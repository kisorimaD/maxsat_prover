CXX = g++
CXXFLAGS = -std=c++17 -Iinclude
LDFLAGS = 

EXE = maxsat_prover
SRCDIR = src
BINDIR = obj
TEST_EXE = $(BINDIR)/cpp_tests

OBJECTS = $(patsubst $(SRCDIR)/%.cpp,$(BINDIR)/%.o,$(wildcard $(SRCDIR)/*.cpp))
CORE_OBJECTS = $(filter-out $(BINDIR)/main.o $(BINDIR)/cli.o,$(OBJECTS))

all: $(EXE)

$(EXE): $(OBJECTS)
	$(CXX) $(OBJECTS) -g -O3 -o $(EXE) $(LDFLAGS)
	
$(BINDIR)/%.o: $(SRCDIR)/%.cpp | $(BINDIR)
	$(CXX) $(CXXFLAGS) -g -O3 -c -MMD -MP -o $@ $<

$(BINDIR)/cpp_tests.o: tests/cpp_tests.cpp | $(BINDIR)
	$(CXX) $(CXXFLAGS) -g -O3 -c -MMD -MP -o $@ $<

$(TEST_EXE): $(CORE_OBJECTS) $(BINDIR)/cpp_tests.o
	$(CXX) $^ -g -O3 -o $@ $(LDFLAGS)

-include $(OBJECTS:.o=.d) $(BINDIR)/cpp_tests.d

$(BINDIR):
	mkdir -p $(BINDIR)

clean:
	rm -rf $(BINDIR) $(EXE)

check: $(EXE) $(TEST_EXE) $(BINDIR)/fold.json
	./$(TEST_EXE)
	python3 -m unittest discover -s tests -v

certificate: $(EXE)
	printf '13803/10000 3 2\n' | ./$(EXE) generate > pre_certificate.jsonl
	python3 stitch_certificate.py pre_certificate.jsonl proof_tree.json
	python3 verify_certificate.py proof_tree.json

.PHONY: clean all check certificate

check-v2: $(EXE) $(TEST_EXE)
	./$(TEST_EXE)
	python3 -m unittest discover -s tests -p test_compat.py -v
	python3 -m unittest discover -s tests -p test_v2.py -v

.PHONY: check-v2

$(BINDIR)/fold.inc $(BINDIR)/fold.json &: fold_synth.py | $(BINDIR)
	python3 fold_synth.py --out $(BINDIR)/fold.json --cpp $(BINDIR)/fold.inc

$(BINDIR)/reductions.o: $(BINDIR)/fold.inc
$(BINDIR)/reductions.o: CXXFLAGS += -I$(BINDIR)

check-fold: $(EXE) $(TEST_EXE) $(BINDIR)/fold.json
	python3 verify_fold.py $(BINDIR)/fold.json
	./$(TEST_EXE)
	python3 -m unittest discover -s tests -p test_fold_v2.py -v

.PHONY: check-fold

PRIORITY_DIR = $(BINDIR)/priority

certificate-weighted-priority: $(EXE)
	./$(EXE) generate-v2 --profile weighted-priority-v2 --target 5211/4000 \
		--policy profiles/weighted_priority.json --out $(PRIORITY_DIR)/proof.jsonl \
		--unresolved $(PRIORITY_DIR)/open.jsonl
	python3 verify_certificate_v2.py $(PRIORITY_DIR)/proof.jsonl --profile weighted-priority-v2 \
		--report $(PRIORITY_DIR)/report.json
	cp profiles/priority_lemmas.json profiles/weighted_priority.json $(PRIORITY_DIR)/

check-weighted-priority: $(EXE)
	python3 -m unittest discover -s tests -p test_weighted_priority.py -v

check-weighted-reference: $(EXE)
	python3 tests/priority_reference.py

.PHONY: certificate-weighted-priority check-weighted-priority check-weighted-reference

MINONES_DIR = $(BINDIR)/minones

certificate-minones: $(EXE)
	./$(EXE) generate-v2 --profile minones-v2 --target 1486/625 --policy profiles/minones.json \
		--out $(MINONES_DIR)/proof.jsonl --terminal-out $(MINONES_DIR)/repair.json \
		--unresolved $(MINONES_DIR)/open.jsonl
	python3 verify_certificate_v2.py $(MINONES_DIR)/proof.jsonl --profile minones-v2 \
		--report $(MINONES_DIR)/report.json
	python3 -m verifier.v2.repair $(MINONES_DIR)/repair.json

check-minones: certificate-minones $(TEST_EXE)
	./$(TEST_EXE)
	python3 -m unittest discover -s tests -p test_minones.py -v

check-minones-reference: $(EXE)
	python3 tests/minones_reference.py

.PHONY: certificate-minones check-minones check-minones-reference

SEARCH_DIR = $(BINDIR)/search

certificate-search: $(EXE)
	python3 -m search.driver --profile weighted-priority-v2 --mode fit-measure --seed 0 --out $(SEARCH_DIR)/weighted
	python3 -m search.driver --profile minones-v2 --out $(SEARCH_DIR)/minones
	python3 -m search.driver --profile minones-components-sat-v2 --out $(SEARCH_DIR)/components
	python3 -m search.driver --profile signed-conditions-v2 --tau 3 --out $(SEARCH_DIR)/signed

check-search: certificate-search
	SEARCH_RESULTS=$(abspath $(SEARCH_DIR)) python3 -m unittest discover -s tests -p test_search.py -v

.PHONY: certificate-search check-search

# Reuse an existing proof, including a locally fitted measure.
visualize: $(EXE)
	@test -f $(PRIORITY_DIR)/proof.jsonl || $(MAKE) certificate-weighted-priority
	python3 visualize.py $(PRIORITY_DIR)/proof.jsonl --html $(PRIORITY_DIR)/index.html

.PHONY: visualize

# Standalone synthesis worker. Deliberately omit the v1/v2 dispatchers.
LOCAL_OBJECTS = $(addprefix $(BINDIR)/,cnf.o reductions.o block.o residual_search.o group_cover.o measure.o cert_json.o)
$(BINDIR)/local-worker: search/local_worker.cpp $(LOCAL_OBJECTS)
	$(CXX) $(CXXFLAGS) -O3 $^ -o $@ $(LDFLAGS)

all check: $(BINDIR)/local-worker
$(BINDIR)/finite-worker: search/finite_worker.cpp | $(BINDIR)
	$(CXX) $(CXXFLAGS) -O3 $< -o $@
all check: $(BINDIR)/finite-worker

SYNTHESIS_DIR = $(BINDIR)/synthesis
synthesis-triples: $(BINDIR)/local-worker
	python3 -m search.synthesize --config experiments/weighted-triples.json --out $(SYNTHESIS_DIR)/triples
	python3 -m search.synthesize --config experiments/weighted-triples.json --out $(SYNTHESIS_DIR)/triples-fit \
		--refit-from $(SYNTHESIS_DIR)/triples/proof.jsonl

synthesis: all synthesis-triples
	python3 -m search.synthesize --config experiments/weighted-31.json --out $(SYNTHESIS_DIR)/31
	python3 -m search.synthesize --config experiments/weighted-22.json --out $(SYNTHESIS_DIR)/22
	python3 -m search.synthesize --config experiments/weighted-root.json --out $(SYNTHESIS_DIR)/root
	python3 -m search.synthesize --config experiments/weighted-root-matching.json --out $(SYNTHESIS_DIR)/root-matching
	python3 -m search.synthesize --config experiments/finite-3.json --out $(SYNTHESIS_DIR)/finite-3
	python3 -m search.synthesize --config experiments/finite-small.json --out $(SYNTHESIS_DIR)/small
	python3 -m search.synthesize --config experiments/minones-coupled.json --out $(SYNTHESIS_DIR)/coupled

check-synthesis: all $(TEST_EXE)
	./$(TEST_EXE)
	python3 -m unittest discover -s tests -p 'test_synthesis*.py' -v

check-synthesis-blind:
	python3 tests/synthesis_blind.py --out $(SYNTHESIS_DIR)/blind

check-synthesis-ablation: $(BINDIR)/finite-worker
	python3 -m search.ablation --config experiments/ablation.json --out $(SYNTHESIS_DIR)/ablation

check-synthesis-long: all check-synthesis-blind certificate-minones check-synthesis-ablation
	python3 -m search.synthesize --config experiments/weighted-root.json --out $(SYNTHESIS_DIR)/one-leaf \
		--import-tree $(SYNTHESIS_DIR)/blind/root/tree.json --hole /no/yes/next
	python3 -m search.synthesize --config experiments/weighted-components.json --out $(SYNTHESIS_DIR)/components
	OPENBLAS_NUM_THREADS=1 python3 -m search.synthesize --config experiments/priority-compatibility.json --out $(SYNTHESIS_DIR)/priority-compatibility
	OPENBLAS_NUM_THREADS=1 python3 -m search.synthesize --config experiments/priority-free.json --out $(SYNTHESIS_DIR)/priority-free
	OPENBLAS_NUM_THREADS=1 python3 -m search.synthesize --config experiments/priority-short.json --out $(SYNTHESIS_DIR)/priority-short
	OPENBLAS_NUM_THREADS=1 python3 -m search.synthesize --config experiments/priority-incidence.json --out $(SYNTHESIS_DIR)/priority-incidence
	OPENBLAS_NUM_THREADS=1 python3 -m search.synthesize --config experiments/priority-marked.json --out $(SYNTHESIS_DIR)/priority-marked
	python3 -m search.synthesize --config experiments/finite-all.json --out $(SYNTHESIS_DIR)/finite-all
	OPENBLAS_NUM_THREADS=1 python3 tests/synthesis_long.py --out $(SYNTHESIS_DIR)

SYNTHESIS_JOBS ?= 2
check-synthesis-observations: $(BINDIR)/finite-worker
	python3 tests/synthesis_observations.py --out $(SYNTHESIS_DIR)

check-synthesis-weights: synthesis
	python3 tests/synthesis_weights.py --out $(SYNTHESIS_DIR)

check-synthesis-exhaustive: check-synthesis-long check-synthesis-observations
	python3 tests/synthesis_marked.py --out $(SYNTHESIS_DIR)
	python3 tests/synthesis_stress.py --out $(SYNTHESIS_DIR)
	python3 tests/synthesis_exhaustive.py --jobs $(SYNTHESIS_JOBS) --out $(SYNTHESIS_DIR)

synthesis-replay: synthesis check-synthesis-long check-synthesis-observations
	python3 -E -S -m search.bundle --out $(SYNTHESIS_DIR)

.PHONY: synthesis synthesis-triples check-synthesis check-synthesis-blind check-synthesis-ablation check-synthesis-long \
	check-synthesis-observations check-synthesis-weights check-synthesis-exhaustive synthesis-replay

VCSP_DIR = $(BINDIR)/vcsp
$(BINDIR)/vcsp-cover: vcsp/cover_worker.cpp include/cover_problem.h | $(BINDIR)
	$(CXX) $(CXXFLAGS) -O3 $< -o $@

check: $(BINDIR)/vcsp-cover
