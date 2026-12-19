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

vcsp: $(BINDIR)/vcsp-cover
	python3 -m vcsp catalog --out $(VCSP_DIR)/catalog.json
	python3 -m vcsp interfaces --out $(VCSP_DIR)/interfaces.json
	python3 -m vcsp frontier --out $(VCSP_DIR)/frontier.json
	python3 -m vcsp transfer --catalog $(VCSP_DIR)/catalog.json --out $(VCSP_DIR)/transfer.json
	python3 -m vcsp local experiments/vcsp/minority.json --out $(VCSP_DIR)/minority.json
	python3 -m vcsp local experiments/vcsp/mixed.json --out $(VCSP_DIR)/mixed.json
	python3 -m vcsp local experiments/vcsp/coupled.json --out $(VCSP_DIR)/coupled.json
	OPENBLAS_NUM_THREADS=1 python3 -m vcsp policy weighted --out $(VCSP_DIR)/weighted.json
	python3 -m vcsp lower $(VCSP_DIR)/weighted.json --out $(VCSP_DIR)/lower.json
	python3 -m vcsp policy minones --out $(VCSP_DIR)/minones.json
	python3 -m vcsp policy signed --out $(VCSP_DIR)/signed.json
	python3 -m vcsp policy signed --ratio 3 --residual $(VCSP_DIR)/weighted.json --out $(VCSP_DIR)/signed-3.json
	python3 -m vcsp policy signed --ratio 6 --residual $(VCSP_DIR)/weighted.json --out $(VCSP_DIR)/signed-6.json

vcsp-attained:
	python3 -E -S -m vcsp policy weighted --prices experiments/vcsp/prices.json --out $(VCSP_DIR)/control.json
	python3 -E -S -m vcsp lower $(VCSP_DIR)/control.json --minimize --witness tests/fixtures/vcsp/attain-3.wcnf \
		--witness tests/fixtures/vcsp/attain-4.wcnf --witness tests/fixtures/vcsp/attain-5.wcnf \
		--out $(VCSP_DIR)/attained.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/attained.json

vcsp-mine: vcsp-attained
	python3 -E -S -m vcsp mine $(VCSP_DIR)/attained.json --out $(VCSP_DIR)/mined.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/mined.json
	python3 -E -S -m vcsp explain $(VCSP_DIR)/mined.json
	python3 -E -S -m vcsp compose weighted tests/fixtures/vcsp/dirty.wcnf --library $(VCSP_DIR)/mined.json \
		--depth 1 --out $(VCSP_DIR)/mined-chain.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/mined-chain.json
	python3 -E -S -m vcsp solve $(VCSP_DIR)/control.json tests/fixtures/vcsp/dirty.wcnf \
		--prefix $(VCSP_DIR)/mined-chain.json --audit

vcsp-demo: $(BINDIR)/vcsp-cover
	python3 -m vcsp boundary experiments/vcsp/windows.json --roles 3 3 --slots 6 8 \
		--profile weighted --instance tests/fixtures/vcsp/port4.wcnf --out $(VCSP_DIR)/boundary.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/boundary.json
	python3 -m vcsp interactive --script experiments/vcsp/session.txt
	python3 -m vcsp refute $(VCSP_DIR)/open.json --id split --out $(VCSP_DIR)/rejected.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/rejected.json
	python3 -E -S -m vcsp explain $(VCSP_DIR)/rejected.json
	python3 -m vcsp interactive --script experiments/vcsp/counts.txt
	python3 -m vcsp rewrite weighted tests/fixtures/vcsp/lift.wcnf --library $(VCSP_DIR)/counted.json \
		--no-learn --depth 1 --out $(VCSP_DIR)/counted-chain.json \
		--point '{"m":"3/2","copies":{"of":"opposite","mode":"supports","base":2},"blocks":{"of":"opposite","mode":"disjoint","cap":3,"base":"2/3"}}'
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/counted-chain.json
	python3 -m vcsp interactive --script experiments/vcsp/impact.txt
	python3 -m vcsp impact $(VCSP_DIR)/contact.json --point '{"m":"4/3"}' --out $(VCSP_DIR)/m-only.json
	python3 -m vcsp impact $(VCSP_DIR)/contact.json --out $(VCSP_DIR)/discount.json \
		--point '{"m":"4/3","singles":{"of":"single","mode":"supports","base":"9/10"}}'
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/discount.json
	python3 -m vcsp compose weighted tests/fixtures/vcsp/contact.wcnf --library $(VCSP_DIR)/discount.json \
		--depth 1 --out $(VCSP_DIR)/discount-chain.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/discount-chain.json
	python3 -m vcsp tune experiments/vcsp/pivots.json --features 0 --out $(VCSP_DIR)/scalar.json
	python3 -m vcsp tune experiments/vcsp/pivots.json --out $(VCSP_DIR)/tuned.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/tuned.json
	python3 -m vcsp compose weighted tests/fixtures/vcsp/pivots.wcnf --library $(VCSP_DIR)/tuned.json \
		--depth 1 --out $(VCSP_DIR)/tuned-chain.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/tuned-chain.json
	python3 -m vcsp tune experiments/vcsp/branches.json --depth 2 --limit 2000 --out $(VCSP_DIR)/branches.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/branches.json
	python3 -m vcsp compose weighted tests/fixtures/vcsp/dirty.wcnf --library $(VCSP_DIR)/branches.json \
		--depth 1 --out $(VCSP_DIR)/branches-chain.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/branches-chain.json
	python3 -m vcsp rewrite minones tests/fixtures/vcsp/chain.cnf --depth 1 \
		--library $(VCSP_DIR)/project.json --no-learn --out $(VCSP_DIR)/chain-minones.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/chain-minones.json
	python3 -m vcsp window weighted tests/fixtures/vcsp/tails.wcnf --roles 3 3 --slots 6 8 --dirty 2 \
		--out $(VCSP_DIR)/window.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/window.json
	python3 -m vcsp discover weighted tests/fixtures/vcsp/lift.wcnf --private 1 --private 2 --port 3 \
		--depth 2 --out $(VCSP_DIR)/lift.json
	python3 -m vcsp transport $(VCSP_DIR)/lift.json --pair-limit 4 --instance tests/fixtures/vcsp/chain.wcnf \
		--out $(VCSP_DIR)/transport.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/transport.json
	python3 -m vcsp rewrite weighted tests/fixtures/vcsp/lift.wcnf --slots 2 --limit 2000 \
		--export $(VCSP_DIR)/learned.json --out $(VCSP_DIR)/rewrite.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/rewrite.json
	python3 -m vcsp compose weighted tests/fixtures/vcsp/ports.wcnf --library obj/vcsp/manual.json \
		--depth 2 --point '{"m":"3/2"}' --out $(VCSP_DIR)/combined.json
	python3 -m vcsp reduce weighted tests/fixtures/vcsp/chain.wcnf --pin 1 --slots 2 --private 1 \
		--out $(VCSP_DIR)/chain.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/combined.json
	python3 -E -S verify_vcsp.py $(VCSP_DIR)/chain.json

check-vcsp: $(BINDIR)/vcsp-cover
	python3 -m unittest discover -s tests -p 'test_vcsp*.py' -v

check-vcsp-blind:
	python3 tests/vcsp_blind.py --out $(VCSP_DIR)/blind

vcsp-experiment: $(BINDIR)/vcsp-cover
	python3 -m vcsp experiment --long --out $(VCSP_DIR)/experiment

vcsp-counterexamples:
	python3 -E -S tests/vcsp_counterexamples.py --out $(VCSP_DIR)/counterexamples

check-vcsp-long: check-vcsp vcsp vcsp-attained vcsp-demo certificate-minones vcsp-experiment
	python3 -E -S tests/vcsp_counterexamples.py --source $(VCSP_DIR)/transfer.json \
		--policies $(VCSP_DIR) --out $(VCSP_DIR)/counterexamples
	python3 tests/vcsp_blind.py --legacy --out $(VCSP_DIR)/blind
	python3 tests/vcsp_conflicts.py --count 2000 --seed 681 $(VCSP_DIR)/minones.json
	python3 tests/vcsp_signed.py --count 300 --seed 321 $(VCSP_DIR)/signed-3.json $(VCSP_DIR)/signed-6.json
	python3 tests/vcsp_offers.py --count 300 --seed 294 $(VCSP_DIR)/weighted.json
	python3 tests/vcsp_directed.py --count 6000 --seed 249 $(VCSP_DIR)/weighted.json
	python3 tests/vcsp_incidences.py --count 1000 --seed 565 $(VCSP_DIR)/weighted.json
	python3 tests/vcsp_stress.py --count 3000 --seed 247 $(VCSP_DIR)/weighted.json \
		$(VCSP_DIR)/signed.json $(VCSP_DIR)/signed-3.json $(VCSP_DIR)/signed-6.json $(VCSP_DIR)/minones.json

.PHONY: vcsp vcsp-attained vcsp-mine vcsp-demo vcsp-counterexamples check-vcsp check-vcsp-blind vcsp-experiment check-vcsp-long
