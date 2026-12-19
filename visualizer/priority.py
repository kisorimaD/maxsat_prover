"""Presentation of replayed Priority inequalities for both certificate versions."""
from fractions import Fraction

from synthesis.language import require
from verifier.v2 import rational
from verifier.v2.weighted_dispatch import price


def identifier(name, scenario):
    if "part" in scenario:
        return name+"/"+scenario["part"]
    for field, key in (("rare_width", "rare"), ("binary", "count"), ("ternaries", "ternary")):
        if scenario.get(field) is not None:
            name += f"/{key}={scenario[field]}"
    return name


def table(records, short=None):
    """Expand one control row into all joint cases, omitting proved exclusions.

    The base forest witness explains the six initial coordinates. For a
    refined case the two displayed terms use the actual joint powers.
    """
    header = records[0]
    source = short or header
    bases = tuple(rational(source["bases"][k]) for k in "qABCUVDE" if k in source["bases"])
    cases = {r["id"]: r for r in short["branches"]} if short else {}
    exclusions = {}
    checks, decisions, rows = [], [], []
    for row in records:
        if row["kind"] == "decision":
            decisions.append(row)
        if row["kind"] == "supports" or row["kind"] == "induction" and not short:
            checks.append(row)
        if row["kind"] != "branch":
            continue
        name = row["id"]
        case = cases[name] if short else row
        if "exclusion" in case:
            exclusions[name] = case["exclusion"]
            continue
        for scenario in case["scenarios"] if short else [{}]:
            powers = scenario["powers"] if short else [side["powers"] for side in row["effects"]]
            terms = [price(bases, tuple(p)) for p in powers]
            total = rational(scenario["price"] if short else row["cost"])
            require(sum(terms) == total, "displayed terms do not match the verified cost")
            item = {k: row[k] for k in ("family", "drops", "decision", "regimes", "observations")}
            if short:
                item["refinement"] = {k: v for k, v in scenario.items() if k not in ("price", "powers")}
            rows.append(dict(item, id=identifier(name, scenario), effects=case["effects"], powers=powers,
                             terms=list(map(float, terms)), cost=float(total), exact=str(total), slack=float(1-total)))
    if short:
        checks.extend(dict(kind="induction", id=name, checks=values) for name, values in short["induction"].items())
    # Sort before conversion to browser numbers can turn close costs into ties.
    rows.sort(key=lambda r: Fraction(r["exact"]), reverse=True)
    require(len({r["id"] for r in rows}) == len(rows), "ambiguous displayed cases")
    return dict(branches=rows, policy=header["policy"]["nodes"], decisions=decisions,
                checks=checks, exclusions=exclusions, runs=[])
