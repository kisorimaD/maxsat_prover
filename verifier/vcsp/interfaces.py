"""Independently replay a universal monotone two-input representation."""

from vcsp.core import assignments, fields, integer, literals, require, truth


def replay(doc):
    fields(doc, "format", "regions")
    require(
        doc["format"] == "vcsp-interfaces-1" and type(doc["regions"]) is list and len(doc["regions"]) == 2,
        "both triangles of the unit square are required",
    )
    sizes = []
    for i, region in enumerate(doc["regions"]):
        require(type(region) is list and 2 <= len(region) <= 5, "too many output slots")
        seen = set()
        occurrences = []
        units = 0
        for tail, head, coefficients in region:
            integer(tail, -1, 1)
            if tail >= 0:
                require(tail not in seen, "copied tail")
                seen.add(tail)
            else:
                units += len(head) == 1
            require(
                type(head) is list and head and len(set(map(abs, literals(head)))) == len(head),
                "repeated or missing selector",
            )
            for x in head:
                occurrences.append(integer(abs(x), 1, 2))
            require(
                type(coefficients) is list
                and len(coefficients) == 3
                and all(integer(c, 0, 1) >= 0 for c in coefficients)
                and any(coefficients),
                "invalid linear price",
            )
        require(
            seen == {0, 1} and max(occurrences.count(v) for v in set(occurrences)) <= 3,
            "lost an input or introduced a high degree",
        )
        require(len(region) < 5 or units, "no unit discount at a one-slot decrease")
        # A nonnegative linear form dominates the target on a triangle
        # iff it does at the three vertices. Equality everywhere holds
        # if some single extension is tight at all three vertices.
        for mask in range(4):
            goal = ((1, i, i, 0)[mask], (1, 1, 0, 0)[mask], (1, 0, 1, 0)[mask])
            tight = False
            for ones in assignments(sorted(set(occurrences))):
                value = [0] * 3
                for port, body, cost in region:
                    if port >= 0 and mask & (1 << port):
                        continue
                    if any(truth(x, ones) for x in body):
                        continue
                    for j in range(3):
                        value[j] += cost[j]
                require(all(g <= v for g, v in zip(goal, value, strict=True)), "table undercut at a corner")
                tight |= tuple(value) == goal
            require(tight, "no common optimum for this region")
        sizes.append(len(region))
    return dict(status="verified", scope="monotone-two-tail-table", slots=sizes, regions=2, rows=8)


def conditions(config):
    """Derive the admissible sizes from the actual output circuits."""
    from .frontier import guards, layouts

    fields(config, "tests", "table")
    replay(config["table"])
    return guards(config["tests"], layouts(config["table"]))
