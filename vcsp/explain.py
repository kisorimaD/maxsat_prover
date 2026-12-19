"""Readable statements reconstructed from verified local artifacts."""

from decimal import Decimal
from json import dumps

from verifier.vcsp.dispatch import verify

from .core import rational, require
from .pattern import RULE, names, new_names


def text(s):
    return dumps(s, ensure_ascii=False)


def number(x):
    v = rational(x)
    if len(str(v)) < 22:
        return str(v)
    if 10**12 % v.denominator == 0 and abs(v) < 10**12:
        return str(Decimal(v.numerator) / Decimal(v.denominator))
    return f"≈{Decimal(v.numerator) / Decimal(v.denominator):.9g}"


def span(pair):
    a, b = pair
    return str(a) if a == b else f"{a}…{b if b is not None else '∞'}"


def literal(x):
    return ("¬" if x < 0 else "") + f"x{abs(x)}"


def lits(values):
    return ", ".join(map(literal, values)) or "∅"


def window(w):
    terms = [f"внутренних имён {span(w['roles'])}", f"позиций {span(w['slots'])}"]
    for k, label in (("ports", "внешних имён"), ("dirty", "непустых хвостов")):
        if w[k] is not None:
            terms.append(f"{label} ≤ {w[k]}")
    return "все позиции выбранных имён, " + ", ".join(terms)


def gate(op, head, tags):
    args = [literal(x) for x in head] + [f"D[{text(t)}]" for t in tags if t is not None]
    return op.upper() + "(" + ", ".join(args) + ")"


def left(spec):
    if "window" in spec:
        return [window(spec["window"])]
    p = spec["pattern"]
    inner = p["private"]
    outer = sorted(names(p) - set(inner))
    rows = [f"Профиль {p['profile']}. Требуются разные позиции формулы."]
    if inner:
        rows.append("Перечислены все вхождения переменных  " + lits(inner))
    if outer:
        rows.append("Допустимы внешние вхождения переменных  " + lits(outer))
    if p["profile"] == "minones":
        rows.append("Инверсия имён запрещена. Внешние роли могут совпадать.")
    else:
        rows.append("Разным ролям соответствуют разные переменные. Можно менять полярность роли.")
    w = p["weights"]
    if w == "hard":
        rows.append("Жёсткие клаузы. За каждое истинное имя платим один раз.")
    elif w == "layer":
        rows.append(
            "Общий слой λ = min wᵢ. Неизрасходованная часть каждого веса остаётся на исходной позиции."
        )
    elif w == "*":
        rows.append("Каждый вес wᵢ положителен и независим.")
    else:
        rows.append("Фиксированные веса в порядке позиций  " + text(w))
    if p["tails"]:
        groups = {}
        for tag in dict.fromkeys(t for _, _, t in p["rows"] if t is not None):
            groups.setdefault(span(p["tails"][tag]), []).append(text(tag))
        for size, tags in groups.items():
            rows.append(f"Ширина {size} у хвостов " + ", ".join(tags))
    rows.extend(f"  C{i} = {gate(op, head, [t])}" for i, (op, head, t) in enumerate(p["rows"]))
    if spec.get("outside"):
        rows.append("Каждый из этих литералов должен входить во внешнюю OR  " + lits(spec["outside"]))
    return rows


def guard(query):
    if "count" in query:
        mode = (
            "непересекающихся по позициям" if query["mode"] == "disjoint" else "с различными наборами позиций"
        )
        return [f"Число вхождений {mode} в диапазоне {span(query['between'])}", *left(query["count"])]
    flag = "Требуется вхождение" if query["exists"] else "Требуется отсутствие вхождений"
    if "probe" in query:
        flag = "Должно найтись" if query["exists"] else "Должно отсутствовать"
        return [
            f"{flag} множество из {query['arity']} меток {text(query['probe'])} "
            f"на ≤ {query['limit']} позициях"
        ]
    links = ", ".join(f"{literal(a)} ↦ {literal(b)}" for a, b in query.get("bind", ()))
    return [flag + (f" при {links}" if links else ""), *left(query)]


def branch(p, a):
    pins = ", ".join(f"x{abs(x)}={int(x > 0)}" for x in a["pin"])
    if pins:
        yield "Фиксации во всей формуле  " + pins
    extra = sorted(new_names(p, a))
    if extra:
        yield "Свежие имена  " + lits(extra)
    yield "Сохранить до подстановки  " + (", ".join(f"C{i}" for i in a["keep"]) or "∅")
    for op, head, group in a["emit"]:
        tags = [p["rows"][i][2] for i in group]
        if p["weights"] == "layer":
            tags = list(dict.fromkeys(tags))
            weight = "λ"
        elif p["weights"] == "hard":
            weight = "hard"
        else:
            weight = "min(" + ", ".join(f"w{i}" for i in group) + ")"
        yield f"Добавить {gate(op, head, tags)}    вес {weight}    источники {text(group)}"


def describe(item, prices=None):
    if "id" in item:
        origin = {"manual": "задана вручную", "synthesized": "получена поиском", "transferred": "перенесена"}
        yield f"Запись {text(item['id'])}    {origin[item['origin']]}"
    if "rule" in item:
        p = item["rule"]["pattern"]
        yield from left(dict(pattern=p, outside=item.get("outside", [])))
    else:
        yield from left(item)
    for t in item.get("tests", []):
        yield from ("  " + s for s in guard(t))
    if "window" in item:
        yield f"Искать и проверить выход заново для каждого вхождения в {item['profile']}."
        return
    if "rule" not in item:
        yield "Наблюдение без действия."
        return
    path = item.get("derivation", [])
    actions = item["rule"]["actions"]
    yield "На каждой границе минимум по ветвям равен исходному минимуму."
    for j, a in enumerate(actions):
        steps = (len(path[j]) - 1 if isinstance(path[0], list) else len(path)) if path else 0
        yield f"Ветвь {j + 1}" + (f"    Проверено правок {steps}" if steps else "")
        yield from ("  " + s for s in branch(p, a))
        if prices:
            c = prices["arms"][j]["claim"]
            dk = "" if c["k"] is None else f"    Δk ≤ {c['k']}"
            yield f"  Δm ≤ {c['m']}{dk}    Верхняя цена {number(c['price'])}"


def rules(doc, result, key):
    kind = doc["format"]
    claims = {}
    if kind == "vcsp-impact-1":
        claims = {row["id"]: row for row in doc["steps"]}
    if kind in ("vcsp-impact-1", "vcsp-composition-1"):
        entries = doc["library"]["entries"]
        for name, value in doc["point"].items():
            if isinstance(value, dict):
                cap = f", предел {value['cap']}" if "cap" in value else ""
                yield f"Цена {text(name)}  {number(value['base'])} для {value['mode']} от {text(value['of'])}{cap}"
            else:
                yield f"Цена {text(name)}  {number(value)}"
    elif kind == "vcsp-library-1":
        entries = doc["entries"]
    elif kind == RULE:
        entries = [dict(rule=doc)]
    else:
        require(key is None, "no entry IDs in this artifact")
        yield from structural(doc, result)
        return
    selected = [item for item in entries if key is None or item.get("id") == key]
    require(selected, "unknown entry ID")
    for item in selected:
        ident = item.get("id")
        yield ""
        yield from describe(item, claims.get(ident))
        if ident in claims:
            cost = result["rules"][ident]["price"]
            yield f"Сумма верхних цен {number(cost)} " + ("< 1" if rational(cost) < 1 else "≥ 1")
    if kind == "vcsp-composition-1":
        yield f"\nНа данном входе листьев {result['leaves']}, цена всего дерева {number(result['price'])}."
        queue = [doc["tree"]]
        while queue:
            node = queue.pop()
            if "leaf" in node:
                continue
            if key is None or key == node["use"]:
                m = node["match"]
                yield f"{text(node['use'])}    Имена {text(m.get('roles', m.get('private')))}    Позиции {text(m.get('positions', m.get('take')))}"
            queue.extend(reversed(node["children"]))


def structural(doc, result):
    if doc["format"] == "vcsp-refutation-1":

        def display(value):
            return "∞" if value is None else str(value)

        p = doc["rule"]["pattern"]
        yield "Предложенное правило опровергнуто."
        yield from left(dict(pattern=p, outside=doc["outside"]))
        for test in doc["tests"]:
            yield from guard(test)
        yield f"Подстановка  {text(doc['match']['roles'])}    Позиции {text(doc['match']['positions'])}"
        yield "Полная формула до замены"
        for i, (op, args, w) in enumerate(doc["input"]["factors"]):
            yield f"  {i}    {gate(op, args, [])}    вес {display(w)}"
        for j, (action, outcome) in enumerate(
            zip(doc["rule"]["actions"], result["branches"], strict=True), 1
        ):
            yield f"Ветвь {j}    Минимум {display(outcome['value'])}"
            yield from ("  " + s for s in branch(p, action))
        yield f"Минимум до замены {display(result['before'])}, после замены {display(result['after'])}."
    elif doc["format"] == "vcsp-boundary-1":
        for test in doc["tests"]:
            yield from guard(test)
        yield "Проверяемый блок  " + window(doc["block"])
        if result["excluded"]:
            yield "Такой блок исключён."
        else:
            b = result["lower"]
            yield f"Внешних имён ≥ {b['ports']}, непустых хвостов ≥ {b['dirty']}, внешних вхождений ≥ {b['incidences']}."
        if result["applies_to_sample"] is not None:
            yield "Условия на примере " + ("выполнены." if result["applies_to_sample"] else "нарушены.")
    elif doc["format"] == "vcsp-transport-1":
        yield f"Метки {text(result['probe'])}, степень от {result['degree']}. Нужна инъекция в позиции."
        for test in doc["guards"]:
            yield from guard(test)
        for rule in doc["rules"]:
            yield from describe(dict(rule=rule))
        yield f"При падении числа позиций на d теряется не более {result['tail_rate']}·d меток."
        yield "Предел для полных носителей по числу выбывших позиций  " + text(result["full"])
    elif doc["format"] == "vcsp-patches-1":
        yield f"Фиксации {lits(doc['pins'])}. Проверено шагов {result['steps']}. Цена {number(result['ratio'])}."
        for fact in doc["facts"]:
            e = fact["effect"]
            yield f"Метки {text(fact['probe'])}    Потеря ≤ {e['bound']}    Исчезли {text(e['missing'])}"
            yield f"Источники оставшихся позиций  {text(e['origins'])}"
    elif doc["format"] == "vcsp-window-1":
        yield window(doc["query"]["window"])
        hit = doc["witness"]
        if hit is None:
            yield "На данном входе вхождений нет."
        else:
            yield "Найденное вхождение  " + text(hit)
            if "patch" in doc and doc["patch"] is not None:
                yield "Цена найденной замены  " + number(doc["price"])
    elif doc["format"] == "vcsp-window-family-1":
        yield "Допустимые условия для поиска блока с полной окрестностью"
        for test in doc["tests"]:
            yield window(test["window"])
    else:
        raise ValueError(
            "expected a local rule, counterexample, library, impact, composition, window, boundary, transport or patches"
        )


def explain(doc, key=None):
    result = verify(doc)
    require(result["status"] == "verified", "unresolved obligations, use verify for details")
    return "\n".join([f"Проверено    {result['scope']}", *rules(doc, result, key)])
