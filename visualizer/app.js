"use strict";
const $ = selector => document.querySelector(selector);
const initial = JSON.parse($("#data").textContent);
const esc = s => String(s).replaceAll("&", "&amp;").replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;").replaceAll('"', "&quot;");
const json = x => `<pre>${esc(JSON.stringify(x, null, 2))}</pre>`;
const details = (name, body) => `<details><summary>${name}</summary>${body}</details>`;
const pair = ([n,d]) => Number(n)/Number(d);
const fmt = x => x.toFixed(11).replace(/0+$/, "").replace(/\.$/, "");
const costText = r => r.slack > 0 && r.slack < 5e-12 ? "1 − " + r.slack.toExponential(3) : fmt(r.cost);
const drop = n => n === 9 ? "9+" : n;
const vector = arr => "(" + arr.join(", ") + ")";
const tag = text => `<span class="tag">${esc(text)}</span>`;
const questions = {
    root: "Осталось не более шести клауз?",
    connected: "Есть несколько компонент?",
    pair: "Две переменные вместе входят не более чем в четыре клаузы?",
    big: "Есть переменная степени не ниже 6?",
    five: "Есть переменная степени 5?",
    "five-kind": "Единственное редкое вхождение лежит в неединичной клаузе?",
    guard: "Есть защищённое вхождение?",
    "five-sign": "Редкое вхождение образует единичную клаузу?",
    rare: "Есть центр (3,1) с неединичной редкой клаузой?",
    cubic: "Все переменные имеют степень 3?",
    active: "Есть переменная, отличная от синглтона?",
    regular: "Все переменные имеют степень 4?",
    balanced: "Есть центр с двумя вхождениями каждого знака?",
    wide: "Центр (2,2) входит в небинарную клаузу?",
    contact: "Центр (2,2) соседствует с синглтоном?",
    "mixed-22": "Центр (2,2) соседствует с переменной степени 3?",
    port: "Две общие клаузы и не более одной граничной переменной?",
    "mixed-contact": "Центр (2,2) соседствует с синглтоном в бинарной клаузе?",
    "mixed-singleton": "Синглтон степени 4 соседствует с переменной степени 3?"
};
const actions = {
    tiny: "Решить напрямую по маскам удовлетворённых клауз.",
    split: "Решить компоненты независимо и сложить штрафы.",
    "pair-reduce": "Заменить локальную пару переменных эквивалентным блоком.",
    large: "Ветвиться по переменной максимальной степени. Для неединичного редкого вхождения в правой ветви зафиксировать соседа.",
    "five-rare": "Ветвиться по центру степени 5. В правой ветви зафиксировать соседний литерал редкой клаузы ложным.",
    "guard-delete": "Удалить защищённое вхождение и повторить упрощение.",
    "five-singleton": "Ветвиться по переменной типа (4,1) с единичной редкой клаузой.",
    "five-32": "Ветвиться по переменной типа (3,2).",
    "four-rare": "Ветвиться по центру типа (3,1) с неединичной редкой клаузой.",
    "cubic-branch": "Выбрать центр степени 3 с предпочтением переменной без единичных клауз. Допускается одно перенаправление.",
    cover: "Решить задачу покрытия со штрафами. После обработки троек использовать взвешенное паросочетание.",
    "regular-22": "Ветвиться по центру (2,2), входящему в клаузу ширины, отличной от двух.",
    "regular-contact": "Ветвиться по центру (2,2), соседнему с синглтоном.",
    binary: "Зафиксировать меньшую часть разбиения и решить оставшиеся пути и циклы.",
    "one-port": "Заменить блок таблицей оптимумов по граничной переменной.",
    "mixed-balanced": "Ветвиться по центру (2,2), соприкасающемуся с переменной степени 3.",
    "balanced-contact": "Выбрать центр (2,2) в бинарной клаузе с синглтоном.",
    "singleton-branch": "Ветвиться по центру (3,1) с единичной редкой клаузой и соседом степени 3. Предпочитать одну общую клаузу.",
    impossible: "Исключено предыдущими проверками."
};
let data, report, rows, selected, groups, family, tab, tabs;
const button = (cmd, value, text, cls="") =>
    `<button class="${cls}" data-cmd="${cmd}" data-key="${esc(value)}">${text}</button>`;
const option = (v, text, current) =>
    `<option value="${esc(v)}" ${v===current?"selected":""}>${esc(text)}</option>`;
const metric = (label, value) => `<div class="metric"><b>${value}</b>${label}</div>`;
const go = (key, label) => button("tab", key, label + " →", "link");

function start(model) {
    data = model;
    report = data.report;
    rows = data.branches || data.rows;
    selected = 0;
    family = "";
    groups = new Map();
    if (data.view === "priority" || data.branches) {
        for (const [i,r] of rows.entries()) {
            if (!groups.has(r.family)) groups.set(r.family, []);
            groups.get(r.family).push(i);
        }
        resetGraphs();
        tabs = {policy:"Граф алгоритма", execution:"Дерево выполнения", priority:"Анализ сложности"};
    }
    if (data.view === "strategies") {
        rows.sort((a,b) => b.cost-a.cost);
        tabs = {strategies:"Стратегии"};
    } else if (data.view === "synthesis") {
        tabs = {synthesis:"Дерево и цены", setup:"Эксперимент"};
        if (data.branches) Object.assign(tabs, {policy:"Резервный алгоритм", priority:"Неравенства · "+rows.length});
    } else if (data.view !== "priority") tabs = {records:"Стратегия"};
    if (report.lemmas.length || data.view !== "synthesis") tabs.lemmas = "Леммы · " + report.lemmas.length;
    tabs.report = "Отчёт";
    const min = report.profile.startsWith("minones");
    const title = min ? "Min-Ones 3-SAT" : report.profile.startsWith("signed") ? "Signed OR/AND" : "Weighted MaxSAT";
    document.title = title + " · " + data.q + " — MaxSAT Prover";
    $("#filename").textContent = data.filename;
    $("#lookup").value="";
    $("#lookup").hidden = !groups.size;
    $("#ids").innerHTML = groups.size ? rows.map(r=>option(r.id,"",null)).join("") : "";
    if (data.view === "synthesis") {
        synthesisView.start(title);
        return show("synthesis");
    }
    $("#summary").innerHTML = `
      <div><h1>${title} <span title="q = ${esc(data.target)}">O*(${esc(data.q)}<sup>${min?"k":"m"}</sup>)</span></h1>
      <div class="line"><code>${esc(report.profile)}</code>
      ${button("tab","lemmas","✓ Проверен с допущениями","verified")}</div></div>
      <div class="stats">${metric("Узлы",report.nodes)}
      ${groups.size ? metric("Семейства",groups.size)+metric("Случаи",rows.length) : ""}
      ${data.view==="strategies"?metric("Стратегии",rows.length):""}
      ${metric("Открыто",report.open)}</div>`;
    show(groups.size ? "policy" : data.view);
}

function show(next) {
    tab = next;
    const activeTab = tab==="measure" ? "priority" : tab;
    $("nav").innerHTML = Object.entries(tabs).map(([k,v])=>button("tab",k,v,k===activeTab?"active":"")).join("");
    $("nav").scrollLeft = $("nav .active").offsetLeft - $("nav").offsetLeft - 20;
    const section = ({priority,policy,execution,measure,strategies,records,lemmas,
        synthesis:synthesisView.render, setup:synthesisView.setup,
        report:()=>`<article><h2>Результат проверки</h2>${json(report)}</article>`})[tab]();
    const sub = activeTab==="priority" ? `<div class="subnav">
        ${button("tab","priority","Карта ветвлений",tab==="priority"?"chosen":"")}
        ${button("tab","measure","Потенциал и проверки",tab==="measure"?"chosen":"")}</div>` : "";
    $("#view").innerHTML = sub + section;
    if (tab==="synthesis") synthesisView.bind();
    if (tab==="policy" || (tab==="execution" && data.runs.length)) drawGraph();
    const active=$(".families .chosen");
    if (active && active.parentElement.scrollWidth>active.parentElement.clientWidth)
        active.parentElement.scrollLeft=active.offsetLeft-active.parentElement.offsetLeft-10;
}

function priority() {
    const indices = groups.get(family) || rows.map((r,i)=>i);
    const cells = new Map();
    for (const i of indices) {
        const key = rows[i].drops.join();
        if (!cells.has(key)) cells.set(key,[]);
        cells.get(key).push(i);
    }
    const current = rows[selected].drops.join();
    const item = (name, group) => button("family",name,
        `<span>${name || "Все семейства"}</span><small>${group.length}</small>`, name===family?"chosen":"");
    const side = `<aside class="families"><h2>Семейства</h2>${item("",rows)}
        ${Array.from(groups, ([name,group])=>item(name,group)).join("")}</aside>`;
    const heat = ["#eff4fb","#dce9fc","#bed6fd","#8cb6f9","#548bed","#2b63ca","#194797","#102c63"];
    const levels = [.35,.5,.65,.8,.9,.98,.999];
    let grid = "<b></b>";
    const axis = n => `<b>${drop(n)}</b>`;
    for(let n=1;n<=9;n++) grid+=axis(n);
    for(let x=1;x<=9;x++) {
        grid+=axis(x);
        for(let y=1;y<=9;y++) {
            const key = [x,y].join(), ids=cells.get(key);
            if(!ids) { grid+='<div class="blank"></div>'; continue; }
            const best=rows[ids[0]], n=levels.filter(t=>best.cost>=t).length;
            const tooltip = `Δm = (${drop(x)}, ${drop(y)}) · ${ids.length} вар. · max ${costText(best)} · ${best.id}`;
            grid+=`<button data-cmd="pick" data-key="${ids[0]}" title="${esc(tooltip)}"
                aria-label="${esc(tooltip)}" aria-pressed="${current===key}"
                style="background:${heat[n]};color:${n>=5?"white":"#162d51"}">
                ${best.cost>=.9995?"≈1":best.cost.toFixed(3).slice(1)}</button>`;
        }
    }
    const map = `<article class="map"><div class="line spread"><h2>Карта стоимости</h2>
      ${button("pick",indices[0],"К максимуму","link")}</div>
      <p>Максимальная сумма вкладов для каждой пары уменьшений числа клауз.</p>
      <div class="axis">Правая ветвь · Δm →</div>
      <div class="plot"><div class="axis">← Левая ветвь · Δm</div><div class="grid">${grid}</div></div>
      <div class="scale">${["0",...levels].map((t,i)=>`<span style="border-color:${heat[i]}">${t}</span>`).join("")}</div>
      <p class="note">9+ означает Δm ≥ 9. Пустая клетка означает, что такой пары в выборке нет.</p>
      </article>`;
    return `<div class="workspace">${side}${map}${branch(cells.get(current))}</div>`;
}

function monomial(powers) {
    return powers.map((p,i)=>p ? "qABCUVDE"[i]+(p===1?"":`<sup>${String(p).replace("-","−")}</sup>`) : "").join(" ");
}

function branch(ids) {
    const r=rows[selected];
    const witnesses=data.runs.map((run,i)=>{
        const at=run.nodes.findIndex(n=>sameEffects(r,n,run.nodes));
        return at<0?"":button("example",i+","+at,esc(run.name)+" →","link");
    }).join("");
    const variants=ids.map(i=>option(i,rows[i].id+"  ·  "+costText(rows[i]),selected)).join("");
    const forest=["Стертые позиции","Удалено троек","Удалено четвёрок","Резолюции троек","Резолюции четвёрок","Общие позиции"];
    const effects=forest.map((name,i)=>`<tr><td>${name}</td>${r.effects.map(e=>`<td>${e.forest[i]}</td>`).join("")}</tr>`).join("");
    const kids=r.effects.map((e,i)=>`<div class="child"><small>${i?"Правая":"Левая"} · Δm = ${drop(r.drops[i])}</small>
        <div class="math">${monomial(r.powers[i])}</div><code>${fmt(r.terms[i])}</code></div>`).join("");
    return `<article class="inspector">
      <div class="line spread"><h2>Случай ${vector(r.drops.map(drop))}</h2><small>Вариант ${ids.indexOf(selected)+1} из ${ids.length}</small></div>
      <select aria-label="Вариант ветвления" id="variant">${variants}</select>
      <p>${actions[data.decisions.find(d=>d.id===r.decision).action]}</p>
      ${r.refinement?`<p>Гарантированное уменьшение числа длинных клауз
        <b>${vector(r.refinement.long_removed)}</b> для левой и правой ветвей.</p>`:""}
      <div class="fork"><span>m</span></div><div class="kids">${kids}</div>
      <div class="bar">${r.terms.map(t=>`<i style="width:${100*t}%"></i>`).join("")}</div>
      <div class="line spread"><b>Сумма</b><strong class="cost">${costText(r)} ≤ 1</strong></div>
      <div class="line spread muted">Запас <code>${r.slack.toPrecision(6)}</code></div>
      <div class="links">${button("decision",r.decision,"На графе →","link")}${go("measure","Мера")}</div>
      ${r.witness?synthesisView.witness(r,selected):""}
      ${witnesses?`<div class="matches">Те же изменения потенциала в дереве ${witnesses}</div>`:""}
      ${details("Точная дробь",`<code class="fraction">${r.exact}</code>`)}
      ${r.refinement?details("Совместный случай и показатели",json({observations:r.observations,...r.refinement,powers:r.powers})):""}
      ${details(r.refinement?"Леса до уточнения и режимы":"Эффекты и режимы",`<table><tr><th>Лес слияний</th><th>Л</th><th>П</th></tr>${effects}</table>
        <p>${r.regimes.map(x=>x.join(" / ")).join(" · ")}</p>${json(r.effects)}`)}
      ${details("Леммы для этого решения", assumptions(r.decision))}
      </article>`;
}

function assumptions(id) {
    return report.lemmas.filter(l=>!id || l.nodes.includes(id)).map(l=>
        details(esc(l.id),`<p>${esc(l.scope)}</p><p lang="en">${esc(l.statement)}</p>` +
        (data.view==="priority" && !id? l.nodes.map(n=>button("decision",n,esc(n),"link")).join(" "):""))).join("");
}
function lemmas() {
    return `<article class="text"><h2>Допущения доказательства</h2>
    <p>Верификатор проверил сертификат. Оценка времени зависит от следующих лемм, принятых без доказательства.</p>
    ${assumptions()}</article>`;
}

function measure() {
    const keys = "qABCUVDE".slice(0,Object.keys(report.bases).length);
    const width = report.bases.D ? " D<sup>s</sup>" : "";
    const marks = report.bases.E ? " E<sup>z</sup>" : "";
    const baseRows=Array.from(keys,k=>`<tr><td>${k}</td><td>${fmt(pair(report.bases[k]))}</td>
        <td>${report.bases[k].join("/")}</td></tr>`).join("");
    const checks=data.checks.filter(r=>r.kind==="induction").map(r=>
        `<tr><td>${r.id}</td><td>${r.checks.map((v,i)=>`<span title="${v.join("/")}">${r.prices?.[i] ?? fmt(pair(v))}</span>`).join(" · ")}</td></tr>`).join("");
    return `<div class="columns"><article><h2>Потенциал формулы</h2>
        <p>Для максимальной степени не выше 4</p>
        <div class="math">q<sup>m</sup>${width} A<sup>n₃</sup> B<sup>n₄</sup> C<sup>[n₃ &gt; 0]</sup> U<sup>u</sup></div>
        <p>Для степени 5 и выше</p><div class="math">q<sup>m</sup>${width}${marks} B<sup>2n₃ + n₄</sup> V<sup>u</sup></div>
        <p>m — число клауз с повторами, n₃ и n₄ — числа переменных соответствующей степени.
        u учитывает единичные клаузы переменных степени 3 и переменных степени 4, чей литерал встречается хотя бы дважды.</p>
        ${width?"<p>s — число клауз ширины один или два.</p>":""}
        ${marks?`<p>При максимальной степени пять z учитывает до двух пятёрок с единичной на повторяющемся знаке. В остальных случаях z = 0.</p>
          ${synthesisView.orders()}`:""}
        <p>Вклад ветви ограничивает отношение потенциала потомка к потенциалу родителя. Сумма вкладов не должна превышать 1.</p>
        <table><tr><th>База</th><th>Значение</th><th>Дробь</th></tr>${baseRows}</table>
        ${report.dual?details("Двойственная оценка",json(report.dual)):""}
        ${report.short_interval?details("Границы для данной системы",json(report.short_interval)):""}</article>
        <article><h2>Индукционные проверки</h2><p>Каждое значение ≤ 1. Наведите курсор для точной дроби.</p>
        <table>${checks}</table>
        ${report.incidence_exclusions?details("Исключённые конфигурации",json(data.exclusions)):""}
        ${details("Гистограммы опор",data.checks.filter(r=>r.kind==="supports").map(r=>details(r.id,json(r.counts))).join(""))}</article></div>`;
}

function weight(expr) {
    const [op,v] = Object.entries(expr)[0];
    if(op==="input") return "w"+v;
    if(op==="integer") return v;
    return op==="sum" ? v.map(weight).join(" + ") : op+"("+v.map(weight).join(", ")+")";
}
const literal = n => (n<0?"¬":"")+"x<sub>"+String(n).replace("-","")+"</sub>";
function tree(ref) {
    const node=typeof ref==="object"?ref:data.nodes[ref];
    const clauses=node.formula.clauses.map(c=>{
        const parts=c.literals.map(literal).concat(c.tails.map(t=>`T<sub>${t.id}</sub>${t.kind==="nonempty"?"+":""}`));
        return `<div><small>C${c.id}</small> (${parts.join(" ∨ ") || "⊥"}) <small>[${weight(c.weight)}]</small></div>`;
    }).join("");
    const children=(node.alternatives||[]).map((a,i)=>{
        const decrease = a.decrease ?? -a.powers[0];
        const assigned = ["branch","minority"].includes(node.kind) ? [i?-node.pivot:node.pivot] : [];
        if (node.kind==="minority" && i===1) {
            const rare=node.formula.clauses.find(c=>c.literals.includes(-node.pivot));
            assigned.push(...rare.literals.filter(x=>x!==-node.pivot).map(x=>-x));
        }
        const sign = assigned.length ? assigned.map(literal).join(", ")+" · " : "";
        return `<li><div class="edge">${sign}Δm = ${decrease} · offset = ${weight(a.offset)}
            ${a.rows?" · rows "+a.rows.join(", "):""}</div>${tree(a.child ?? a.proof)}</li>`;
    }).join("");
    return `<div class="node"><b>${node.kind}</b> ${node.pivot?literal(node.pivot):""}
        <small>${node.id?"#"+node.id+" · ":""}m = ${node.formula.clauses.length}</small>
        ${details("Формула",clauses||"∅")}
        ${["guard_delete","fold","cover"].includes(node.kind)?details("Правило",json({
            guard:node.guard,internal:node.internal,groups:node.groups,variables:node.variables})):""}</div>
        ${children?`<ul>${children}</ul>`:""}`;
}

function strategies() {
    const list=rows.map((r,i)=>button("pick",i,`<span>${r.family} · ${vector(r.drops)}<small>
        № ${i+1} · ${r.node ? (typeof r.node==="object"?r.node.kind:"#"+r.node+" "+data.nodes[r.node].kind):"analytic"}</small></span>
        <code>${fmt(r.cost)}</code>`, i===selected?"chosen":"")).join("");
    return `<div class="columns strategies"><aside><h2>По убыванию стоимости</h2>
      <input id="filter" type="search" placeholder="Семейство, правило или вектор" aria-label="Поиск стратегий">
      <div class="list">${list}</div></aside><article id="tree">${strategy()}</article></div>`;
}
function strategy() {
    const r=rows[selected];
    const path=r.path.map(([clause,choice])=>clause ?
        "C"+clause+" → "+(choice==="empty"?"∅":vector(choice.degrees)+" · "+vector(choice.placements))
        : "neighbor_positive = "+choice.neighbor_positive+" · "+vector(choice.placements));
    return `<h2>${r.family} · ${vector(r.drops)}</h2><p>${path.join(" → ")}</p>
        <div class="math">Σ q<sup>−Δm</sup> ≈ ${fmt(r.cost)} ≤ 1</div>${details("Точная стоимость",esc(r.exact))}
        ${r.node ? `<p>Δm показывает уменьшение числа клауз за шаг. Вектор суммирует уменьшения до каждого вызова.</p>${tree(r.node)}` : "<p>Аналитическое ветвление диспетчера.</p>"}`;
}

function records() {
    const order=data.header.priority || data.header.policy;
    const items=report.costs || report.families || {};
    const bars=Object.entries(items).map(([name,value])=>{
        const cost=pair(value.split("/").concat("1"));
        return `<div class="line spread"><code>${esc(name)}</code>${fmt(cost)}</div>
          <div class="bar"><i style="width:${100*cost}%"></i></div>`;
    }).join("");
    return `<div class="columns"><article><h2>Порядок действий</h2><p>${order.map(tag).join(" → ")}</p>
        ${bars || json(report.graph_cases)}</article>
        <article><h2>Записи сертификата</h2>${data.rows.map(r=>r.proof ?
            Object.entries(r.proof).map(([k,v])=>details(esc(k),json(v))).join("") :
            details(esc(r.id||r.kind),json(r))).join("")}</article></div>`;
}

document.addEventListener("click", event=>{
    const btn=event.target.closest("[data-cmd]");
    if(!btn) return;
    const {cmd,key}=btn.dataset;
    if(handleGraph(cmd,key)) return;
    if(cmd==="tab") show(key);
    if(cmd==="family") {
        family=key;
        selected=groups.get(key)?.[0] ?? 0;
        show("priority");
    }
    if(cmd==="decision") {
        policyKey=key;
        show("policy");
    }
    if(cmd==="pick") {
        selected=Number(key);
        if(tab==="setup") family=rows[selected].family;
        if(tab==="strategies") {
            $(".list .chosen").classList.remove("chosen");
            btn.classList.add("chosen");
            $("#tree").innerHTML=strategy();
        } else show("priority");
    }
    if(cmd==="pick" && btn.matches(":focus-visible"))
        $('.grid [aria-pressed="true"]')?.focus({preventScroll:true});
    if(cmd==="pick" && matchMedia("(max-width: 760px)").matches)
        $(".inspector, #tree").scrollIntoView();
    if(cmd!=="pick") window.scrollTo(0,0);
});
document.addEventListener("change", e=>{
    if(e.target.id==="variant") {
        selected=Number(e.target.value);
        show("priority");
        $("#variant").focus({preventScroll:true});
    }
});
document.addEventListener("input", e=>{
    if(e.target.id==="filter") {
        const query=e.target.value.toLowerCase().trim();
        for(const b of document.querySelectorAll(".list button"))
            b.hidden=!b.textContent.toLowerCase().includes(query);
    }
});

function findBranch() {
    const input=$("#lookup");
    const id=input.value.toLowerCase().trim();
    if (!id) return;
    const i=rows.findIndex(r=>r.id.toLowerCase()===id);
    if(i===-1) {
        input.setCustomValidity("Выберите идентификатор из списка");
        input.reportValidity();
        return;
    }
    selected=i;
    family=rows[i].family;
    input.value="";
    input.blur();
    show("priority");
    if(matchMedia("(max-width: 760px)").matches) $(".inspector").scrollIntoView();
}
$("#lookup").oninput=e=>{
    e.target.setCustomValidity("");
    if(rows.some(r=>r.id===e.target.value)) findBranch();
};
$("#lookup").onkeydown=e=>{if(e.key==="Enter") findBranch();};

async function load(file) {
    if(!file || $("#open").disabled) return;
    const status=$("#status");
    $("#open").disabled=true;
    status.hidden=false;
    const isRun=file.name.toLowerCase().endsWith(".wcnf");
    status.textContent=(isRun?"Построение дерева ":"Проверка ")+file.name+"…";
    try {
        if(isRun && data.view!=="priority") throw Error("Сначала откройте сертификат weighted-priority-v2");
        const response=await fetch(isRun?"/execute":"/verify",{method:"POST",body:file});
        if(!response.ok) throw Error(await response.text());
        const model=await response.json();
        if(isRun) {
            data.runs.unshift({name:file.name,nodes:model});
            chooseRun(0);
        } else {
            model.filename=file.name;
            start(model);
        }
        status.hidden=true;
    } catch (error) {
        status.textContent="Не удалось открыть "+file.name+" — "+error.message;
    } finally {
        $("#open").disabled=false;
        $("#file").value="";
        window.scrollTo(0,0);
    }
}
if(initial.interactive) {
    $("#open").hidden=false;
    $("#open").onclick=()=>$("#file").click();
    $("#file").onchange=e=>load(e.target.files[0]);
    document.addEventListener("dragover",e=>e.preventDefault());
    document.addEventListener("drop",e=>{ e.preventDefault(); load(e.dataTransfer.files[0]); });
}
start(initial);
