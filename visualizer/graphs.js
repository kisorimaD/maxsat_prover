"use strict";

// Tests have a single successor on any given formula. Only action nodes
// can create new calls. Decision IDs distinguish the two paths to cover.
const labels = {
    tiny:"Прямой перебор", split:"Разделить компоненты", "pair-reduce":"Свернуть пару",
    large:"Степень ≥ 6", "five-rare":"Редкая клауза", "guard-delete":"Удалить защиту",
    "five-singleton":"Центр (4,1)", "five-32":"Центр (3,2)", "four-rare":"Центр (3,1)",
    "cubic-branch":"Кубический случай", cover:"Покрытие", "regular-22":"Центр (2,2)",
    "regular-contact":"Контакт с синглтоном", binary:"Пути и циклы", "one-port":"Свернуть блок",
    "mixed-balanced":"Сосед степени 3", "balanced-contact":"Бинарный контакт",
    "singleton-branch":"Синглтон (3,1)", impossible:"Исключено"
};
const rules = {
    root:"Не более 6 клауз?", connected:"Несколько компонент?", pair:"Пара в ≤ 4 клаузах?",
    big:"Степень ≥ 6?", five:"Степень 5?", "five-kind":"Редкая клауза шире 1?",
    guard:"Есть защита?", "five-sign":"Редкая клауза единичная?", rare:"Неединичный (3,1)?",
    cubic:"Все степени равны 3?", active:"Есть не синглтон?", regular:"Все степени равны 4?",
    balanced:"Есть центр (2,2)?", wide:"Есть клауза ширины ≠ 2?", contact:"Сосед — синглтон?",
    "mixed-22":"(2,2) рядом с тройкой?", port:"Один порт или меньше?",
    "mixed-contact":"Бинарный контакт?", "mixed-singleton":"(3,1) рядом с тройкой?"
};
const explanations = {
    root:"Клауза — дизъюнкция литералов. Цель — минимизировать суммарный вес невыполненных клауз. При m ≤ 6 достаточно хранить не более 64 масок выполненных клауз.",
    connected:"Две клаузы связаны, если у них есть общая переменная или цепочка таких пересечений. У разных компонент нет общих переменных, поэтому их можно оптимизировать независимо.",
    pair:"Рассматриваются все вхождения двух переменных вместе. Если их объединение помещается в четыре клаузы, пару можно заменить локальным блоком. Дальше используется отсутствие таких пар.",
    big:"Выбирается переменная максимальной степени. Отрицательный ответ ограничивает число вхождений каждой переменной пятью.",
    five:"Сначала выбирается переменная степени 5 без единичной редкой клаузы, если такая есть. После отрицательного ответа максимальная степень уже не выше 4.",
    "five-kind":"У центра типа (4,1) знак с одним вхождением называется редким. Если рядом с ним есть другой литерал, в одной из ветвей его можно зафиксировать.",
    guard:"Ищем в положительной клаузе центра соседа, все вхождения которого лежат в положительных клаузах центра. Это позволяет удалить защищённое вхождение.",
    "five-sign":"После предыдущих исключений остаются два типа центра степени 5 — (4,1) с редкой единичной клаузой и (3,2).",
    rare:"Выбираем переменную с тремя вхождениями одного знака и одним другого. У единственного вхождения должен быть сосед в той же клаузе.",
    cubic:"После упрощения степени не ниже 3, а более высокие степени уже разобраны. Если четвёрок нет, все переменные имеют степень 3.",
    active:"Синглтон имеет одно вхождение редкого знака в единичной клаузе. Если все центры такие, задачу можно свести к покрытию со штрафами.",
    regular:"Если троек нет, все переменные имеют степень 4. При отрицательном ответе задача содержит переменные обоих типов.",
    balanced:"У сбалансированной переменной два положительных и два отрицательных вхождения. К этому моменту остальные центры степени 4 — синглтоны.",
    wide:"Учитываются клаузы, содержащие переменную типа (2,2). Клауза ширины два после присваивания может стать единичной.",
    contact:"Проверяется, встречаются ли в одной клаузе центр (2,2) и синглтон. Если таких контактов нет, остаётся бинарная задача.",
    "mixed-22":"Ищем в одной клаузе переменную (2,2) и переменную степени 3. Ориентация центра определяет, какие две клаузы считать положительными.",
    port:"Сосед степени 3 должен встретиться в обеих положительных клаузах центра. Не более одной переменной блока может встречаться также вне блока.",
    "mixed-contact":"Ищем бинарную клаузу из центра (2,2) и синглтона степени 4. При её сокращении важно учесть возможную отмену противоположных единиц.",
    "mixed-singleton":"Выбираем центр (3,1) с единичной редкой клаузой и соседом степени 3. Сначала рассматриваем пары с одной общей клаузой. Это правило приоритета используется в оценке ветвей."
};
const kindName = {test:"Проверка", branch:"Ветвление", reduction:"Редукция",
    terminal:"Терминал", split:"Компоненты", impossible:"Исключено"};
const kind = action => {
    if(!action) return "test";
    if(["tiny","cover","binary"].includes(action)) return "terminal";
    if(["pair-reduce","guard-delete","one-port"].includes(action)) return "reduction";
    return ["split","impossible"].includes(action) ? action : "branch";
};
const signText = x => "x"+Math.abs(x)+"="+(x>0?"1":"0");
const assigns = a => a.map(signText).join(", ");
const decisionOf = node => "decision/"+node.path.at(-1);
let policyNodes, policyKey, folded, runIndex, callIndex, expanded, zoom, layout;

function resetGraphs() {
    policyKey="root";
    folded=new Set();
    policyNodes=new Map();
    function visit(key,parent,path) {
        const rule=data.policy.find(n=>n[0]===key);
        if(!rule) {
            const id="decision/"+path.at(-1);
            policyNodes.set(id,{parent,path,action:key,children:[]});
            return id;
        }
        const item={parent,path,rule,children:[]};
        policyNodes.set(key,item);
        item.children=[visit(rule[4],key,[...path,key]),visit(rule[5],key,[...path,"!"+key])];
        return key;
    }
    visit("root",null,[]);
    resetRun(0);
}

function resetRun(index) {
    runIndex=index;
    callIndex=0;
    const kids=data.runs[index]?.nodes[0].children || [];
    expanded=new Set(matchMedia("(max-width: 760px)").matches?[0]:[0,...kids]);
}
function chooseRun(index) {
    resetRun(index);
    show("execution");
}

function graphShell(title, tools, intro) {
    return `<div class="explorer"><article class="canvas">
        <div class="line spread toolbar"><h2>${title}</h2><div class="line controls">
        ${button("zoom","out","−","outline")}${button("zoom","fit","По ширине","outline")}
        ${button("zoom","in","+","outline")}${button("home","","К корню","outline")}</div></div>
        <div class="graph-tools">${tools}</div>
        <div class="viewport"><div class="extent"><div class="diagram"></div></div></div>
        <div class="legend">${Object.entries(kindName).slice(0,5).map(([k,v])=>`<span class="${k}">${v}</span>`).join("")}</div>
        </article><aside class="explain"><div class="intro">${intro}</div><div id="inspect"></div></aside></div>`;
}

function policy() {
    const choices=[...policyNodes].map(([key,n])=>option(key,n.action?
        labels[n.action]+" · "+n.path.at(-1):questions[key],policyKey)).join("");
    return graphShell("Выбор правила",`<select id="jump" aria-label="Перейти к узлу">${choices}</select>
        ${button("unfold","","Раскрыть всё","link")}`,
        `<b>Как читать граф</b><p>После упрощения пройдите от корня по одному пути. Ответ «Да» ведёт вправо, «Нет» — вниз.
        Цветной узел задаёт действие.</p>
        <small>Порядок проверок задан в профиле. Генератор перебирает случаи для выбранных правил.</small>`);
}

function policyInfo() {
    const {parent,action,rule,path,children}=policyNodes.get(policyKey);
    const previous=path.map(k=>button("graph",k.replace("!",""),
        `<b>${k.startsWith("!")?"Нет":"Да"}</b> ${questions[k.replace("!","")]}`,"path-row")).join("");
    let content;
    if(rule) {
        const next=children.map((key,i)=>{
            const a=policyNodes.get(key).action;
            return button("graph",key,`<b>${i?"Нет":"Да"}</b> <span>${a?labels[a]:questions[key]}</span> →`,"next");
        }).join("");
        content=`<h2>${questions[policyKey]}</h2><p>${explanations[policyKey]}</p>
            ${policyKey==="five"?synthesisView.orders():""}
            ${next}
            ${button("fold",policyKey,folded.has(policyKey)?"Раскрыть поддерево":"Свернуть поддерево","link")}
            ${details("Условие и выбор кандидата",`<p>Область — <code>${esc(rule[1])}</code><br>
            Условие — <code>${esc(rule[2])}</code><br>Выбор — <code>${esc(rule[3])}</code></p>`)}`;
    } else {
        const families=[...groups].filter(([,ids])=>rows[ids[0]].decision===policyKey);
        const links=families.map(([name,ids])=>button("family",name,
            `<span>${name} · ${ids.length} случаев</span> →`,"next")).join("");
        const examples=data.runs.map((run,i)=>{
            const at=run.nodes.findIndex(n=>decisionOf(n)===policyKey);
            return at<0?"":button("example",i+","+at,esc(run.name)+" →","link");
        }).join("");
        content=`<h2>${labels[action]}</h2><code>${esc(action)}</code><p>${actions[action]}</p>
            ${examples?"<h3>В дереве выполнения</h3>"+examples:""}
            ${links?"<h3>В анализе сложности</h3>"+links:""}
            <h3>Структурные допущения</h3>${assumptions(policyKey)}`;
    }
    return `<div class="line spread">${tag(kindName[kind(action)])}
        ${parent?button("graph",parent,"↑ К родителю","link"):""}</div>${content}
        ${path.length?details("Путь от корня · "+path.length,previous):""}
        ${details("Обозначения",`<p>Степень переменной — число вхождений. Пара (a,b) задаёт числа вхождений двух знаков.
        Тройка — переменная степени 3. У синглтона единственное вхождение редкого знака образует единичную клаузу.</p>`)}
        ${data.branches?go("synthesis","Дерево и цены"):go("execution","Посмотреть выполнение на формуле")}`;
}

function execution() {
    if(!data.runs.length) return '<article>Для построения дерева соберите решатель командой <code>make visualize</code>.</article>';
    const run=data.runs[runIndex];
    const opts=data.runs.map((r,i)=>option(i,r.name,runIndex)).join("");
    const limited=run.nodes.some(n=>n.truncated);
    return graphShell("Рекурсивные вызовы",
        `<select id="run" aria-label="Формула WCNF">${opts}</select>
        ${initial.interactive?button("wcnf","","Открыть WCNF","link"):""}
        ${button("expand","","Раскрыть всё","link")}${button("collapse","","Свернуть","link")}`,
        `<b>Конкретный запуск · ${run.nodes.length} узлов</b>
        <p>Нажмите на узел со знаком ▾, чтобы раскрыть потомков. Каждый узел показывает число клауз после упрощения.</p>
        <small>Дерево строит решатель для выбранной WCNF. Терминальные процедуры показаны одним узлом.${limited?" Достигнут предел в 255 узлов, часть поддеревьев скрыта.":""}</small>`);
}

const runNodes = () => data.runs[runIndex].nodes;
const parentOf = i => runNodes().findIndex(n=>n.children.includes(i));
const powers = (a,b) => b.features.map((v,i)=>v-a.features[i]);
function potential(exps) {
    return exps.reduce((x,p,i)=>x*pair(report.bases["qABCUV"[i]])**p,1);
}
function sameEffects(row,node,nodes) {
    return decisionOf(node)===row.decision && node.children.length===2 &&
        node.children.every((j,k)=>powers(node,nodes[j]).join()===row.effects[k].powers.join());
}
function callInfo() {
    const nodes=runNodes(), n=nodes[callIndex], parent=parentOf(callIndex);
    const k=kind(n.action), sum=n.children.reduce((s,i)=>s+potential(powers(n,nodes[i])),0);
    const kids=n.children.map((i,j)=>{
        const child=nodes[i], diff=powers(n,child);
        return button("graph",i,`<div class="line spread"><b>${edgeTitle(n,child,j)}</b> m = ${child.formula.length} →</div>
            <div class="line spread"><span class="math">${monomial(diff)||"1"}</span><code>${fmt(potential(diff))}</code></div>
            <small>Δm = ${-diff[0]} · Штраф +${child.penalty}</small>`,"child-link");
    }).join("");
    const cases=rows.flatMap((row,i)=>sameEffects(row,n,nodes)?[i]:[]);
    const explanation={split:"Компоненты независимы. Их минимальные штрафы складываются.",
        branch:"Из двух результатов выбирается меньший штраф с учётом упрощений.",
        reduction:"После преобразования решается одна подзадача."};
    return `<div class="line spread">${tag("№ "+(callIndex+1)+" · "+kindName[k])}
        ${parent>=0?button("graph",parent,"↑ К родителю","link"):""}</div>
        <h2>${labels[n.action]} · m = ${n.formula.length}</h2>
        ${button("decision",decisionOf(n),"Путь на графе алгоритма →","link")}
        <p>${actions[n.action]} ${explanation[k]||""}</p>
        ${button("formula",callIndex,"Формулы и упрощения ↗","outline primary")}
        ${n.truncated?"<p>Достигнут предел размера дерева.</p>":""}
        ${kids}
        ${kids && k!=="split"?`<div class="line spread total">Отношение потенциалов${k==="branch"?" (сумма)":""} <b>${fmt(sum)}</b></div>`:""}
        ${details("Потенциал узла",`<div class="math">${monomial(n.features)||"1"}</div>
          <p>Подпись под присваиванием показывает отношение потенциала потомка к потенциалу текущего узла. Штраф учитывается отдельно.</p>${go("measure","Параметры меры")}`)}
        ${cases.length?`<h3>Совпадения по показателям потенциала</h3>`+
        cases.map(i=>button("case",i,esc(rows[i].id)+" →","link")).join(""):""}
        ${k==="branch"?button("decision",decisionOf(n),"Все случаи правила →","link"):""}`;
}

function edgeTitle(parent,child,index) {
    if(parent.action==="split") return "Компонента "+(index+1);
    return assigns(child.assignment) || "Редукция";
}

// Policy: the negative path travels down one column, positive subtrees grow right.
// Calls: allocate one horizontal slot per visible leaf and centre each parent.
function graphLayout() {
    const policyView=tab==="policy", boxes=new Map(), edges=[];
    const narrow=$(".viewport").clientWidth<510;
    const width=policyView?(narrow?158:204):(narrow?148:166), height=60;
    let right=0,bottom=0;
    function put(key,x,y,action,title,subtitle) {
        const box={key,x:x+20,y:y+20,type:kind(action),title,subtitle};
        boxes.set(key,box);
        right=Math.max(right,x+width+40);
        bottom=Math.max(bottom,y+height+40);
        return box;
    }
    function rule(key,x,y) {
        const {action,children}=policyNodes.get(key);
        const box=put(key,x,y,action,action?labels[action]:rules[key],action||key);
        if(folded.has(key)) {
            box.subtitle+=" · ▸";
            return y;
        }
        if(!children.length) return y;
        const [yes,no]=children;
        const last=rule(yes,x+width+(narrow?42:58),y);
        const end=rule(no,x,last+height+36);
        edges.push([box,boxes.get(yes),"Да"],[box,boxes.get(no),"Нет"]);
        return end;
    }
    let leaf=0;
    function call(i,depth) {
        const n=runNodes()[i], visible=expanded.has(i)?n.children:[];
        const children=visible.map(j=>call(j,depth+1));
        const x=children.length?(children[0].x+children.at(-1).x)/2-20:leaf++*(width+20);
        const suffix=n.truncated?" · …":n.children.length&&!visible.length?" ▾":"";
        const box=put(i,x,depth*(height+76),n.action,"m = "+n.formula.length+suffix,labels[n.action]);
        children.forEach((b,j)=>edges.push([box,b,edgeTitle(n,runNodes()[b.key],j)]));
        return box;
    }
    if(policyView) {
        for(let p=policyNodes.get(policyKey).parent;p;p=policyNodes.get(p).parent) folded.delete(p);
        rule("root",0,0);
    } else call(0,0);
    return {boxes,edges,width,height,right,bottom};
}

function drawGraph(keepZoom=false) {
    const policyView=tab==="policy", current=policyView?policyKey:callIndex;
    const viewport=$(".viewport"), diagram=$(".diagram");
    layout=graphLayout();
    const {boxes,edges,width,height,right,bottom}=layout;
    const path=new Set();
    for(let b=boxes.get(current);b;b=edges.find(e=>e[1]===b)?.[0]) path.add(b.key);
    const lines=edges.map(([a,b,label])=>{
        const active=path.has(b.key);
        const color=active?"#245bbe":label==="Да"?"#378777":"#8596ae";
        let d,x,y;
        if(policyView && a.x!==b.x) {
            x=(a.x+width+b.x)/2;
            y=a.y+height/2;
            d=`M${a.x+width} ${y} H${b.x-2}`;
        } else {
            const start=a.x+width/2;
            x=b.x+width/2;
            y=policyView?a.y+height+18:b.y-24;
            const fork=a.y+height+20;
            d=`M${start} ${a.y+height} V${fork} H${x} V${b.y-2}`;
        }
        const caption=label.length>19?label.slice(0,18)+"…":label;
        const textWidth=Math.min(caption.length*7+14,width+8);
        return `<path d="${d}" stroke="${color}" stroke-width="${active?2.4:1.6}" fill="none" marker-end="url(#end)"/>
            <rect x="${x-textWidth/2}" y="${y-10}" width="${textWidth}" height="20" rx="4" fill="#f7f9fc"/>
            <text x="${x}" y="${y+4}" text-anchor="middle" fill="${color}" font-size="12" font-weight="600"><title>${esc(label)}</title>${esc(caption)}</text>`;
    }).join("");
    const html=[...boxes.values()].map(b=>`<button data-cmd="graph" data-key="${esc(b.key)}"
        aria-pressed="${current===b.key}" class="vertex ${b.type} ${path.has(b.key)?"route":""}"
        style="left:${b.x}px;top:${b.y}px;width:${width}px;height:${height}px">
        <b>${esc(b.title)}</b><small>${esc(b.subtitle)}</small></button>`).join("");
    diagram.innerHTML=`<svg width="${right}" height="${bottom}" aria-hidden="true">
        <defs><marker id="end" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse">
        <path d="M0 0 L10 5 L0 10 Z" fill="#758ba9"/></marker></defs>${lines}</svg>${html}`;
    if(!keepZoom) zoom=Math.min(1,Math.max(.80,viewport.clientWidth/right));
    updateZoom();
    const b=boxes.get(current);
    if(b) {
        viewport.scrollLeft=(b.x+width/2)*zoom-viewport.clientWidth/2;
        viewport.scrollTop=(b.y+height/2)*zoom-viewport.clientHeight*.36;
    }
    if(policyView) $("#jump").value=policyKey;
    $("#inspect").innerHTML=policyView?policyInfo():callInfo();
    $(".explain").scrollTop=0;
}
function updateZoom() {
    const {right,bottom}=layout;
    $(".extent").style.cssText=`width:${right*zoom}px;height:${bottom*zoom}px`;
    $(".diagram").style.transform=`scale(${zoom})`;
}

window.addEventListener("resize",()=>{
    if($(".viewport")) drawGraph();
});
function handleGraph(cmd,key) {
    if(cmd==="graph" || cmd==="home") {
        if(tab==="policy") policyKey=cmd==="home"?"root":key;
        else {
            callIndex=cmd==="home"?0:Number(key);
            expanded.add(callIndex);
        }
        drawGraph(true);
        if(matchMedia("(max-width: 760px)").matches && cmd==="home")
            $(".viewport").scrollIntoView({block:"nearest"});
    } else if(cmd==="fold" || cmd==="unfold") {
        if(cmd==="unfold") folded.clear();
        else if(folded.has(key)) folded.delete(key);
        else folded.add(key);
        drawGraph(true);
    } else if(cmd==="zoom") {
        const vp=$(".viewport"), previous=zoom;
        zoom=key==="fit"?Math.min(1.25,vp.clientWidth/layout.right):
            Math.min(1.8,Math.max(.15,zoom*(key==="in"?1.2:1/1.2)));
        const x=(vp.scrollLeft+vp.clientWidth/2)*zoom/previous;
        const y=(vp.scrollTop+vp.clientHeight/2)*zoom/previous;
        updateZoom();
        vp.scrollLeft=x-vp.clientWidth/2;
        vp.scrollTop=y-vp.clientHeight/2;
    } else if(cmd==="collapse" || cmd==="expand") {
        if(cmd==="expand") expanded=new Set(runNodes().keys());
        else resetRun(runIndex);
        drawGraph();
    } else if(cmd==="example") {
        const [index,at]=key.split(",").map(Number);
        resetRun(index);
        callIndex=at;
        for(let i=at;i>=0;i=parentOf(i)) expanded.add(i);
        show("execution");
        window.scrollTo(0,0);
    } else if(cmd==="case") {
        selected=Number(key);
        family=rows[selected].family;
        show("priority");
        window.scrollTo(0,0);
    } else if(cmd==="formula") showFormula(Number(key));
    else if(cmd==="close") $("#formula").close();
    else if(cmd==="wcnf") $("#file").click();
    else return false;
    return true;
}
document.addEventListener("change",e=>{
    if(e.target.id==="jump") handleGraph("graph",e.target.value);
    if(e.target.id==="run") chooseRun(Number(e.target.value));
});

// Allow dragging empty space without swallowing clicks or native touch scrolling.
document.addEventListener("pointerdown",e=>{
    const vp=e.target.closest(".viewport");
    if(!vp || e.pointerType!=="mouse" || e.button!==0 || e.target.closest("button")) return;
    vp.setPointerCapture(e.pointerId);
    const x=e.clientX+vp.scrollLeft,y=e.clientY+vp.scrollTop;
    vp.onpointermove=event=>{
        vp.scrollLeft=x-event.clientX;
        vp.scrollTop=y-event.clientY;
    };
    vp.onlostpointercapture=()=>vp.onpointermove=null;
});

const cleanupNames={normalize:"Нормализация",duplicates:"Слияние дубликатов",opposite:"Встречные единичные клаузы",
    pure:"Чистый литерал",resolve11:"Резолюция (1,1)",autarky:"Автаркия"};
function clauses(formula,assignment=[]) {
    const rows=formula.map(([lits,w],i)=>{
        const hit=lits.some(x=>assignment.includes(x));
        const parts=lits.map(x=>assignment.includes(x)?`<mark>${literal(x)}</mark>`:
            assignment.includes(-x)?`<del>${literal(x)}</del>`:literal(x));
        return `<tr class="${hit?"satisfied":""}"><td>${i+1}</td><td>${parts.join(" ∨ ")||"⊥"}</td><td>${w}</td></tr>`;
    }).join("");
    return rows?`<table><tr><th>№</th><th>Клауза</th><th>Вес</th></tr>${rows}</table>`:"<p>Пустая формула</p>";
}
function cleanupLog(cleanup) {
    if(!cleanup) return "";
    const steps=cleanup.steps.map(step=>{
        const lits=step.literals.map(literal).join(", ");
        const affected=step.block.clauses.map(c=>[c.literals,c.weight.integer]);
        return details(`${cleanupNames[step.rule]} ${lits} · штраф +${step.penalty}`,clauses(affected));
    }).join("");
    return details("До упрощения · m = "+cleanup.before.length,clauses(cleanup.before))+
        (steps||'<p class="note">Дополнительных упрощений нет.</p>');
}
function showFormula(index,side=0) {
    const nodes=runNodes(), n=nodes[index], child=nodes[n.children[side]];
    const tabs=n.children.map((i,j)=>button("side",j,edgeTitle(n,nodes[i],j),side===j?"chosen":"")).join("");
    const formula=$("#formula");
    formula.innerHTML=`<div class="line spread"><h2>Вызов № ${index+1} · ${labels[n.action]}</h2>
        ${button("close","","Закрыть","outline")}</div>
        <div class="subnav">${tabs}</div>
        ${child?.assignment.length?"<p>Зелёные клаузы выполнены. Зачёркнутые литералы ложны. Нумерация локальна для каждой формулы.</p>":""}
        <div class="columns"><div><h3>Текущая формула · m = ${n.formula.length}</h3>
        ${clauses(n.formula,child?.assignment)}
        ${n.cleanup?details("Как получена формула · штраф +"+n.penalty,cleanupLog(n.cleanup)):""}</div>
        <div>${child?`<h3>Потомок № ${n.children[side]+1} · m = ${child.formula.length}</h3>
            <p>Δm = ${n.formula.length-child.formula.length} · Дополнительный штраф +${child.penalty}</p>
            ${cleanupLog(child.cleanup)}${clauses(child.formula)}`:`<h3>${n.truncated?"Предел дерева":"Конец пути"}</h3><p>${actions[n.action]}</p>`}</div></div>`;
    formula.querySelectorAll('[data-cmd="side"]').forEach(b=>b.onclick=()=>showFormula(index,Number(b.dataset.key)));
    if(!formula.open) formula.showModal();
    formula.scrollTop=0;
}
