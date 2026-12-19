/* Synthesis reports use exact rational strings and zero-based proof indices. */
const synthesisView = (() => {
    const names = {"assign-both":"Оба значения", "group-cover":"Покрытие", cover:"Покрытие",
        minority:"Редкий знак", branch:"Ветвление", fold:"Свёртка", "pair-fold":"Свёртка",
        resolve11:"Резолюция (1,1)", pure:"Чистый литерал", coupled:"Совместное правило",
        priority:"Резервная политика", guarded:"Условное действие", matching:"Паросочетание",
        components:"Компоненты", tiny:"Маски клауз", open:"Открытый случай"};
    const fields = {degree:"степень", majority:"большая кратность", minority:"меньшая кратность",
        positive:"положительных вхождений", negative:"отрицательных вхождений",
        "rare-length":"ширина редкой клаузы", "binary-contacts":"бинарных контактов", m:"число клауз"};
    const scope = {"all-inputs":"Все входы", bench:"Конечный стенд", family:"Одно семейство"};
    const status = {verified:"Проверено", conditional:"Проверено с допущениями", incomplete:"Есть открытые случаи"};
    const perPage = 60;
    // The policy graph has its own cursor over fallback inequalities.
    let query, action, subset, group, page, entries, rows, selected;
    function step(s) {
        if(typeof s === "string") return ({template:"Заданный центр", connected:"Связная формула",
            disconnected:"Независимые компоненты", extension:"Расширение Priority", fallback:"Резервная политика",
            coupled:"Два критических блока"})[s] || s;
        const [op,v,c] = s;
        if(op==="select") return (c==="first"?"Первый ID":"Максимальная степень") +
            (v==="all"?" среди всех переменных":" среди свидетелей "+v);
        if(Array.isArray(op)) {
            if(op.length!==4) return op.join(" ")+" → "+v;
            const [where,field,sign,level] = op;
            const on = {"exists-variable":"∃x · ", selected:"Центр · ", formula:""}[where];
            return on+fields[field]+" "+({">=":"≥","<=":"≤"}[sign]||sign)+" "+level+" → "+(v==="yes"?"да":"нет");
        }
        const label = op==="empty-tail"?"Пустота хвоста":"Сосед";
        const place = report.scope==="bench"?"позиция "+v:"C"+v;
        const result = c==="empty"?"пусто":c==="nonempty"?"непусто":c.degrees ?
            "кратности "+vector(c.degrees)+", размещение "+vector(c.placements):JSON.stringify(c);
        return label+" · "+place+" → "+result;
    }
    function start(title) {
        page = 0;
        rows = data.rows;
        selected = 0;
        query = action = subset = group = "";
        const q = esc(data.q);
        $("#summary").innerHTML = `
          <div class="v3-title"><h1>${title} <span title="q = ${esc(data.target)}">q ${data.q_exact?"=":"≈"} ${q}</span></h1>
          <div class="line"><code>${esc(report.profile)}</code> ${tag(scope[report.scope])}
          <span class="verified ${report.open?"v3-warning":""}">${status[report.status]}</span></div></div>
          <div class="stats">${metric("Узлы",report.nodes)}${metric("Листья",report.leaves.length)}
          ${metric("Открыто",report.open)}${metric("Доля ручных узлов",esc(report.manual_fraction))}</div>`;
        entries = rows.map((r,i)=>{
            const leaf = report.leaves[r.leaf], error = report.obligations[r.issue];
            const op = leaf?.action || "open", name = names[op] || op;
            const path = (leaf||error).path.map(step);
            const id = leaf?"№ "+r.leaf:"? "+r.issue;
            const vectorText = leaf?.drops ? " · "+vector(leaf.drops) : "";
            const search = [op,name,id,vectorText,...path,leaf?.source,error?.reason,leaf?.program?.op].join(" ").toLowerCase();
            return {i,leaf,error,op,name,path,id,vectorText,search};
        });
    }
    function label(branch, i) {
        const shapes = new Set(branch.selected_degrees.map(([p,n])=>vector([Math.max(p,n),Math.min(p,n)])));
        const name = shapes.size===1 ? [...shapes][0] : names[branch.action] || branch.action;
        const [start,stop] = branch.leaves;
        return "Ветвь "+(i+1)+" · "+name+" · "+(stop-start);
    }
    function render() {
        const types = [...new Set(entries.map(e=>e.op))];
        return `<div class="columns strategies v3">
          <aside><div class="line spread"><h2>Пути по убыванию цены</h2><span id="v3-count"></span></div>
          ${report.dispatch?.length>1 ? `<select id="v3-group" aria-label="Ветвь диспетчера">
            ${option("","Все ветви диспетчера",group)}
            ${report.dispatch.map((p,i)=>option(String(i),label(p,i),group)).join("")}
          </select>` : ""}
          <input type="search" id="v3-query" value="${esc(query)}" placeholder="Номер, проверка, вектор или правило" aria-label="Поиск по путям">
          <div class="line"><select id="v3-type" aria-label="Действие">
            ${option("","Все действия",action)}${types.map(k=>option(k,names[k]||k,action)).join("")}
          </select><select id="v3-set" aria-label="Фильтр листьев">
            ${[["","Все пути"],["open","Открытые"],["derived","Ручные"],["synthesized","Синтезированные"]]
                .map(([k,v])=>option(k,v,subset)).join("")}
          </select></div>
          <div class="list" id="v3-list"></div>
          <div class="line spread" id="v3-pages"><button class="outline" id="v3-prev">← Назад</button>
            <span id="v3-page"></span><button class="outline" id="v3-next">Далее →</button></div>
          </aside><article id="v3-detail" aria-live="polite"></article>
        </div>`;
    }
    function display(i) {
        const panel = $("#v3-detail");
        if(i===undefined) {
            panel.innerHTML="<p>Нет путей с такими условиями.</p>";
            return;
        }
        selected=i;
        for(const target of $("#v3-list").children) {
            const on = Number(target.value)===i;
            target.classList.toggle("chosen",on);
            target.setAttribute("aria-pressed",on);
        }
        const {leaf,error,path,name,id,vectorText} = entries[i];
        const {proof,price,group} = rows[i], branch = report.dispatch?.[group];
        const via = path.map(p=>`<li>${esc(p)}</li>`).join("");
        const origin = leaf?.source==="derived"?"Ручной фрагмент":"Синтезировано";
        const info = proof?.formula ? tree(proof)+details("Все маски, подстановки и сдвиги",json(proof)) :
            proof ? json(proof) : "";
        panel.innerHTML = `
          <div class="line spread"><h2>${esc(name+vectorText)}</h2><code>${esc(id)}</code></div>
          <div class="v3-chips">
            ${leaf?tag(origin):""} ${leaf?.inputs ? tag(leaf.inputs+" входов"):""}
            ${(leaf?.lemmas || []).map(tag).join(" ")}
          </div>
          ${error?`<div class="v3-warning">${esc(error.reason)} · ${esc(error.next)}</div>`:""}
          ${leaf?`<div class="v3-price">Цена ≈ ${esc(price)} ${error?"&gt; 1":"≤ 1"}</div>
            ${details("Точная цена",esc(leaf.cost))}`:""}
          ${via?`<h3>Условия пути</h3><ol>${via}</ol>`:""}
          ${branch?details("Факты и привязка центра",json(branch)):""}
          ${error?details("Оставшееся обязательство",json(error)):""}
          ${leaf?details("Проверенный лист",json(leaf)):""}
          ${leaf?.program?`<h3>Программа с проверкой цены</h3>${json(leaf.program)}`:""}
          ${leaf?.action==="priority" && data.branches ? go("priority","Совместные оценки"):""}
          ${info?`<h3>Локальное доказательство</h3>${info}`:""}`;
    }
    function update(reset) {
        if(reset) page=0;
        const key=query.trim().toLowerCase();
        const matches = entries.filter(e=>(!group || rows[e.i].group===Number(group)) &&
            (!key || e.search.includes(key)) && (!action||action===e.op) &&
            (!subset || (subset==="open" ? e.error : e.leaf?.source===subset)));
        const shown=matches.slice(page*perPage,(page+1)*perPage);
        $("#v3-count").textContent=matches.length;
        $("#v3-list").innerHTML=shown.map(({i,id,name,error,vectorText})=>
            `<button value="${i}"><span>${esc(name)}<small>${esc(id+vectorText)}</small></span>
            <code class="${error?"v3-bad":""}">${esc(rows[i].price)}</code></button>`).join("");
        $("#v3-list").scrollTop=0;
        $("#v3-pages").hidden=matches.length<=perPage;
        $("#v3-page").textContent=(page+1)+" / "+Math.ceil(matches.length/perPage);
        $("#v3-prev").disabled=page===0;
        $("#v3-next").disabled=(page+1)*perPage>=matches.length;
        display(shown.some(x=>x.i===selected)?selected:shown[0]?.i);
    }
    function bind() {
        $("#v3-list").onclick = e=>{
            const target=e.target.closest("button");
            if(!target) return;
            display(Number(target.value));
            if(matchMedia("(max-width:760px)").matches) $("#v3-detail").scrollIntoView();
        };
        $("#v3-query").oninput=e=>{query=e.target.value;update(true)};
        $("#v3-type").onchange=e=>{action=e.target.value;update(true)};
        $("#v3-set").onchange=e=>{subset=e.target.value;update(true)};
        if($("#v3-group")) $("#v3-group").onchange=e=>{group=e.target.value;update(true)};
        $("#v3-prev").onclick=()=>{page--;update(false)};
        $("#v3-next").onclick=()=>{page++;update(false)};
        update(false);
    }
    function orders() {
        if (!report.five_preference) return "";
        const terms = {unit:"С единичной", collision:"С парой бинарных", ordinary:"Обычная", singleton:"Синглтон"};
        const order = sequence => sequence.map(k=>terms[k]).join(" → ");
        const values = report.five_orders.map(t=>`<tr><td>${order(t.order)}</td><td>${t.improved}</td></tr>`).join("");
        return `<h3>Выбор центра степени пять</h3>
          <p>${order(report.five_preference)}</p>
          ${details("Сравнение порядков",
             `<p>Парой считаются бинарные клаузы, которые на одной ветви дают противоположные единичные.
               Для каждого порядка показано число показателей E, по которым он уступает выбранному.</p>
              <table><tr><th>Несинглтоны</th><th>Хуже</th></tr>${values}</table>`)}`;
    }
    function support() {
        if (!report.attainment) return "";
        const links = data.branches.map((r,i)=>r.witness ?
            button("pick",i,`m = ${r.witness.clauses} · падения ${vector(r.drops)} →`,"link"):"").join("");
        return `<h3>Формулы для нижней границы</h3>
          <p>На этих входах проверены выбор центра и точные изменения всех восьми координат.
             Для этой политики при q ≤ <code>${esc(report.attainment.lower)}</code> хотя бы одна сумма
             превышает единицу при любом выборе остальных коэффициентов.</p>
          <div class="v3-support">${links}</div>`;
    }
    function witness(r, index) {
        const d = r.witness;
        const reason = {
            "fallback":"Диспетчер сразу выбрал резервное правило.",
            "inapplicable unit-dominance":"Вес единичной клаузы недостаточен для фиксации знака.",
            "inapplicable group-cover":"Нужное покрытие неприменимо к выбранной окрестности.",
            "empty residual before second step":"После очистки первого остатка не осталось переменных для второго шага."
        }[d.guard] || "Дополнительное действие неприменимо на этой формуле.";
        return `<div class="matches">
          <b>Точная цена на конкретной формуле</b>
          <p>n = ${d.variables} · m = ${d.clauses} · центр ${d.pivot}. ${reason}
             Сдвиги штрафа ${vector(d.penalties)}. Оба вклада совпали с границами.</p>
          <a download="priority-${index}.wcnf" href="data:text/plain;charset=utf-8,${encodeURIComponent(r.wcnf)}">Скачать WCNF</a>
          ${details("Входная формула",`<pre>${esc(r.wcnf)}</pre>`)}
        </div>`;
    }
    function setup() {
        const info = data.comparisons.map(r=>
            `<tr><td>${esc(r.name)}</td><td>${esc(r.before)}</td><td>${esc(r.after)}</td></tr>`).join("");
        const bounds = report.bench_lower_bound || report.triple_interval || report.short_interval;
        return `<div class="columns v3"><article><h2>Параметры</h2>
          <p>Профиль ${esc(report.profile)} · мера ${esc(report.measure)} · ${esc(scope[report.scope])}</p>
          <div>Цель q = <code>${esc(report.q)}</code></div>
          ${report.fitted?`<div>Подобрано q = <code>${esc(report.fitted)}</code></div>`:""}
          <p>Максимальная цена ${report.maximum===null?"пока неизвестна":"≈ "+esc(data.maximum)}.
          Закреплено узлов — ${report.manual_nodes} из ${report.nodes}.</p>
          ${details("Ручные пути",json(report.manual))}
          ${details("Конфигурация без закреплённых поддеревьев",json(data.config))}
          ${details("SHA-256 дерева и конфигурации",json([report.tree_sha256,report.config_sha256]))}
          </article><article><h2>Проверенные условия</h2>
          ${(report.dispatch||[]).map((branch,i)=>details(esc(label(branch,i)),
              `<ol>${branch.path.map(s=>`<li>${esc(step(s))}</li>`).join("")}</ol>`)).join("")}
          ${report.inputs?`<p>Проверено входов — ${report.inputs}. Цена относится к указанному стенду.</p>`:""}
          ${info?`<p>Цена на контрольных входах</p><table>
            <tr><th>Вход</th><th>Контроль</th><th>Выбор</th></tr>${info}</table>`:""}
          ${bounds?details("Границы для данной системы",json(bounds)):""}
          ${support()}
          ${report.bases?details("Коэффициенты",json(report.bases)):""}
          ${orders()}
          ${report.triple_measure?details("Мера по тройкам",json(report.triple_measure)):""}
          ${report.normalization?details("Нормализация",json(report.normalization)):""}
          ${report.rank?details("Ранг",json(report.rank)):""}
          <p>Внешних лемм — ${report.lemmas.length}. Цена и статус пересчитаны по сертификату.</p></article></div>`;
    }
    return {start,render,bind,setup,orders,witness};
})();
