"""Build a self-contained local viewer from verified incidence records."""

import json
from pathlib import Path

base = Path(__file__).resolve().parent.parent
codes = []
for s in ("21-9-3-b", "76-13-5", "18-6-3", "21-7-3", "9-5-2-b", "13-9-2"):
    doc = json.loads((base / "pr_staging/codes" / f"{s}.json").read_bytes())
    route = json.loads((base / "routing" / f"{s}.json").read_bytes())
    if not doc["checks"]["X"] or not doc["checks"]["Z"]:
        raise ValueError(s)
    codes.append(
        dict(
            slug=s,
            n=doc["n"],
            k=doc["k"],
            d=doc["distance"]["d"],
            nx=len(doc["checks"]["X"]),
            nz=len(doc["checks"]["Z"]),
            layers=doc["locality"]["layers"],
            edges=route["edges"],
            flags=route["flags"],
            slots=route["schedule"],
            w=max(route["row_weights"]),
        )
    )
html = """<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'">
<title>CSS syndrome extraction · Schedule inspector</title>
<style>
:root{color-scheme:light;--ink:#112e35;--sub:#4b656d;--rule:#cddad9;--teal:#116d65;--orange:#a24f1b}
*{box-sizing:border-box}
body{margin:0;background:#f5f8f6;color:var(--ink);font:15px/1.5 system-ui,sans-serif}
main{max-width:1110px;margin:0 auto;padding:32px 24px 48px}
h1{margin:4px 0 10px;font-size:clamp(26px,4vw,40px);line-height:1.15;letter-spacing:-.04em}
p{margin:6px 0;color:var(--sub)}.sup{font-size:12px;letter-spacing:.15em;color:var(--teal);font-weight:750}
header,.row,nav{display:flex;align-items:center;justify-content:space-between;gap:10px;flex-wrap:wrap}
button,select{font:inherit;cursor:pointer;border:1px solid var(--rule);border-radius:6px;background:white;color:var(--ink);padding:7px 12px;font-weight:600}
nav{justify-content:start;gap:6px;margin:20px 0 24px}nav button{font-family:ui-monospace,monospace}
button:hover,select:hover{border-color:var(--teal)}
button[aria-pressed=true]{background:var(--ink);color:white;border-color:var(--ink)}
section{background:white;border:1px solid var(--rule);border-radius:12px;padding:20px}
.metrics{display:grid;grid-template-columns:repeat(6,1fr);margin:12px 0 22px;border-block:1px solid var(--rule);padding:12px 0;gap:8px}
.metrics small{display:block;font-size:13px;color:var(--sub)}
.metrics b{font-size:23px;display:block;font-weight:640;font-variant-numeric:tabular-nums}
h2{font-size:20px;margin:0}
label{color:var(--sub)} select{min-width:85px}
.scroller{max-height:63vh;overflow:auto;margin:14px 0;border:1px solid var(--rule);border-radius:7px}
table{border-spacing:0;background:white;min-width:100%;font:14px ui-monospace,monospace;text-align:center}
td,th{min-width:59px;border-bottom:1px solid #e4ebeb;padding:5px 6px;height:34px}
th{position:sticky;left:0;background:#f3f6f7;z-index:1}thead th{top:0;z-index:2}
thead th:first-child{z-index:3}th:first-child{min-width:72px}th button{border:0;background:transparent;padding:3px 8px;border-radius:4px}
td button{font:inherit;border:none;border-radius:4px;padding:3px 5px;width:100%;background:transparent}
td button:hover,th button:hover{outline:1px solid var(--ink)}
td[data-wire="0"],.tag0{background:#e4f3ef;color:#07564d}
td[data-wire="1"],.tag1{background:#fff0e3;color:#8b4315}
td button{color:inherit}td.hot{box-shadow:inset 0 0 0 2px var(--ink);font-weight:bold}
td.dim{color:#96a4a7;background:#f7f9f9}td.blank{color:#bac4c5}
#status{min-height:27px;margin:8px 0 0;font-weight:600}
.hint{font-size:14px}.tag0,.tag1{padding:3px 6px;border-radius:4px;display:inline-block}
a{color:var(--teal)}footer{margin-top:18px;font-size:14px;color:var(--sub)}
@media(max-width:730px){main{padding:22px 12px}section{padding:12px}.metrics{grid-template-columns:repeat(3,1fr)}nav button{padding:6px}td,th{min-width:46px;padding:4px 2px}}
</style>
<main>
<div class="sup">QUANTUM ERROR CORRECTION &nbsp; / &nbsp; CSS</div>
<h1>Syndrome extraction schedules</h1>
<p>Inspect one cycle of either memory experiment. Select a slot to see simultaneous gates, or a data site to trace it across checks.</p>
<nav id="codes" aria-label="Choose a code"></nav>
<section>
<header><h2 id="title"></h2><div><a id="source">Construction</a> &nbsp; <a id="wiredata">Wiring JSON</a></div></header>
<div class="metrics" id="metrics"></div>
<div class="row"><div class="hint" id="legend"></div><div><label>Data site <select id="site"></select></label> <button id="clear">Reset</button></div></div>
<div id="status" aria-live="polite"></div>
<div class="scroller"><table aria-label="CNOTs per slot by check"><thead id="slots"></thead><tbody id="gates"></tbody></table></div>
<p id="detail" class="hint"></p>
</section>
<footer>Site, check and slot numbers start at zero. An X ancilla controls its data gates. A Z ancilla receives them. Colors identify planar wiring graphs. Layout layers count data planes. <a href="DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md">Verification report</a></footer>
</main>
<script>
const data=PAYLOAD;
const el=id=>document.getElementById(id);
const codeName=c=>'[['+[c.n,c.k,c.d].join(',')+']]';
let curr,activeSlot=-1,selectedSite=-1,grid;
function paint(){
 const buttons=document.querySelectorAll('#slots button');
 buttons.forEach((b,i)=>b.setAttribute('aria-pressed',activeSlot===i));
 const cells=document.querySelectorAll('td[data-wire]');
 let count=0;
 cells.forEach(c=>{
 const match=(activeSlot<0||+c.dataset.slot===activeSlot)&&(selectedSite<0||+c.dataset.site===selectedSite);
 const show=activeSlot>=0||selectedSite>=0;
 c.classList.toggle('hot',show&&match);c.classList.toggle('dim',!match);if(match)count++;
 });
 el('site').value=selectedSite;
 el('status').textContent=(activeSlot>=0?'Slot '+activeSlot:selectedSite>=0?'Site q'+selectedSite:'Full cycle')+' · '+count+(count===1?' CNOT':' CNOTs')+(activeSlot>=0?' in parallel':'');
}
function reset(){activeSlot=-1;selectedSite=-1;paint()}
function site(i){activeSlot=-1;selectedSite=i;paint()}
function slot(i){selectedSite=-1;activeSlot=activeSlot===i?-1:i;paint()}
function render(index){
 curr=data[index];
 const c=curr,r=c.nx+c.nz,f=+c.flags,depth=c.slots.length+2*f;
 const plane=new Map(c.edges.flatMap((pairs,p)=>pairs.map(([a,q])=>[a+','+q,p])));
 grid=Array.from({length:r},()=>Array(depth).fill(null));
 c.slots.forEach((layer,t)=>layer.forEach(([a,q])=>grid[a][t+f]={q,p:plane.get(a+','+q)}));
 if(f)grid.forEach((row,a)=>row[0]=row[depth-1]={q:-a-1,p:0});
 el('title').textContent=codeName(c)+' memory';
 el('source').href='pr_staging/notes/'+c.slug+'.md';el('wiredata').href='routing/'+c.slug+'.json';
 el('metrics').innerHTML=[['Check weight',c.w],['Data layers',c.layers],['Wiring planes',c.edges.length],['CNOT slots',depth],['Memory cycles',c.d],['Fault distance',c.d]].map(([label,v])=>'<div><small>'+label+'</small><b>'+v+'</b></div>').join('');
 el('legend').innerHTML=c.edges.map((edges,p)=>'<span class="tag'+p+'">Plane '+p+' · '+edges.length+' data edges</span>').join(' &nbsp; ');
 el('site').innerHTML='<option value="-1">All</option>'+Array.from({length:c.n},(_,i)=>'<option value="'+i+'">q'+i+'</option>').join('');
 el('slots').innerHTML='<tr><th>Check</th>'+Array.from({length:depth},(_,i)=>'<th><button data-slot="'+i+'" aria-label="Slot '+i+'">'+i+'</button></th>').join('')+'</tr>';
 el('gates').innerHTML=grid.map((row,a)=>'<tr><th>'+(a<c.nx?'X'+a:'Z'+(a-c.nx))+'</th>'+row.map((v,t)=>!v?'<td class="blank">·</td>':'<td data-slot="'+t+'" data-wire="'+v.p+'" data-site="'+v.q+'"><button title="Plane '+v.p+' / slot '+t+'">'+(v.q<0?'f'+a:'q'+v.q)+'</button></td>').join('')+'</tr>').join('');
 el('detail').textContent='Each row is one check. Each column is one CNOT slot. A dot is idle.'+(c.flags?' The two boundary slots couple each check to its own flag f on plane 0. Click a flag to select its slot.':'');
 document.querySelectorAll('#codes button').forEach((b,i)=>b.setAttribute('aria-pressed',i===index));
 reset();
}
data.forEach((c,i)=>{let b=document.createElement('button');b.textContent=codeName(c);b.onclick=()=>render(i);el('codes').appendChild(b)});
el('slots').onclick=e=>{const b=e.target.closest('button');if(b)slot(+b.dataset.slot)};
el('gates').onclick=e=>{const cell=e.target.closest('td[data-wire]');if(cell){let q=+cell.dataset.site;if(q<0)slot(+cell.dataset.slot);else site(q)}};
el('site').onchange=e=>site(+e.target.value);el('clear').onclick=reset;render(0);
</script></html>"""
(base / "schedules.html").write_text(
    html.replace("PAYLOAD", json.dumps(codes, separators=(",", ":")))
)
