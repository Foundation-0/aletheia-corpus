#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python -I -B - <<'PY'
import csv,json,re,subprocess
from collections import Counter
from pathlib import Path
name = 'ASTRA62_CHIASM_TRANSFER_REPORT'
text = subprocess.check_output(['pandoc','-f','markdown+tex_math_dollars','-t','html5',
    '--wrap=none','--math-method=mathml','--fail-if-warnings',name+'.md'],text=True)
data=json.loads(Path('REPLAY.json').read_text())
with open('DECISIONS.csv') as fp:
    obs=Counter((r['bank'],r['y'],float(r['U']),float(r['T']),r['primary']) for r in csv.DictReader(fp)
                if r['selected']=='1')
colors={'A':'#08766b','N':'#c54d22','R':'#495ab3'}
head="""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>ASTRA-62 · Ascertainment transfer</title>
<style>
*{box-sizing:border-box}body{background:#fafbf9;color:#172b36;font:17px/1.61 system-ui,sans-serif;margin:auto;max-width:1120px;padding:2rem 4% 5rem}
h1,h2,h3{line-height:1.17;letter-spacing:-.025em;text-wrap:balance}h1{font-size:clamp(2rem,4vw,3.25rem);max-width:25ch}
h2{margin:3em 0 .8em;border-top:2px solid #29404a;padding-top:1em}h3{margin-top:2em}
a{color:#00665c;text-underline-offset:.18em}p,li{max-width:88ch}li{margin-bottom:.5rem}
small,nav,figcaption{color:#395262;font-size:14px}nav{display:flex;gap:1em;flex-wrap:wrap}
pre,code{background:#e8efee;border-radius:3px;padding:2px 4px;font-size:.92em}code{overflow-wrap:anywhere}
pre,math[display=block]{overflow:auto;padding:1em .3em}pre code{padding:0}
table{border-collapse:collapse;font-size:.89em;line-height:1.4;background:white;margin:.8em 0;width:100%;font-variant-numeric:tabular-nums}
th,td{padding:10px 11px;border-bottom:1px solid #dbe2df;text-align:left}th{background:#193945;color:white}
.hscroll{overflow-x:auto}figure{background:#fff;border:1px solid #cadbd6;margin:1.8em auto;padding:1.1em}
figure h3{margin:0 0 .5em}.panels{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}
svg{font:12px system-ui;fill:#294451;width:100%}figure input{margin:1.1em .4em 1.1em 0;accent-color:#116c61}
figure label{font-size:15px;font-weight:600;cursor:pointer;margin-right:1.2em}.panel{display:none}
#p:checked~.primary,#b:checked~.locked,#o:checked~.oracle{display:block}
circle{stroke:white;stroke-width:.8;opacity:.8}circle:hover{r:7px;stroke:#213749;stroke-width:1.5;opacity:1}
circle.wrong{stroke:#520e04;stroke-width:2.5;opacity:1}
@media(max-width:780px){.panels{grid-template-columns:1fr}figure{padding:.7em}body{font-size:16px}}
@media print{body{max-width:none;background:white;font-size:10pt}figure,table{break-inside:avoid}h2,h3{break-after:avoid}th{color:black;background:#eee}}
</style><body><nav>"""
for title,anchor in [('Endpoint','endpoint-and-evidence'),('Operator','bare-selection-operator-and-its-transfer'),
    ('Ceilings','what-can-be-proved-about-separability'),('512K','secondary-512k-ledger-replay'),
    ('PR 20','stage-a-b-extraction-of-pr-20'),('Placement','local-inference-and-global-placement-on-main'),
    ('Stage 1b','lpi-431-implementation-for-kernels-103-stage-1b'),('Verification','verification-and-reproduction')]:
    if 'id="'+anchor+'"' not in text:
        raise ValueError(anchor)
    head+=f'<a href="#{anchor}">{title}</a>'
head+='</nav>'
plot="""<figure><h3>Which surviving clauses become writes?</h3>
<figcaption>Each circle represents one observed score pair. Area increases with row count. Hover for exact scores.
Pale green marks the write region. Dark outlines mark false writes.</figcaption>"""
for y,meaning in [('A','Current'),('R','Retracted'),('N','Non-fact')]:
    plot+=f'<small style="font-weight:650;color:{colors[y]}">● {meaning} ({y})　</small>'
plot+='<br>'
views=[('p','primary','LOCO'),('b','locked','Locked'),('o','oracle','Hindsight only')]
for idx,mode,label in views:
    plot+=f'<input type="radio" name="mode" id="{idx}" '+('checked' if idx=='p' else '')+f'><label for="{idx}">{label}</label>'
def x(u):return 34+20*(u+7)
def y(t):return 32+14*(8-t)
for idx,mode,label in views:
    plot+=f'<div class="panel {mode}"><div class="panels">'
    for bank,fold in data['folds'].items():
        cut=fold['fit']['cut']
        oracle=data['common_oracles']['u']
        left,btm,top=(cut,0,5.75) if mode=='primary' else ((-7,5.75,8) if mode=='locked' else (oracle['threshold'],oracle['T'],8))
        plot+=f'<svg viewBox="0 0 310 320" role="img" aria-label="{bank} {label}"><text x="34" y="18" font-weight="700">{bank}</text>'
        plot+=f'<path fill="#d9f2e6" d="M34 32 H294 V{y(btm)} H{x(left)} V{y(top)} H34 Z"/>'
        for v in (-6,-4,-2,0,2,4,6):
            plot+=f'<path stroke="#dbe4e5" d="M{x(v)} 32 v224"/><text text-anchor="middle" x="{x(v)}" y="273">{v}</text>'
        for t in (-8,-6,-4,-2,0,2,4,6,8):
            plot+=f'<path stroke="#dbe4e5" d="M34 {y(t)} h260"/><text x="27" y="{y(t)+4}" text-anchor="end">{t}</text>'
        plot+=f'<text x="7" y="19">T</text><text x="301" y="273">U</text>'
        writes=Counter()
        for (b,g,u,t,p),n in sorted(obs.items(),key=lambda pair:-pair[1]):
            if bank!=b: continue
            accepted=(t>=top or (t>=btm and u>cut)) if mode=='primary' else (t>=btm and u>=left)
            if mode=='primary' and accepted != (p=="A"):
                raise ValueError("region disagrees with gate")
            if accepted:writes[g]+=n
            wrong='wrong' if accepted and g!='A' else ''
            plot+=f'<circle class="{wrong}" cx="{x(u)}" cy="{y(t)}" r="{max(2,n**.5*.83)}" fill="{colors[g]}"><title>{n} × {g}   U = {u}   T = {t}</title></circle>'
        expected=oracle["writes"][bank] if idx=='o' else {g:fold[mode]['cm'][g+'A'] for g in colors}
        if Counter(expected)!=writes:raise ValueError("write counts")
        plot+=f'<text x="34" y="304" font-weight="600">{writes["A"]} true writes · {writes["N"]} N→A · {writes["R"]} R→A</text></svg>'
    plot+='</div></div>'
plot+='<figcaption>Horizontal U = log p(A)/p(N) in log-odds units. Vertical T = log p(A)/p(R) in log-odds units. The hindsight tab uses the shared thresholds chosen with evaluation labels.</figcaption></figure>'
plot=plot.replace("log p(A)/p(N)","log[p(A)/p(N)]").replace("log p(A)/p(R)","log[p(A)/p(R)]")
text=re.sub(r'<table(?: [^>]*)?>', '<div class="hscroll"><table>', text).replace('</table>','</table></div>')
text=text.replace('<h3 id="what-is-actually-cached">',plot+'<h3 id="what-is-actually-cached">')
if plot not in text:raise ValueError('placement')
Path(name+'.html').write_text(head+text+'</body></html>\n')
PY
