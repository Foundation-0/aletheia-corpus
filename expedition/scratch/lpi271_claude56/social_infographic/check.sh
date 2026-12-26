set -e
python3 build.py ../CONTROLLED_DATASET_PRE_TOGGLE.json
F="--headless --disable-gpu --hide-scrollbars --window-size=2400,1600 --force-device-scale-factor=1"
chromium $F --screenshot=claude56_controlled_audit.png claude56_controlled_audit.html 2>/dev/null
python3 - <<'P'
h=open('claude56_controlled_audit.html').read()
js='''<script>window.addEventListener("load",()=>{const o=[];const leaf=[];
document.querySelectorAll('body *').forEach(e=>{if(e.closest('style,script'))return;const r=e.getBoundingClientRect();
if(r.right>2352.5||r.bottom>1600||r.left<47)o.push('OUT '+e.className+' '+e.textContent.slice(0,40)+' '+[r.right,r.bottom].map(Math.round));
if(e.scrollWidth>e.clientWidth+1&&e.clientWidth)o.push('OVERX '+e.tagName+'.'+e.className+' '+e.textContent.slice(0,40)+' '+(e.scrollWidth-e.clientWidth));
if(e.scrollHeight>e.clientHeight+4&&e.clientHeight&&!e.matches('h1,h2,h3,h4,b,span,code'))o.push('OVERY '+e.tagName+'.'+e.className+' '+e.textContent.slice(0,40)+' '+(e.scrollHeight-e.clientHeight));});
const w=document.createTreeWalker(document.body,4);let n;while(n=w.nextNode()){if(!n.textContent.trim()||n.parentElement.closest('style,script'))continue;const g=document.createRange();g.selectNodeContents(n);for(const r of g.getClientRects())leaf.push([r,n.textContent.trim().slice(0,30)])}
for(let i=0;i<leaf.length;i++)for(let j=i+1;j<leaf.length;j++){const a=leaf[i][0],b=leaf[j][0];const x=Math.min(a.right,b.right)-Math.max(a.left,b.left),y=Math.min(a.bottom,b.bottom)-Math.max(a.top,b.top);if(x>1&&y>7)o.push('HIT '+leaf[i][1]+' | '+leaf[j][1]+' '+x.toFixed()+','+y.toFixed())}
document.body.innerHTML='<pre id=z>'+[...document.querySelectorAll('.hero,.pn,.kpi,main,footer')].map(e=>e.className+' '+Math.round(e.getBoundingClientRect().top)+'-'+Math.round(e.getBoundingClientRect().bottom)).join('\\n')+'\\nISSUES '+o.length+'\\n'+o.join('\\n')+'\\nEND</pre>'})</script>'''
open('_t.html','w').write(h.replace('</body>',js+'</body>'))
P
chromium $F --dump-dom _t.html 2>/dev/null --virtual-time-budget=3000 | tee /tmp/dump.html | sed -n "/id=.z/,/^END/p"
rm -f _t.html; file claude56_controlled_audit.png
