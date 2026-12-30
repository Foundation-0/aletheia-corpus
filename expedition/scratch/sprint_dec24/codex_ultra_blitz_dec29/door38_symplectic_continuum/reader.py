"""Render the sealed Markdown as an offline MathML reader. Requires Pandoc 3.15."""
from pathlib import Path
import re
import subprocess

stem='DOOR38_SYMPLECTIC_CONTINUUM_REPORT'
body=subprocess.check_output(['pandoc','--from=markdown+tex_math_dollars','--to=html5',
                              '--math-method=mathml','--fail-if-warnings',stem+'.md'],text=True)
links=re.findall('<h2 id="([^"]+)">([^<]+)</h2>',body.replace('\n',' '))
nav=''.join(f'<a href="#{key}"><span>{i:02d}</span>{title}</a>' for i,(key,title) in enumerate(links,1))
body=re.sub(r'<colgroup>.*?</colgroup>','',body,flags=re.S)
body=re.sub('<table[^>]*>', '<div class="grid"><table>',body).replace('</table>', '</table></div>')
body=re.sub('<img src="kepler-frontier.svg"[^>]*>',Path('kepler-frontier.svg').read_text(),body)
if len(links)!=11 or '<svg' not in body or body.count('<math')<80:
    raise ValueError("reader structure")
head="""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Door 38 · Long-time Hamiltonian integration</title>
<style>
:root{color:#173249;background:white;font:17px/1.61 system-ui,sans-serif;scroll-padding:28px}
body{margin:0 auto;max-width:1490px;display:grid;grid-template-columns:255px minmax(0,1fr)}
main{padding:3.5vw 4vw 7vw;min-width:0}p,li{max-width:90ch}
nav{position:sticky;top:0;max-height:100vh;overflow:auto;background:#f3f7f9;align-self:start;min-height:100vh}
nav strong,nav a{display:block;padding:12px 16px 12px 22px;font-size:14px;line-height:1.4;text-decoration:none}
nav strong{font-size:18px;margin-top:35px}nav span{color:#8195a5;margin-right:9px;font-variant-numeric:tabular-nums}
nav a:hover{background:#d8ebe9}a{color:#006b65;text-underline-offset:.18em}
h1,h2,h3{line-height:1.18;letter-spacing:-.024em}h1{font-size:clamp(29px,3.15vw,49px);margin-top:0;max-width:40ch}
h2{font-size:32px;border-top:2px solid #0d7773;padding-top:25px;margin-top:64px}
h3{font-size:23px;margin-top:38px}li{margin:.7em 0}figure{margin:28px 0}figcaption{font-size:14px;color:#526374}
.grid,pre,math[display=block]{overflow:auto}math[display=block]{padding:10px 0}
.grid{margin:1.4em 0}table{border-collapse:collapse;width:100%;font-size:14px;font-variant-numeric:tabular-nums;line-height:1.45}
th,td{padding:8px 9px;border-bottom:1px solid #cdd8df}th{color:white;background:#193f50;white-space:nowrap}
td:first-child{font-weight:600}tr:nth-child(even){background:#f1f6f8}tr:hover{background:#e3f3ed}
code{font-size:.91em;overflow-wrap:anywhere}pre{padding:18px;background:#f3f7f9}
@media(max-width:1000px){body{display:block}nav{position:static;min-height:auto;padding-bottom:15px}nav strong{margin:0}nav a{display:inline-block;padding:5px 12px}main{padding:24px 5vw}}
@media print{body{display:block}nav{display:none}.grid{overflow:visible}table{font-size:8pt}th,td{padding:3px}h2,h3{break-after:avoid}tr{break-inside:avoid}}
</style></head><body><nav><strong>DOOR 38</strong>"""
Path(stem+'.html').write_text(head+nav+'</nav><main>'+body+'</main></body></html>\n',encoding='utf8')
