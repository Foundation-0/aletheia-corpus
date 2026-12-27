from pathlib import Path as P
import re
p=P('paper.txt').read_text().split('\n')
s='\n### Numerical table cells from the PDF\n\nCaption text and descriptive labels are in the originals. Fixed-width text retains the extracted line order.\n'
for n,a,b in [('1',330,349),('2',408,415),('3',457,461),('4',479,486),('5',602,609),('A.1',904,907),('8',946,957),('9',1007,1012),('10',1027,1031),('11',1243,1249)]:
 s+=f'\n**{n}** · [PDF text L{a}–{b}](raw/paper.txt#L{a})\n\n```text\n'+'\n'.join(p[a-1:b])+'\n```\n'
s+='\n### OpenStriker exhibits\n\n[Report](raw/os/REPORT.md) · [full metrics](raw/os/data/december_2026_metrics.json) · [catalog](raw/catalog.json) · [citations and limits](raw/os/docs/CITATIONS_DEC_2026.md). All numerical tables below refer to the authors’ audit.\n'
for g in re.findall(r'(?:^\|[^\n]*\n)+',P('os/REPORT.md').read_text(),re.M):
 s+='\n```text\n'+g+'```\n'
s+='\n### Exact mathematical statements from the examples\n'
for p in [P('os/examples/sample_paper.tex'),P('os/examples/worked_lp_dual_certificate/paper.tex')]:
 t=p.read_text();s+='\n['+str(p)+'](raw/'+str(p)+')\n\n```tex\n'+t[t.index('\\begin{theorem}') if p.name!='paper.tex' else t.index('Let $A'):t.index('\\end{proof}')+11]+'\n```\n'
s+='\n### Replay records\n'
for f in ['verify.log','transfers.log','bounds.log']:
 s+='\n['+f+'](raw/'+f+')\n\n```text\n'+P(f).read_text()+'```\n'
P('exhibits.txt').write_text(s)
