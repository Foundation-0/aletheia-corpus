from inspect_tex import *
for t in sys.argv[1:]:
 i=int(t)
 k=m.rows[i-1][1].split('/')[-1]
 if k in docs:
  content=body(k)
  cp=claim(content); cs=' '.join(strip(v[2]) for v in cp)
  print(i,cs[:340] if cs else next(x for x in open('abstracts.txt') if x.startswith(t+' '))[:340].strip())
