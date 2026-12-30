"""Move a full matching orbit into a spare tick while changing at least one check order."""
import json,sys
from pathlib import Path
from lift import evaluate

def variations(slug):
 c=json.loads(Path('results/codes',slug+'.json').read_bytes());n=c['n']
 d=json.loads(Path('inputs',slug+'.json').read_bytes());t=d['ticks'];p=d['lift']
 orders={(a,b):j for j,l in enumerate(t) for a,b in l}
 for j,l in enumerate(t):
  for i in sorted({max(a,b)//p for a,b in l}):
   m=[g for g in l if max(g)//p==i]
   for u in range(len(t)+1):
    if u in [j,j+1]:continue
    middle=t[u:j] if u<j else t[j+1:u]
    # Preserve opposite-type comparisons on data and change the order at this check.
    if not any(max(a,b)//p==i for h in middle for a,b in h):continue
    if {min(a,b) for a,b in m}&{min(a,b) for h in middle for a,b in h if (a>=n)!=(m[0][0]>=n)}:continue
    tt=t.copy();tt[j]=[g for g in l if g not in m];tt.insert(u,m)
    yield (j,i,u),dict(ticks=tt,lift=p)

if __name__=='__main__':
 for path in sorted(Path('inputs').glob('*-*.json')):
  s=path.stem;v=list(variations(s))
  print(s,len(v),flush=True)
  if not sys.argv[1:] or not s.startswith(sys.argv[1]):continue
  cap=int(sys.argv[2])
  for tag,order in v:
   f=Path('.work')/(s+'.'+'.'.join(map(str,tag)))
   f.write_text(json.dumps(order,separators=(',',':'))+'\n')
   for side in 'XZ':
    h,b=evaluate(s,str(f),side,cap-1,False)
    print(f,side,h,len(b) if b else 'pass',flush=True)
    if b or min(h,default=cap)<cap-2:break
   else:break
