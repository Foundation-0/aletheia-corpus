import os,json,sys
from pathlib import Path
W=Path(os.environ['W'])
def cut(slug,dx,dz):
 n=int(slug.split('-')[0])
 h=json.loads((W/'h'/f'{slug}.json').read_text())
 index={j:i for i,j in enumerate(sorted(set(range(n))-set(dx+dz)))}
 x,z=[[[index[q] for q in r if q in index]for r in h[t] if set(cuts).isdisjoint(r)]for t,cuts in zip('XZ',(dx,dz))]
 print(len(index),len(x),len(z),max(map(len,x+z)))
 for r in x+z: print(len(r),*r)
if __name__=='__main__':
 cut(sys.argv[1],*[list(map(int,s.split()))for s in sys.argv[2:]])
