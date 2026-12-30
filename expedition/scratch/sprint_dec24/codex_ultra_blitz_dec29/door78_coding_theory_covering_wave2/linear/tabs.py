import re
from pathlib import Path
def tab(q,group='B'):
    return {(int(n),int(k)):tuple(map(int,d.split('-'))) for n,k,d in re.findall(r'n=(\d+)&k=(\d+)">([\d-]+)<',Path(f'sources/{group}{q}.html').read_text())}
qs=(2,3,4,5,7,8,9)
def gr(q,k,d):return sum((d+q**i-1)//q**i for i in range(k))
if __name__=='__main__':
 for q in qs:
  t=tab(q)
  print(q,'griesmer parameters')
  for l in range(3,8):
   print(l,[(n,v[-1]) for (n,k),v in t.items() if k==l and len(v)>1 and gr(q,k,v[-1])==n][:40])
