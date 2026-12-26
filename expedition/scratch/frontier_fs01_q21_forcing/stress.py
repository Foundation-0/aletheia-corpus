import runpy,json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
d=runpy.run_path('verify_fs01_q21_forcing.py')
def run(params):
 p,s,m,n=params
 cap=25
 vals=[d['residue'](n*p**k,s,m,p,cap) for k in range(6)]
 a=d['trace'](p,s)
 data=d['filters'](vals,p,a,cap)
 orders=[[d['order_at'](x,p,cap) for x in l] for l in data]
 for i in range(2,6):
  if p>=5 and (s in (3,4) or (p+1)%s==0):
   d['require'](data[2][i]%p**(3*i-4)==0,(params,i))
 return [params,vals,orders]
if __name__=='__main__':
 rows=[(p,s,m,n) for p in (3,5,7,11,13) for s,m,n in [(1,1,1),(2,1,1),(3,p,1),(4,1,p),(p,1,1),(p+1,-1,1),(2*p+1,1,1),(3,-1,2),(4,1,1),(3,1,1),(6,1,1),(8,1,1)]]
 with ProcessPoolExecutor(max_workers=4) as pool:
  results=list(pool.map(run,rows))
 Path('stress.json').write_text(json.dumps(dict(cap=25,results=results),indent=1)+'\n')
 print('pass',len(rows))
