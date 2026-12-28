from hunt import *
def candidates():
 for file in sorted(base.glob('*.log')):
  for line in file.read_text().splitlines():
   if not line.startswith('result'):continue
   _,t,p,d,b,seed,exe,time,rc,*res=line.split()
   if rc!='0':continue
   t,p,d=map(int,(t,p,d))
   j,count,passed,k,*v=map(int,res)
   if exe in ("speed","quick"): v=v[1:]
   key,C,f,dim,edges=data(t,p)
   n=C*p
   w=max(len(r) for r in f['X']+f['Z'])
   motif=ls['evaluate'](f,v,p)
   checks={s:[sorted(c*p+(u+i)%p for c,u in row) for row in rows for i in range(p)]for s,rows in motif.items()}
   yield dict(n=n,k=k,d=d,w=w,period=p,source=key,coords=v,checks=checks,screen=exe,seed=int(seed),draw=j,passed=passed)
def protocol(a):
 return ' '.join(map(str,[a['n'],a['k'],a['w'],a['period'],a['d']]))+'\n'+''.join(str(len(mat))+'\n'+''.join(' '.join(map(str,[len(row),*row]))+'\n' for row in mat) for mat in a['checks'].values())
if __name__=='__main__':
 done={}
 for a in candidates():
  tag=f"{a['n']}-{a['k']}-{a['d']}"
  if tag in done:continue
  print(tag,a['coords'])
  (base/(tag+'.in')).write_text(protocol(a))
  (base/(tag+'.raw')).write_text(json.dumps(a))
  done[tag]=True
