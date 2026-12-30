from eight import *
def collapse(x,z,p,q):
 if p>q:p,q=q,p
 def remove(r):return (r&((1<<q)-1))|((r>>(q+1))<<q)
 a=[remove(v)^(((v>>q)&1)<<p) for v in x]
 b=[remove(v) for v in z if not ((v>>p^v>>q)&1)]
 return thin(a),thin(b)
def scan_collapses(slug,wt=None,d=8,limit=10):
 rec=next(r for r in board if r['slug']==slug)
 if wt is None:wt=rec['w']
 x,z=load(slug)
 n,k=rec['n'],rec['k'];goal=pack(n-1,d,wt)+1
 print('scan',slug,goal,wt,flush=True)
 if goal>k:return
 hits=0
 for c,a,b in [('X',x,z),('Z',z,x)]:
  logs=all8(a,b,n) if d==8 else exact_log(a,b,n,d)
  bwords=exact(a,n,wt)
  base=basis(b)
  candidates=0;full=0
  for p,q in combinations(range(n),2):
   pair=(1<<p)|(1<<q)
   if any(pair&v==pair for v in logs):continue
   candidates+=1
   aa,bb=collapse(a,bwords,p,q)
   if n-1-len(aa)-len(bb)>k:continue
   full+=1
   if n-1-len(aa)-len(bb)<goal:continue
   lows=exact_log(aa,bb,n-1,d-1)
   if lows:continue
   if exact_log(bb,aa,n-1,d-1):continue
   xx,zz=(aa,bb) if c=='X' else (bb,aa)
   print('HIT',slug,c,p,q,n-1-len(aa)-len(bb),flush=True)
   out=f'{n-1}-{n-1-len(aa)-len(bb)}-{d}-w{wt}-from-{slug}-{c}collapse{p}-{q}'
   Path(out+'.json').write_text(json.dumps(doc(xx,zz)))
   hits+=1
   if hits>=limit:return
  print(c,candidates,full,flush=True)
if __name__=='__main__':
 for s in ['112-6-8','84-14-8-b','100-20-8-b','96-16-8-b','120-24-8-b','112-28-8','60-4-8','70-10-8','60-8-8-d']:
  scan_collapses(s,limit=1)
