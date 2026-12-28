import itertools,pathlib
def subs(rows,n,k,out):
 B=[sum(1<<j for j,x in enumerate(rows) if (x>>p)&1) for p in range(n)]
 choices=[]
 def rec(x,i,c,sel):
  if c==0:
   choices.append((len(rows)-x.bit_count(),sel));return
  for j in range(i,n+1-c): rec(x|B[j],j+1,c-1,sel+(j,))
 rec(0,0,k,())
 best,sel=max(choices,key=lambda t:t[0])
 res=rows
 for pos in reversed(sel):
  res=[(x&((1<<pos)-1))|((x>>(pos+1))<<pos) for x in res if not (x>>pos)&1]
 print(n,'->',n-k,best,sel,flush=True)
 path=pathlib.Path('chain')/out
 path.mkdir(exist_ok=True)
 (path/f'a{n-k}.8.7.{best}H').write_text(''.join('%x\n'%r for r in res))
if __name__=='__main__':
 ar=[int(i,2) for i in open('../deliverable/data/code41.txt')]
 for k in range(1,5):subs(ar,41,k,str(41-k))
