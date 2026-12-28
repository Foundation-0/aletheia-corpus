from mk2 import P,co,fac,M
import json
L=[fac(k) for k in range(5)]
def fmt(t):
 return str(list(t)).replace(' ','')
with open('basis','w') as f:
 def out(*args):print(*args,file=f)
 for k,(D,W,U) in enumerate(L):
  out(f'def w{k+1} : List Int :=',fmt(W))
  out(f'def d{k+1} : Int :=',D)
 out()
 for i,x in enumerate(P):
  pts=','.join('⟨%d,%d⟩'%co(t) for t in x)
  out(f'def v{i} : Row := ⟨⟨{pts}⟩,',','.join(fmt(u[i]) for d,w,u in L)+'⟩')
 out('def reps : List Row := ['+','.join(f'v{i}' for i in range(60))+']')
with open('deliverable/factors.txt','w') as f:
 for d,w,_ in L:print(d,*w,file=f)
 for i,x in enumerate(P):
  print(*(v for a in x for v in co(a)),*(t for _,_,u in L for t in u[i]),file=f)
