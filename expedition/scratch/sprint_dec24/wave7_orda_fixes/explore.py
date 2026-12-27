from original import *
import inspect
func=inspect.getsource(optimize_s8_embedding)
exec(func.replace("optimize_s8_embedding","six").replace("68","64").replace("s8[b], 8","s8[b], 6").replace('len(spares) == 4','len(spares) == 0'))
h=DORY_L3_DOWN_HIST64;s=build_s8_codebook();a=[s[x] for x in optimize_s8_embedding(s,h)[0]]
b,p,n=six(list(range(64)),h);print('passes',n)
o=list(range(64))
def scores(w,d):
 es=0
 for i in range(64):
  for j in range(64):
   e,c,_=pair_capacitive_metrics(w[i],w[j],d); es+=h[i]*h[j]*(e+4*c)
 es/=sum(h)**2
 ps=[sum(h[i] for i in o if w[i]>>k&1)/sum(h) for k in (0,d-1)]
 ext=sum(8*p*(1-p) for p in ps)
 print('energy',es,'external',ext,'iso',es*(9 if d==8 else 17),'shield', (es+ext)*(13 if d==8 else 17),'unsh', (es+ext)*17)
 return es,ext
x,z=scores(a,8)
for words in (o,b,[((0 if k>=32 else 1)<<5)|((m:=(k-32 if k>=32 else 31-k)) ^ (m>>1)) for k in o]):
 y,t=scores(words,6)
 print('iso',17*y/(9*x),'area',.75*17*y/(9*x))
 for left,right in ((y,x),(y,x+z),(y+t,x+z)):
  print('shield edp',17*left/(13*right),'area',17*left/(13*right)*.75,'extra',17*left/(13*right)*6/9,'both',17*left/(13*right)*7/9,'unsh',left/right*.75)
print('ordered')
for w,d in ((o,6),(a,8),(b,6)):
 r=[pair_capacitive_metrics(u,v,d) for u,v in zip(w,w[1:])]
 print(sum(e+c*4 for e,c,_ in r)*(17 if d==6 else 9),max(i[-1] for i in r))
import random
for perm in [list(range(64)),[i^(i>>1) for i in o], [x for k in range(32) for x in (k,k+32)], [x for k in range(32) for x in (k,63-k)],sorted(o,key=lambda x:(x%16,x)), sorted(o,key=lambda x:sum(((x>>i)&1)<<(5-i) for i in range(6)))]:
 def cost(w,d):
  return sum(e+c*4 for e,c,_ in [pair_capacitive_metrics(w[u],w[v],d) for u,v in zip(perm,perm[1:])])*(17 if d==6 else 9)
 print(perm[:6],cost(o,6),cost(a,8),cost(b,6))
for d,w in [(6,b),(6,o),(8,s)]:
 for ex in (None,0,1):
  print(d, ex,max(pair_capacitive_metrics(u if ex==None else u*2, v if ex==None else v*2+ex,d+(ex!=None))[-1] for u in w for v in w))
w=[((0 if k>=32 else 1)<<5)|((m:=(k-32 if k>=32 else 31-k)) ^ (m>>1)) for k in o]
tot=ext=0
for i in o:
 for j in o:
  u=w[i];v=w[j] if (w[i]^w[j]).bit_count()<=3 else w[j]^127
  e,c,_=pair_capacitive_metrics(u,v,7)
  tot+=(e+4*c)*h[i]*h[j]
  ext+=4*((u^v)&65).bit_count()*h[i]*h[j]
print(tot/sum(h)**2,ext/sum(h)**2)
for ee in (tot,tot+ext):
 for r in (x,x+z):
  print(ee/sum(h)**2*17/(13*r),ee/sum(h)**2*17/(13*r)*7/8,ee/sum(h)**2*17/(13*r)*8/9,ee/sum(h)**2/r*7/8)
