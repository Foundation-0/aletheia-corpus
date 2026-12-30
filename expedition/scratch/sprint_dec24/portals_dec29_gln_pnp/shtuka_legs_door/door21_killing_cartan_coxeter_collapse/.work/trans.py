from ast import literal_eval
from collections import Counter
from math import factorial
def tr(A):
 # 6 bits ascending
 bits=tuple(1<<i for i in range(0,56,7))
 cur={sum(i*b for i,b in zip(t,bits)):x>>56 for t,x in A.items()}
 if any(x%(1<<56) for x in A.values()):raise ValueError
 layers=[cur]
 for i in range(1,93):
  new={}
  get=new.get
  for a,x in cur.items():
   e=a
   prev=-1
   for b in bits:
    y=e&127
    if y>prev+1:new[a-b]=get(a-b,0)+x*y
    prev=y
    e>>=7
  cur={k:v//i for k,v in new.items() if v}
  if i%10==0:print('down',i,len(cur),flush=True)
  layers.append(cur)
 for i in range(91,-1,-1):
  new={a:x<<(92-i) for a,x in layers[i].items()}
  layers[i]=None
  get=new.get
  for a,x in cur.items():
   e=a
   for b in bits:
    y=e&127
    e>>=7
    if (e&127)!=y+1 :new[a+b]=get(a+b,0)-x
  cur=new
  if i%10==0:print('up',i,len(cur),flush=True)
 return cur
if __name__=='__main__':
 A=literal_eval(open('a.txt').read())
 T=tr(A)
 h=Counter()
 with open('t.txt','w') as f:
  for a,x in T.items():
   if not x: continue
   if x%(1<<156): raise ValueError(a,x)
   d=x>>156
   t=tuple((a>>i)&127 for i in range(0,56,7))
   v=(d&-d).bit_length()-1+120-sum(i.bit_count() for i in t)
   h[v]+=1
   if v<115:print(v,*t,d,file=f)
 print(sorted(h.items()))
