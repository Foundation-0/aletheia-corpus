from duals import *
def fit(d,n,N):
 g=gegen(d,n)[1:]
 cols=[[-poly_eval(f,F(t,N)) for f in g] for t in range(-N,N//2+1)]+[[F(i==j) for i in range(n)] for j in range(n)]
 init=len(cols)-n
 B=list(range(init,len(cols)))
 inv=cols[init:]
 for k in range(500):
  y=[sum(row[i] for j,row in enumerate(inv) if B[j]<init) for i in range(n)]
  # Compute reduced costs as integers.
  from math import lcm
  if k==0:
   D=lcm(*(v.denominator for col in cols for v in col))
   scaled=[[int(v*D) for v in col] for col in cols]
  den=lcm(*(v.denominator for v in y if v))
  yy=[int(v*den) for v in y]
  s,e=max(((D*den if i<init else 0)-dot(yy,x),i) for i,x in enumerate(scaled))
  if s<=0: break
  col=[dot(row,cols[e]) for row in inv]
  _,_,j=min((sum(row)/col[i],B[i],i) for i,row in enumerate(inv) if col[i]>0)
  base=scale(inv[j],1/col[j])
  inv=[add(row,scale(base,-col[i])) if i!=j else base for i,row in enumerate(inv)]
  B[j]=e
 else: assert False
 vals=[round(x*10**10) for x in y]
 print(k, B, vals)
 for z in [999999,999990,999900,999000,990000,980000,960000]:
  c=[F(z,1000000)]+[F(v,10**10) for v in vals]
  f=[c[0]]
  for p,x in zip(g,c[1:]):f=add(f,scale(p,x))
  try: print(z,certify_sign(f,F(-1),F(1,2)),float(sum(c)/c[0]));break
  except AssertionError:pass
fit(16,14,512)
