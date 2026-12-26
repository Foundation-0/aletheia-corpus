from fractions import Fraction as F
def rn(x,p):
 e=x.numerator.bit_length()-x.denominator.bit_length()
 g=F(2)**(e-(x<F(2)**e)+1-p)
 return round(x/g)*g
def bound(x,p):
 r=rn(x,p)
 e=r.numerator.bit_length()-r.denominator.bit_length()
 g=F(2)**(e+1-p)
 if r>x:
  return r-g/(4 if r==F(2)**e else 2)
 return r+g/2
seen=set()
for A in range(2,24):
 for i in range(1,A):
  for j in range(1,A-i+1):
   for k in range(0,5):
    for m in range(i+k+1,i+k+6):
     a=m-F(i*i,A)
     b=k+F(i*j,A)
     c=F(j*j,A)
     t=c+b*b/a
     if t>j+k: continue
     row=tuple((bound(t,p)-t,c+bound(rn(b,p)**2/rn(a,p),p)-t) for p in (11,24,53))
     key=tuple(tuple((x>0)-(x<0) for x in z) for z in row)
     if len(set(key))==1 and key[0] not in seen:
      print(A,i,j,k,m,a,b,c,t,key[0],[tuple(q*2**p for q in z) for p,z in zip((11,24,53),row)])
      seen.add(key[0])
