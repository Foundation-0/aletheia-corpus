from collections import Counter
def counts(r,s):
 d=[{(0,0):1}]+[{} for i in range(r)]
 for i in range(115):
  for j in reversed(range(r)):
   for m in range(1,r-j+1):
    t=d[j+m]
    for (a,b),v in d[j].items():
     if a+i*m>s or a+i*m+(r-j-m)*(i+1)>s:continue
     k=a+i*m,b+m*i.bit_count()-(m-m.bit_count())
     t[k]=t.get(k,0)+v
 print(sorted(((b,v) for (a,b),v in d[r].items() if a==s),reverse=True)[:15])
counts(8,240)
