from verify_braid_b_exact import *
for d in [Q(1,4),Q(27,100),Q(28,100),Q(29,100),Q(3,10),Q(5,16),Q(3197,10000),Q(1,3),Q(2,5)]:
 tab=Counter()
 for i in range(16):
  for j in range(16):
   if i&j:continue
   k=(i|j).bit_count()
   tab[tuple(sorted((i,j)))]+=d**k*(1-2*d)**(4-k)
 v,s,n=price(tab,2)
 print(d,s,round(float(d*v/4),7),'reg CS C0',float(d/2-2*d*d+(3*d**3-2*d**4/(1-d))/(1-d)),'C1',float(d/4-d**3/(2*(1-d))))
