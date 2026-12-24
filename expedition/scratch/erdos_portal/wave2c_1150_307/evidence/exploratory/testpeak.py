exec(open("peak.py").read().split("def run")[0])
for i in [11998,31604,33908,53726]:
 a=[16-j-2*((i^(i>>j))&((1<<(16-j))-1)).bit_count() for j in range(1,16)]
 print(i,a)
 m=10**6
 v=max((sum(x*y for x,y in zip(a,cheb(j,m)[1:])),j) for j in range(-868000,-864000))
 print(16*10**12+2*v[0]*10**12//m**15,v[1])
