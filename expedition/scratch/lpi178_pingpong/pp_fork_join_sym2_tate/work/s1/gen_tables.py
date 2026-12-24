curves = {
 "c11a1": ((0,-1,1,-10,-20), {11}),
 "c14a1": ((1,0,1,4,-6), {2,7}),
 "c37a1": ((0,0,1,-1,0), {37}),
 "c389a1": ((0,1,1,-2,0), {389}),
 "c27a1": ((0,0,1,0,-7), {3}),
 "c32a1": ((0,0,0,-1,0), {2}),
 "c49a1": ((1,-1,0,-2,-1), {7}),
}
def primes(n): return [p for p in range(2,n) if all(p%q for q in range(2,p))]
def ap(c,p):
    a1,a2,a3,a4,a6=c
    n=1
    for x in range(p):
        for y in range(p):
            if (y*y+a1*x*y+a3*y-(x**3+a2*x*x+a4*x+a6))%p==0: n+=1
    return p+1-n
for k,(c,bad) in curves.items():
    ps=[p for p in primes(100) if p not in bad]
    print(k, ps, [ap(c,p) for p in ps])
