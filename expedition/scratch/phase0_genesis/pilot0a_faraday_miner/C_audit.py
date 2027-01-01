"""Independent Python integer replay of every all-pass tuple and its perturbations."""
import time
import math

start = time.process_time()
def rotate(x, j):
    j %= len(x)
    return x[-j:] + x[:-j]

def advance(x):
    def h(l,v):
        return max((v-l,v+l,l)[m-3], 0)
    u = [a*v+b*l+c*r+e*s+f*h(l,v)+g*h(v,r)
         for l,v,r,s in zip(rotate(x,1),x,rotate(x,-1),rotate(x,-2))]
    return tuple(v+l-r for v,l,r in zip(x,rotate(u,-1),u))

def verify(d, k):
    if k==11:
        x = seed(d,0)
        x = (x[0]+1,x[1]-1)+x[2:]
    else:
        x = seed(d,k)
    seen = {}
    while x not in seen:
        assert len(seen)<512 and sum(x)==97
        seen[x] = len(seen)
        x = advance(x)
    cyc = list(seen)[seen[x]:]
    shifts = [s for s in range(d) if all(rotate(y,s)==advance(y) for y in cyc)]
    if status == "KILLED_TRIVIAL":
        assert all(sorted(y)==sorted(cyc[0]) for y in cyc)
    return len(cyc), shifts

def seed(d,k):
    v = tuple((83*i*i+311*k*k+137*i*k+59)%503-251 for i in range(1,d))
    return (97-sum(v),)+v

for row in open("C_results.log"):
    if row.startswith("SWEEP"):break
    status, mode, pars, _, maxima = row.split()
    a,b,c,e,f,g = map(int,pars.split("=")[1].split(","))
    m = int(mode[2:])
    maxp = list(map(int,maxima.split("=")[1].split(",")))
    shifts, short = set(range(-3,4)), True
    for d in range(3,9):
        periods = []
        for k in range(12):
            p,S = verify(d,k)
            shifts = {s for s in shifts if s%d in S}
            periods.append(p)
            short &= p//math.gcd(p,d)<=d//2
        assert max(periods)==maxp[d-3]
        for sign in (-1,1):
            x = (-5,1)+(0,)*(d-3)+(5,)
            for t in range(1,129):
                x = tuple(101*v+sign*(y-z) for v,y,z in zip(advance(x),x,rotate(x,1)))
                assert sum(x)==101**t and any(i%101 for i in x)
    assert short == (status!="REJECT_PERIOD")
    print(status, mode, pars, "permutation checked" if status=="KILLED_TRIVIAL" else "norm changes", "common shifts", sorted(shifts))
print("CPU",time.process_time()-start)
