def gauss(d,monomials):
    """A term is a bitmask of variables. The empty mask is 1, addition is XOR."""
    terms = set(monomials)
    active = (1<<d)-1
    pairs = 0
    while True:
        pair = next((m for m in terms if m.bit_count()==2),0)
        if not pair:
            break
        u = pair & -pair
        v = pair ^ u
        A = [m^u for m in terms if m!=pair and m&u]
        B = [m^v for m in terms if m!=pair and m&v]
        terms = {m for m in terms if not m&pair}
        for a in A:
            for b in B:
                terms.symmetric_difference_update([a|b])
        active ^= pair
        pairs += 1
    check(active.bit_count()==d-2*pairs,"pair dimension")
    value = 0 if terms-{0} else (-1 if 0 in terms else 1) << (d-pairs)
    return value,2*pairs


def binary_basis(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return list(basis.values())


def counting():
    tested = 0
    for d in range(5):
        masks = [m for m in range(1<<d) if m.bit_count()<=2]
        for f in range(1<<len(masks)):
            terms = [m for i,m in enumerate(masks) if f>>i&1]
            result,rank = gauss(d,terms)
            brute = sum((-1)**sum(x&m==m for m in terms) for x in range(1<<d))
            rows = [sum(m^u for m in terms if m&u and m!=u) for u in (1<<i for i in range(d))]
            check(rank==len(binary_basis(rows)) and result==brute,"Gauss rank and sign")
            tested += 1
    check([gauss(2,t)[0] for t in ([3],[3,1,2],[1],[])]==[2,-2,0,4],"affine signs")
    check(gauss(20,[3<<(2*i) for i in range(10)])==(1024,20),"rank 20")
    print("Gauss: all",tested,"quadratic Boolean polynomials d=0..4 vs sum and polar rank PASS, rank-20 case PASS")

    def population(n,edges):
        rows = [sum(1<<j for j,g in enumerate(edges) if i in g) for i in range(n)]
        check(all(1<=r.bit_count()<=3 for r in rows),"degree")
        states = {}
        for y in range(1<<len(edges)):
            occ = [(y&r).bit_count() for r in rows]
            if all(o%2 for o in occ):
                c = [o//2 for o in occ]
                check(2*sum(c)==3*y.bit_count()-n,"carry count")
                for i,row in enumerate(rows):
                    if row.bit_count()==3:
                        pair = row^(row&-row)
                        check(c[i]==int(y&pair==pair),"carry product")
                R = prod(P[i] for i,b in enumerate(c) if b)
                V = prod(prod(P[i] for i in e) for j,e in enumerate(edges) if y>>j&1)
                B = sum(P[i]**2 for i,b in enumerate(c) if b)
                check(V==prod(P[:n])*R**2 and (R==1 or (R>=30 and B>=38)),"V and excess")
                states[y] = (c,R,B)
        return states

    trip = [(1,5,6),(1,3,7),(1,4,8),(0,4,6),(2,4,6),(2,3,7),(2,5,7),(0,3,8)]
    states = population(9,trip)
    check(set(states)=={31,242} and all(r>1 for _,r,_ in states.values()),"tripartite NO")
    for i,j in combinations(range(3),2):
        check(any(all(len({e[k] for e in t})==3 for k in (i,j)) for t in combinations(trip,3)),
              "perfect pair projections")
    tri = population(3,[(0,1,2)]*3)
    check(len(tri)==4 and sum(c[0]==0 for c,_,_ in tri.values())==3,"nonaffine anchor")
    edges = [(0,1,2),(0,1,3),(0,2,4),(1,2,5)]
    orig = population(6,edges)
    check(list(orig)==[15] and orig[15][0][0]==1,"empty anchor")
    fixed = population(6,[tuple({0:3,3:0}.get(i,i) for i in e) for e in edges])
    u,R,B = fixed[15]
    check(u==[0,1,1,1,0,0] and (R,B)==(105,83) and dot(u,mv(gram(6),u))==126,"anchored optimum")
    H = [row[1:4] for row in gram(4)[1:4]]
    v = [1,Q(38,37),1]
    check(mv(H,v)==[Q(460,37),0,Q(4200,37)] and dot(v,mv(H,v))==Q(4660,37)
          and (1+Q(647,722))*v[1]**2==2 and 25+121>126,"weighted optimum")
    check(3*C/Q(113,16)>Q(28,10) and Q(74*16,113)>Q("2.9314"),"beta and weighted minimum")
    print("Tripartite parity masks 31,242, covers 0. Anchor sizes 3/4 and 0/1. Sharp carry 126, weighted 4660/37.")

    sat = [(i,j+4,i+8) for i in range(4) for j in range(4) if i!=j]
    pop = population(12,sat)
    check(len(pop)==32 and all(sum(c[i]==0 for c,_,_ in pop.values())==24 for i in range(12)),
          "row-copy anchor")
    check(sum(R==1 for _,R,_ in pop.values())==sum(all(i!=j for i,j in enumerate(p))
          for p in permutations(range(4)))==9,"permanent")
    y0 = min(pop)
    basis = binary_basis([y^y0 for y in pop])
    d = len(basis)
    check(d==5,"parity dim")

    def at(x):
        y = y0
        for i,b in enumerate(basis):
            if x>>i&1:
                y ^= b
        return pop[y][0]

    # Boolean Mobius inversion on the parity manifold. Project the 8 distinct rows.
    polys = []
    for j in range(8):
        truth = [at(x)[j] for x in range(1<<d)]
        for i in range(d):
            for x in range(1<<d):
                if x>>i&1:
                    truth[x] ^= truth[x^(1<<i)]
        polys.append({x for x,b in enumerate(truth) if b})
    total = 0
    for bits in range(256):
        t = set()
        for j,p in enumerate(polys):
            if bits>>j&1:
                t ^= p
        check(all(m.bit_count()<=2 for m in t),"quadratic")
        total += gauss(d,t)[0]
    check(total==9*256,"full character projector")

    def stats(states,m):
        k = (m+5)//4
        mass = lambda h: sum(Q(1,R**h) for u,R,B in states.values() if u[0]==0)
        Z = mass(k)
        return Z,mass(k+1)/Z,sum(Q(B,R**k) for u,R,B in states.values() if u[0]==0)/Z
    z,j,_ = stats(pop,12)
    z0,j0,m0 = stats(fixed,4)
    check(9<=z<10 and 0<z0<1 and j>=Q(4,5) and j0==Q(1,105) and m0==83 and
          4*j0<Q(1,6)<j/4,"J thresholds")
    print("J4-I4: parity=32 anchored=24 exact=9 via brute, permanent and 256 Gauss sums. YES/NO thresholds PASS")
    for b in (2,3):
        rows = []
        for i in range(b):
            a,h,c,x,z = range(5*i,5*i+5)
            rows.extend([(a,x,z),(a,x,z),(h,x,z),(c,a),(c,h),(c,(h+5)%(5*b))])
        edges = [tuple(i for i,row in enumerate(rows) if j in row) for j in range(5*b)]
        ring = population(6*b,edges)
        check(all(len(e)==3 for e in edges) and len(ring)==1<<(b+1) and
              sum(R==1 for _,R,_ in ring.values())==2**b+1,"ring")
    # Count 20 separated free bits by a generic live-row frontier and by the product rule.
    def dp(cols):
        last = {i:j for j,col in enumerate(cols) for i in col}
        states = {frozenset():1}
        for j,col in enumerate(cols):
            close = {i for i in col if last[i]==j}
            table = Counter()
            for s,val in states.items():
                for choice in (set(),set(col)):
                    if not s&choice and close<=s|choice:
                        table[(s|choice)-close] += val
            states = table
        return states.get(frozenset(),0)
    check(dp(sat)==9 and dp(trip)==0 and dp([(3*i,3*i+1,3*i+2) for i in range(20)
          for _ in range(2)])==1<<20,"frontier")
    print("Reconstructed rings B=2,3 and live-row DP including 20 independent pairs PASS (separate fixture)")


if __name__=="__main__":
    source_check()
    prime_spine()
    disk_certificate()
    arithmetic()
    finite()
    networks_and_flows()
    counting()
    full_ray()
    print("PASS: all programmed checks, including expected counterexamples. No open problem inferred.")
