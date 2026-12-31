"""Exact finite checks for LPI-449/450. Run with python3 -I -B."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path


def check(test, context):
    if not test:
        raise ValueError(context)


def rank(rows, prime=None):
    """Sparse echelon rank over Q or F_prime. Input rows are dictionaries."""
    pivots = {}
    for data in rows:
        row = {i: Q(v) if prime is None else v % prime for i, v in data.items()}
        row = {i: v for i, v in row.items() if v}
        while row:
            i = min(row)
            a = row[i]
            if i not in pivots:
                inv = Q(1) / a if prime is None else pow(a, -1, prime)
                pivots[i] = {j: (v*inv if prime is None else v*inv % prime)
                             for j, v in row.items()}
                break
            for j, v in pivots[i].items():
                w = row.get(j, 0) - a*v
                if prime is not None:
                    w %= prime
                if w:
                    row[j] = w
                else:
                    row.pop(j, None)
    return len(pivots)


def laver():
    first, largest = [], []
    previous = None
    for k in range(10):
        n = 1 << k
        # One-based representatives, row n is the identity.
        tab = [[0]*(n+1) for _ in range(n+1)]
        tab[n] = list(range(n+1))
        for x in range(n-1, 0, -1):
            tab[x][1] = x+1
            for y in range(2, n+1):
                prev = tab[x][y-1]
                check(prev > x, (k, x, y))
                tab[x][y] = tab[prev][x+1]
        if previous is not None:
            half = n//2
            def reduce_index(x):
                return (x-1)%half+1
            for x,y in product(range(1,n+1),repeat=2):
                check(reduce_index(tab[x][y]) == previous[reduce_index(x)][reduce_index(y)],
                      ("projection",k,x,y))
        previous = tab
        periods = []
        for x in range(1, n+1):
            row = tab[x][1:]
            r = row.index(n)+1
            check(n % r == 0 and row == row[:r]*(n//r), (x, r))
            periods.append(r)
        first.append(periods[0])
        largest.append(max(periods))
        if k <= 3:
            for x, y, z in product(range(1, n+1), repeat=3):
                check(tab[x][tab[y][z]] == tab[tab[x][y]][tab[x][z]], (x, y, z))
            print(f"A{k}", [r[1:] for r in tab[1:]], "periods", periods)
    check(first == [1,1,2,4,4,8,8,8,8,16], first)
    check(largest == [1 << k for k in range(10)], largest)
    print("First periods", first, "q(0..4)", [first.index(1 << k) for k in range(5)])


def local_models():
    # Chojecki Ex 2.8, including zeros of intermediate denominators via
    # cross multiplication, and Prop 3.9 on a finite monomial sample.
    def phi(t, x):
        return (x-1, t*x-1)

    for s, t, x in product([Q(1), Q(3,2), Q(2)], [Q(1), Q(5,4), Q(3)],
                           [Q(i,6) for i in range(-12,13)]):
        a,b = phi(s,x)
        c,d = phi(t,s*x)
        e,f = phi(s*t,x)
        check(a*c*f == b*d*e, "moving leg cocycle")
    check(phi(2,Q(1,2)) == (Q(-1,2),0), "pole")
    for p in (2,3,5,7):
        # Q exponents in units of 1/6, Y exponent remains unchanged.
        poly = {0:1, 2:2, 5:-1, 11:3}
        acc = {0:1}
        for _ in range(p):
            out = Counter()
            for a,b in product(acc,poly):
                out[a+b] += acc[a]*poly[b]
            acc = {a:b%p for a,b in out.items() if b%p}
        check(acc == {p*a:b%p for a,b in poly.items() if b%p}, "partial Frobenius")

    # Ulam Prop 5.4 on every line of F4^2, using all 1-by-2 tests.
    def mul(x, y):
        z = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
        return z ^ 7 if z & 4 else z  # w^2+w+1

    def invariant(v):
        def image(a,b):
            return bool(mul(a,v[0]) ^ mul(b,v[1]))
        return all(image(a,b) == image(mul(a,a),mul(b,b))
                   for a,b in product(range(4),repeat=2))
    lines = [(0,1)] + [(1,a) for a in range(4)]
    check([v for v in lines if invariant(v)] == [(0,1),(1,0),(1,1)], "descent")
    # Count actual image of the block presentation modulo p^r.
    count = 0
    for p in (2,3):
        for r,e in product(range(1,4),range(5)):
            m = p**r
            for t in (0,1,p,p**2,p**3):
                s = next(j for j in range(r,-1,-1) if t % p**j == 0)
                image = {(p**e*x+t*y, m*y) for x,y in product(range(m),repeat=2)}
                size = len({(a%m,b%m) for a,b in image})
                loss = min(r,e)-min(s,e)
                check(m*m == size * p**(min(r,e)+r-loss), (p,r,e,t))
                check(len({t*y % p**min(e,r) for y in range(m)}) == p**loss, "boundary")
                count += 1
    print("Cocycle, partial Frobenius, F4 lines and block length tests", count)


def flags():
    for slopes, degree, mass in [((),4,8), ((2,),7,12)]:
        # (y-x)^2 times binomial factors
        b = {(0,2):1,(1,1):-2,(2,0):1}
        factors = [(1,0),(0,1),(1,1)] + [d for s in slopes for d in ((s,1),(1,s))]
        for a,c in factors:
            nxt = Counter(b)
            for (i,j),v in b.items():
                nxt[i+a,j+c] -= v
            b = {k:v for k,v in nxt.items() if v}
        check(max(i for i,j in b) == degree and sum(v for v in b.values() if v>0)==mass, b)
        check(all(b.get((j,i)) == v for (i,j),v in b.items()), "symmetry")
        readings = [(1,0),(0,1),(-1,1),(1,1)] + [(-1,s) for s in slopes]
        for a,c in readings:
            hist = Counter()
            for (i,j),v in b.items():
                hist[a*i+c*j] += v
            check(not any(hist.values()), (a,c))
        for d in (degree-1,degree):
            rows = defaultdict(Counter)
            for i,j in product(range(d+1),repeat=2):
                for a,c in readings:
                    rows[a,c,a*i+c*j][min(i,j),max(i,j)] += 1
            nullity = (d+1)*(d+2)//2 - rank(rows.values())
            check(nullity == int(d==degree), (slopes,d,nullity))
        print("Symmetric slopes", slopes, "first width", degree, "mass", mass)


def branch_signs():
    # M = augmentation / constants. Gauge last entry 0, solve sum for penultimate.
    def eig(cycles):
        n = sum(cycles)
        check(n%3==0, cycles)
        perm = []
        for c in cycles:
            i = len(perm)
            perm.extend([*range(i+1,i+c),i])
        dims = []
        for sign in (1,-1):
            cols = []
            for i in range(n-2):
                v = [int(i==j)-int(j==n-2) for j in range(n)]
                cols.append({j:v[perm[j]]-v[perm[-1]]-sign*v[j] for j in range(n-2)})
            dims.append(n-2-rank(cols,3))
        return tuple(dims)
    for d in (6,12,18,24,30):
        for s in (9,15,21,27,33):
            c = [eig(t) for t in [(2,d-2),(1,d-1),(1,1,1,d-3)]]
            t = [eig(t) for t in [(1,s-1),(1,1,s-2)]]
            check(c==[(0,2),(0,0),(2,0)] and t==[(0,1),(1,0)],(c,t))
    check(eig((3,3)) == (2,0), "non-fixed-label control")
    print("Astra (35) inert changes at e=0", [b-a for a,b in c], [b-a for a,b in t])


def nine_nodes():
    """Appendix D.6. Signed integral couplings, including exchange of triples."""
    def lift(a,b):
        d = sum(a)
        if not d:
            return (0,)*9
        if a.count(0)==2:
            return tuple(v if u else 0 for u in a for v in b)
        if b.count(0)==2:
            return tuple(u if v else 0 for u in a for v in b)
        return tuple(0 if u and v else (u or v or -d) for u in a for v in b)

    checked = 0
    for d in range(7):
        triples = [u for u in product(range(d+1),repeat=3) if sum(u)==d]
        for a,b in product(triples,repeat=2):
            if (a+b).count(0)<2:
                continue
            m = lift(a,b)
            check(tuple(sum(m[i:i+3]) for i in (0,3,6))==a, "rows")
            check(tuple(sum(m[i::3]) for i in range(3))==b, "columns")
            check(lift(b,a)==tuple(m[j+3*i] for j in range(3) for i in range(3)), "exchange")
            for p,q in product(permutations(range(3)),repeat=2):
                check(lift(tuple(a[i] for i in p),tuple(b[j] for j in q))
                      ==tuple(m[3*i+j] for i in p for j in q), "equivariance")
            checked += 1
    print("D.6 valuation pairs through total six",checked)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def zorn(x,y):
    a,u,v,b = x[0],x[1:4],x[4:7],x[7]
    c,w,z,d = y[0],y[1:4],y[4:7],y[7]
    vz,uw = cross(v,z),cross(u,w)
    return (a*c+dot(u,z), *(a*w[i]+d*u[i]-vz[i] for i in range(3)),
            *(c*v[i]+b*z[i]+uw[i] for i in range(3)), b*d+dot(v,w))


def albert():
    # abc - a n(X) - b n(Y) - c n(Z) + tr((XY)Z), split Zorn basis.
    basis = [tuple(int(i==j) for j in range(8)) for i in range(8)]
    norm = {(0,1,2):1}
    for i in range(3):
        start = 3+8*i
        norm[i,start,start+7] = -1
        for j in (1,2,3):
            norm[i,start+j,start+j+3] = 1
    for i,j,k in product(range(8),repeat=3):
        p = zorn(zorn(basis[i],basis[j]),basis[k])
        if p[0]+p[7]:
            norm[i+3,j+11,k+19] = p[0]+p[7]
    check(len(norm)==45 and set(norm.values())=={-1,1}, "Albert support")
    # Coefficients of dN_x(Ax) as homogeneous linear equations in A_ij.
    equations = defaultdict(Counter)
    for triple,c in norm.items():
        for i in triple:
            rest = [a for a in triple if a!=i]
            for j in range(27):
                equations[tuple(sorted(rest+[j]))][i,j] += c
    equations = list(equations.values())
    dims = []
    for point in ((),(0,1,2),(0,),(0,1)):
        for dual in (False,True):
            extra = [{((j,i) if dual else (i,j)):1 for j in point} for i in range(27)]
            dims.append(729-rank(equations+extra))
    check(dims[::2]==dims[1::2]==[78,52,61,52], dims)
    print("Split Albert vector and covector stabilizer dimensions", dims[::2])
    return norm


def match_graph(source, target):
    """Deterministically match the two incidence graphs, with early pruning."""
    def visit(partial, free):
        if not free:
            return tuple(partial[i] for i in range(27))

        def choices(i):
            return [j for j in sorted(free)
                    if all((a in source[i]) == (b in target[j]) for a,b in partial.items())]
        _,i,options = min((len(v),i,v) for i in range(27) if i not in partial
                          for v in [choices(i)])
        for j in options:
            found = visit({**partial,i:j},free-{j})
            if found is not None:
                return found
        return None
    return visit({},set(range(27)))


def geometry():
    def pair(x,y):
        return x[0]*y[0]-dot(x[1:],y[1:])

    def add(x,y,t=1):
        return tuple(a+t*b for a,b in zip(x,y,strict=True))

    h,*e = [tuple(int(i==j) for j in range(7)) for i in range(7)]
    H = (3,-1,-1,-1,-1,-1,-1)
    pairs = list(combinations(range(6),2))
    lines = e + [add(add(H,h,-1),a) for a in e] + [add(add(h,e[i],-1),e[j],-1) for i,j in pairs]
    check(len(set(lines))==27 and all(pair(a,a)==-1 and pair(H,a)==1 for a in lines), "classes")
    V = set(range(27))
    adj = [{j for j,b in enumerate(lines) if pair(a,b)==1} for a in lines]
    skew = [V-{i}-adj[i] for i in V]
    for graph,deg,lam,mu in ((adj,10,1,5),(skew,16,10,8)):
        check(all(len(s)==deg for s in graph), "degree")
        check(all(len(graph[i]&graph[j])==(lam if j in graph[i] else mu)
                  for i,j in combinations(V,2)), "common neighbours")
        check(sum(map(len,graph))//2 == (135 if deg==10 else 216), "edges")

    def cliques(graph, n, pool):
        if n==0:
            yield frozenset()
        for i in sorted(pool):
            tail = {j for j in pool & graph[i] if j>i}
            if len(tail)>=n-1:
                for c in cliques(graph,n-1,tail):
                    yield c|{i}
    triangles = set(cliques(adj,3,V))
    sixes = list(cliques(skew,6,V))
    check(len(triangles)==45 and len(sixes)==72 and not list(cliques(skew,7,V)), "cliques")
    def double(a,b):
        return not a&b and all(len(adj[i]&b)==5 for i in a) and all(len(adj[i]&a)==5 for i in b)
    check(all(sum(double(a,b) for b in sixes)==1 for a in sixes), "partners")
    check(sum(double(a,b) for a,b in combinations(sixes,2))==36, "double sixes")

    roots = [add(e[i],e[i+1],-1) for i in range(5)] + [(1,-1,-1,-1,0,0,0)]
    weights = [add(tuple(3*a for a in l),H,-1) for l in lines]  # tripled
    check(all(pair(w,H)==0 and pair(w,w)==-12 for w in weights), "norms")
    differences = {add(a,b,-1) for a in lines for b in lines if pair(a,b)==0}
    check(len(differences)==72 and set(roots)<=differences, "roots")
    check(all(abs(pair(w,a)) in (0,3) for w in weights for a in differences), "minuscule")
    check(all(-pair(weights[i],weights[j])==(3 if j in skew[i] else -6)
              for i,j in combinations(V,2)), "inner products")
    zero = (0,)*7
    check(triangles == {frozenset((i,j,k)) for i,j,k in combinations(V,3)
                        if add(add(weights[i],weights[j]),weights[k])==zero}, "norm triples")
    gens = [tuple(lines.index(add(x,a,pair(x,a))) for x in lines) for a in roots]
    group = {tuple(range(27)):0}
    todo = list(group)
    for g in todo:
        for s in gens:
            a = tuple(g[i] for i in s)
            if a not in group:
                group[a] = 1-group[g]
                todo.append(a)
            check(group[a]!=group[g], "Coxeter parity")
    check(len(group)==51840 and sum(group.values())==25920 and {g[0] for g in group}==V, "W")
    print("Incidence edges 135, skew edges 216, triangles 45, sixes 72, double sixes 36")
    print("E6 roots",len(differences),"W",len(group),"even",sum(group.values()))
    norm = albert()
    target = [set() for _ in V]
    for triple in norm:
        for i in triple:
            target[i].update(set(triple)-{i})
    perm = match_graph(adj,target)
    check(perm is not None, "Zorn correspondence")
    triangles = sorted(tuple(sorted(t)) for t in triangles)
    coeff = {t:norm[tuple(sorted(perm[i] for i in t))] for t in triangles}
    check(len(set(perm))==27 and len(coeff)==len(norm), "bijection")
    print("Picard E_i,Q_i,L_ij -> Albert slots",perm)
    # Each simple reflection preserves support. Solve for correcting signs.
    rows = [{i:1 for i in t} for t in triangles]
    check(rank(rows)==21, "diagonal Lie algebra")
    check(rank([dict(enumerate(w)) for w in weights])==6, "span of weights")
    check(rank([dict(enumerate(a)) for a in roots])==6, "simple roots")
    check(all(pair(a,a)==-2 for a in differences), "root lengths")
    unsigned = []
    linear, rhs, labels = [], [], []
    for k,g in enumerate(gens):
        flips = [int(coeff[t]!=coeff[tuple(sorted(g[i] for i in t))]) for t in triangles]
        check(rank(rows,2)==rank([{**r,27:b} for r,b in zip(rows,flips,strict=True)],2), "sign lift")
        unsigned.append(sum(flips))
        linear.extend({27*k+i:1 for i in t} for t in triangles)
        rhs.extend(flips)
        labels.extend((k,t) for t in triangles)
    check(unsigned==[12]*6, "uncorrected signs")
    print("Sign disagreements before lifting the simple reflections",unsigned)
    # Simultaneous signed permutation lifts, including the Coxeter presentation.
    for i in range(6):
        for j in range(i+1):
            word = [i,i] if i==j else [i,j]*(2+pair(roots[i],roots[j]))
            for start in V:
                u = start
                row = Counter()
                for k in word:
                    row[27*k+u] += 1
                    u = gens[k][u]
                check(u==start, "Coxeter word")
                linear.append(row)
                rhs.append(0)
                labels.append((i,j,start))
    r = rank(linear,2)
    aug = rank([{**row,162:v} for row,v in zip(linear,rhs,strict=True)],2)
    check((r,aug)==(156,157), "simultaneous lifts")
    print("Coxeter system ranks", r, aug)
    for size in range(1,7):
        bad = []
        for indices in combinations(range(6),size):
            sub = [(row,b) for row,b in zip(linear,rhs,strict=True)
                   if all(col//27 in indices for col in row)]
            a = rank([row for row,b in sub],2)
            b = rank([{**row,162:v} for row,v in sub],2)
            if a!=b:
                bad.append((indices,a,b))
        if bad:
            print("First inconsistent subsets",bad)
            break
    check(size==4 and bad==[((1,2,3,5),102,103)], "D4 obstruction")
    trial = set(bad[0][0])
    pivots = {}
    witness = None
    for idx,row in enumerate(linear):
        if any(col//27 not in trial for col in row):
            continue
        support = {col for col,val in row.items() if val%2}
        used = {idx}
        while support:
            lead = min(support)
            if lead not in pivots:
                pivots[lead] = support, used
                break
            data, dependency = pivots[lead]
            support = support ^ data
            used = used ^ dependency
        if not support and sum(rhs[a] for a in used)%2:
            if witness is None or len(used)<len(witness):
                witness = used
    check(witness is not None, "missing parity certificate")
    check(all(sum(linear[a].get(col,0) for a in witness)%2==0 for col in range(162))
          and sum(rhs[a] for a in witness)%2==1, "parity certificate")
    check(len(witness)==16, "certificate size")
    print("XOR certificate",len(witness),[labels[i] for i in sorted(witness)])
    even_lifts(gens,roots,pair,coeff)


def even_lifts(gens,roots,pair,coeff):
    """Necessary relations in W+ for g_i = s_0 s_i and g_0 = 1."""
    vertices = range(27)
    moves = [tuple(gens[0][s[u]] for u in vertices) for s in gens]
    inverse = [tuple(g.index(u) for u in vertices) for g in moves]
    data, rhs = [], []
    for i in range(1,6):
        for t,c in coeff.items():
            data.append({27*(i-1)+u:1 for u in t})
            rhs.append(int(c!=coeff[tuple(sorted(moves[i][u] for u in t))]))
        for j in range(i):
            for start in vertices:
                u, row = start, Counter()
                for _ in range(2+pair(roots[i],roots[j])):
                    row[27*(i-1)+u] += 1
                    u = moves[i][u]
                    if j:
                        u = inverse[j][u]
                        row[27*(j-1)+u] += 1
                check(u==start, "even word")
                data.append(row)
                rhs.append(0)
    ranks = (rank(data,2),rank([{**row,135:b} for row,b in zip(data,rhs,strict=True)],2))
    check(ranks==(129,130), "even subgroup signed lift")
    print("Even subgroup necessary relations",ranks)


def readout():
    walsh = [[(-1)**((i&q).bit_count()) for i in range(4)] for q in range(4)]
    best = max(sum(max(sum(row[i]*s[labels[i]] for i in range(4))
                       for s in product((-1,1),repeat=2)) for row in walsh)
               for labels in product(range(2),repeat=4))
    check(Q(16+best,32)==Q(13,16), "two-bit classical optimum")
    path = Path(__file__).resolve().parents[1]/"t0_raw"/"yoneda_qgct_sub"
    paper, = json.loads((path/"papers.json").read_bytes())
    counts = []
    for entry in paper["receipts"]:
        raw = (path/("verification_"+Path(entry["href"]).name)).read_bytes()
        obj = json.loads(raw)
        check(sha256(raw).hexdigest()==entry["sha256"] and obj["source_sha256"]==entry["source"], "receipt")
        check(obj["judgement"]=="accepted" and
              set(obj.get("axioms",obj.get("permitted_axioms",[])))=={"Classical.choice","Quot.sound","propext"},
              "judgement")
        counts.append(len(obj["theorems"]) if "theorems" in obj else 1+obj["modules_excluding_root"])
        check(counts[-1]==entry["count"], "metadata")
    check(counts==[5296,24,5,8], counts)
    print("Classical optimum 13/16, receipt counts",counts,"(metadata only)")


if __name__ == "__main__":
    laver()
    local_models()
    flags()
    branch_signs()
    nine_nodes()
    geometry()
    readout()
    print("PASS")
