"""Finite supporting prices, two nested exposed faces, and exact LP controls."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def plus(row, other, a):
    if a:
        for j, x in other.items():
            y = row.get(j, 0) + a*x
            if y:
                row[j] = y
            else:
                row.pop(j, None)


def dot(row, x):
    return sum((v*x[i] for i, v in row.items()), Q(0))


def certified(n, constraints, cost, x, y):
    check(len(x) == n and len(y) == len(constraints) and min(x+y) >= 0, "variable signs")
    lhs, rhs = {}, Q(0)
    for (a,b), t in zip(constraints,y):
        check(dot(a,x) <= b, "primal feasibility")
        plus(lhs,a,t)
        rhs += b*t
    check(all(lhs.get(j,0) >= cost.get(j,0) for j in range(n)), "dual feasibility")
    check(rhs == dot(cost,x), "strong duality")
    return rhs


def solve(n, constraints, *objectives):
    """Bland pivots for max c*x, Ax<=b, x>=0, b>=0.
    Refine faces using only zero reduced costs for all earlier objectives.
    Original slack columns retain the first objective's dual certificate.
    """
    basis, rows, rhs = [], [], []
    for i,(a,b) in enumerate(constraints):
        check(b >= 0, "slack basis")
        basis.append(n+i)
        rows.append({**{j:Q(t) for j,t in a.items() if t}, n+i:Q(1)})
        rhs.append(Q(b))
    prices, steps = [], []
    for obj in objectives:
        p = {j:Q(t) for j,t in obj.items() if t}
        for i,j in enumerate(basis):
            plus(p, rows[i], -p.get(j,0))
        pivots = 0
        while True:
            j = min((c for c,v in p.items() if v>0 and all(c not in z for z in prices)), default=None)
            if j is None:
                break
            ratios = [(rhs[i]/a[j],basis[i],i) for i,a in enumerate(rows) if a.get(j,0)>0]
            check(ratios, "bounded objective")
            val, _, r = min(ratios)
            scale = rows[r][j]
            row = {c:v/scale for c,v in rows[r].items()}
            for i,a in enumerate(rows):
                if i != r and j in a:
                    rhs[i] -= a[j]*val
                    plus(a,row,-a[j])
            rows[r], rhs[r], basis[r] = row, val, j
            plus(p,row,-p[j])
            pivots += 1
        steps.append(pivots)
        prices.append(p)
    x = [Q(0)]*n
    for i,j in enumerate(basis):
        if j<n:
            x[j] = rhs[i]
    y = [-prices[0].get(n+i,Q(0)) for i in range(len(rows))]
    return certified(n,constraints,objectives[0],x,y), x, y, steps


def ladder(n):
    # Nonnegative prices on unordered two-terminal wires, closed under
    # replacing a path by its endpoints. A stock's price is the sum.
    w = n+1
    nodes = range(2*w)
    index = {e:i for i,e in enumerate(combinations(nodes,2))}
    def links(*pairs):
        out = {}
        for a,b in pairs:
            if a != b:
                j = index[min(a,b),max(a,b)]
                out[j] = out.get(j,0)+1
        return out
    rules = []
    for i,j in combinations(nodes,2):
        for k in nodes:
            if k not in (i,j):
                r = links((i,j))
                plus(r,links((i,k),(k,j)),-1)
                rules.append((r,0))
    straight = links((0,w),(n,w+n))
    crossed = links((0,w+n),(n,w))
    rules.append((straight,1))
    for i,j in product(range(w),repeat=2):
        rules.append((links((0,i),(i,n),(w,w+j),(w+j,w+n)),1))
    for base in (0,w):
        for i in range(base,base+n):
            rules.append((links((i,i+1)),Q(1,n)))
    opt,x,_,steps = solve(len(index),rules,crossed)
    gamma = Q(1,2)
    check(opt == 2 and dot(straight,x) <= 1 and opt > 1+gamma, "tariff")
    def d(i,j):
        return dot(links((i,j+w)),x)
    cells = [d(i,j+1)-d(i,j)-d(i+1,j+1)+d(i+1,j) for i,j in product(range(n),repeat=2)]
    gap = opt-dot(straight,x)
    check(sum(cells)==gap and max(cells)*n*n>=gamma, "mixed difference")
    rho = 6/gamma/n
    check(gamma**3/72*rho*rho == gamma/(2*n*n), "coefficient of log(2)")
    print(f"ladder n={n} straight={dot(straight,x)} crossed={opt} budget={1+gamma} "
          f"gap={gap} pivots={steps[0]} symbolic_coeff={gamma**3/72}*log(2)")


def cube():
    # Four sites. delta is indexed by subset mask, plus two short and
    # two full auxiliary coordinates. Avoid building a saturated face in.
    U = 15
    cap = [s.bit_count() for s in range(16)]
    rules = [({i:1},cap[i]) for i in range(16)]
    for a,b in combinations(range(16),2):
        row = {a^b:1}
        plus(row,{a:1,b:1},-1)
        rules.append((row,0))
    rules.extend([({16:1,17:1},1),({16:1,18:1,19:1},2)])
    objectives = [{U:1}]+[{i:1} for i in (16,17,18,19)]
    optimum,x,_,steps = solve(20,rules,*objectives)
    check(optimum == 4 and x[:16]==cap and x[16:]==[1,0,1,0], "two-stage face")
    check(all(x[s]+x[U^s]==x[U] for s in range(16)), "complements")
    # A vertex on the same total face obtained by reversing the two priorities.
    _,z,_,_ = solve(20,rules,*[objectives[i] for i in (0,3,4,1,2)])
    check(z[:16]==cap and z[16:]==[0,1,2,0], "face control")
    print(f"cube total={optimum} modular=16/16 short_then_full=1010 "
          f"reversed=0120 pivots={steps}")
    # Test all normalized nonnegative integer tables below the unit envelope.
    count = saturated = worst = 0
    for f in product(*(range(s.bit_count()+1) for s in range(8))):
        if any(f[a^b]>f[a]+f[b] for a,b in combinations(range(8),2)):
            continue
        count += 1
        e = 3-f[7]
        saturated += int(e==0)
        check(all(0<=s.bit_count()-f[s]<=e for s in range(8)), "pointwise stability")
        defect = max(abs(f[a]+f[b]-f[a|b]-f[a&b]) for a,b in product(range(8),repeat=2))
        check(defect<=e, "modular defect stability")
        if e:
            worst = max(worst,Q(defect,e))
    check(worst==1, "attained stability")
    # Uniform rank one on two sites is submodular but not modular.
    f = [0,1,1,1]
    check(all(f[a]+f[b]>=f[a|b]+f[a&b] for a,b in product(range(4),repeat=2))
          and f[1]+f[2] != f[3], "total ablation")
    print(f"cube3 feasible_tables={count} saturated={saturated} worst_defect/deficit={worst} "
          "U12 complement_excess=1")


def polymatroid(name,f):
    w = [5,3,3,1]
    n = len(w)
    masks = range(1<<n)
    tab = [Q(f(s)) for s in masks]
    check(tab[0]==0 and all(tab[a] <= tab[a|b] and tab[a]+tab[b]>=tab[a|b]+tab[a&b]
                           for a,b in product(masks,repeat=2)), "polymatroid")
    A = [({i:1 for i in range(n) if s>>i&1},tab[s]) for s in masks if s]
    c = dict(enumerate(w))
    # Demand-cover tariff, dualized into additive prices. Two exposed
    # coordinate blocks tie-break among maximizers in descending weight order.
    order = sorted(range(n),key=lambda i:-w[i])
    value,x,y,steps = solve(n,A,c,*[{i:1} for i in order])
    greedy,chain,s = [Q(0)]*n,[Q(0)]*len(A),0
    for k,i in enumerate(order):
        t = s | (1<<i)
        greedy[i] = tab[t]-tab[s]
        chain[t-1] = w[i]-(w[order[k+1]] if k+1<n else 0)
        s = t
    lovasz = certified(n,A,c,greedy,chain)
    check(x == greedy and value == lovasz, "Edmonds equality")
    print(f"{name} LP=Lovasz={value} ratio={value/lovasz} support(LP/chain)="
          f"{sum(t>0 for t in y)}/{sum(t>0 for t in chain)} rows/calls={len(A)}/{n} "
          f"pivots={sum(steps)}")


def failures():
    # Triangle fractional vertex cover via its packing dual.
    edges = [(0,1),(1,2),(2,0)]
    A = [({j:1 for j,e in enumerate(edges) if i in e},1) for i in range(3)]
    value,_,cover,_ = solve(3,A,{0:1,1:1,2:1},{0:1},{1:1},{2:1})
    ip = min(sum(v) for v in product((0,1),repeat=3) if all(v[i]+v[j]>=1 for i,j in edges))
    check(value==Q(3,2) and cover==[Q(1,2)]*3 and ip==2, "cover gap")
    print(f"triangle_cover LP={value} IP={ip} IP/LP={ip/value} after_ties={ip/value}")
    # Matching on a three-edge path = intersection of two partition matroids.
    A = [({0:1,1:1},1),({1:1,2:1},1)]
    c = {0:2,1:3,2:2}
    v,x,_,_ = solve(3,A,c,{1:1},{0:1},{2:1})
    feasible = lambda t: all(dot(a,t)<=b for a,b in A)
    best = max(dot(c,t) for t in product((0,1),repeat=3) if feasible(t))
    greedy = [0,0,0]
    for i in (1,0,2):
        greedy[i] = 1
        if not feasible(greedy):
            greedy[i] = 0
    check(v==best==4 and x==[1,0,1] and dot(c,greedy)==3, "intersection")
    print(f"path_matching LP=IP={v} naive_greedy={dot(c,greedy)} LP/naive={v/dot(c,greedy)}")
    # A cut function is submodular but decreases at the full set.
    cut = [sum((s>>a&1) != (s>>b&1) for a,b in edges) for s in range(8)]
    check(max(cut)==2 and cut[-1]==0, "cut control")
    print("triangle_cut nonnegative_additive_total<=0 max_cut=2 (different objectives)")


def reject(value):
    raise ValueError(value)


def quotient():
    path = Path(__file__).with_name("sources")/"quotient_instances.json"
    records = json.loads(path.read_text(),parse_float=reject,parse_constant=reject)
    check(len(records)==3, "quotient inputs")
    for item in records:
        n = item["num_vertices"]
        free = [j for j in range(n) if j not in item["goals"]]
        pos = {j:i for i,j in enumerate(free)}
        cost = {pos[j]:Q(item["weights_mu"][j]) for j in free}
        check(all(Q(item["primal_h"][j])==0 for j in item["goals"]), "goal zero")
        rules = []
        for u,v,w in item["edges"]:
            row = {pos[u]:1} if u in pos else {}
            if v in pos:
                plus(row,{pos[v]:1},-1)
            rules.append((row,Q(w)))
        for j,b in enumerate(item.get("upper_caps",[])):
            rules.append(({pos[j]:1} if j in pos else {},Q(b)))
        h = [Q(item["primal_h"][j]) for j in free]
        y = list(map(Q,item["dual_edge_y"]+item.get("dual_cap_z",[])))
        v = certified(len(free),rules,cost,h,y)
        opt,x,t,steps = solve(len(free),rules,cost,*[{j:1} for j in range(len(free))])
        check(v==opt==Q(item["primal_objective"])==Q(item["dual_objective"]) and x==h, "replay")
        print(f'{item["name"]} obj={v} ratio={opt/v} support(new/stored)='
              f'{sum(a>0 for a in t)}/{sum(a>0 for a in y)} pivots={sum(steps)}')


if __name__ == "__main__":
    for length in (1,2,4):
        ladder(length)
    cube()
    polymatroid("uniform",lambda s:min(2,s.bit_count()))
    polymatroid("weighted_modular",lambda s:sum(Q(i+1,2) for i in range(4) if s>>i&1))
    polymatroid("coverage",lambda s:len({j for i in range(4) if s>>i&1 for j in (i,i+1)}))
    failures()
    quotient()
    print("PASS 3C finite duality; no stronger polymatroid or quotient objective")
