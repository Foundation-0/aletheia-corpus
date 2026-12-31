"""Standalone finite checks for the conservation cube. Run with Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb


def check(ok, *witness):
    if not ok:
        raise ValueError(witness)


def fold(head, *args):
    for arg in args:
        head = head, arg
    return head


def split(t):
    args = []
    while isinstance(t, tuple):
        t, a = t
        args.append(a)
    return t, args[::-1]


def show(t):
    if isinstance(t, str):
        return t
    return '(' + show(t[0]) + show(t[1]) + ')'


def head_step(t):
    h, args = split(t)
    if h == 'I' and args:
        return fold(*args)
    if len(args) >= 3:
        a, b, c, *rest = args
        if h == 'S':
            return fold(a, c, (b, c), *rest)
        if h == 'B':
            return fold(a, (b, c), *rest)
        if h == 'C':
            return fold(a, c, b, *rest)
    return None


def roots(t, alphabet):
    if 'I' in alphabet:
        yield 'I', t
    if isinstance(t, tuple):
        u, v = t
        if isinstance(v, tuple) and 'B' in alphabet:
            yield fold('B', u, *v)
        if isinstance(u, tuple):
            if 'C' in alphabet:
                yield fold('C', u[0], v, u[1])
            if 'S' in alphabet and isinstance(v, tuple) and v[1] == u[1]:
                yield fold('S', u[0], v[0], u[1])


def inverse(t, alphabet, full):
    yield from roots(t, alphabet)
    if isinstance(t, tuple):
        for left in inverse(t[0], alphabet, full):
            yield left, t[1]
        if full:
            for right in inverse(t[1], alphabet, full):
                yield t[0], right


def steps(t):
    if isinstance(t, tuple):
        h, args = split(t)
        if (h == 'I' and len(args) == 1) or (h in 'SBC' and len(args) == 3):
            yield head_step(t)
        for u in steps(t[0]):
            yield u, t[1]
        for u in steps(t[1]):
            yield t[0], u


def is_program(t):
    if not isinstance(t, tuple) or t[1] != 'y':
        return False
    g = t[0]
    return (isinstance(g, tuple) and g[1] == 'x'
            and not set(show(g[0])).intersection('xy'))


def shortest():
    goal = fold('x', 'y', 'y')
    for alphabet in ('SC', 'SBC', 'SCI', 'SBCI'):
        layer = {goal: 1}
        seen = set()
        counts = []
        for distance in range(7):
            counts.append(len(layer))
            hits = sorted((show(t[0][0]), layer[t]) for t in layer if is_program(t))
            if hits:
                check((distance, hits) == optimum(alphabet), alphabet, distance, hits)
                check(counts == {'SC':[1,1,2,5,14,43,138], 'SBC':[1,1,2,6,22,95,451],
                                 'SCI':[1,6,32,175], 'SBCI':[1,6,36,236]}[alphabet])
                print('W', alphabet, 'layers', *counts, 'programs/path-counts', hits)
                break
            seen.update(layer)
            new = Counter()
            for t, ways in layer.items():
                for u in set(inverse(t, alphabet, True)) - seen:
                    check(t in steps(u), alphabet, u, t)
                    new[u] += ways
            layer = new
        else:
            raise ValueError(alphabet)
    check(fold('C', ('a', 'b'), 'd', 'c') in roots(fold('a','b','c','d'), 'C'))


@lru_cache(None)
def trees(n, alphabet):
    if n == 1:
        return tuple(alphabet)
    return tuple((a, b) for k in range(1, n) for a in trees(k, alphabet)
                 for b in trees(n-k, alphabet))


def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])


def optimum(alphabet):
    if 'I' in alphabet:
        return 3, [('((CS)I)', 1), ('(S(CI))', 1)]
    return 6, [('(C((S(CC))(CC)))', 1)]


def program_sizes():
    target = fold('x', 'y', 'y')
    for alphabet in ('SBC', 'SBCI'):
        cap, programs = optimum(alphabet)
        for n in range(1, cap+1):
            total = comb(2*n-2, n-1) // n * len(alphabet)**n
            check(len(trees(n, alphabet)) == total)
            accepted = []
            records = Counter()
            for f in trees(n, alphabet):
                t = fold(f, 'x', 'y')
                for depth in range(32):
                    if t == target:
                        accepted.append((show(f), 1))
                        records['ok'] += 1
                        break
                    word = show(t)
                    if word.count('x') > 1 or word.count('y') > 2:
                        records['excess'] += 1
                        break
                    u = head_step(t)
                    if u is None:
                        if 'I' not in alphabet or next(steps(t), None) is None:
                            records['blocked'] += 1
                            break
                        u = next(steps(t))
                    t = u
                else:
                    raise RuntimeError(('unclassified', f))
            check(sorted(accepted) == (programs if n == cap else []), n, accepted)
            print('size', alphabet, n, total, records['blocked'], records['excess'], records['ok'])


def profile(t):
    _, args = split(t)
    return (len(args), sum(isinstance(a, tuple) for a in args),
            sum(isinstance(b, tuple) and b[1] == a for a, b in zip(args, args[1:])))


def feasible(N, k, m, s):
    if m == 0:
        return s == 0 and k == N
    if not 0 <= s <= m <= k or k == s:
        return False
    starts = [1]*(k-m) + [2]*(m-s)
    cost = sum(starts)
    for _ in range(s):
        i = starts.index(min(starts))
        starts[i] += 1
        cost += starts[i]
    return cost <= N


def cube():
    vertices = ('S', 'SB', 'SI', 'SC', 'SBI', 'SBC', 'SCI', 'SBCI')
    first = {}
    for N in range(11):
        peak = [0]*8
        silent = [0, 0]
        found = set()
        targets = trees(N+1, 'S')
        check(len(targets) == comb(2*N, N)//(N+1))
        for t in targets:
            k, m, s = profile(t)
            found.add((k,m,s))
            incoming = list(inverse(t, 'SBCI', False))
            check(len(set(incoming)) == len(incoming))
            counts = Counter()
            copies = []
            for source in incoming:
                h, args = split(source)
                check(head_step(source) == t, source, t)
                check(size(t) - size(source) + 1 == (size(args[2]) if h == 'S' else 0))
                counts[h] += 1
                if h == 'S':
                    copies.append(size(args[2]))
            for j, p in enumerate((2, 3)):
                missed = sum(unary_observation(p, N+1, e)[0] for e in copies)
                silent[j] = max(silent[j], missed)
            check([counts[h] for h in 'SBCI'] == [s,m,max(0,k-1),k+1], t)
            for j, v in enumerate(vertices):
                d = sum(counts[h] for h in v)
                peak[j] = max(peak[j], d)
                if d >= 2:
                    first.setdefault(v, N+1)
        possible = {(k,m,s) for k in range(N+1) for m in range(k+1)
                    for s in range(m+1) if feasible(N,k,m,s)}
        check(found == possible, N, found ^ possible)
        expected = [N//3, 2*N//3, N+1, N-1, N+1+N//3, N-1+N//3, 2*N, 2*N]
        if N == 0:
            expected = [int('I' in v) for v in vertices]
        check(peak == expected, N, peak)
        for j, p in enumerate((2, 3)):
            q = p if (N+1)%p == 0 else p*(p-1)
            check(silent[j] == N//(2*q+1), p, N, silent)
        print('cube', N+1, len(targets), len(found), *peak)
    check([first[v] for v in vertices] == [7,4,2,4,2,4,2,2])
    print('first collisions', *[first[v] for v in vertices])


def bound(p, b, c):
    return ((2*p+1)*b + (2*p*p+1)*c - (p+1)*min(b,c)
            - (p > 2)*min(c,max(0,b-c)))


def relaxed(p, limit):
    # Enumerate increasing start sizes of one run. Allow either label
    # for multiples of p^2, even when no coloring realizes the labels.
    runs = {}

    def extend(last, budget, b, c):
        if last:
            key = b,c
            runs[key] = min(runs.get(key,limit+1), budget+last+1)
        for z in range(last+p, (limit-budget-1)//2+1, p):
            extend(z, budget+z, b+1, c)
            if z % (p*p) == 0:
                extend(z, budget+z, b, c+1)

    extend(0,0,0,0)
    reachable = {(0,0):0}
    todo = [(0,0)]
    while todo:
        i,j = todo.pop()
        for (a,d), cost in runs.items():
            key = i+a,j+d
            val = reachable[i,j]+cost
            if val < reachable.get(key,limit+1):
                reachable[key] = val
                todo.append(key)
    return reachable


def build(p,b,c):
    args = []

    def block(*lengths):
        prev = 'S'
        n = 0
        for length in lengths + (lengths[-1]+1,):
            piece = fold(*(['S']*(length-n)))
            prev = (piece,prev) if n else piece
            args.append(prev)
            n = length

    pairs = min(b,c)
    double = min(pairs,b-pairs) if p > 2 else 0
    for _ in range(double):
        block(p,2*p,p*p)
    for _ in range(pairs-double):
        block(p,p*p)
    for _ in range(c-pairs):
        block(p*p)
    for _ in range(b-pairs-double):
        block(p)
    return fold('S',*args)


def packing():
    limit = 128
    for p in (2,3,5,7):
        costs = relaxed(p,limit)
        expected = {(b,c):bound(p,b,c) for b in range(limit+1) for c in range(limit+1)
                    if bound(p,b,c) <= limit}
        check(costs == expected, p, costs.items() ^ expected.items())
        for (b,c), N in costs.items():
            t = build(p,b,c)
            check(size(t) == N+1)
            defects = []
            for u in inverse(t,'S',False):
                check(head_step(u) == t)
                defects.append(size(t)-size(u)+1)
            check(len(defects) == b+c and all(d%p == 0 for d in defects))
            check(sum(d%(p*p) == 0 for d in defects) == c)
        print('packing',p,len(costs),'N(2,1)',bound(p,2,1))


def jet_add(x,y):
    return x[0]+y[0], x[1]+y[1]


def jet_mul(x,y):
    return x[0]*y[0], x[0]*y[1]+x[1]*y[0]


def evaluate(tree, env):
    if isinstance(tree,str):
        return env[tree]
    return jet_mul(evaluate(tree[0],env), evaluate(tree[1],env))


def resource():
    tags = "xyz"
    cases = 0
    for n in range(1,6):
        for z in trees(n,'xy'):
            for h in 'SBCI':
                t = fold(h,'x','y',z,'z')
                u = head_step(t)
                for tag in tags:
                    assignment = {v:(1,int(v == tag)) for v in tags}
                    diff = evaluate(u,assignment)[1] - evaluate(fold(*split(t)[1]),assignment)[1]
                    check(diff == (show(z).count(tag) if h == 'S' else 0))
                    cases += 1
    check(head_step(fold('I','S','S')) == head_step(('I',('S','S'))))
    check(head_step(fold('S','x','y','z')) == fold('x','z',('y','z')))
    check(evaluate(('x','x'), {'x':(1,1)}) == (1,2))
    for p in (2,3,5,7):
        for k in (p,p*p):
            z = fold(*(['x']*k))
            payload = fold('y','y',z)
            out = head_step(fold('S','y','y',z))
            env = {'x':(1,1),'y':(1,0)}
            defect = evaluate(out,env)[1] - evaluate(payload,env)[1]
            check(defect == k and size(out) == 2*k+2)
            check(defect%p == 0 and (defect%(p*p) == 0) == (k == p*p))
            check((defect - tau(defect,p))//p % p == int(k == p))
    check(carry(1,1,2) == 1 and tau(1,2)**2 == 1 and 2**2 % 4 != 2)
    print('resource components', cases)


def tau(a,p):
    return pow(a,p,p*p)


def carry(a,b,p):
    d = tau(a,p)+tau(b,p)-tau(a+b,p)
    check(d%p == 0)
    return (d//p)%p


def polynomial(x,y):
    # Composition (x,y) -> (x*y+x, y*y) -> u*u+u*v
    u,v = jet_add(jet_mul(x,y),x),jet_mul(y,y)
    return jet_add(jet_mul(u,u),jet_mul(u,v))


def ring(p):
    q = p*p
    F = range(p)
    A = range(q)
    # Distinguish formal derivatives, functions and finite differences.
    for x in A:
        check(p*(x**p-x)%q == 0 and p*(p*x**(p-1)-1)%q == q-p)
        check((x**p-x)%p == 0 and (p*x**(p-1)-1)%p == p-1)
        diff_square = ((x+p)**2-x**2)//p
        check(diff_square-2*x == p and (diff_square-2*x)%q != 0)
        null_shift = p*((x+p)**p-(x+p)-x**p+x)
        check(null_shift%q == 0 and (null_shift//p)%q == q-p)
    nonzero = 0
    for a,b in product(F,repeat=2):
        c = carry(a,b,p)
        nonzero += bool(c)
        check(c == (-sum((comb(p,i)//p)*a**i*b**(p-i) for i in range(1,p)))%p)
        check(tau(a,p)*tau(b,p)%q == tau(a*b,p))
        for d in F:
            check((c+carry(a+b,d,p)-carry(b,d,p)-carry(a,b+d,p))%p == 0)
    check(nonzero and sum(carry(a,1,p) for a in F)%p == 1)
    check({(tau(a,p)+p*d)%q for a,d in product(F,repeat=2)} == set(A))
    for a,b,r,s in product(F,repeat=4):
        x,y = tau(a,p)+p*r,tau(b,p)+p*s
        check((x+y-tau(a+b,p)-p*(r+s+carry(a,b,p)))%q == 0)
        check((x*y-tau(a*b,p)-p*(a*s+b*r))%q == 0)
    for x,y in product(A,repeat=2):
        u,v = x*y+x,y*y
        for r,s in product(F,repeat=2):
            primal,tangent = polynomial((x,r),(y,s))
            predicted = (2*u+v)*((y+1)*r+x*s)+2*y*s*u
            check(tangent == predicted)
            a,b = x+p*r,y+p*s
            m = a*b+a
            check((m*m+m*b*b-primal-p*tangent)%q == 0)
    # Exhaust all coefficients of 2-input linear forms over the lift.
    good = 0
    for a,b in product(A,repeat=2):
        exact = all((a*tau(x,p)+b*tau(y,p)-tau(a*x+b*y,p))%q == 0
                    for x,y in product(F,repeat=2))
        check(exact == (a*b == 0 and a == tau(a,p) and b == tau(b,p)))
        good += exact
    check(good == 2*p-1)
    print('ring', p, 'nonzero-carry-pairs',nonzero,'JVP',p**6,'linear-pass',good)


def tensors(p, rank):
    # Two coordinates on each input leg, one scalar output.
    indices = list(product(range(2),repeat=rank))
    tests = []
    for vals in product(range(p),repeat=rank*2):
        row = []
        for index in indices:
            t = 1
            for j,a in enumerate(index):
                t *= tau(vals[2*j+a],p)
            row.append(t%(p*p))
        tests.append(row)
    count = 0
    # Test coordinate units first. Every coefficient still gets considered.
    tests.sort(key=lambda row: sum(bool(x) for x in row) != 1)
    for coeff in product(range(p*p), repeat=len(indices)):
        success = True
        for row in tests:
            val = sum(a*b for a,b in zip(coeff,row))%(p*p)
            if val != tau(val,p):
                success = False
                break
        check(success == (sum(bool(a) for a in coeff) <= 1 and
                          all(a == tau(a,p) for a in coeff)), coeff)
        count += success
    check(count == 1+(p-1)*len(indices))
    print('tensor',p,rank,'total',(p*p)**len(indices),'pass',count)


def function_derivations():
    # Enumerate functions by evaluating all cubics. Each possible D(X)
    # forces D on every representative. Test consistency and both laws.
    A = range(4)
    reps = []
    for a,b,c,d in product(A, repeat=4):
        f = tuple((a+b*x+c*x*x+d*x**3)%4 for x in A)
        grad = tuple((b+2*c*x+3*d*x*x)%4 for x in A)
        reps.append((f, grad))
    functions = {f for f,_ in reps}
    check(len(functions) == 64)

    def add(f,g):
        return tuple((x+y)%4 for x,y in zip(f,g))

    def mul(f,g):
        return tuple(x*y%4 for x,y in zip(f,g))

    scaled = {mul((2,)*4, f) for f in functions}
    radical = {f for f in functions if all(x%2 == 0 for x in f)}
    check(len(scaled) == 4 and len(radical) == 16 and scaled < radical)
    check((0,0,2,2) in radical - scaled)
    accepted = set()
    scalar_commutators = set()
    kernel = functions.copy()
    for v in functions:
        deriv = {}
        for f, grad in reps:
            val = mul(v, grad)
            if deriv.setdefault(f, val) != val:
                break
        else:
            for f,g in product(functions,repeat=2):
                check(deriv[add(f,g)] == add(deriv[f],deriv[g]))
                check(deriv[mul(f,g)] == add(mul(f,deriv[g]),mul(g,deriv[f])))
            accepted.add(v)
            if len(set(v)) == 1:
                X = tuple(A)
                for f in functions:
                    check(deriv[mul(X,f)] == add(mul(X,deriv[f]),mul(v,f)))
                scalar_commutators.add(v[0])
            kernel.intersection_update(f for f in functions if not any(deriv[f]))
    check(accepted == radical)
    check(scalar_commutators == {0,2})
    check(kernel == {(a,b,a,b) for a,b in product(A,repeat=2)})
    print('mod4 functions, pP, radical, derivations, common kernel',
          len(functions),len(scaled),len(radical),len(accepted),len(kernel))


@lru_cache(None)
def power_observation(p, n):
    # Compare actual values and their within-residue differences.
    q = p*p
    values = tuple(pow(x,n,q) for x in range(q))
    return tuple((v-values[x%p])%q for x,v in enumerate(values)), values


def unary_observation(p, n, e):
    after = power_observation(p,n)
    before = power_observation(p,n-e)
    return after[0] == before[0], after[1] == before[1]


def global_tests(p):
    period = p*(p-1)
    limit = 2*p*period+2
    minima = {}
    for n in range(4,limit+1):
        for e in range(1,(n-2)//2+1):
            silent, equal = unary_observation(p,n,e)
            check(equal == (e%period == 0), p,n,e)
            check(silent == (equal or (e%p == n%p == 0)), p,n,e)
            key = e%p == 0, e%(p*p) == 0, silent, equal
            minima.setdefault(key,n)
    expected = {(False,False,False,False):4,
                (True,False,True,True):2*period+2,
                (True,True,True,True):2*p*period+2}
    if p > 2:
        for deep, k in ((False,p),(True,p*p)):
            expected[True,deep,False,False] = 2*k+2
            expected[True,deep,True,False] = 2*k+p
    check(minima == expected, p,minima)
    print('unary', p, 'through', limit, 'sorted minima', *sorted(minima.values()))


def two_colors(p, limit):
    q = p*p
    points = tuple(product(range(q), repeat=2))

    @lru_cache(None)
    def observe(a,b):
        vals = tuple(pow(x,a,q)*pow(y,b,q)%q for x,y in points)
        changes = tuple((z-vals[(x%p)*q+y%p])%q for (x,y),z in zip(points,vals))
        return changes, vals

    count = 0
    for k in range(1,(limit-2)//2+1):
        for i in range(k+1):
            j = k-i
            for extra in range(2,limit-2*k+1):
                for a in range(extra+1):
                    b = extra-a
                    before = observe(a+i,b+j)
                    after = observe(a+2*i,b+2*j)
                    equal = i%(p*(p-1)) == j%(p*(p-1)) == 0
                    silent = equal or i%p == j%p == a%p == b%p == 0
                    check((before[1] == after[1]) == equal, p,i,j,a,b)
                    check((before[0] == after[0]) == silent, p,i,j,a,b)
                    count += 1
    print('two colors',p,'through',limit,'profiles',count)


def coproduct(p, d):
    # Local basis 0=unit, 1..d=linear directions. In a tensor of two
    # local factors only the (0,0) coefficient has precision p^2.
    def normalize(raw):
        return {slot: n for slot,x in raw.items()
                if (n := x % (p*p if slot == (0,0) else p))}

    def times(f,g):
        out = Counter()
        for (i,j),x in f.items():
            for (k,l),y in g.items():
                if not (i and k or j and l):
                    out[i+k,j+l] += x*y
        return normalize(out)

    def relation(x):
        power = x
        for _ in range(p-1):
            power = times(power,x)
        diff = Counter(power)
        diff.subtract(x)
        return normalize(diff)

    # Compute the images of the generators directly by powering.
    images = {}
    for i in range(1,d+1):
        for a,b in product(range(p),repeat=2):
            x = {(0,0): tau(a,p)+tau(b,p), (i,0):1, (0,i):1}
            t = relation(x)
            check(not times(t,{(0,0):p}))
            images[i,a,b] = t
    pairs = 0
    for u in product(range(p),repeat=2*d):
        ts = [images[i+1,u[i],u[i+d]] for i in range(d)]
        for i in range(d):
            for j in range(i,d):
                result = times(ts[i],ts[j])
                expect = normalize(Counter([(i+1,j+1),(j+1,i+1)]))
                check(result == expect, p,d,u,i,j,result)
                pairs += bool(result)
    check((pairs == 0) == (p == 2 and d == 1))
    return pairs


if __name__ == '__main__':
    shortest()
    program_sizes()
    cube()
    packing()
    resource()
    for prime in (2,3,5,7):
        ring(prime)
    for prime, order in ((2,2),(3,2),(2,3)):
        tensors(prime,order)
    function_derivations()
    for prime in (2,3,5,7):
        global_tests(prime)
    for prime, limit in ((2,20),(3,38),(5,20),(7,16)):
        two_colors(prime,limit)
        print('coproduct',prime,'nonzero products in dimensions 1,2',
              coproduct(prime,1),coproduct(prime,2))
    print("formal vs difference and null functions PASS")
    print("PASS")
