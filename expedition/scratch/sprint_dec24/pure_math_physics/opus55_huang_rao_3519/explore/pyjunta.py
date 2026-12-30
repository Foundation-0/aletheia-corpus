# pure-stdlib, integer-only branch-and-bound for the junta model (explicit model when n <= 3k+1)
from math import comb
from itertools import permutations

def build(k, n):
    Tn = k + 2
    Pn = min(2 * k - 1, n - Tn)
    Sn = Tn + Pn
    Np = n - Sn
    U = [m for m in range(1 << Sn) if bin(m).count('1') <= k and k - bin(m).count('1') <= Np]
    N = len(U)
    idx = {m: i for i, m in enumerate(U)}
    size = [bin(m).count('1') for m in U]
    w = [comb(Np, k - s) for s in size]
    DIS = [0] * N
    for a in range(N):
        ma, sa = U[a], size[a]
        x = 0
        for b in range(N):
            if ma & U[b] == 0 and (k - sa) + (k - size[b]) <= Np:
                x |= 1 << b
        DIS[a] = x
    LFT = [0] * N
    for a in range(N):
        m = U[a]
        x = 0
        for j in range(Tn, Sn):
            if m >> j & 1:
                for i in range(Tn, j):
                    if not (m >> i & 1):
                        x |= 1 << idx[m ^ (1 << j) ^ (1 << i)]
        if size[a] < k:
            for s in range(Tn, Sn):
                if not (m >> s & 1):
                    b = idx.get(m | (1 << s))
                    if b is not None:
                        x |= 1 << b
        LFT[a] = x
    RGT = [0] * N
    for a in range(N):
        x = LFT[a]
        while x:
            lb = x & -x
            RGT[lb.bit_length() - 1] |= 1 << a
            x ^= lb
    sizes = sorted(set(size))
    CONT = [[(s, 0) for s in sizes] for _ in range(Tn)]
    cm = [{s: 0 for s in sizes} for _ in range(Tn)]
    for a in range(N):
        for i in range(Tn):
            if U[a] >> i & 1:
                cm[i][size[a]] |= 1 << a
    CONT = [[(comb(Np, k - s), cm[i][s]) for s in sizes if cm[i][s]] for i in range(Tn)]
    CONTALL = [0] * Tn
    for i in range(Tn):
        for _, mm in CONT[i]:
            CONTALL[i] |= mm
    ts = [a for a in range(N) if U[a] < (1 << Tn) and size[a] == k]
    return dict(k=k, n=n, Tn=Tn, Sn=Sn, Np=Np, U=U, N=N, size=size, w=w, DIS=DIS, LFT=LFT, RGT=RGT,
                CONT=CONT, CONTALL=CONTALL, ts=ts, idx=idx)

def solve(k, n, t=None):
    M = build(k, n)
    Tn, N, U, w, DIS, LFT, RGT, CONT, CONTALL, ts, size = (M[x] for x in
        ('Tn', 'N', 'U', 'w', 'DIS', 'LFT', 'RGT', 'CONT', 'CONTALL', 'ts', 'size'))
    if t is None:
        t = comb(n - 2, k - 2) + 1
    nodes = [0]

    def ub(i, OUT):
        return sum(wt * (mm & ~OUT).bit_count() for wt, mm in CONT[i])

    def inc(i, IN):
        return sum(wt * (mm & IN).bit_count() for wt, mm in CONT[i])

    def close(IN, OUT, newin, newout):
        # returns (IN, OUT) closed under: in => disjoint partners out, in => left shifts in,
        # out => right shifts out, maximality (out set needs an in partner)
        while newin or newout:
            if newin:
                x = newin; newin = 0
                add_in = 0
                while x:
                    lb = x & -x; a = lb.bit_length() - 1; x ^= lb
                    add_in |= LFT[a] | lb
                add_in &= ~IN
                if add_in & OUT:
                    return None
                IN |= add_in
                x = add_in; add_out = 0
                while x:
                    lb = x & -x; a = lb.bit_length() - 1; x ^= lb
                    add_out |= DIS[a]
                if add_out & IN:
                    return None
                add_out &= ~OUT
                newout |= add_out
                OUT |= add_out
            if newout:
                x = newout; newout = 0
                add_out = 0
                while x:
                    lb = x & -x; a = lb.bit_length() - 1; x ^= lb
                    add_out |= RGT[a]
                add_out &= ~OUT
                if add_out & IN:
                    return None
                OUT |= add_out
                # maximality on every set whose partner-availability may have dropped
                changed = 0
                y = add_out
                while y:
                    lb = y & -y; a = lb.bit_length() - 1; y ^= lb
                    changed |= DIS[a] | lb
                force_in = 0
                y = changed
                while y:
                    lb = y & -y; b = lb.bit_length() - 1; y ^= lb
                    free = DIS[b] & ~OUT
                    if free == 0:
                        if OUT >> b & 1:
                            return None
                        if not (IN >> b & 1):
                            force_in |= lb
                    elif OUT >> b & 1 and free & (free - 1) == 0:
                        if not (free & IN):
                            force_in |= free
                newin |= force_in & ~IN
        return IN, OUT

    def feasible_bound(IN, OUT):
        for i in range(Tn):
            if ub(i, OUT) < t:
                return False
        return True

    def dfs(IN, OUT):
        nodes[0] += 1
        bi = None; bs = None
        for i in range(Tn):
            if inc(i, IN) >= t:
                continue
            s = ub(i, OUT) - t
            if bi is None or s < bs:
                bi, bs = i, s
        if bi is None:
            return IN
        und = CONTALL[bi] & ~IN & ~OUT
        best = None; bsc = None
        x = und
        while x:
            lb = x & -x; a = lb.bit_length() - 1; x ^= lb
            sc = w[a] * 16 + bin(U[a] & ((1 << Tn) - 1)).count('1')
            if bsc is None or sc > bsc:
                best, bsc = a, sc
        for v in (1, -1):
            r = close(IN, OUT, 1 << best, 0) if v == 1 else close(IN, OUT | (1 << best), 0, 1 << best)
            if r is not None and feasible_bound(*r):
                res = dfs(*r)
                if res is not None:
                    return res
        return None

    # Sym(T) orbit split on the pattern of C(T,k)
    nts = len(ts)
    pos = {U[a]: j for j, a in enumerate(ts)}
    pm = []
    for p in permutations(range(Tn)):
        row = []
        for a in ts:
            m = 0
            for i in range(Tn):
                if U[a] >> i & 1:
                    m |= 1 << p[i]
            row.append(pos[m])
        pm.append(row)
    pm = pm[1:]
    orbits = 0
    found = None
    for pat in range(1 << nts):
        canon = True
        for row in pm:
            q = 0
            for j in range(nts):
                if pat >> j & 1:
                    q |= 1 << row[j]
            if q < pat:
                canon = False
                break
        if not canon:
            continue
        orbits += 1
        inm = 0; outm = 0
        for j, a in enumerate(ts):
            if pat >> j & 1:
                inm |= 1 << a
            else:
                outm |= 1 << a
        r = close(0, 0, inm, outm)
        if r is None or not feasible_bound(*r):
            continue
        res = dfs(*r)
        if res is not None:
            found = res
            break
    fam = None
    if found is not None:
        fam = [U[a] for a in range(N) if found >> a & 1]
    return dict(k=k, n=n, t=t, Np=M['Np'], vars=N, orbits=orbits, nodes=nodes[0], feasible=found is not None,
                family=fam, w=w, U=U, Sn=M['Sn'])

if __name__ == '__main__':
    import sys, time
    k, n = int(sys.argv[1]), int(sys.argv[2])
    t = int(sys.argv[3]) if len(sys.argv) > 3 else None
    t0 = time.time()
    r = solve(k, n, t)
    print('k=%d n=%d t=%d Np=%d vars=%d orbits=%d feasible=%s nodes=%d time=%.1fs' % (
        k, n, r['t'], r['Np'], r['vars'], r['orbits'], r['feasible'], r['nodes'], time.time() - t0))
