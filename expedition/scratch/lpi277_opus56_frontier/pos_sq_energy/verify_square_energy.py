"""Exact verifier for REPORT_SQUARE_ENERGY.md. Only int and Fraction arithmetic is used."""
import random
import sys
from fractions import Fraction as F
from itertools import combinations


def check(ok, msg):
    if not ok:
        print("FAIL: " + msg)
        sys.exit(1)


def charpoly(A):
    """Faddeev-LeVerrier over int. Coefficients, constant term first."""
    n = len(A)
    c = [0] * n + [1]
    M = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        for i in range(n):
            M[i][i] += c[n - k + 1]
        M = [[sum(M[l][j] for l in range(n) if A[i][l]) for j in range(n)] for i in range(n)]
        t = sum(M[i][i] for i in range(n))
        check(t % k == 0, "charpoly division")
        c[n - k] = -t // k
    return c


def above(q, a):
    """Roots of real-rooted q larger than a: Descartes' rule is exact for real-rooted polynomials."""
    q = q[:]
    n = len(q) - 1
    if a:
        for i in range(n):
            for j in range(n - 1, i - 1, -1):
                q[j] += a * q[j + 1]
    signs = [x > 0 for x in q if x]
    return sum(signs[i] != signs[i + 1] for i in range(len(signs) - 1))


def sminus(p, bound, bits=14):
    """Rational enclosure (lo, hi) of the sum of squares of the negative roots of p."""
    n = len(p) - 1
    K = 1 << bits
    q = [(-1) ** i * p[i] * K ** (n - i) for i in range(n + 1)]
    lo = hi = 0
    for i in range(1, above(q, 0) + 1):
        a, b = 0, bound * K
        while b - a > 1:
            m = (a + b) // 2
            if above(q, m) >= i:
                a = m
            else:
                b = m
        lo += a * a
        hi += b * b
    return F(lo, K * K), F(hi, K * K)


def matrix(n, edges):
    A = [[0] * n for _ in range(n)]
    for i, j in edges:
        A[i][j] = A[j][i] = 1
    return A


def connected(A):
    seen, todo = {0}, [0]
    while todo:
        v = todo.pop()
        for j, x in enumerate(A[v]):
            if x and j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen) == len(A)


def twin(A, u, adjacent):
    B = [r + [r[u]] for r in A]
    B.append(A[u] + [0])
    n = len(A)
    B[u][n] = B[n][u] = int(adjacent)
    return B


def delete(A, v):
    return [[x for j, x in enumerate(r) if j != v] for i, r in enumerate(A) if i != v]


def encl(A, bits=14):
    return sminus(charpoly(A), len(A), bits)


def certificate():
    # Both sides have degree at most 6 in each variable, so an 8^3 grid proves the identity.
    for s in range(1, 9):
        for t in range(1, 9):
            for x in range(-4, 4):
                l = 4*s*x*x*(x+t)**2 + (s-t)*(x-s)**2*((3*s-t)*x + 2*s*s)
                r = (x+s)**2 * (4*s*x*x - (s-t)*(5*s+t)*x + 2*s*s*(s-t))
                check(l == r, "certificate identity")
    for s in range(-4, 4):
        for t in range(-4, 4):
            l = ((2*s*s-(2*t+2*s)*(3*s-t))*(s-t) - t*(s+t)*(3*s-t)
                 + 2*t*(2*s-t)*(s-t) + (2*s-t)*(s*s+t*t))
            check(l == -2*s**3, "certificate value")
    cnt = 0
    for t in range(1, 7):
        for d in range(1, 13):
            s = t + F(d, 3)
            k, m = (s-t)*(3*s-t)/(4*s), 2*s*s/(3*s-t)
            u1, u2 = -t/(s*s-t*t), (s*s+t*t)/(s*s-t*t)**2
            val = -k*(t + m-3*t-2*s + ((s+t)**2-2*(s+t)*(m-t))*u1 + (s+t)**2*(m-t)*u2)
            check(val == s*s/2, "dual value")
            check(m >= t and k > 0, "dual signs")
            for i in range(-60, 61):
                x = F(i, 4)
                if x != -t:
                    g = -k*(x-s)**2*(x+m)/(x+t)**2
                    check(g <= (x*x if x < 0 else 0), "dual feasibility")
                    cnt += 1
    print("PASS edge-module certificate: identities on full degree grids,", cnt, "feasibility samples")


def closed_forms():
    for n in range(2, 9):
        p = charpoly(matrix(n, combinations(range(n), 2)))
        q = [1]
        for r in [n - 1] + [-1] * (n - 1):
            q = [(q[i-1] if i else 0) - r * (q[i] if i < len(q) else 0) for i in range(len(q) + 1)]
        check(p == q, "K_n spectrum")
    for a in range(1, 5):
        for b in range(a, 5):
            p = charpoly(matrix(a+b, [(i, a+j) for i in range(a) for j in range(b)]))
            check(p == [0]*(a+b-2) + [-a*b, 0, 1], "K_ab spectrum")
            check(a*b >= a+b-1 and (a < 2 or a*b >= a+b), "K_ab order")
    print("PASS closed forms: s^-(K_n)=n-1, s^-(K_ab)=ab, s^-(C4)=4=n")
    # C5: (x-2)(x^2+x-1)^2. With y^2+y-1=0, s^+ = 4+2y^2 = 7-sqrt5.
    p = charpoly(matrix(5, [(i, (i+1) % 5) for i in range(5)]))
    check(p == [-2, 5, 0, -5, 0, 1], "C5 polynomial")
    lo, hi = sminus(p, 5, 40)
    ex = (10 - hi - 4, 10 - lo - 4)
    check((3-ex[0])**2 >= 5 >= (3-ex[1])**2 and ex[1] < 3, "C5 excess")
    print("PASS C5: s^+ - (n-1) enclosure contains 3-sqrt5, width below 2^-35:", ex[1]-ex[0] < F(1, 2**35))
    for r in range(3, 6):
        for a in range(2, 4):
            n = r*a
            e = [(i, j) for i, j in combinations(range(n), 2) if i // a != j // a]
            A = matrix(n, e)
            check(all(sum(x) == n-a for x in A), "Turan regular")
            check(above(charpoly(A), 0) == 1, "Turan has one positive eigenvalue")
            check((n-a)**2 * r == 2*(r-1)*len(e), "BN equality")
    print("PASS Bollobas-Nikiforov equality on balanced complete multipartite graphs, r=3..5, part 2..3")


def exhaustive():
    for n in range(2, 8):
        pairs = list(combinations(range(n), 2))
        cache, total, strict = {}, 0, 0
        mm = mp = None
        for code in range(1 << len(pairs)):
            deg = [0]*n
            E = [pairs[i] for i in range(len(pairs)) if code >> i & 1]
            for i, j in E:
                deg[i] += 1
                deg[j] += 1
            if len(E) < n-1 or any(deg[i] < deg[i+1] for i in range(n-1)):
                continue
            A = matrix(n, E)
            if not connected(A):
                continue
            total += 1
            p = tuple(charpoly(A))
            if p not in cache:
                cache[p] = sminus(list(p), n)
            lo, hi = cache[p]
            if len(E) == n-1:
                check(all(p[i] == 0 for i in range(n-1, -1, -2)), "tree spectrum symmetric")
                continue
            ex = 2*len(E) - hi - (n-1)
            check(ex > 0, "s^+ bound")
            mp = ex if mp is None else min(mp, ex)
            if len(E) < len(pairs):
                ex = lo - (n-1)
                check(ex > 0, "s^- bound")
                mm = ex if mm is None else min(mm, ex)
            strict += 1
        tail = "" if mm is None else " min excess lower bounds: s^- %d/4096, s^+ %d/4096" % (mm*4096//1, mp*4096//1)
        print("PASS all connected graphs n=%d: %d degree-sorted labelled graphs, %d spectra%s" % (n, total, len(cache), tail))


def lemmas():
    r = random.Random(7)
    done = strict = 0
    while done < 250:
        n = r.randrange(1, 5)
        S = [i for i in range(n) if r.random() < F(3, 5)]
        base = [e for e in combinations(range(n), 2) if r.random() < F(1, 2)]
        p, q = r.randrange(2, 5), r.randrange(1, 4)
        if p < q:
            continue
        def build(a, b):
            X, Y = range(n, n+a), range(n+a, n+a+b)
            return matrix(n+a+b, base + [(i, j) for i in X for j in Y] + [(i, j) for i in S for j in [*X, *Y]])
        G, H, gain = build(p, q), (build(p-1, q) if p > q else build(p-1, q-1)), (q if p > q else 2*p-1)
        a, b = encl(G), encl(H)
        check(a[1] >= b[0] + gain, "edge-module lemma")
        strict += a[0] >= b[1] + gain
        done += 1
    print("PASS edge-module lemma on", done, "random graphs; certified with strict margin:", strict)
    cog = nodom = strict = 0
    for _ in range(400):
        A = [[0, 1], [1, 0]]
        while len(A) < r.randrange(4, 10):
            A = twin(A, r.randrange(len(A)), r.randrange(2))
        n = len(A)
        p = charpoly(A)
        shifted = [x for x in p]
        for i in range(n):
            for j in range(n-1, i-1, -1):
                shifted[j] -= shifted[j+1]
        neg = above([(-1)**i*c for i, c in enumerate(p)], 0)
        zero1 = next(i for i, c in enumerate(shifted) if c)
        le1 = above([(-1)**i*c for i, c in enumerate(shifted)], 0) + zero1
        check(neg == le1, "cograph eigenvalue in (-1,0)")
        need = n-1 if any(sum(x) == n-1 for x in A) else n
        nodom += need == n
        lo, hi = sminus(p, n)
        check(hi >= need, "cograph theorem")
        strict += lo >= need
        for u in range(n):
            tw = [v for v in range(n) if v != u and A[u][v] and all(A[u][j] == A[v][j] for j in range(n) if j not in (u, v))]
            if tw:
                check(hi >= encl(delete(A, u))[0] + 1, "true twin lemma")
                break
        cog += 1
    print("PASS cographs:", cog, "samples, no eigenvalue in (-1,0);", nodom, "without dominating vertex; strict:", strict)


def asymptotic():
    # Star centre with L leaves joined to one vertex of a triangle: quotient quartic, n = L+4.
    for L in (2, 3, 4):
        e = [(0, i+4) for i in range(L)] + [(0, 1), (1, 2), (1, 3), (2, 3)]
        full = charpoly(matrix(L+4, e))
        p = [2*L, L+1, -(L+3), -1, 1]
        q = [0]*(L-1) + p
        q = [(q[i-1] if i else 0) + (q[i] if i < len(q) else 0) for i in range(len(q)+1)]
        check(full == q, "quotient quartic")
    last = None
    for k in (2, 4, 6, 8, 10):
        L = 10**k
        lo, hi = sminus([2*L, L+1, -(L+3), -1, 1], L+5, 60)
        a, b = lo + 1 - (L+3), hi + 1 - (L+3)
        check(a > 0 and (last is None or b < last), "excess decreases")
        last = a
        den = 10**(k//2)
        check(b*den < 2, "excess below 2/sqrt(L)")
        print("PASS star plus triangle L=10^%d: 0 < s^- - (n-1) < 2/10^%d" % (k, k//2))


certificate()
closed_forms()
exhaustive()
lemmas()
asymptotic()
print("ALL CHECKS PASSED")
