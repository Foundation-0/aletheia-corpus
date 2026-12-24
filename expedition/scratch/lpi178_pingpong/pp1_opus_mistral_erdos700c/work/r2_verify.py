"""Round 2 (Model B) independent exact verification suite for Erdős #700, part 1.

Exact integer arithmetic only. f(n) and gcd(n,C(n,k)) are computed with the
multiplicative recurrence  C_k = C_{k-1} * (n-k+1) // k  (exact division),
which is independent of Kummer carries / Lucas digits / math.comb internals.
No floats. Failures are printed, never silently asserted.
"""
import sys, os, math, random
from math import gcd, prod

FAIL = []

def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg, flush=True)

def factorint(n):
    F = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            F[p] = F.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        F[n] = F.get(n, 0) + 1
    return F

def primes_upto(b):
    return [q for q in range(2, b + 1) if all(q % r for r in range(2, int(q ** .5) + 1))]

def row_gcds(n):
    """yields (k, gcd(n, C(n,k)), C(n,k)) for k = 2..n//2, exact recurrence."""
    C = n  # C(n,1)
    for k in range(2, n // 2 + 1):
        C = C * (n - k + 1) // k
        yield k, gcd(n, C), C

def f_exact(n):
    best = None
    for k, g, C in row_gcds(n):
        if best is None or g < best:
            best = g
            if best == 1:
                break
    return best

def P(n):
    return max(factorint(n))

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"

    if which in ("all", "1"):
        # ---- 1. L1: n/gcd(n,C(n,k)) <= gcd(n,k), all composite n <= 3000 ----
        bad = tot = 0
        for n in range(4, 3001):
            F = factorint(n)
            if len(F) == 1 and list(F.values())[0] == 1:
                continue
            for k, g, C in row_gcds(n):
                tot += 1
                if n // g > gcd(n, k):
                    bad += 1
                    if bad < 5:
                        print("L1 FAIL n,k:", n, k, flush=True)
        print(f"[1] L1 saving<=gcd(n,k): {tot} pairs, {bad} failures", flush=True)
        check(bad == 0, "L1 violated")

    if which in ("all", "2"):
        # ---- 2. f(n) <= n/P(n), all composite n <= 5000 ----
        bad = tot = 0
        for n in range(4, 5001):
            F = factorint(n)
            if len(F) == 1 and list(F.values())[0] == 1:
                continue
            tot += 1
            f = f_exact(n)
            if f * P(n) > n:
                bad += 1
                print("bound FAIL n:", n, "f=", f, "n/P=", n // P(n), flush=True)
        print(f"[2] f(n)<=n/P(n): {tot} composites, {bad} failures", flush=True)
        check(bad == 0, "f<=n/P violated")

    if which in ("all", "3"):
        # ---- 3. kicker equality gcd(n,C(n,p^a)) = n/p^a for p^a||n, 1<p^a<=n/2 ----
        bad = tot = 0
        for n in range(4, 5001):
            F = factorint(n)
            if len(F) == 1 and list(F.values())[0] == 1:
                continue
            ks = {p ** a: None for p, a in F.items() if 1 < p ** a <= n // 2}
            if not ks:
                continue
            for k, g, C in row_gcds(n):
                if k in ks:
                    tot += 1
                    pa = k
                    if g != n // pa:
                        bad += 1
                        if bad < 8:
                            print("kicker FAIL n,p^a:", n, pa, "gcd=", g, "n/p^a=", n // pa, flush=True)
        print(f"[3] kicker gcd=n/p^a: {tot} pairs, {bad} failures", flush=True)
        check(bad == 0, "kicker equality violated")

    if which in ("all", "4"):
        # ---- 4. f(q^a) = q for prime powers q^a <= 20000, a >= 2 ----
        bad = tot = 0
        for q in primes_upto(140):
            a = 2
            while q ** a <= 20000:
                n = q ** a
                tot += 1
                f = f_exact(n)
                if f != q:
                    bad += 1
                    print("primepower FAIL n:", n, "f=", f, "q=", q, flush=True)
                a += 1
        print(f"[4] f(q^a)=q: {tot} prime powers, {bad} failures", flush=True)
        check(bad == 0, "f(q^a)=q violated")

    if which in ("all", "5"):
        # ---- 5. LD: p ∤ C(n,k)  =>  p^v_p(n) | k, all composite n <= 3000 ----
        bad = tot = 0
        for n in range(4, 3001):
            F = factorint(n)
            if len(F) == 1 and list(F.values())[0] == 1:
                continue
            for k, g, C in row_gcds(n):
                for p, a in F.items():
                    if C % p != 0:
                        tot += 1
                        if k % (p ** a) != 0:
                            bad += 1
                            if bad < 5:
                                print("LD FAIL n,k,p:", n, k, p, flush=True)
        print(f"[5] LD p^a|k when p∤C: {tot} triples, {bad} failures", flush=True)
        check(bad == 0, "LD violated")

    if which in ("all", "6"):
        # ---- 6. squarefree strengthening: M(k) = n/gcd | gcd(n,k) ----
        bad = tot = 0
        for n in range(4, 3001):
            F = factorint(n)
            if any(a > 1 for a in F.values()) or len(F) < 2:
                continue
            for k, g, C in row_gcds(n):
                M = n // g
                tot += 1
                if gcd(n, k) % M != 0:
                    bad += 1
                    if bad < 5:
                        print("M|gcd FAIL n,k:", n, k, "M=", M, "gcd(n,k)=", gcd(n, k), flush=True)
        print(f"[6] squarefree M(k)|gcd(n,k): {tot} pairs, {bad} failures", flush=True)
        check(bad == 0, "M|gcd violated")

    if which in ("all", "7"):
        # ---- 7. f(4r) = 4 for ALL odd r in [5, 4001] (composite r included) ----
        bad = tot = 0
        exc = []
        for r in range(5, 4002, 2):
            n = 4 * r
            tot += 1
            f = f_exact(n)
            if f != 4:
                bad += 1
                exc.append((r, f))
        print(f"[7] f(4r)=4, odd r in [5,4001]: {tot} checked, {bad} exceptions: {exc[:30]}", flush=True)
        check(bad == 0, "f(4r)=4 violated for some odd r")

    if which in ("all", "8"):
        # ---- 8. engine (codom.nf_squarefree) vs exact recurrence ----
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from codom import nf_squarefree
        bad = tot = 0
        for n in range(4, 5001):
            F = factorint(n)
            if any(a > 1 for a in F.values()) or len(F) < 2:
                continue
            tot += 1
            b, S, k = nf_squarefree(n)
            f = f_exact(n)
            if b != n // f:
                bad += 1
                if bad < 8:
                    print("engine FAIL n:", n, "engine n/f=", b, "exact n/f=", n // f, flush=True)
        rnd = random.Random(12345)
        samp = 0
        while samp < 120:
            n = rnd.randrange(5001, 40000) | 1
            F = factorint(n)
            if any(a > 1 for a in F.values()) or len(F) < 2:
                continue
            samp += 1
            tot += 1
            b, S, k = nf_squarefree(n)
            f = f_exact(n)
            if b != n // f:
                bad += 1
                print("engine FAIL n:", n, "engine n/f=", b, "exact n/f=", n // f, flush=True)
        print(f"[8] engine vs exact: {tot} squarefree n, {bad} failures", flush=True)
        check(bad == 0, "engine disagrees with exact computation")

    print()
    if FAIL:
        print("TOTAL FAILURES:", len(FAIL), flush=True)
        for m in FAIL:
            print(" -", m, flush=True)
        sys.exit(1)
    print("ALL CHECKS PASSED", flush=True)

if __name__ == "__main__":
    main()
