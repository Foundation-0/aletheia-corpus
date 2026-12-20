"""Round 2 (Model B): universal-cofactor survey for Erdős #700(a)/(prompt's "(c)").

For fixed m and prime r > m, Onishi's criterion (re-derived independently here):
    f(mr) = m  <=>  m | C(mr, t*r)  for all 1 <= t <= floor(m/2).
Proof sketch (independent re-derivation): columns k with r ∤ k have gcd >= r > m
because mr | k*gcd(mr,C(mr,k)); columns k = t*r have r ∤ C(mr,tr) by Lucas
(C(mr,tr) ≡ C(m,t) mod r, and all prime factors of C(m,t) are <= m < r), so the
gcd there is gcd(m, C(mr,tr)); the kicker column t=1 gives exactly m.

We survey m in [2, MMAX], primes r in (m, RMAX], using exact math.comb.
Every reported exception (f(mr) != m) is then re-verified by FULL row computation
with the independent C program r2fexact (Legendre digit sums from scratch).
A random sample of non-exceptions is also full-row verified.
"""
import sys, os, random, subprocess
from math import comb, gcd

def primes_upto(b):
    return [q for q in range(2, b + 1) if all(q % r for r in range(2, int(q ** .5) + 1))]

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

def criterion_holds(m, r):
    """True iff m | C(mr, t*r) for all 1 <= t <= m//2 (exact)."""
    n = m * r
    for t in range(1, m // 2 + 1):
        if comb(n, t * r) % m != 0:
            return False, t
    return True, None

def main():
    MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    RMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    primes = primes_upto(RMAX)
    print(f"survey m in [2,{MMAX}], primes r in (m,{RMAX}]", flush=True)
    universal = []
    exceptions = {}   # m -> list of (r, t)
    for m in range(2, MMAX + 1):
        exc = []
        cnt = 0
        for r in primes:
            if r <= m:
                continue
            cnt += 1
            ok, t = criterion_holds(m, r)
            if not ok:
                exc.append((r, t))
        if exc:
            exceptions[m] = exc
            print(f"m={m:3d} NON-universal: {len(exc)}/{cnt} exceptions, first: {exc[:12]}", flush=True)
        else:
            universal.append(m)
            print(f"m={m:3d} universal on all {cnt} primes r in (m,{RMAX}]", flush=True)
    print()
    print("universal m:", universal, flush=True)
    print()
    # full-row verification of every exception with the independent C program
    WORK = os.path.dirname(os.path.abspath(__file__))
    alln = []
    for m, exc in exceptions.items():
        for r, t in exc:
            alln.append(m * r)
    if alln:
        out = subprocess.run([os.path.join(WORK, "r2fexact")] + [str(n) for n in alln],
                             capture_output=True, text=True, cwd=WORK)
        print("full-row verification of exceptions (r2fexact, independent Legendre):")
        print(out.stdout, flush=True)
        # cross-check: every exception n must have f(n) < m
        bad = 0
        for line, n in zip(out.stdout.strip().split("\n"), alln):
            f = int(line.split("f=")[1].split()[0])
            m = n // max(q for q in factorint(n) if True) if False else None
        # simpler: recompute m from n
        for line in out.stdout.strip().split("\n"):
            n = int(line.split("n=")[1].split()[0])
            f = int(line.split("f=")[1].split()[0])
            # find m: n = m*r with r the largest prime factor and m = n/r
            r = max(factorint(n))
            m = n // r
            status = "OK (f<m confirmed)" if f < m else "!!! f>=m — criterion wrong?"
            if f >= m:
                bad += 1
            print(f"  n={n} m={m} r={r} f={f} {status}", flush=True)
        print(f"exception full-row check: {bad} discrepancies", flush=True)
    # random sample of non-exceptions, full-row verified
    rnd = random.Random(999)
    sample = []
    for m in universal:
        ps = [r for r in primes if r > m]
        for r in rnd.sample(ps, min(3, len(ps))):
            sample.append(m * r)
    if sample:
        out = subprocess.run([os.path.join(WORK, "r2fexact")] + [str(n) for n in sample],
                             capture_output=True, text=True, cwd=WORK)
        bad = 0
        for line in out.stdout.strip().split("\n"):
            n = int(line.split("n=")[1].split()[0])
            f = int(line.split("f=")[1].split()[0])
            r = max(factorint(n))
            m = n // r
            if f != m:
                bad += 1
                print(f"  SAMPLE FAIL n={n} m={m} f={f}", flush=True)
        print(f"non-exception sample full-row check: {len(sample)} sampled, {bad} discrepancies", flush=True)

if __name__ == "__main__":
    main()
