"""Round 2 (Model B): universal-cofactor survey, fast exact version.

Criterion (re-derived independently, see r2_universal.py header):
    f(mr) = m  <=>  for every prime l | m with a = v_l(m):
                        v_l(C(mr, t*r)) >= a   for all 1 <= t <= floor(m/2)
where v_l(C(n,k)) = (s_l(k) + s_l(n-k) - s_l(n)) / (l-1)  (Legendre digit sums,
exact small-integer arithmetic, independent of math.comb and of Kummer code).

Every exception is full-row verified with the independent C program r2fexact.
For each exception we also record WHICH (t, l) valuation fails.
"""
import sys, os, subprocess
from math import gcd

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

def dsum(x, p):
    s = 0
    while x:
        s += x % p
        x //= p
    return s

def vp_choose(n, k, p):
    return (dsum(k, p) + dsum(n - k, p) - dsum(n, p)) // (p - 1)

def criterion_failures(m, r):
    """list of (t, l, v, a) where v_l(C(mr,tr)) = v < a = v_l(m)."""
    n = m * r
    F = factorint(m)
    bad = []
    for t in range(1, m // 2 + 1):
        k = t * r
        for l, a in F.items():
            v = vp_choose(n, k, l)
            if v < a:
                bad.append((t, l, v, a))
    return bad

def main():
    MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    RMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    primes = primes_upto(RMAX)
    print(f"survey m in [2,{MMAX}], primes r in (m,{RMAX}]", flush=True)
    universal = []
    exceptions = {}
    for m in range(2, MMAX + 1):
        exc = []
        cnt = 0
        for r in primes:
            if r <= m:
                continue
            cnt += 1
            bad = criterion_failures(m, r)
            if bad:
                exc.append((r, bad))
        if exc:
            exceptions[m] = exc
            print(f"m={m:3d} NON-universal: {len(exc)}/{cnt} exc; first: {[(r, b[:2]) for r, b in exc[:8]]}", flush=True)
        else:
            universal.append(m)
            print(f"m={m:3d} universal on all {cnt} primes", flush=True)
    print()
    print("UNIVERSAL m:", universal, flush=True)
    print("NON-universal m:", sorted(exceptions), flush=True)
    print()

    # full-row verification of every exception with independent C program
    WORK = os.path.dirname(os.path.abspath(__file__))
    alln = [m * r for m, exc in exceptions.items() for r, _ in exc]
    if alln:
        out = subprocess.run([os.path.join(WORK, "r2fexact")] + [str(n) for n in alln],
                             capture_output=True, text=True, cwd=WORK)
        lines = out.stdout.strip().split("\n")
        assert len(lines) == len(alln), (len(lines), len(alln))
        bad = 0
        print("full-row verification of ALL exceptions (r2fexact):")
        for line, n in zip(lines, alln):
            f = int(line.split("f=")[1].split()[0])
            r = max(factorint(n))
            m = n // r
            if f >= m:
                bad += 1
                print(f"  !!! n={n} m={m} r={r} f={f} — criterion said exception but f>=m", flush=True)
        print(f"  {len(alln)} exceptions full-row verified, {bad} discrepancies (all should have f<m)", flush=True)
        # show a few
        for line in lines[:12]:
            print("   ", line, flush=True)
    # sample of non-exceptions full-row verified
    import random
    rnd = random.Random(999)
    sample = []
    for m in universal:
        ps = [r for r in primes if r > m]
        for r in rnd.sample(ps, min(2, len(ps))):
            sample.append(m * r)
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
    print(f"non-exception sample: {len(sample)} full-row verified, {bad} discrepancies", flush=True)

    # exception structure summary for small m
    print()
    print("exception structure (m: r -> failing (t,l,v,a)):")
    for m in sorted(exceptions):
        if m > 16:
            break
        exc = exceptions[m]
        print(f" m={m}: {len(exc)} exceptions")
        for r, bad in exc[:10]:
            print(f"   r={r}: {bad}", flush=True)

if __name__ == "__main__":
    main()
