"""
Round 2 (Model B) — Adversarial attack suite on Round 1.

Attacks:
[A] f(4r)=4 claim: R1 says "for every PRIME r>=5". Test primes only vs all odd.
[B] (log log n)^2 conjecture: compute exact n/f for more primorials + lcm(1..y).
[C] B3 close-pair rate: R1 assumed ~1/6; previous R2 found 91.4%. Which is right?
[D] L3 critical regime: verify Q(n) >= (log n)^A implies f(n) <= n/(log n)^A via k=Q(n).
[E] Squarefree exact formula: n/f = max{prod S : interior point in digit-box intersection}.
    Test on edge cases: n with repeated prime factors (non-squarefree) — formula should FAIL.
[F] Search for counterexamples to Conjecture 700c+(i): small n/f relative to (log log n)^2.
"""
import sys, os, math, random
from math import prod, log, gcd, comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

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

def f_exact(n):
    """Exact f(n) via multiplicative recurrence for C(n,k)."""
    best = n
    C = n  # C(n,1)
    for k in range(2, n // 2 + 1):
        C = C * (n - k + 1) // k
        g = gcd(n, C)
        if g < best:
            best = g
            if best == 1:
                break
    return best

def attack_A():
    """f(4r)=4: test prime r vs composite odd r separately."""
    print("=== [A] f(4r)=4 attack ===", flush=True)
    prime_ok = prime_bad = comp_ok = comp_bad = 0
    prime_exceptions = []
    comp_exceptions = []
    for r in range(5, 2002, 2):
        n = 4 * r
        f = f_exact(n)
        is_prime = len(factorint(r)) == 1 and list(factorint(r).values())[0] == 1
        if is_prime:
            if f == 4:
                prime_ok += 1
            else:
                prime_bad += 1
                prime_exceptions.append((r, f))
        else:
            if f == 4:
                comp_ok += 1
            else:
                comp_bad += 1
                comp_exceptions.append((r, f))
    print(f"  prime r: {prime_ok} ok, {prime_bad} BAD: {prime_exceptions[:20]}", flush=True)
    print(f"  composite odd r: {comp_ok} ok, {comp_bad} bad (expected: R1 only claimed prime r)", flush=True)
    print(f"  first composite exceptions: {comp_exceptions[:10]}", flush=True)
    # Verify R1's proof for prime r: the claim was f(4r)=4 for prime r>=5.
    # R1's proof: 2^g2 <= 4 < r, so saving > r needs r ∤ C(4r,k). By Lucas, r|k, so k in {r,2r}.
    # Then v2(C(4r,r)) >= 2 and v2(C(4r,2r)) >= 2, so prime 2 saves nothing.
    # Let's check: for prime r, is it true that the ONLY k with r ∤ C(4r,k) are k=r, 2r?
    print("  Checking R1's Lucas claim for prime r:", flush=True)
    for r in primes_upto(200):
        if r < 5:
            continue
        n = 4 * r
        bad_k = []
        C = n
        for k in range(2, n // 2 + 1):
            C = C * (n - k + 1) // k
            if C % r != 0:  # r ∤ C(n,k)
                bad_k.append(k)
        expected = {r, 2 * r}
        actual = set(bad_k)
        if actual != expected:
            print(f"    r={r}: r∤C at k={sorted(actual)}, expected {sorted(expected)}", flush=True)
    print("  (no output above = Lucas claim verified for primes 5..199)", flush=True)

def attack_B():
    """Compute exact n/f for more primorials and lcm(1..y)."""
    print("\n=== [B] (log log n)^2 conjecture: new data ===", flush=True)
    from r2_engine import nf_dfs, primes_upto as r2_primes

    # Primorials
    print("  Primorials:", flush=True)
    for y in [13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        ps = r2_primes(y)
        n = prod(ps)
        b, S, steps = nf_dfs(n, ps)
        L = log(n)
        r1 = log(b) / log(L)
        r2 = log(b) / (log(L) ** 2)
        print(f"    y={y:3d} logn={L:6.2f} n/f={b:>9d} S={S} logR/loglog={r1:.3f} logR/loglog^2={r2:.3f}", flush=True)

    # lcm(1..y) — non-squarefree, use brute force for small y
    print("  lcm(1..y) via brute force:", flush=True)
    for y in range(2, 20):
        n = 1
        for i in range(2, y + 1):
            n = n * i // gcd(n, i)
        f = f_exact(n)
        L = log(n)
        if L > 1:
            r2 = log(n // f) / (log(L) ** 2)
            print(f"    y={y:3d} n={n:>10d} logn={L:6.2f} n/f={n//f:>7d} logR/loglog^2={r2:.3f}", flush=True)

def attack_C():
    """B3 close-pair co-dominability rate — precise measurement."""
    print("\n=== [C] B3 close-pair rate attack ===", flush=True)
    from r2_engine import codominable_mine, primes_upto as r2_primes

    for y in [29, 37, 43]:
        ps = r2_primes(y)
        rnd = random.Random(42)
        pair_tot = pair_ok = 0
        ratio_buckets = {}
        for _ in range(500):
            S = [p for p in ps if rnd.random() < 0.5]
            if len(S) < 4:
                continue
            n = prod(S)
            Ss = sorted(S)
            for i in range(len(Ss)):
                for j in range(i + 1, len(Ss)):
                    p, q = Ss[i], Ss[j]
                    ratio = q / p
                    bucket = round(ratio * 10) / 10
                    ok, k = codominable_mine(n, (p, q))
                    if bucket not in ratio_buckets:
                        ratio_buckets[bucket] = [0, 0]
                    ratio_buckets[bucket][0] += 1
                    if ok:
                        ratio_buckets[bucket][1] += 1
                    if 1.4 <= ratio <= 1.6:
                        pair_tot += 1
                        if ok:
                            pair_ok += 1
        print(f"  y={y}: close pairs [1.4,1.6]: {pair_ok}/{pair_tot} = {100*pair_ok/max(pair_tot,1):.1f}%", flush=True)
        print(f"    By ratio bucket (ratio: ok/total):", flush=True)
        for b in sorted(ratio_buckets):
            t, o = ratio_buckets[b]
            if t >= 5:
                print(f"      {b:.1f}: {o}/{t} = {100*o/t:.1f}%", flush=True)

def attack_D():
    """L3: Q(n) >= (log n)^A implies f(n) <= n/(log n)^A via k=Q(n)."""
    print("\n=== [D] L3 critical regime attack ===", flush=True)
    # R1's L3: if Q(n) >= (log n)^A, then k=Q(n) gives gcd(n, C(n,Q(n))) = n/Q(n) <= n/(log n)^A.
    # The kicker lemma: for p^a || n with p^a <= n/2, gcd(n, C(n,p^a)) = n/p^a.
    # So f(n) <= n/Q(n). If Q(n) >= (log n)^A, then f(n) <= n/(log n)^A. ✓
    # But wait: we need Q(n) <= n/2 for the kicker to apply!
    # Q(n) is the largest prime POWER dividing n. If n = p^a, then Q(n) = n, and n/2 < Q(n) = n.
    # So the kicker k=Q(n) is NOT in range (1, n/2] when n is a prime power!
    # For n = p^a, Q(n) = p^a = n, and k must be <= n/2. So k=Q(n)=n is invalid.
    # R1's L3 has a HOLE for prime powers!
    print("  Checking: for prime powers n=p^a, is Q(n) <= n/2?", flush=True)
    for p in [2, 3, 5, 7, 11]:
        for a in range(2, 8):
            n = p ** a
            if n > 100000:
                break
            F = factorint(n)
            Q = max(p ** e for p, e in F.items())
            in_range = Q <= n // 2
            f = f_exact(n)
            bound = n // Q if Q <= n // 2 else None
            print(f"    n={n}={p}^{a} Q={Q} Q<=n/2? {in_range} f={f} n/Q={n//Q}", flush=True)
    # The fix: for prime powers, use k = p^(a-1) instead.
    # gcd(p^a, C(p^a, p^(a-1))) = p (since f(p^a) = p).
    # And n/f = p^(a-1) = n/p. So f(n) = p = n/Q(n) * Q(n)/p... hmm.
    # Actually for n=p^a: f(n)=p, n/f = p^(a-1). And Q(n)=p^a=n. So n/Q(n)=1.
    # The bound f(n) <= n/Q(n) gives f(n) <= 1, which is FALSE (f(p^a)=p >= 2).
    # So the bound f(n) <= n/Q(n) is WRONG for prime powers!
    # Wait, let me re-check. R1 says "f(n) <= n/Q(n) where Q(n) is the largest prime power dividing n".
    # For n=p^a: Q(n)=p^a=n, n/Q(n)=1. But f(p^a)=p >= 2. So f(n) <= n/Q(n) is 2 <= 1, FALSE!
    print("\n  CRITICAL: checking f(n) <= n/Q(n) for prime powers:", flush=True)
    for p in [2, 3, 5, 7]:
        for a in range(2, 6):
            n = p ** a
            f = f_exact(n)
            F = factorint(n)
            Q = max(pp ** e for pp, e in F.items())
            bound = n // Q
            ok = f <= bound
            print(f"    n={n}={p}^{a} f={f} Q={Q} n/Q={bound} f<=n/Q? {ok} {'!!! FAIL' if not ok else ''}", flush=True)

def attack_E():
    """Squarefree exact formula on non-squarefree n — should fail."""
    print("\n=== [E] Squarefree formula on non-squarefree n ===", flush=True)
    from codom import nf_squarefree
    # The formula n/f = max{prod S : co-dominable} is claimed for SQUAREFREE n only.
    # For non-squarefree n, partial savings are possible (e.g., save p^1 out of p^2).
    # Test: n = 12 = 2^2 * 3. Squarefree formula would only allow S ⊆ {2,3} with full primes.
    # But actual n/f might involve partial saving of 2.
    for n in [12, 18, 20, 24, 28, 36, 44, 45, 48, 50, 72, 75, 98, 99, 100]:
        F = factorint(n)
        if all(e == 1 for e in F.values()):
            continue  # skip squarefree
        f = f_exact(n)
        R = n // f
        # What does the squarefree engine say?
        try:
            b, S, k = nf_squarefree(n)
        except Exception as ex:
            b = f"ERROR: {ex}"
        print(f"  n={n} fact={F} exact n/f={R} engine(sqfree)={b}", flush=True)

def attack_F():
    """Search for counterexamples to Conjecture 700c+(i): log(n/f) >= c*(log log n)^2."""
    print("\n=== [F] Counterexample search for 700c+(i) ===", flush=True)
    from r2_engine import nf_dfs, primes_upto as r2_primes
    # Search over random squarefree n with many prime factors.
    # Look for n/f unusually SMALL relative to (log log n)^2.
    rnd = random.Random(12345)
    worst = []
    for _ in range(2000):
        y = rnd.choice([23, 29, 31, 37])
        ps = r2_primes(y)
        S = [p for p in ps if rnd.random() < 0.5]
        if len(S) < 3:
            continue
        n = prod(S)
        if n < 100:
            continue
        b, Sbest, steps = nf_dfs(n, sorted(S))
        L = log(n)
        if L <= 1:
            continue
        ratio = log(b) / (log(L) ** 2)
        worst.append((ratio, n, sorted(S), b))
    worst.sort()
    print(f"  Lowest log(n/f)/(log log n)^2 ratios among {len(worst)} random subsets:", flush=True)
    for r, n, S, b in worst[:10]:
        print(f"    ratio={r:.3f} n={n} n/f={b} primes={S}", flush=True)
    # Also check: are there n where n/f is surprisingly small (like n/f < log n)?
    print("  Checking if n/f can be < log n (would violate even A=1):", flush=True)
    small = [(r, n, S, b) for r, n, S, b in worst if b < log(n)]
    if small:
        for r, n, S, b in small[:5]:
            print(f"    !!! n={n} n/f={b} < log n={log(n):.1f} primes={S}", flush=True)
    else:
        print("    None found (good for A=1)", flush=True)

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "A"):
        attack_A()
    if which in ("all", "B"):
        attack_B()
    if which in ("all", "C"):
        attack_C()
    if which in ("all", "D"):
        attack_D()
    if which in ("all", "E"):
        attack_E()
    if which in ("all", "F"):
        attack_F()
