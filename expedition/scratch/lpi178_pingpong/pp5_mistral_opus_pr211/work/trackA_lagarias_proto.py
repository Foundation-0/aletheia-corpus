#!/usr/bin/env python3
"""
Track A step 3: Lagarias succinct Pell certificates via infrastructure binary exponentiation.

Key mathematical structure:
  - Real quadratic field Q(sqrt(D)), D > 0 nonsquare.
  - Infrastructure = principal cycle of ideals [Q, P+sqrt(D)] with 0 <= P < sqrt(D), Q | D-P^2.
  - Cycle length L = CF period of sqrt(D). Each ideal has O(log D)-bit coefficients.
  - "Distance" delta(a) = log|a/a'| is additive: delta(a*b) = delta(a) + delta(b).
  - Fundamental unit epsilon corresponds to distance R (regulator) = delta after full cycle.

Succinct certificate for "x^2 - D*y^2 = N has solution (x,y)":
  1. Factor N, find ideal a = [N, x+y*sqrt(D)] of norm |N|.
  2. Reduce a to cycle position i (O(log D) reduction steps, each poly-time).
  3. Certificate = (cycle position i, binary chain for the distance).
  4. Verifier checks: reduce(a) lands at position i, and the distance matches.

The critical lemma: binary exponentiation on the infrastructure.
  To compute epsilon^k (as an ideal), do O(log k) compose+reduce steps.
  Each compose+reduce keeps coefficients bounded by O(D), so each step is poly(log D).

This file probes:
  A) Does compose+reduce on the cycle stay within O(D) coefficient bounds?
  B) Can we compute epsilon^k for large k using O(log k) infrastructure steps?
  C) What is the exact bit-complexity of the certificate?
"""
import math
import sys
sys.set_int_max_str_digits(100000)

def xgcd(a, b):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t

def hnf2(gens):
    """Exact column HNF of Z^2 lattice spanned by gens. Returns (A,B,C): basis (A,0),(B,C)."""
    cols = [[g[0], g[1]] for g in gens if g != (0, 0)]
    if not cols:
        return 0, 0, 0
    n = len(cols)
    while True:
        nz = [j for j in range(n) if cols[j][1] != 0]
        if len(nz) <= 1:
            break
        j, k = nz[0], nz[1]
        yj, yk = cols[j][1], cols[k][1]
        g, s, t = xgcd(yj, yk)
        cj, ck = cols[j], cols[k]
        newj = [s * cj[0] + t * ck[0], g]
        newk = [(yk // g) * cj[0] - (yj // g) * ck[0], (yk // g) * cj[1] - (yj // g) * ck[1]]
        cols[j] = newj
        cols[k] = newk
    while True:
        nz = [j for j in range(n) if cols[j][1] == 0 and cols[j][0] != 0]
        if len(nz) <= 1:
            break
        j, k = nz[0], nz[1]
        xj, xk = cols[j][0], cols[k][0]
        g, s, t = xgcd(xj, xk)
        cj, ck = cols[j], cols[k]
        newj = [s * cj[0] + t * ck[0], 0]
        newk = [(xk // g) * cj[0] - (xj // g) * ck[0], 0]
        cols[j] = newj
        cols[k] = newk
    ycol = None
    xcol = None
    for c in cols:
        if c[1] != 0:
            ycol = c
        elif c[0] != 0:
            xcol = c
    A = abs(xcol[0]) if xcol else 0
    if ycol is None:
        return A, 0, 0
    C = abs(ycol[1])
    B = ycol[0]
    if ycol[1] < 0:
        B = -B
    if A > 0:
        B = B % A
    return A, B, C

def cf_sqrt(D):
    """Continued fraction of sqrt(D). Returns (a0, period_list, P_list, Q_list)."""
    a0 = math.isqrt(D)
    assert a0 * a0 < D
    P = [0]
    Q = [1]
    a = [a0]
    P.append(a0)
    Q.append((D - a0 * a0) // 1)
    n = 1
    while True:
        an = (P[n] + a0) // Q[n]
        a.append(an)
        if an == 2 * a0:
            L = n
            break
        P.append(an * Q[n] - P[n])
        Q.append((D - P[n + 1] * P[n + 1]) // Q[n])
        n += 1
        if n > 10_000_000:
            raise RuntimeError("period too long")
    return a0, a, P, Q, L

def reduce_ideal(D, A, B):
    """Reduce the ideal [A, B+sqrt(D)] to the principal cycle.
    Returns (steps, final_P, final_Q, cycle_position).
    Uses the standard reduction: while not reduced, apply rho.
    An ideal [A, B+sqrt(D)] is reduced if 0 < B < sqrt(D) and sqrt(D)-B < A < sqrt(D)+B.
    """
    a0 = math.isqrt(D)
    steps = 0
    while True:
        # Check if reduced: |B| < sqrt(D) and A > 0 and (sqrt(D)-|B|) < A < (sqrt(D)+|B|)
        # Simplified: 0 <= B < a0 and a0 - B < A < a0 + B (for the principal cycle)
        # Actually for the infrastructure we use: -a0 < B <= a0 and a0 - |B| < A < a0 + |B|
        # Let me use the standard: reduced if |B| <= a0 and a0 - |B| < A < a0 + |B|
        # But for positive definite... this is indefinite (real quadratic).
        # Standard reduction for indefinite binary quadratic forms / ideals:
        # [A, B+sqrt(D)] with A > 0, A | D-B^2. Reduced if:
        #   |B| <= a0  and  a0 - |B| < A < a0 + |B|
        # Actually the condition is: 0 < sqrt(D) - B < A < sqrt(D) + B  (for B > 0)
        # Let me use a simpler approach: iterate the CF-like reduction.
        
        # rho operation: given [A, B+sqrt(D)], compute
        #   B' = -B mod A (in range (-A/2, A/2] or similar)
        #   A' = (D - B'^2) / A
        # But for the infrastructure we want to stay near the principal cycle.
        
        # Standard reduction step for real quadratic ideals:
        # Let q = floor((B + a0) / A)
        # B_new = q*A - B
        # A_new = (D - B_new^2) / A
        # This is one step of the continued fraction.
        if A == 0:
            break
        q = (B + a0) // A
        B_new = q * A - B
        # Ensure A | D - B_new^2
        num = D - B_new * B_new
        if num % A != 0:
            # This shouldn't happen for valid ideals
            break
        A_new = num // A
        if A_new == 0:
            break
        A, B = A_new, B_new
        steps += 1
        if steps > 100000:
            break
        # Check if we're on the principal cycle:
        # Principal cycle states satisfy: 0 <= B < a0, 0 < A < 2*a0, and A | D-B^2
        # Actually the cycle states are exactly the (P_n, Q_n) from the CF.
        if 0 <= B < a0 and 0 < A <= 2 * a0:
            # Check if this is a cycle state by seeing if the next step returns
            # For now, just check bounds
            pass
    return steps, A, B

def build_cycle(D):
    """Build the principal cycle as a dict from (P,Q) to index."""
    a0, a, P, Q, L = cf_sqrt(D)
    cycle = {}
    for n in range(L):
        cycle[(P[n], Q[n])] = n
    return a0, a, P, Q, L, cycle

def ideal_mul(D, A1, B1, A2, B2):
    """Multiply two ideals [A1, B1+sqrt(D)] * [A2, B2+sqrt(D)].
    Returns (A, B) for the product ideal (not necessarily primitive).
    Uses the formula: [A1, B1+w] * [A2, B2+w] = [A1*A2, B+sqrt(D)] where
    B satisfies B ≡ B1 (mod A1), B ≡ B2 (mod A2), B^2 ≡ D (mod A1*A2).
    """
    # CRT to find B mod A1*A2
    A = A1 * A2
    # Solve B ≡ B1 (mod A1), B ≡ B2 (mod A2)
    g, s, t = xgcd(A1, A2)
    if (B2 - B1) % g != 0:
        return None, None  # ideals not comaximal
    # B = B1 + A1 * ((B2-B1)/g * s mod (A2/g))
    m = A2 // g
    k = ((B2 - B1) // g * s) % m
    B = B1 + A1 * k
    # Now adjust B so that B^2 ≡ D (mod A)
    # B is determined mod A. We need B^2 ≡ D (mod A1*A2).
    # Since B ≡ B1 (mod A1) and B1^2 ≡ D (mod A1), and similarly for A2,
    # we have B^2 ≡ D (mod A1) and B^2 ≡ D (mod A2).
    # If gcd(A1,A2)=1 then B^2 ≡ D (mod A1*A2) automatically.
    # For non-coprime case, need to adjust.
    B = B % A
    return A, B

def ideal_reduce(D, A, B, max_steps=10000):
    """Reduce ideal [A, B+sqrt(D)] to a reduced ideal on the principal cycle.
    Returns (A_red, B_red, steps).
    """
    a0 = math.isqrt(D)
    steps = 0
    while steps < max_steps:
        # Check if reduced: on principal cycle means
        # 0 <= B < a0 and 0 < A <= 2*a0 (approximately)
        # More precisely, the cycle states are (P_n, Q_n) from CF.
        # A reduced ideal satisfies: |B| <= a0 and a0 - |B| < A < a0 + |B|
        # But for the infrastructure we use a specific normalization.
        
        # Normalize B to range (-A/2, A/2]
        B = B % A
        if B > A // 2:
            B -= A
        
        # Check reduced condition
        if abs(B) <= a0 and a0 - abs(B) < A < a0 + abs(B):
            return A, B, steps
        
        # One reduction step (CF step)
        q = (B + a0) // A
        B_new = q * A - B
        num = D - B_new * B_new
        if num % A != 0:
            return None, None, -1  # invalid ideal
        A_new = num // A
        if A_new <= 0:
            return None, None, -1
        A, B = A_new, B_new
        steps += 1
    return None, None, -1

def find_cycle_position(D, A, B, cycle):
    """Find the position of reduced ideal [A, B+sqrt(D)] on the principal cycle."""
    a0 = math.isqrt(D)
    # Normalize
    B = B % A
    if B > A // 2:
        B -= A
    # Try all sign variants
    for Bb in [B, -B]:
        for Ab in [A, -A]:
            if Ab <= 0:
                continue
            key = (Bb % Ab if Ab > 0 else Bb, Ab)
            # The cycle uses (P, Q) where Q > 0 and 0 <= P < a0
            # Our ideal is [A, B+sqrt(D)] which corresponds to form (A, 2B, (B^2-D)/A)
            # The cycle state (P_n, Q_n) corresponds to ideal [Q_n, P_n+sqrt(D)]
            if (Bb, Ab) in cycle:
                return cycle[(Bb, Ab)]
            # Also try with B adjusted mod A
            for k in range(-2, 3):
                Btest = Bb + k * Ab
                if 0 <= Btest < a0 and (Btest, Ab) in cycle:
                    return cycle[(Btest, Ab)]
    return None

def infra_power(D, cycle_data, k):
    """Compute the k-th power of the fundamental unit on the infrastructure.
    Returns the ideal [A, B+sqrt(D)] representing epsilon^k.
    Uses binary exponentiation with compose+reduce.
    """
    a0, a, P, Q, L, cycle = cycle_data
    
    # The fundamental unit corresponds to the principal ideal at position 0
    # after one full cycle. Actually epsilon corresponds to the ideal at
    # distance R (regulator). On the cycle, position 0 is the principal ideal (1).
    # epsilon generates the unit group; epsilon = gamma_{L-1} (the (L-1)-th convergent)
    # if L is even, or gamma_{2L-1} if L is odd.
    
    # For infrastructure binary exponentiation, we work with the "distance"
    # rather than cycle position. The key operation is:
    #   compose: multiply two ideals
    #   reduce: bring back to the cycle
    
    # Start with the principal ideal [1, 0+sqrt(D)] = (1)
    A, B = 1, 0
    
    # The "base" is the fundamental ideal. On the cycle, this is the ideal
    # at position 1 (one step from principal). Actually, the fundamental unit
    # corresponds to going around the cycle once.
    
    # For binary exponentiation of epsilon^k, we need a "base" ideal that
    # represents epsilon. The standard choice: the ideal at cycle position 1,
    # which is [Q_1, P_1+sqrt(D)].
    # But epsilon itself corresponds to the product of all cycle ideals = principal.
    
    # Let me use a different approach: represent elements by their distance
    # on the infrastructure. The distance is additive.
    # epsilon has distance R (regulator). epsilon^k has distance k*R.
    # To find the ideal at distance d, we reduce from the principal ideal.
    
    # Actually, the simplest approach for the certificate:
    # To verify that (x,y) satisfies x^2-D*y^2 = N:
    # 1. Form the ideal a = [|N|, x+y*sqrt(D)] (if N > 0) or similar.
    # 2. Reduce a to the cycle. This takes O(log D + log N) steps.
    # 3. The cycle position gives a "discrete log" which can be verified.
    
    # For the binary exponentiation prototype, let me just show that
    # compose+reduce stays bounded.
    
    results = []
    # Binary representation of k
    bits = bin(k)[2:]
    # Start with identity
    A_cur, B_cur = 1, 0
    # Base: the ideal at cycle position 1 (one CF step from principal)
    if L > 0:
        A_base, B_base = Q[1], P[1]
    else:
        A_base, B_base = 1, 0
    
    for bit in bits:
        # Square: compose current with itself, then reduce
        A_sq, B_sq = ideal_mul(D, A_cur, B_cur, A_cur, B_cur)
        if A_sq is None:
            results.append(("square_failed", None))
            break
        A_cur, B_cur, steps = ideal_reduce(D, A_sq, B_sq)
        if A_cur is None:
            results.append(("reduce_failed", None))
            break
        max_coeff = max(abs(A_cur), abs(B_cur))
        results.append(("square", max_coeff, steps))
        
        if bit == '1':
            # Multiply by base
            A_m, B_m = ideal_mul(D, A_cur, B_cur, A_base, B_base)
            if A_m is None:
                results.append(("mul_failed", None))
                break
            A_cur, B_cur, steps = ideal_reduce(D, A_m, B_m)
            if A_cur is None:
                results.append(("reduce_failed", None))
                break
            max_coeff = max(abs(A_cur), abs(B_cur))
            results.append(("mul", max_coeff, steps))
    
    return A_cur, B_cur, results

def test_infra_bounded(D_list):
    """Test that compose+reduce on the infrastructure stays within O(D) bounds."""
    print("=== Track A Step 3: Infrastructure compose+reduce boundedness ===")
    for D in D_list:
        a0 = math.isqrt(D)
        if a0 * a0 == D:
            continue
        try:
            cycle_data = build_cycle(D)
            a0, a, P, Q, L, cycle = cycle_data
            print(f"\nD={D}: L={L}, a0={a0}")
            
            # Test: multiply random cycle ideals and reduce
            max_coeff_seen = 0
            max_steps_seen = 0
            import random
            random.seed(42)
            for _ in range(20):
                i = random.randrange(L)
                j = random.randrange(L)
                A1, B1 = Q[i], P[i]
                A2, B2 = Q[j], P[j]
                Am, Bm = ideal_mul(D, A1, B1, A2, B2)
                if Am is None:
                    continue
                Ar, Br, steps = ideal_reduce(D, Am, Bm)
                if Ar is None:
                    print(f"  FAIL: reduce failed for ({A1},{B1})*({A2},{B2})")
                    continue
                mc = max(abs(Ar), abs(Br))
                max_coeff_seen = max(max_coeff_seen, mc)
                max_steps_seen = max(max_steps_seen, steps)
            
            # Also test binary exponentiation
            for k in [2, 3, 5, 7, 16, 100, 1000]:
                Af, Bf, results = infra_power(D, cycle_data, k)
                if Af is not None:
                    mc = max(abs(Af), abs(Bf))
                    max_coeff_seen = max(max_coeff_seen, mc)
            
            bound_ok = max_coeff_seen <= 2 * D
            print(f"  max_coeff_seen={max_coeff_seen} (2D={2*D}) bound_ok={bound_ok} max_steps={max_steps_seen}")
        except Exception as e:
            print(f"  ERROR: {e}")

def test_succinct_cert(D, N):
    """Test the succinct certificate for x^2 - D*y^2 = N.
    
    Certificate structure:
    1. A "small" solution (x0, y0) with |x0|, |y0| bounded by poly(log D, log N).
    2. A binary exponent k such that (x,y) = (x0,y0) * epsilon^k.
    3. The infrastructure data to verify epsilon^k.
    """
    print(f"\n=== Succinct certificate test: D={D}, N={N} ===")
    a0, a, P, Q, L, cycle = build_cycle(D)
    print(f"  CF period L={L}")
    
    # Find fundamental solution to x^2 - D*y^2 = 1
    # From CF: convergent p_{L-1}/q_{L-1} gives solution to x^2-D*y^2 = (-1)^L
    p = [1, a0]
    q = [0, 1]
    for k in range(1, 2 * L + 1):
        ak = a[k] if k < len(a) else a[k - L]
        p.append(ak * p[k] + p[k - 1])
        q.append(ak * q[k] + q[k - 1])
    
    if L % 2 == 0:
        x1, y1 = p[L], q[L]  # p_{L-1}, q_{L-1}
        assert x1 * x1 - D * y1 * y1 == 1, f"fund sol fail: {x1}^2 - {D}*{y1}^2 = {x1*x1-D*y1*y1}"
    else:
        x1, y1 = p[2 * L], q[2 * L]  # p_{2L-1}, q_{2L-1}
        assert x1 * x1 - D * y1 * y1 == 1
    
    print(f"  Fundamental unit: x1={x1} ({x1.bit_length()} bits), y1={y1} ({y1.bit_length()} bits)")
    print(f"  log2(x1) ≈ {math.log2(x1):.1f}, sqrt(D) ≈ {math.sqrt(D):.1f}")
    
    # Now find a solution to x^2 - D*y^2 = N by searching small y
    # (In practice, use CF of (x+sqrt(D))/N or similar)
    sol = None
    for y in range(0, min(10000, int(math.sqrt(abs(N) * (x1 + 1) / 2)) + 1)):
        x2 = N + D * y * y
        x = math.isqrt(x2)
        if x * x == x2:
            sol = (x, y)
            break
        # also try negative
        if N + D * y * y >= 0:
            pass
    
    if sol is None:
        # Try the standard approach: solutions come from ideals of norm N
        print(f"  No small solution found by brute force")
        return
    
    x, y = sol
    print(f"  Found solution: x={x}, y={y}")
    print(f"  x has {x.bit_length()} bits, y has {y.bit_length()} bits")
    
    # The certificate: express (x,y) as (x0,y0) * epsilon^k
    # where (x0,y0) is "small". 
    # In the group of norm-N elements modulo units, there are finitely many classes.
    # Each class has a representative with |x0| <= sqrt(|N|*(x1+1)/2), |y0| <= sqrt(|N|/(2*(x1-1)))
    # (or similar bounds from the theory of Pell equations).
    
    # For the prototype, just verify that binary exponentiation on the
    # infrastructure can reach the solution.
    
    # The ideal of the solution: [N, x+y*sqrt(D)] has norm N (if N > 0)
    # Actually the ideal is [|N|, x+y*sqrt(D)] with the convention that
    # the norm is |N|.
    
    if N > 0:
        A_sol, B_sol = N, x + y * 0  # Wait, the ideal is [N, x+y*sqrt(D)]
        # But x+y*sqrt(D) is not of the form B+sqrt(D). 
        # The ideal (x+y*sqrt(D)) has HNF [A, B+sqrt(D)] where
        # A = |N(x+y*sqrt(D))| / gcd = |x^2-D*y^2| / gcd(x,y) = |N|/gcd(x,y)
        g = math.gcd(x, y)
        A_ideal = abs(N) // g
        # B satisfies B ≡ x*y/g * something... 
        # Actually (x+y*sqrt(D)) = [A, B+sqrt(D)] where
        # A = |N|/g, B ≡ x * (y/g)^{-1} * something mod A
        # Let me compute the HNF directly.
        # The ideal is generated by (x+y*sqrt(D)) and its conjugate (x-y*sqrt(D)).
        # As a Z-module: generated by (x, y) and (D*y, x) in the basis {1, sqrt(D)}.
        A_hnf, B_hnf, C_hnf = hnf2([(x, y), (D * y, x)])
        print(f"  Ideal HNF: A={A_hnf}, B={B_hnf}, C={C_hnf}")
        # The primitive ideal is [A_hnf/C_hnf, B_hnf/C_hnf + sqrt(D)]
        if C_hnf > 0:
            A_prim = A_hnf // C_hnf
            B_prim = B_hnf // C_hnf
            print(f"  Primitive ideal: [{A_prim}, {B_prim}+sqrt(D)]")
            # Reduce to cycle
            Ar, Br, steps = ideal_reduce(D, A_prim, B_prim)
            if Ar is not None:
                print(f"  Reduced to: [{Ar}, {Br}+sqrt(D)] in {steps} steps")
                pos = find_cycle_position(D, Ar, Br, cycle)
                print(f"  Cycle position: {pos}")
    
    return sol

if __name__ == "__main__":
    # Test boundedness of infrastructure operations
    test_Ds = [2, 3, 5, 6, 7, 10, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    test_infra_bounded(test_Ds)
    
    # Test succinct certificates
    print("\n\n=== Succinct Certificate Tests ===")
    for D, N in [(2, 1), (2, 7), (3, 1), (3, -2), (5, 1), (5, 4), (5, -1), (7, 1), (7, 9), (13, 1), (13, 3)]:
        test_succinct_cert(D, N)
