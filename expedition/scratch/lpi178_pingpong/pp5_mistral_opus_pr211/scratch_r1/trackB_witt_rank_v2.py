#!/usr/bin/env python3
"""
Track B: F_p-rank scaling probe for the Witt / jet-elimination linear system.

Simplified approach:
1. Count monomials (unknowns) and conditions exactly for small p, l.
2. For very small cases, build the actual matrix mod p and compute rank.
3. Extrapolate scaling behavior.

Key parameters from abc-lean AuxiliaryPolynomial.lean:
  m = 2^l, A = p^m, B = 512*A, D = 512*(l+3), M = D+2900
  g = (l+3)*B = 512*(l+3)*p^m
  unknowns: monomials of weight < g + 2640*A
  conditions per centre: monomials of weight <= g + 256*A
  weight of x_j = p^j
"""
import math
import sys

sys.set_int_max_str_digits(100000)

def count_monomials_fast(bound, m, p):
    """Count monomials (e_0,...,e_m) with sum e_j * p^j < bound.
    Uses DP: dp[w] = number of ways to achieve weight w using coordinates 0..idx.
    """
    # weights: w_j = p^j for j=0..m
    weights = [p ** j for j in range(m + 1)]
    
    # dp[w] = count of monomials with exact weight w
    max_w = bound - 1
    if max_w < 0:
        return 0
    
    dp = [0] * (max_w + 1)
    dp[0] = 1
    
    for w_j in weights:
        new_dp = [0] * (max_w + 1)
        for w in range(max_w + 1):
            if dp[w] == 0:
                continue
            e = 0
            while w + e * w_j <= max_w:
                new_dp[w + e * w_j] += dp[w]
                e += 1
        dp = new_dp
    
    return sum(dp)

def count_monomials_recursive(bound, m, p):
    """Count monomials (e_0,...,e_m) with sum e_j * p^j < bound. Recursive."""
    count = 0
    def rec(idx, remaining):
        nonlocal count
        if idx > m:
            count += 1
            return
        w = p ** idx
        max_e = (remaining - 1) // w if remaining > 0 else -1
        for e in range(max_e + 1):
            rec(idx + 1, remaining - e * w)
    rec(0, bound)
    return count

def probe_scaling():
    """Probe how unknowns/conditions scale with l for various p."""
    print("=== Track B: Scaling probe ===")
    print()
    print(f"{'p':>3} {'l':>3} {'m=2^l':>6} {'log2(A)':>8} {'log2(unk)':>10} {'log2(cond)':>10} {'unk/cond':>10}")
    print("-" * 70)
    
    for p in [2, 3, 5, 7]:
        for l in range(0, 8):
            m = 2 ** l
            A = p ** m
            D = 512 * (l + 3)
            M = D + 2900
            B = 512 * A
            g = (l + 3) * B
            
            weight_unk = g + 2640 * A
            weight_cond = g + 256 * A + 1
            
            # For large m, exact counting is too slow. Use log approximation.
            if m <= 3:
                n_unk = count_monomials_recursive(weight_unk, m, p)
                n_cond = count_monomials_recursive(weight_cond, m, p)
                log_unk = math.log2(n_unk) if n_unk > 0 else 0
                log_cond = math.log2(n_cond) if n_cond > 0 else 0
                ratio = n_unk / max(1, n_cond)
                print(f"{p:>3} {l:>3} {m:>6} {m*math.log2(p):>8.1f} {log_unk:>10.1f} {log_cond:>10.1f} {ratio:>10.4f}")
            else:
                # Approximate: the count is dominated by the highest-weight coordinates.
                # log2(count) ≈ sum_{j=0}^m log2(weight_bound / p^j + 1)
                # ≈ sum_{j=0}^m log2(weight_bound) - j*log2(p)
                # = (m+1)*log2(weight_bound) - log2(p)*m*(m+1)/2
                lb = math.log2(weight_unk)
                lc = math.log2(weight_cond)
                log_p = math.log2(p)
                approx_unk = (m + 1) * lb - log_p * m * (m + 1) / 2
                approx_cond = (m + 1) * lc - log_p * m * (m + 1) / 2
                print(f"{p:>3} {l:>3} {m:>6} {m*log_p:>8.1f} {approx_unk:>10.1f} {approx_cond:>10.1f} {'~1':>10} (approx)")
    
    print()
    print("=== Analysis ===")
    print("log2(unknowns) ≈ (m+1)*log2(W) - log2(p)*m*(m+1)/2")
    print("where m = 2^l, W ≈ p^m * poly(l)")
    print("So log2(W) ≈ m*log2(p) + log2(poly(l))")
    print("log2(unknowns) ≈ (m+1)*(m*log2(p) + O(log l)) - log2(p)*m*(m+1)/2")
    print("               ≈ log2(p)*m*(m+1)/2 + O(m*log l)")
    print("               ≈ log2(p) * 2^l * (2^l+1) / 2")
    print("               ≈ log2(p) * 4^l / 2  (DOUBLE EXPONENTIAL in l!)")
    print()
    print("The number of unknowns AND conditions both scale as ~p^(4^l/2).")
    print("The rank is at most min(unknowns, conditions).")
    print("Question: does rank achieve this bound, or collapse?")

def exact_rank_tiny(p, m, weight_bound):
    """Compute exact F_p rank for very small parameters.
    
    Instead of full Witt addition, we use a simpler model:
    The matrix maps coefficients of P to coefficients of P(1+x) mod low-weight terms.
    
    For the centre c=0: P(0+x) = P(x), so conditions just kill low-weight monomials.
    For the centre c=1: P(1+x) where 1 = (1,0,...,0) as Witt vector.
    
    In characteristic p, the Witt addition (1+x)_j can be computed using
    the fact that the ghost map mod p gives: w_j(1+x) = w_j(1) + w_j(x) = 1 + x_0^{p^j}.
    But w_j(y) = y_0^{p^j} mod p (since p^i = 0 for i>=1).
    So (1+x)_0^{p^j} = 1 + x_0^{p^j} mod p.
    This means (1+x)_0 = 1 + x_0 (taking p^j-th roots, which are unique in char p).
    
    For j >= 1, the ghost map doesn't determine (1+x)_j mod p because
    w_j only sees the 0-th component mod p.
    
    So we need the full universal formulas. Let me compute them by
    working over Z/p^k for sufficient k and then reducing.
    
    Actually, the simplest correct approach: use the known explicit formulas
    for Witt addition in characteristic p.
    
    S_0(x,y) = x_0 + y_0
    S_1(x,y) = x_1 + y_1 + sum_{i=1}^{p-1} (1/p * binom(p,i)) * x_0^i * y_0^{p-i}
    where 1/p * binom(p,i) = binom(p-1,i-1)/i, computed mod p.
    
    For higher j, it's more complex. Let me just handle m=0,1 (i.e., l=0).
    """
    print(f"\n=== Exact rank: p={p}, m={m}, weight_bound={weight_bound} ===")
    
    if m > 1:
        print(f"  m={m} too large for exact computation, skipping")
        return
    
    # Enumerate monomials in x_0,...,x_m with weight < weight_bound
    monomials = []
    def gen(idx, w, exps):
        if idx > m:
            monomials.append(tuple(exps))
            return
        wj = p ** idx
        max_e = (weight_bound - 1 - w) // wj
        for e in range(max_e + 1):
            exps.append(e)
            gen(idx + 1, w + e * wj, exps)
            exps.pop()
    gen(0, 0, [])
    
    n = len(monomials)
    print(f"  {n} monomials (unknowns)")
    
    if n == 0 or n > 500:
        print(f"  Skipping (n={n})")
        return
    
    # Build the matrix for centre c=1.
    # For m=0: only x_0. (1+x)_0 = 1 + x_0.
    # P(1+x) = sum c_e * (1+x_0)^e
    # Coefficient of x_0^k in (1+x_0)^e = binom(e, k)
    # 
    # For m=1: x_0, x_1. (1+x)_0 = 1+x_0, (1+x)_1 = x_1 + S_1(1,x_0)
    # S_1(1,x_0) = sum_{i=1}^{p-1} c_i * x_0^{p-i} where c_i = binom(p,i)/p mod p
    
    if m == 0:
        # Matrix: rows = output monomials x_0^k, cols = input monomials x_0^e
        # Entry [k, e] = binom(e, k) mod p
        max_e = max(m[0] for m in monomials)
        n_rows = max_e + 1
        n_cols = n
        matrix = [[0] * n_cols for _ in range(n_rows)]
        for j, m_exp in enumerate(monomials):
            e = m_exp[0]
            for k in range(e + 1):
                matrix[k][j] = math.comb(e, k) % p
    else:  # m == 1
        # (1+x)_0 = 1 + x_0
        # (1+x)_1 = x_1 + sum_{i=1}^{p-1} c_i * x_0^{p-i}
        # where c_i = binom(p,i) // p mod p (since binom(p,i) is divisible by p)
        
        # Compute c_i mod p
        c_coeffs = {}
        for i in range(1, p):
            binom = math.comb(p, i)
            assert binom % p == 0
            c_coeffs[i] = (binom // p) % p
        
        # For each input monomial x_0^{e0} * x_1^{e1}:
        # (1+x_0)^{e0} * (x_1 + S_1)^{e1}
        # = (1+x_0)^{e0} * sum_{k=0}^{e1} binom(e1,k) * x_1^k * S_1^{e1-k}
        # 
        # S_1 = sum_{i=1}^{p-1} c_i * x_0^{p-i}
        # S_1^t = (sum c_i * x_0^{p-i})^t
        
        # This is getting complex. Let me just compute polynomial multiplication mod p.
        
        # Represent polynomials as dict: (e0, e1) -> coeff mod p
        def poly_mul(p1, p2):
            result = {}
            for (a0, a1), c1 in p1.items():
                for (b0, b1), c2 in p2.items():
                    key = (a0 + b0, a1 + b1)
                    result[key] = (result.get(key, 0) + c1 * c2) % p
            return {k: v for k, v in result.items() if v != 0}
        
        def poly_pow(poly, e):
            result = {(0, 0): 1}
            for _ in range(e):
                result = poly_mul(result, poly)
            return result
        
        # (1+x)_0 = 1 + x_0 = {(0,0):1, (1,0):1}
        S0 = {(0, 0): 1, (1, 0): 1}
        
        # (1+x)_1 = x_1 + S_1 where S_1 = sum_{i=1}^{p-1} c_i * x_0^{p-i}
        S1 = {(0, 1): 1}  # x_1 term
        for i in range(1, p):
            if c_coeffs[i] != 0:
                S1[(p - i, 0)] = c_coeffs[i]
        
        # Build matrix
        all_outputs = set()
        columns = []
        for m_exp in monomials:
            e0, e1 = m_exp
            # Compute S0^{e0} * S1^{e1}
            result = poly_mul(poly_pow(S0, e0), poly_pow(S1, e1))
            columns.append(result)
            all_outputs.update(result.keys())
        
        output_list = sorted(all_outputs)
        n_rows = len(output_list)
        n_cols = n
        row_idx = {mn: i for i, mn in enumerate(output_list)}
        matrix = [[0] * n_cols for _ in range(n_rows)]
        for j, col in enumerate(columns):
            for mn, c in col.items():
                matrix[row_idx[mn]][j] = c
    
    print(f"  Matrix: {n_rows} rows x {n_cols} cols")
    
    # Gaussian elimination mod p
    rank = 0
    row = 0
    col = 0
    mat = [r[:] for r in matrix]
    while row < n_rows and col < n_cols:
        pivot = None
        for r in range(row, n_rows):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            col += 1
            continue
        mat[row], mat[pivot] = mat[pivot], mat[row]
        inv = pow(mat[row][col], -1, p)
        for r in range(n_rows):
            if r != row and mat[r][col] % p != 0:
                factor = mat[r][col] * inv % p
                for c in range(col, n_cols):
                    mat[r][c] = (mat[r][c] - factor * mat[row][c]) % p
        rank += 1
        row += 1
        col += 1
    
    print(f"  Rank = {rank} / min({n_rows}, {n_cols}) = {min(n_rows, n_cols)}")
    print(f"  Rank deficit: {min(n_rows, n_cols) - rank}")
    print(f"  Rank/n_cols = {rank/n_cols:.4f}")
    return rank, n_rows, n_cols

if __name__ == "__main__":
    probe_scaling()
    
    print("\n\n=== Exact rank for tiny cases ===")
    for p in [2, 3, 5]:
        for m in [0, 1]:
            for wb in range(1, min(15, p**(m+1) + 5)):
                exact_rank_tiny(p, m, wb)
