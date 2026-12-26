#!/usr/bin/env python3
"""
Track B: F_p-rank scaling probe for the Witt / jet-elimination linear system.

Fast version: uses analytical formulas for counts, exact rank only for tiny cases.
"""
import math
import sys

sys.set_int_max_str_digits(100000)

def count_monomials_dp(bound, m, p):
    """Count monomials (e_0,...,e_m) with sum e_j * p^j < bound. DP approach."""
    weights = [p ** j for j in range(m + 1)]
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

def log_approx_count(bound, m, p):
    """Approximate log2 of monomial count using the dominant term."""
    if bound <= 0:
        return 0.0
    log_p = math.log2(p)
    log_bound = math.log2(bound)
    # log2(count) ≈ sum_{j=0}^m log2(bound / p^j + 1)
    # For large bound/p^j, this is ≈ log2(bound) - j*log2(p)
    total = 0.0
    for j in range(m + 1):
        ratio = bound / (p ** j)
        if ratio >= 1:
            total += math.log2(ratio + 1)
    return total

def probe_scaling():
    print("=== Track B: Scaling probe ===")
    print()
    print(f"{'p':>3} {'l':>3} {'m':>4} {'log2A':>7} {'log2unk':>9} {'log2cond':>9} {'unk/cond':>9} {'source':>8}")
    print("-" * 70)
    
    for p in [2, 3, 5, 7]:
        for l in range(0, 10):
            m = 2 ** l
            A = p ** m
            D = 512 * (l + 3)
            M = D + 2900
            B = 512 * A
            g = (l + 3) * B
            
            weight_unk = g + 2640 * A
            weight_cond = g + 256 * A + 1
            
            log_p = math.log2(p)
            logA = m * log_p
            
            if m <= 2 and weight_unk <= 50000:
                n_unk = count_monomials_dp(weight_unk, m, p)
                n_cond = count_monomials_dp(weight_cond, m, p)
                lu = math.log2(n_unk) if n_unk > 0 else 0
                lc = math.log2(n_cond) if n_cond > 0 else 0
                ratio = n_unk / max(1, n_cond)
                src = "exact"
            else:
                lu = log_approx_count(weight_unk, m, p)
                lc = log_approx_count(weight_cond, m, p)
                ratio = 2 ** (lu - lc) if lu > lc else 1.0
                src = "approx"
            
            print(f"{p:>3} {l:>3} {m:>4} {logA:>7.1f} {lu:>9.1f} {lc:>9.1f} {ratio:>9.4f} {src:>8}")
    
    print()
    print("=== Key observation ===")
    print("log2(unknowns) ≈ log2(p) * m * (m+1) / 2  where m = 2^l")
    print("              ≈ log2(p) * 4^l / 2")
    print("This is DOUBLE-EXPONENTIAL in l.")
    print()
    print("The abc-lean threshold has:")
    print("  sizeBound = B.bound^(2m+7) where B.bound = 64*(r + m*e + D + j)")
    print("  threshold = sizeBound^(2^35 * 25 * widthBound * (m+1))")
    print("  widthBound = 160 * r * e")
    print()
    print("With r = D = 512*(l+3), m = 2^l:")
    print("  B.bound ≈ 64 * (512*(l+3) + 2^l + 512*(l+3) + 2900) ≈ 64 * 2^l (for large l)")
    print("  sizeBound ≈ (64*2^l)^(2*2^l+7) ≈ 2^(2^l * log2(64*2^l) * 2)")
    print("  threshold ≈ sizeBound^(2^35 * 25 * 160 * 512*(l+3) * 2^l)")
    print("            ≈ 2^(2^l * l * 2^(2^l * l))  -- TRIPLE EXPONENTIAL!")
    print()
    print("The double-exponential wall comes from m = 2^l in the exponent.")
    print("If the F_p rank of the Witt system collapses polynomially in l,")
    print("then m doesn't need to be 2^l, and the whole tower collapses.")

def exact_rank_tiny(p, m, weight_bound):
    """Exact F_p rank for very small parameters (m <= 1)."""
    if m > 1:
        return None
    
    # Enumerate monomials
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
    if n == 0 or n > 200:
        return None
    
    if m == 0:
        max_e = max(mn[0] for mn in monomials)
        n_rows = max_e + 1
        n_cols = n
        matrix = [[0] * n_cols for _ in range(n_rows)]
        for j, mn in enumerate(monomials):
            e = mn[0]
            for k in range(e + 1):
                matrix[k][j] = math.comb(e, k) % p
    else:
        c_coeffs = {}
        for i in range(1, p):
            binom = math.comb(p, i)
            c_coeffs[i] = (binom // p) % p
        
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
        
        S0 = {(0, 0): 1, (1, 0): 1}
        S1 = {(0, 1): 1}
        for i in range(1, p):
            if c_coeffs[i] != 0:
                S1[(p - i, 0)] = c_coeffs[i]
        
        all_outputs = set()
        columns = []
        for mn in monomials:
            e0, e1 = mn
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
    
    return rank, n_rows, n_cols

if __name__ == "__main__":
    probe_scaling()
    
    print("\n\n=== Exact F_p rank for tiny cases (m=0,1) ===")
    print(f"{'p':>3} {'m':>3} {'wb':>4} {'rows':>6} {'cols':>6} {'rank':>6} {' deficit':>9} {'rank/cols':>10}")
    print("-" * 60)
    for p in [2, 3, 5, 7]:
        for m in [0, 1]:
            for wb in range(1, 13):
                result = exact_rank_tiny(p, m, wb)
                if result is not None:
                    rank, nr, nc = result
                    deficit = min(nr, nc) - rank
                    print(f"{p:>3} {m:>3} {wb:>4} {nr:>6} {nc:>6} {rank:>6} {deficit:>9} {rank/nc:>10.4f}")
