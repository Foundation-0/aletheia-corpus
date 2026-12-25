"""
Exact integer verification engine for Bardakov-Kozlovskaya Conjecture 3.3(2)
(Issue #174, arXiv:2305.07261, MathDB #358383).

Exact definition (Bardakov-Kozlovskaya 2023, p. 5; proof.md eq. (1)-(2)):
  p_n(x, y, z) = prod_{k=0}^{n-1} (z - (-1)^n (alpha + zeta^k beta)^n)
               = Res_u(u^n - x, (t + u)^n - (-1)^n y) |_{t^n = z}
               = sum_{a + 2b + 3c = n} c_{a,b,c}^{(n)} e_1^a e_2^b e_3^c
where alpha^n = x, beta^n = y, zeta = e^{2*pi*i/n}, e_1 = x+y+z, e_2 = xy+yz+zx, e_3 = xyz.

Independent cross-verification:
  1. Direct SymPy resultant Res_u(u^n - x, (t + u)^n - (-1)^n y) for n = 1, 2, 3, 4, 6.
  2. Direct Buchstaber-Kornev n x n circulant-type determinant for n = 1, 2, 3, 4, 6.
  3. Exact Newton identities and conversion to the elementary basis e_1^a e_2^b e_3^c,
     for all even n = 2..60.

Exact conversion from p_n(x, y, z) = sum_{j=0}^n (-1)^j E_j(x, y) z^{n-j} to c_{a,b,c}:
  Write f_k(x, y) = (-1)^{n-k} E_{n-k}(x, y) (symmetric in x, y of degree n-k).
  Step A: Convert each f_k(x, y) to the 2-variable elementary basis s_1 = x+y, s_2 = x*y:
            f_k(x, y) = sum_{2q <= n-k} A[k][q] s_1^{n-k-2q} s_2^q
          by exact peeling, which takes O(n^2) operations per k.
  Step B: Write u = s_1 and v = s_2, so e_1 = u + z, e_2 = v + u*z and e_3 = v*z.
          Store a homogeneous polynomial of degree d as T[q][k] = [u^{d-2q-k} v^q z^k].
          Start with R_0 = p_n and peel off c = 0, 1, ..., floor(n/3), with d = n - 3c:
            - At z = 0 we have e_1 = u, e_2 = v and e_3 = 0. So the k = 0 column of R_c gives
                Q_c(e_1, e_2) = sum_b c_{d-2b, b, c} e_1^{d-2b} e_2^b.
            - Expand Q_c by Horner in e_2. For b from floor(d/2) down to 0:
                H = H * e_2 + c_{d-2b, b, c} * e_1^{d-2b}.
              Multiplying by e_2 = v + u*z needs one addition per entry:
                new[q][k] = old[q-1][k] + old[q][k-1].
              The other term adds c_{d-2b, b, c} * binom(d-2b, k) to row q = 0.
            - R_{c+1} = (R_c - Q_c(e_1, e_2)) / e_3. Dividing by e_3 = v*z moves
              T[q+1][k+1] to T[q][k].
"""

from __future__ import annotations
import math
import time
from typing import Dict, List, Tuple
import sympy as sp


def _check(cond, msg=""):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}" if msg else "VERIFICATION FAILED")



# ---------------------------------------------------------------------------
# 1. Exact Newton identities for p_n(x, y, z) = sum_{j=0}^n (-1)^j E_j(x, y) z^{n-j}
# ---------------------------------------------------------------------------

def poly_mul_int(a: List[int], b: List[int]) -> List[int]:
    """Exact integer polynomial multiplication using Kronecker substitution for large degrees!"""
    la, lb = len(a), len(b)
    if la == 0 or lb == 0:
        return []
    if la <= 12 or lb <= 12:
        res = [0] * (la + lb - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    res[i + j] += ai * bj
        return res
    # Fast Kronecker substitution for nonnegative or arbitrary-sign integer polynomials!
    # Check max abs coeff to determine bit width B safely
    max_a = max(abs(x) for x in a)
    max_b = max(abs(x) for x in b)
    if max_a == 0 or max_b == 0:
        return [0] * (la + lb - 1)
    # Max possible abs output coeff is min(la, lb) * max_a * max_b
    bound = min(la, lb) * max_a * max_b
    # Need 2*bound < 2^B so signed balanced base-2^B decoding is 100% exact!
    B = (2 * bound + 1).bit_length() + 1
    half = 1 << (B - 1)
    mask = (1 << B) - 1

    # Pack the signed polynomial by evaluating it at X = 2^B, then extract balanced digits.
    # The packed product can be negative, so its sign is handled separately.
    def pack(p: List[int]) -> int:
        acc = 0
        for x in reversed(p):
            acc = (acc << B) + x
        return acc

    pa = pack(a)
    pb = pack(b)
    pc = pa * pb
    neg = pc < 0
    if neg:
        pc = -pc
    out_len = la + lb - 1
    res = [0] * out_len
    carry = 0
    for i in range(out_len):
        val = (pc & mask) + carry
        pc >>= B
        if val >= half:
            val -= (1 << B)
            carry = 1
        else:
            carry = 0
        res[i] = -val if neg else val
    _check((pc == 0 and carry == 0), ("Kronecker bit-width overflow!"))
    return res


def compute_E_table(n: int) -> List[List[int]]:
    """
    Compute E_j(1, y) for j = 0..n where
      p_n(1, y, z) = sum_{j=0}^n (-1)^j E_j(1, y) z^{n-j}
    using exact Newton identities:
      S_r(1, y) = n * (-1)^{n*r} * sum_{a=0}^r C(n*r, n*a) y^a,
      j * E_j(1, y) = sum_{r=1}^j (-1)^{r-1} S_r(1, y) E_{j-r}(1, y).
    """
    S: List[List[int]] = [[]]
    for r in range(1, n + 1):
        nr = n * r
        sgn = -n if (nr % 2 == 1) else n
        # S_r is palindromic: C(nr, na) == C(nr, n(r-a))!
        row = [0] * (r + 1)
        for a in range(r // 2 + 1):
            val = sgn * math.comb(nr, n * a)
            row[a] = val
            row[r - a] = val
        S.append(row)

    E: List[List[int]] = [[1]]
    for j in range(1, n + 1):
        acc = [0] * (j + 1)
        for r in range(1, j + 1):
            prod = poly_mul_int(S[r], E[j - r])
            if (r - 1) % 2 == 0:
                for idx, val in enumerate(prod):
                    acc[idx] += val
            else:
                for idx, val in enumerate(prod):
                    acc[idx] -= val
        # Exact division by j
        row = []
        for val in acc:
            _check((val % j == 0), (f"Exact division failed at n={n}, j={j}"))
            row.append(val // j)
        E.append(row)
    return E


# ---------------------------------------------------------------------------
# 2. Fast exact conversion of p_n(x, y, z) to c_{a,b,c}^{(n)} in e_1^a e_2^b e_3^c
# ---------------------------------------------------------------------------

def sym2_to_s1s2(coeffs: List[int]) -> List[int]:
    """
    Given symmetric homogeneous polynomial f(x, y) = sum_{r=0}^d coeffs[r] x^{d-r} y^r,
    return list Q[0 .. d//2] such that f(x, y) = sum_{q=0}^{d//2} Q[q] (x+y)^{d-2q} (x*y)^q.
    """
    d = len(coeffs) - 1
    rem = list(coeffs)
    Q: List[int] = []
    for q in range(d // 2 + 1):
        # Leading remaining term at y^q is rem[q] * x^{d-q} y^q;
        # (x+y)^{d-2q} (xy)^q has lowest y-power x^{d-q} y^q with coeff 1!
        cq = rem[q]
        Q.append(cq)
        if cq != 0:
            deg_s1 = d - 2 * q
            for r in range(deg_s1 + 1):
                rem[q + r] -= cq * math.comb(deg_s1, r)
    # Verify exact zero remainder!
    _check((all(x == 0 for x in rem)), ("Input polynomial was not symmetric in (x, y)!"))
    return Q


def check_indices(n, coeffs):
    """Check the index set before testing its values, including possible zeros."""
    expected = {(n - 2 * b - 3 * c, b, c)
                for c in range(n // 3 + 1) for b in range((n - 3 * c) // 2 + 1)}
    _check(set(coeffs) == expected, f"Incorrect coefficient support at n={n}")


def compute_elementary_coeffs(n: int) -> Dict[Tuple[int, int, int], int]:
    """
    Compute ALL exact integer coefficients c_{a,b,c}^{(n)} (a+2b+3c=n) of p_n(x,y,z)
    in the elementary symmetric basis e_1^a e_2^b e_3^c.

    Uses the (u=s_1=x+y, v=s_2=x*y, z) basis:
      - e_1 = u + z,  e_2 = v + u*z,  e_3 = v*z.
      - Store homogeneous degree-d polynomial in (u, v, z) as T[q][k] = [u^{d-2q-k} v^q z^k].
      - At step c (remaining degree d = n - 3c):
          * Setting z=0 gives Q_c(e_1, e_2) = sum_{b=0}^{d//2} T[b][0] e_1^{d-2b} e_2^b DIRECTLY!
          * Build Q_c(u+z, v+u*z) via addition-only Horner in e_2 = v + u*z!
          * Subtract from T, assert z=0 and v=0 slices vanish identically, and shift by (v*z) => T[q+1][k+1]!
    """
    E = compute_E_table(n)
    # Build initial table T[q][k] for p_n(x, y, z) = sum_{k=0}^n (-1)^{n-k} E_{n-k}(x, y) z^k.
    # For fixed k, deg in (x,y) is n-k, so 0 <= q <= (n-k)//2.
    max_q = n // 2
    T: List[List[int]] = [[0] * (n - 2 * q + 1) for q in range(max_q + 1)]
    for k in range(n + 1):
        j = n - k
        fk = E[j] if (j % 2 == 0) else [-c for c in E[j]]
        qs = sym2_to_s1s2(fk)
        for q, val in enumerate(qs):
            T[q][k] = val

    out: Dict[Tuple[int, int, int], int] = {}
    d = n
    c = 0
    while d >= 0:
        m = d // 2  # max b
        # Extract c_{a, b, c} directly from k = 0 slice!
        cb = [T[b][0] for b in range(m + 1)]
        for b, val in enumerate(cb):
            a = d - 2 * b
            out[(a, b, c)] = val

        if d < 3:
            # Verify entire remaining polynomial equals Q_c(u+z, v+uz)!
            # Check by doing the subtraction and asserting all zeros
            pass

        # Compute H = Q_c(u+z, v+u*z) = sum_{b=0}^m cb[b] (u+z)^{d-2b} (v+u*z)^b by Horner in e_2:
        #   H_0 = cb[m] * e_1^{d-2m} has degree d - 2m and only a q = 0 row.
        #   H_j = H_{j-1} * e_2 + cb[m-j] * e_1^{d-2m+2j} has degree d - 2m + 2j.
        #   H_m = sum_{j=0}^m cb[m-j] e_1^{d-2m+2j} e_2^{m-j} = sum_{b=0}^m cb[b] e_1^{d-2b} e_2^b.
        # Multiplying by e_2 uses only additions.
        deg_h = d - 2 * m
        # H[q][k] for 0 <= q <= (m - b), 0 <= k <= deg_h - 2*q
        c_top = cb[m]
        H: List[List[int]] = [[c_top * math.comb(deg_h, k) for k in range(deg_h + 1)]]
        for step in range(1, m + 1):
            b = m - step
            new_deg = deg_h + 2
            # Multiply H by e_2 = v + u*z:
            #   newH[q][k] = H[q-1][k] (from *v) + H[q][k-1] (from *u*z)!
            #   Note: for q in 0..step, valid k is 0 .. new_deg - 2*q.
            newH: List[List[int]] = []
            for q in range(step + 1):
                max_k = new_deg - 2 * q
                row = [0] * (max_k + 1)
                if q >= 1:
                    prev_v = H[q - 1]
                    for k in range(len(prev_v)):
                        row[k] += prev_v[k]
                if q <= step - 1:
                    prev_uz = H[q]
                    for k in range(len(prev_uz)):
                        row[k + 1] += prev_uz[k]
                newH.append(row)
            # Add cb[b] * (u + z)^{new_deg} into row q = 0!
            c_cur = cb[b]
            if c_cur != 0:
                row0 = newH[0]
                for k in range(new_deg + 1):
                    row0[k] += c_cur * math.comb(new_deg, k)
            H = newH
            deg_h = new_deg

        # Subtract H from T and verify exact divisibility by e_3 = v * z (i.e. q=0 row and k=0 col are ALL ZERO!)
        _check(deg_h == d and len(H) == len(T))
        for q in range(len(T)):
            Tq = T[q]
            Hq = H[q]
            for k in range(len(Tq)):
                Tq[k] -= Hq[k]

        _check((all(x == 0 for x in T[0])), (f"Nonzero q=0 remainder at n={n}, c={c}!"))
        _check((all(T[q][0] == 0 for q in range(len(T)))), (f"Nonzero k=0 remainder at n={n}, c={c}!"))

        if d < 3:
            _check((all(x == 0 for row in T for x in row)), (f"Nonzero final remainder at n={n}!"))
            break

        # Divide by v * z: new_T[q][k] = T[q + 1][k + 1] for new degree d - 3!
        new_d = d - 3
        new_max_q = new_d // 2
        T = [
            [T[q + 1][k + 1] for k in range(new_d - 2 * q + 1)]
            for q in range(new_max_q + 1)
        ]
        d = new_d
        c += 1

    check_indices(n, out)
    return out


# ---------------------------------------------------------------------------
# 3. Independent cross-checks: SymPy resultant & Buchstaber-Kornev determinant
# ---------------------------------------------------------------------------

def cross_verify_small_n():
    print("=== 1. Independent cross-verification against SymPy resultant & Buchstaber-Kornev det ===")
    x, y, z, u, t = sp.symbols('x y z u t')
    e1, e2, e3 = x + y + z, x * y + y * z + z * x, x * y * z

    for n in [1, 2, 3, 4, 6]:
        # Method A: SymPy resultant Res_u(u^n - x, (t+u)^n - (-1)^n y) |_{t^n = z}
        res_poly = sp.Poly(sp.resultant(u**n - x, (t + u)**n - ((-1)**n) * y, u), t)
        p_res = sp.Integer(0)
        for (deg_t,), coeff in res_poly.terms():
            _check(deg_t % n == 0)
            p_res += coeff * z**(deg_t // n)
        p_res = sp.expand(p_res)

        # Method B: Our fast exact engine
        coeffs = compute_elementary_coeffs(n)
        p_eng = sp.expand(sum(val * (e1**a) * (e2**b) * (e3**c) for (a, b, c), val in coeffs.items()))
        _check((sp.expand(p_res - p_eng) == 0), (f"Mismatch vs SymPy resultant at n={n}!"))

        # Method C: Buchstaber-Kornev n x n circulant-type determinant (arXiv:2505.04296 Thm 4)
        # p_n(x, y, z) = det(z I - (-1)^n N), where N is multiplication by
        #   (u + v)^n = sum_{r=0}^n C(n, r) u^r v^{n-r},   u^n = x, v^n = y,
        # on the basis e_j = u^j v^{n-1-j}, 0 <= j < n. Each term shifts the basis:
        #   (u^r v^{n-r}) * e_j = u^{j+r} v^{2n-1-j-r} = y * e_{j+r}    if j + r < n,
        #                                              = x * e_{j+r-n}  if j + r >= n.
        # The terms r = 0 and r = n give the diagonal entry z - (-1)^n (x + y).
        # For n = 2 the off-diagonal entries are -2y (lower) and -2x (upper), and the determinant
        # is (z-x-y)^2 - 4xy = z^2 - 2z(x+y) + (x-y)^2 = p_2(x, y, z).
        M = sp.zeros(n, n)
        sgn_n = (-1)**n
        for j in range(n):
            M[j, j] = z - sgn_n * (x + y)
            for r in range(1, n):
                if j + r < n:
                    M[j + r, j] = -sgn_n * math.comb(n, r) * y
                else:
                    M[j + r - n, j] = -sgn_n * math.comb(n, r) * x
        p_det = sp.expand(M.det())
        _check((sp.expand(p_det - p_eng) == 0), (f"Mismatch vs Buchstaber-Kornev det at n={n}!"))
        print(f"  n={n}: ALL 3 definitions (SymPy resultant, Buchstaber-Kornev {n}x{n} det, fast Newton engine) MATCH IDENTICALLY! ({len(coeffs)} coeffs)")

    # Print small even rows explicitly
    for n in [2, 4, 6]:
        coeffs = compute_elementary_coeffs(n)
        items = sorted(coeffs.items(), key=lambda kv: (kv[0][2], kv[0][1], kv[0][0]))
        print(f"  P_{n}(e1,e2,e3) = " + ", ".join(f"({a},{b},{c}):{v}" for (a, b, c), v in items))


# ---------------------------------------------------------------------------
# 4. Stress-test Conjecture 3.3(2) & sign law (-1)^{b(c+1)+c} up to n = 60+
# ---------------------------------------------------------------------------

def stress_test_even_n(max_n: int = 60):
    print(f"\n=== 2. Exact stress test of Conjecture 3.3(2) & sign law (-1)^(b(c+1)+c) for even n = 2..{max_n} ===")
    t0 = time.perf_counter()
    total_coeffs = 0
    zero_hits = []
    sign_violations = []
    c1_check_ok = True
    b0_table = {}

    for n in range(2, max_n + 1, 2):
        tn = time.perf_counter()
        coeffs = compute_elementary_coeffs(n)
        m = n // 2
        # Check c=0 formula: P_{2m}(e1, e2, 0) = (e1^2 - 4 e2)^m => c_{2m-2b, b, 0} = (-4)^b * C(m, b)
        for b in range(m + 1):
            a = n - 2 * b
            _check((coeffs[(a, b, 0)] == ((-4) ** b) * math.comb(m, b)), (f"c=0 formula mismatch at n={n}, b={b}"))

        n_zeros = 0
        n_sign_bad = 0
        min_abs = None
        for (a, b, c), val in coeffs.items():
            total_coeffs += 1
            expected_sgn = -1 if ((b * (c + 1) + c) % 2 == 1) else 1
            if val == 0:
                n_zeros += 1
                zero_hits.append((n, a, b, c))
            elif (1 if val > 0 else -1) != expected_sgn:
                n_sign_bad += 1
                sign_violations.append((n, a, b, c, val, expected_sgn))
            if min_abs is None or abs(val) < min_abs[0]:
                min_abs = (abs(val), (a, b, c))

        if n <= 12:
            b0_table[n] = [(c, coeffs[(n - 3 * c, 0, c)]) for c in range(n // 3 + 1)]

        if n <= 16 or n % 10 == 0 or n_zeros > 0 or n_sign_bad > 0:
            dt = time.perf_counter() - tn
            print(f"  n={n:2d}: {len(coeffs):4d} coeffs, zeros={n_zeros}, sign_fails={n_sign_bad}, "
                  f"min|c|={min_abs[0]} at {min_abs[1]} ({dt:.2f}s)")

    print(f"\nSUMMARY (even n = 2..{max_n}, total {total_coeffs} exact integer coefficients, {time.perf_counter()-t0:.2f}s):")
    print(f"  Zero coefficients found: {len(zero_hits)} {zero_hits[:5]}")
    print(f"  Sign-law (-1)^(b(c+1)+c) violations: {len(sign_violations)} {sign_violations[:5]}")
    if zero_hits or sign_violations:
        raise SystemExit(
            f"VERIFICATION FAILED: even n=2..{max_n} had {len(zero_hits)} zeros and {len(sign_violations)} sign violations"
        )

    print("\n=== 3. Exact small-n slices for pattern discovery (b=0 and c=1, 2) ===")
    for n in [2, 4, 6, 8, 10, 12]:
        print(f"  n={n:2d}, b=0 (c, val): {b0_table[n]}")
    for n in [4, 6, 8, 10, 12]:
        coeffs = compute_elementary_coeffs(n)
        c1 = [(b, coeffs[(n - 3 - 2 * b, b, 1)]) for b in range((n - 3) // 2 + 1)]
        print(f"  n={n:2d}, c=1 (b, val): {c1}")
    for n in [6, 8, 10, 12]:
        coeffs = compute_elementary_coeffs(n)
        c2 = [(b, coeffs[(n - 6 - 2 * b, b, 2)]) for b in range((n - 6) // 2 + 1)]
        print(f"  n={n:2d}, c=2 (b, val): {c2}")


if __name__ == "__main__":
    cross_verify_small_n()
    stress_test_even_n(max_n=60)
