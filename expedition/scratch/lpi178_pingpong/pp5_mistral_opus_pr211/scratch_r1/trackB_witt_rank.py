#!/usr/bin/env python3
"""
Track B: Exact F_p-rank probe of the Witt / jet-elimination linear system.

From abc-lean src/New/Vojta/Abc/AuxiliaryPolynomial.lean:
  m = 2^l (Witt depth), A = p^m, B = 512*A, D = 512*(l+3), M = D+2900.
  Jet polynomial P in Witt coordinates x_0,...,x_m, where x_j has weight p^j.
  Conditions: P(c + x) must have vanishing low-weight terms at centres c=0,1.

The linear system: coefficients of P (unknowns) -> low-weight Taylor coefficients
of P(c+x) at c=0,1 (conditions). The matrix entries come from Witt addition formulas.

Question: does the F_p-rank of this system scale polynomially in l, or Omega(2^l)?
If polynomial -> D = 512(l+3) is far from optimal, double-exp may collapse.
If exponential -> certifies the wall is real.

For small p in {2,3,5,7} and small l, we:
  1. Enumerate monomials in x_0,...,x_m with weight <= W (for some bound W).
  2. Compute Witt addition (c + x) coordinate formulas mod p.
  3. Build the matrix: rows = conditions (low-weight coeff of P(c+x)), cols = monomials.
  4. Compute exact F_p rank via Gaussian elimination.
"""
import math
import sys
from itertools import product

sys.set_int_max_str_digits(100000)

def witt_add_coeffs(p, m, c_val):
    """
    Compute the Witt addition formulas for (c + x) where c is a constant
    Witt vector (c, 0, 0, ..., 0) and x = (x_0, x_1, ..., x_m).
    
    Returns a list of dictionaries: coord j of (c+x) is a polynomial in x_0,...,x_j.
    Each polynomial is represented as dict: monomial (tuple of exponents) -> coeff mod p.
    
    Witt addition: (c + x)_j = c_j + x_j + sum_{i=1}^{j-1} (some polynomial in c_0..c_{j-1}, x_0..x_{j-1})
    For c = (c_val, 0, ..., 0), the formulas simplify.
    
    The universal Witt addition polynomials S_j(x_0..x_j, y_0..y_j) satisfy:
    ghost_j(c+x) = ghost_j(c) + ghost_j(x)
    where ghost_j(x) = sum_{i=0}^j p^i * x_i^{p^{j-i}}.
    
    So: sum_{i=0}^j p^i * (c+x)_i^{p^{j-i}} = sum_{i=0}^j p^i * c_i^{p^{j-i}} + sum_{i=0}^j p^i * x_i^{p^{j-i}}
    
    For c = (c_val, 0, ..., 0):
    ghost_j(c) = c_val^{p^j}
    
    So: sum_{i=0}^j p^i * (c+x)_i^{p^{j-i}} = c_val^{p^j} + sum_{i=0}^j p^i * x_i^{p^{j-i}}
    
    We can solve for (c+x)_j recursively:
    p^j * (c+x)_j = c_val^{p^j} + sum_{i=0}^j p^i * x_i^{p^{j-i}} - sum_{i=0}^{j-1} p^i * (c+x)_i^{p^{j-i}}
    
    Mod p, the term p^j * (c+x)_j vanishes for j >= 1, so:
    For j = 0: (c+x)_0 = c_val + x_0
    For j >= 1: 0 = c_val^{p^j} + sum_{i=0}^j p^i * x_i^{p^{j-i}} - sum_{i=0}^{j-1} p^i * (c+x)_i^{p^{j-i}}  (mod p)
    
    Wait, this gives a constraint mod p, not a formula for (c+x)_j.
    
    Actually, the Witt addition formulas in characteristic p are:
    (c+x)_0 = c_0 + x_0
    (c+x)_1 = c_1 + x_1 + (c_0^p + x_0^p - (c_0+x_0)^p) / p
    
    In characteristic p, (a+b)^p = a^p + b^p, so (c_0^p + x_0^p - (c_0+x_0)^p)/p = 0 mod p?
    No wait, the division by p happens in Z, then we reduce mod p.
    
    The universal formulas: S_0 = x_0 + y_0
    S_1 = x_1 + y_1 + (x_0^p + y_0^p - (x_0+y_0)^p)/p
    
    In characteristic p, (x_0+y_0)^p = x_0^p + y_0^p, so the fraction is:
    (x_0^p + y_0^p - x_0^p - y_0^p)/p = 0 in char p? No!
    
    The fraction is computed in Z[x_0, y_0] first, then reduced mod p.
    (x_0^p + y_0^p - (x_0+y_0)^p)/p is a polynomial with integer coefficients.
    For p=2: (x_0^2 + y_0^2 - (x_0+y_0)^2)/2 = (x_0^2 + y_0^2 - x_0^2 - 2x_0y_0 - y_0^2)/2 = -x_0*y_0
    So S_1 = x_1 + y_1 - x_0*y_0 in char 2.
    
    For general p: (x_0^p + y_0^p - (x_0+y_0)^p)/p = -sum_{i=1}^{p-1} (p choose i)/p * x_0^i * y_0^{p-i}
    = -sum_{i=1}^{p-1} (p-1 choose i-1)/i * x_0^i * y_0^{p-i}
    
    Mod p, (p choose i)/p ≡ (-1)^{i-1} / i (mod p) for 1 <= i <= p-1.
    
    So the Witt addition in char p has polynomial formulas.
    """
    # For simplicity, compute the addition formulas by solving the ghost equations
    # over Z and then reducing mod p. But this is complex.
    # 
    # Alternative: use the known explicit formulas for small p.
    # 
    # For the F_p rank probe, we need the matrix of the linear map:
    # P -> (low-weight coefficients of P(c+x))
    # 
    # The key observation: P(c+x) as a polynomial in x has coefficients that are
    # polynomials in c. For c = 0 or 1 (constant Witt vectors), these are constants mod p.
    # 
    # Actually, for the linear system, we treat P as having unknown coefficients,
    # and P(c+x) is linear in those coefficients. The matrix entry for
    # (monomial m in P, condition coefficient of x^I in P(c+x)) is the
    # coefficient of x^I in m(c+x).
    # 
    # So we need: for each monomial m = x_0^{e_0} * ... * x_m^{e_m},
    # compute m(c+x) = (c_0+x_0)^{e_0} * (c+x)_1^{e_1} * ... * (c+x)_m^{e_m}
    # and extract the coefficient of each x^I.
    # 
    # This requires the Witt addition formulas for (c+x)_j.
    pass

def witt_add_universal(p, j):
    """
    Compute the universal Witt addition polynomial S_j(x_0..x_j, y_0..y_j) mod p.
    Returns a dict: (exps_x, exps_y) -> coeff mod p.
    
    Uses the ghost component approach: solve for S_j recursively.
    """
    # ghost_j = sum_{i=0}^j p^i * X_i^{p^{j-i}}
    # We need S_j such that ghost_j(S) = ghost_j(X) + ghost_j(Y)
    # 
    # p^j * S_j + sum_{i=0}^{j-1} p^i * S_i^{p^{j-i}} = sum_{i=0}^j p^i * (X_i^{p^{j-i}} + Y_i^{p^{j-i}})
    # 
    # So: S_j = (sum_{i=0}^j p^i * (X_i^{p^{j-i}} + Y_i^{p^{j-i}}) - sum_{i=0}^{j-1} p^i * S_i^{p^{j-i}}) / p^j
    # 
    # This is a polynomial in Z[X_0..X_j, Y_0..Y_j]. We compute it symbolically
    # for small j and p, then reduce mod p.
    # 
    # For the rank probe, we need this mod p. Let's compute directly mod p
    # using the fact that in char p, the formulas simplify.
    pass

def build_witt_matrix(p, m, weight_bound, centres=[0, 1]):
    """
    Build the linear system matrix over F_p.
    
    Unknowns: monomials in x_0,...,x_m with weight <= weight_bound.
    Weight of x_j is p^j. Weight of monomial = sum e_j * p^j.
    
    Conditions: for each centre c, the coefficients of P(c+x) for monomials x^I
    with weight(I) <= some threshold must vanish.
    
    Returns: (matrix as list of lists mod p, num_unknowns, num_conditions)
    """
    # Step 1: enumerate monomials
    # A monomial is (e_0, ..., e_m) with sum e_j * p^j <= weight_bound
    monomials = []
    def gen_monomials(idx, current_weight, current_exps):
        if idx > m:
            monomials.append(tuple(current_exps))
            return
        w_j = p ** idx
        max_e = (weight_bound - current_weight) // w_j
        for e in range(max_e + 1):
            current_exps.append(e)
            gen_monomials(idx + 1, current_weight + e * w_j, current_exps)
            current_exps.pop()
    gen_monomials(0, 0, [])
    
    print(f"  p={p}, m={m}: {len(monomials)} monomials with weight <= {weight_bound}")
    
    # Step 2: compute Witt addition formulas for (c + x) mod p
    # For c = (c_val, 0, ..., 0), we need (c+x)_j as polynomial in x_0,...,x_j.
    #
    # Use the recursive ghost formula. In characteristic p:
    # ghost_j(c+x) = ghost_j(c) + ghost_j(x)
    # sum_{i=0}^j p^i * (c+x)_i^{p^{j-i}} = c_val^{p^j} + sum_{i=0}^j p^i * x_i^{p^{j-i}}
    #
    # Mod p, for j >= 1, the i=j term on LHS is p^j * (c+x)_j ≡ 0 (mod p).
    # So: sum_{i=0}^{j-1} p^i * (c+x)_i^{p^{j-i}} ≡ c_val^{p^j} + sum_{i=0}^{j-1} p^i * x_i^{p^{j-i}}  (mod p)
    #
    # This gives a recurrence for (c+x)_j in terms of lower coordinates,
    # but it's an equation mod p, not an explicit formula.
    #
    # The explicit formula comes from solving over Z and reducing:
    # (c+x)_j = c_j + x_j + (something)/p^j
    #
    # For c = (c_val, 0, ..., 0):
    # (c+x)_0 = c_val + x_0
    # (c+x)_1 = x_1 + f_1(c_val, x_0) where f_1 = (c_val^p + x_0^p - (c_val+x_0)^p)/p
    #
    # In char p: f_1 = -sum_{i=1}^{p-1} binom(p,i)/p * c_val^i * x_0^{p-i}
    # binom(p,i)/p = binom(p-1,i-1)/i ≡ (-1)^{i-1} * inv(i) (mod p)
    #
    # This is getting complex. Let me use a simpler approach:
    # compute the Witt addition by working with ghost components over Z
    # for small enough values, then reduce mod p.
    
    # Actually, for the F_p rank probe, there's an even simpler approach.
    # The matrix we want is the Jacobian of the map:
    # P -> (P(c+x) mod low-weight terms)
    # evaluated at the generic point. 
    #
    # But P(c+x) is linear in the coefficients of P. So the matrix entry
    # for monomial m and output coefficient I is: coeff of x^I in m(c+x).
    #
    # For c = 0: m(0+x) = m(x), so the matrix is just the identity!
    # The conditions at c=0 are: coeff of x^I in P(x) = 0 for low-weight I.
    # This just kills the low-weight monomials of P.
    #
    # For c = 1: m(1+x) where 1 = (1,0,...,0) as a Witt vector.
    # (1+x)_0 = 1 + x_0
    # (1+x)_1 = x_1 + f_1(1, x_0)
    # etc.
    #
    # So the nontrivial part is the centre c=1.
    
    print(f"  Centre c=0: conditions are just low-weight monomials of P itself")
    print(f"  Centre c=1: need Witt addition formulas for (1+x)")
    
    return None, len(monomials), 0

def probe_rank_scaling():
    """
    Probe how the F_p rank of the Witt linear system scales with l.
    
    The key parameters from abc-lean:
      m = 2^l, A = p^m, D = 512*(l+3), M = D+2900.
    
    The number of unknowns (monomials of weight < M*p^m) is roughly:
      E(M * p^m) where E(t) counts monomials of weight < t.
    
    Since x_j has weight p^j, the number of monomials of weight < t is:
      prod_{j=0}^m (floor(t / p^j) + 1) approximately, but with the constraint
      that the total weight is < t.
    
    For large m = 2^l, p^m is huge, so the weight bound M*p^m is enormous.
    The number of monomials is roughly (M*p^m)^{m+1} / (m+1)! * (some factor).
    
    But wait - the weight of x_j is p^j, so x_m has weight p^m = A.
    The total weight bound is M * p^m = M * A.
    
    The number of monomials in x_0,...,x_m with sum e_j * p^j < M * p^m:
    This is like counting lattice points in a simplex. For large m, most
    monomials have e_m = 0 (since p^m is large), e_{m-1} small, etc.
    
    Actually, the count is approximately:
    For each j, e_j can range from 0 to floor((M*p^m) / p^j) = M * p^{m-j}.
    But the sum constraint couples them.
    
    The meanDeficit function in abc-lean counts this. Let me just compute
    the actual numbers for small p, l.
    """
    print("=== Track B: F_p rank scaling probe ===")
    print()
    
    for p in [2, 3, 5, 7]:
        for l in range(0, 5):
            m = 2 ** l
            A = p ** m
            D = 512 * (l + 3)
            M = D + 2900
            B = 512 * A
            g = (l + 3) * B
            
            # Weight bound for unknowns: g + 2640*A
            weight_unknowns = g + 2640 * A
            # Weight bound for conditions: g + 256*A + 1
            weight_conditions = g + 256 * A + 1
            
            # Count monomials in x_0,...,x_m with weight < bound
            # Weight of x_j = p^j
            def count_monomials(bound, m, p):
                """Count monomials (e_0,...,e_m) with sum e_j * p^j < bound."""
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
            
            # For large m, this is too slow. Use approximation.
            if m <= 4:
                n_unknowns = count_monomials(weight_unknowns, m, p)
                n_conditions_per_centre = count_monomials(weight_conditions, m, p)
            else:
                n_unknowns = -1  # too large to count exactly
                n_conditions_per_centre = -1
            
            print(f"p={p}, l={l}: m={m}, A=p^m={A}, D={D}, M={M}")
            print(f"  weight_unknowns = g+2640*A = {weight_unknowns}")
            print(f"  weight_conditions = g+256*A+1 = {weight_conditions}")
            if n_unknowns >= 0:
                print(f"  monomials (unknowns): {n_unknowns}")
                print(f"  conditions per centre: {n_conditions_per_centre}")
                print(f"  total conditions (2 centres): {2 * n_conditions_per_centre}")
                print(f"  ratio unknowns/conditions: {n_unknowns / max(1, 2*n_conditions_per_centre):.4f}")
            else:
                print(f"  monomials: too large to count exactly (m={m})")
            print()

def exact_rank_small(p, m, weight_bound):
    """
    Compute the exact F_p rank of the Witt linear system for small parameters.
    
    The system: find P = sum c_m * m (monomials m of weight <= weight_bound)
    such that for centre c=1, the low-weight coefficients of P(1+x) vanish.
    
    Matrix entry [I, m] = coefficient of x^I in m(1+x) mod p.
    """
    print(f"\n=== Exact F_{p} rank for m={m}, weight_bound={weight_bound} ===")
    
    # Enumerate monomials
    monomials = []
    def gen_monomials(idx, current_weight, current_exps):
        if idx > m:
            monomials.append(tuple(current_exps))
            return
        w_j = p ** idx
        max_e = (weight_bound - current_weight) // w_j
        for e in range(max_e + 1):
            current_exps.append(e)
            gen_monomials(idx + 1, current_weight + e * w_j, current_exps)
            current_exps.pop()
    gen_monomials(0, 0, [])
    
    n = len(monomials)
    print(f"  {n} monomials")
    
    if n > 5000:
        print(f"  Too many monomials ({n}), skipping exact rank")
        return
    
    # For the centre c=1, we need (1+x)_j as a polynomial in x_0,...,x_j mod p.
    # Use the universal Witt formulas.
    #
    # (1+x)_0 = 1 + x_0
    # (1+x)_1 = x_1 + S_1(1, x_0) where S_1(a,b) = (a^p + b^p - (a+b)^p)/p
    # In char p: S_1(1, x_0) = -sum_{i=1}^{p-1} binom(p,i)/p * 1^i * x_0^{p-i}
    #
    # For general j, this is complex. Let me compute the addition formulas
    # by solving the ghost equations over Z for small p, m.
    
    # Actually, let me use a different approach. Instead of computing the
    # full Witt addition, I'll compute the matrix by evaluating at many
    # random points in F_p^{m+1} and doing linear algebra.
    #
    # The map is: coeff vector of P -> (P(1+x) evaluated at various x)
    # But this gives evaluations, not coefficients.
    #
    # Better: the matrix entry [I, m] = coeff of x^I in m(1+x).
    # We can compute m(1+x) by substituting the Witt addition formulas.
    
    # Let me compute the Witt addition formulas for (1+x) explicitly
    # for small p and m using the recursive ghost method over Z.
    
    print(f"  Computing Witt addition formulas for (1+x) mod {p}...")
    
    # Compute S_j(1, x) = (1+x)_j for j = 0..m
    # Using: sum_{i=0}^j p^i * S_i^{p^{j-i}} = 1^{p^j} + sum_{i=0}^j p^i * x_i^{p^{j-i}}
    #
    # Solve for S_j:
    # p^j * S_j = 1 + sum_{i=0}^j p^i * x_i^{p^{j-i}} - sum_{i=0}^{j-1} p^i * S_i^{p^{j-i}}
    #
    # All computations mod p. But p^j ≡ 0 (mod p) for j >= 1, so we can't
    # directly solve for S_j mod p from this equation.
    #
    # The correct approach: compute S_j over Z (as a polynomial with integer
    # coefficients), then reduce mod p. The division by p^j in the formula
    # is exact in Z.
    #
    # For small p, m, we can do this with polynomial arithmetic over Z.
    
    # Let me implement polynomial arithmetic over Z for this.
    # A polynomial is dict: monomial (tuple of exps for x_0..x_m) -> coeff (int)
    
    def poly_add(p1, p2, mod=None):
        result = dict(p1)
        for m, c in p2.items():
            result[m] = result.get(m, 0) + c
            if mod is not None:
                result[m] %= mod
            if result[m] == 0:
                del result[m]
        return result
    
    def poly_mul(p1, p2, mod=None):
        result = {}
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                result[m] = result.get(m, 0) + c1 * c2
                if mod is not None:
                    result[m] %= mod
        return {m: c for m, c in result.items() if c != 0}
    
    def poly_pow(p, e, mod=None):
        result = {tuple([0] * (m + 1)): 1}
        for _ in range(e):
            result = poly_mul(result, p, mod)
        return result
    
    def poly_scale(p, s, mod=None):
        result = {}
        for m, c in p.items():
            val = c * s
            if mod is not None:
                val %= mod
            if val != 0:
                result[m] = val
        return result
    
    # Compute S_j = (1+x)_j for j = 0..m over Z, then reduce mod p.
    # S_0 = 1 + x_0
    # For j >= 1:
    # p^j * S_j = 1 + sum_{i=0}^j p^i * x_i^{p^{j-i}} - sum_{i=0}^{j-1} p^i * S_i^{p^{j-i}}
    
    zero_poly = {}
    one_poly = {tuple([0] * (m + 1)): 1}
    
    # x_i as a polynomial
    def x_poly(i):
        exps = [0] * (m + 1)
        exps[i] = 1
        return {tuple(exps): 1}
    
    S = []  # S[j] = (1+x)_j as polynomial over Z
    
    for j in range(m + 1):
        if j == 0:
            # S_0 = 1 + x_0
            s0 = poly_add(one_poly, x_poly(0))
            S.append(s0)
        else:
            # Compute RHS = 1 + sum_{i=0}^j p^i * x_i^{p^{j-i}} - sum_{i=0}^{j-1} p^i * S_i^{p^{j-i}}
            rhs = dict(one_poly)  # the constant 1 (from 1^{p^j})
            
            # Add sum_{i=0}^j p^i * x_i^{p^{j-i}}
            for i in range(j + 1):
                xi = x_poly(i)
                xi_pow = poly_pow(xi, p ** (j - i))
                term = poly_scale(xi_pow, p ** i)
                rhs = poly_add(rhs, term)
            
            # Subtract sum_{i=0}^{j-1} p^i * S_i^{p^{j-i}}
            for i in range(j):
                Si_pow = poly_pow(S[i], p ** (j - i))
                term = poly_scale(Si_pow, p ** i)
                # subtract
                for mn, c in term.items():
                    rhs[mn] = rhs.get(mn, 0) - c
                    if rhs[mn] == 0:
                        del rhs[mn]
            
            # Now divide by p^j. Each coefficient must be divisible by p^j.
            pj = p ** j
            Sj = {}
            for mn, c in rhs.items():
                if c % pj != 0:
                    print(f"    ERROR: coeff {c} not divisible by p^{j}={pj}")
                    return
                Sj[mn] = c // pj
            S.append(Sj)
    
    print(f"  Computed S_0..S_{m} over Z")
    
    # Now reduce mod p
    S_mod = []
    for j in range(m + 1):
        Sj_mod = {mn: c % p for mn, c in S[j].items() if c % p != 0}
        S_mod.append(Sj_mod)
        nterms = len(Sj_mod)
        print(f"    S_{j} mod {p}: {nterms} terms")
    
    # Now build the matrix.
    # Rows: output monomials x^I (conditions)
    # Cols: input monomials m (unknowns)
    # Entry [I, m] = coeff of x^I in m(1+x) mod p
    #
    # m(1+x) = prod_j (S_j)^{e_j} where m = prod_j x_j^{e_j}
    
    # First, enumerate all output monomials that can appear
    # (those with weight <= weight_bound, since S_j has terms of various weights)
    
    # Actually, let me just compute the matrix column by column.
    # For each input monomial m, compute m(1+x) = prod_j S_j^{e_j} mod p,
    # and record the coefficients.
    
    print(f"  Building matrix...")
    
    # We'll collect all output monomials that appear
    all_output_monomials = set()
    columns = []  # columns[i] = dict: output_monomial -> coeff
    
    for idx, m_exps in enumerate(monomials):
        # Compute prod_j S_j^{e_j} mod p
        result = {tuple([0] * (m + 1)): 1}  # constant 1
        for j in range(m + 1):
            e = m_exps[j]
            if e > 0:
                Sj_pow = poly_pow(S_mod[j], e, mod=p)
                result = poly_mul(result, Sj_pow, mod=p)
        
        columns.append(result)
        all_output_monomials.update(result.keys())
    
    output_monomials = sorted(all_output_monomials)
    n_rows = len(output_monomials)
    n_cols = len(monomials)
    
    print(f"  Matrix size: {n_rows} rows x {n_cols} cols")
    
    if n_rows * n_cols > 10_000_000:
        print(f"  Matrix too large ({n_rows * n_cols} entries), skipping rank computation")
        return
    
    # Build matrix as list of lists
    row_index = {mn: i for i, mn in enumerate(output_monomials)}
    matrix = [[0] * n_cols for _ in range(n_rows)]
    for j, col in enumerate(columns):
        for mn, c in col.items():
            i = row_index[mn]
            matrix[i][j] = c % p
    
    # Gaussian elimination mod p
    print(f"  Computing rank mod {p}...")
    rank = 0
    row = 0
    col = 0
    while row < n_rows and col < n_cols:
        # Find pivot
        pivot = None
        for r in range(row, n_rows):
            if matrix[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            col += 1
            continue
        # Swap
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        # Eliminate
        inv = pow(matrix[row][col], -1, p)
        for r in range(n_rows):
            if r != row and matrix[r][col] % p != 0:
                factor = matrix[r][col] * inv % p
                for c in range(col, n_cols):
                    matrix[r][c] = (matrix[r][c] - factor * matrix[row][c]) % p
        rank += 1
        row += 1
        col += 1
    
    print(f"  Rank = {rank} / {n_rows} rows, {n_cols} cols")
    print(f"  Rank/n_cols = {rank / n_cols:.4f}")
    print(f"  Rank/n_rows = {rank / n_rows:.4f}")
    
    return rank, n_rows, n_cols

if __name__ == "__main__":
    probe_rank_scaling()
    
    # Exact rank for small cases
    print("\n\n=== Exact F_p rank computations ===")
    for p in [2, 3]:
        for m in [1, 2]:
            for wb in [p, p**2, 2*p**2]:
                if wb <= 20:  # keep it small
                    exact_rank_small(p, m, wb)
