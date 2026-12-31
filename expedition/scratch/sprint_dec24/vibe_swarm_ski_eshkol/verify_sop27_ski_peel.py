"""SOP-27 Why-Peel verifier for ski-cube-eshkol-bridge.

Standalone exact checks (100% stdlib int, zero floats, zero bare asserts)
of the new bedrock identities discovered during the SOP-27 recursive
why-peel. Run with Python 3.10+:

  PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_sop27_ski_peel.py
  PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_sop27_ski_peel.py
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_sop27_ski_peel.py

All three modes must produce byte-identical stdout and 0 B stderr.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb


def check(ok, *witness):
    if not ok:
        raise ValueError(witness)


# ---------------------------------------------------------------------------
# Tree utilities (same conventions as verify_ski_eshkol_breakthrough.py)
# ---------------------------------------------------------------------------

def fold(head, *args):
    for arg in args:
        head = head, arg
    return head


def split(t):
    args = []
    while isinstance(t, tuple):
        t, a = t
        args.append(a)
    return t, args[::-1]


def show(t):
    if isinstance(t, str):
        return t
    return '(' + show(t[0]) + show(t[1]) + ')'


def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])


def head_step(t):
    h, args = split(t)
    if h == 'I' and args:
        return fold(*args)
    if len(args) >= 3:
        a, b, c, *rest = args
        if h == 'S':
            return fold(a, c, (b, c), *rest)
        if h == 'B':
            return fold(a, (b, c), *rest)
        if h == 'C':
            return fold(a, c, b, *rest)
    return None


def roots(t, alphabet):
    if 'I' in alphabet:
        yield 'I', t
    if isinstance(t, tuple):
        u, v = t
        if isinstance(v, tuple) and 'B' in alphabet:
            yield fold('B', u, *v)
        if isinstance(u, tuple):
            if 'C' in alphabet:
                yield fold('C', u[0], v, u[1])
            if 'S' in alphabet and isinstance(v, tuple) and v[1] == u[1]:
                yield fold('S', u[0], v[0], u[1])


def inverse_head(t, alphabet):
    """Head predecessors: roots + left-spine recursion only."""
    yield from roots(t, alphabet)
    if isinstance(t, tuple):
        for left in inverse_head(t[0], alphabet):
            yield left, t[1]


def all_steps(t):
    """All one-step full reducts (any context)."""
    u = head_step(t)
    if u is not None:
        yield u
    if isinstance(t, tuple):
        for lu in all_steps(t[0]):
            yield lu, t[1]
        for ru in all_steps(t[1]):
            yield t[0], ru


@lru_cache(None)
def trees(n, alphabet):
    if n == 1:
        return tuple(alphabet)
    return tuple((a, b) for k in range(1, n) for a in trees(k, alphabet)
                 for b in trees(n - k, alphabet))


# ---------------------------------------------------------------------------
# PEEL (a): The atomic-collapse invariant and the 3->6 jump for W
# ---------------------------------------------------------------------------

def peel_a_atomic_collapse():
    """Bedrock: I is the ONLY cube combinator whose contractum can be an atom.

    S f g z -> f z (g z) : always ((f z) (g z)), an application node.
    B f g z -> f (g z)   : always an application node.
    C f g z -> f z g     : always ((f z) g), an application node.
    I z     -> z         : atom iff z is an atom.

    Therefore in {S,B,C} (no I), no composite term can ever reduce to an
    atom. This forces the W implementer to route all structure through
    application-preserving steps, explaining the 3->6 cost jump.
    """
    # 1. Contractum shape analysis: for each rule, check RHS is never an atom
    #    (except I with atomic argument).
    # S: RHS = (f z) (g z) -- always a tuple
    f, g, z = 'f', 'g', 'z'
    s_rhs = fold(f, z, (g, z))
    check(isinstance(s_rhs, tuple), 'S contractum must be application')
    # B: RHS = f (g z) -- always a tuple
    b_rhs = fold(f, (g, z))
    check(isinstance(b_rhs, tuple), 'B contractum must be application')
    # C: RHS = (f z) g -- always a tuple
    c_rhs = fold(f, z, g)
    check(isinstance(c_rhs, tuple), 'C contractum must be application')
    # I: RHS = z -- atom iff z is atom
    i_rhs_atom = head_step(fold('I', 'z'))
    check(i_rhs_atom == 'z', 'I contractum on atom is atom')
    i_rhs_comp = head_step(fold('I', ('a', 'b')))
    check(i_rhs_comp == ('a', 'b'), 'I contractum on composite is composite')

    # 2. Exhaustive: no closed F over {S,B,C} up to size 5 reduces F x to atom x.
    #    (If such F existed, it would be an "identity" without I.)
    alpha = 'SBC'
    tested = 0
    for n in range(1, 6):
        for F in trees(n, alpha):
            fx = fold(F, 'x')
            # BFS to normal form, bounded
            frontier = {show(fx): fx}
            seen = set(frontier)
            reaches_atom = False
            for _ in range(12):
                nxt = {}
                for s, t in frontier.items():
                    if isinstance(t, str):
                        reaches_atom = True
                        break
                    for u in all_steps(t):
                        su = show(u)
                        if su not in seen:
                            seen.add(su)
                            nxt[su] = u
                if reaches_atom:
                    break
                if not nxt:
                    break
                frontier = nxt
            check(not reaches_atom, 'no SBC identity', n, show(F))
            tested += 1
    print('peel-a atomic-collapse: SBC identity search', tested, 'terms, 0 reach atom')

    # 3. With I, identity IS achievable at size 1 (I itself).
    check(head_step(fold('I', 'x')) == 'x', 'I is identity')
    # B I also works: B I f x -> I (f x) -> f x... no, B I f x = I (f x) -> f x.
    # Actually B I x = I x? No: B I f x -> I (f x) -> f x. So B I is NOT identity
    # on one argument. Let me check: B I x -> ? B needs 3 args. B I x is
    # under-saturated. So the only size-1 identity is I.
    print('peel-a atomic-collapse: I is unique size-1 identity')

    # 4. CC rotator: CC f g z -> g z f in exactly 2 steps (cyclic shift).
    D = fold('C', 'C')
    t0 = fold(D, 'f', 'g', 'z')
    t1 = head_step(t0)
    check(t1 is not None, 'CC step 1 exists')
    t2 = head_step(t1)
    check(t2 is not None, 'CC step 2 exists')
    check(show(t2) == show(fold('g', 'z', 'f')), 'CC f g z -> g z f',
          show(t0), show(t1), show(t2))
    check(head_step(t2) is None, 'CC rotator normal after 2 steps')
    print('peel-a CC-rotator: CC f g z ->', show(t1), '->', show(t2),
          '(2 steps, cyclic shift)')

    # 5. Distance invariant: d = |F| - 1 + sum(|z| over S steps).
    #    Verify on the three W optimizers.
    def trace_distance(F, target, max_steps=20):
        """Full reduction; return (steps, sum_of_S_copy_sizes, path)."""
        t = fold(F, 'x', 'y')
        path = [show(t)]
        s_copy_sum = 0
        for _ in range(max_steps):
            if show(t) == show(target):
                return len(path) - 1, s_copy_sum, path
            stepped = False
            for u in all_steps(t):
                # Detect if this is an S step by comparing sizes
                h, args = split(t)
                # Find which redex fired: check all possible head steps
                # Simpler: just track size change
                delta = size(u) - size(t)
                # S step: delta = |z| - 1; B/C/I step: delta = -1
                if delta >= 0:
                    s_copy_sum += delta + 1  # |z| = delta + 1
                t = u
                path.append(show(t))
                stepped = True
                break
            if not stepped:
                break
        return -1, s_copy_sum, path

    target = fold('x', 'y', 'y')
    # CSI: size 3, expect d=3, one S step copying y (|z|=1)
    csi = fold('C', 'S', 'I')
    d, ssum, path = trace_distance(csi, target)
    check(d == 3, 'CSI distance', d, path)
    check(size(csi) - 1 + ssum == d, 'CSI distance invariant', size(csi), ssum, d)
    print('peel-a distance-invariant: CSI size', size(csi), 'd', d,
          'S-copy-sum', ssum, 'path', ' -> '.join(path))

    # S(CI): size 3, expect d=3
    sci = fold('S', fold('C', 'I'))
    d, ssum, path = trace_distance(sci, target)
    check(d == 3, 'S(CI) distance', d, path)
    check(size(sci) - 1 + ssum == d, 'S(CI) distance invariant')
    print('peel-a distance-invariant: S(CI) size', size(sci), 'd', d,
          'S-copy-sum', ssum)

    # C(S(CC)(CC)): size 6, expect d=6
    D = fold('C', 'C')
    csc = fold('C', fold('S', D, D))
    d, ssum, path = trace_distance(csc, target)
    check(d == 6, 'C(S(CC)(CC)) distance', d, path)
    check(size(csc) - 1 + ssum == d, 'C(S(CC)(CC)) distance invariant')
    print('peel-a distance-invariant: C(S(CC)(CC)) size', size(csc), 'd', d,
          'S-copy-sum', ssum)

    # 6. The lower bound: d >= |F| because at least one S step must copy y.
    #    Equality iff exactly one S step copies an atom (|z|=1) and no other S.
    #    For CSI: |F|=3, d=3, ssum=1 (one S copying atom y). 3-1+1=3. OK.
    #    For C(S(CC)(CC)): |F|=6, d=6, ssum=1. 6-1+1=6. OK.
    print('peel-a bedrock: d = |F|-1 + Sum|z| >= |F| (one S must copy y, |z|>=1)')
    print('peel-a PASS')


# ---------------------------------------------------------------------------
# PEEL (b): Tagged vs untagged inversion; collision sizes and peak formulas
# ---------------------------------------------------------------------------

def peel_b_collisions():
    """Bedrock: syntactic non-erasure (every input leaf appears in output)
    does NOT imply injective inversion. Tagged rules (distinct variables per
    slot) are injective iff non-erasing; untagged rules collide because
    different tree structures can produce the same output.
    """
    vertices = ('S', 'SB', 'SI', 'SC', 'SBI', 'SBC', 'SCI', 'SBCI')
    expected_first = [7, 4, 2, 4, 2, 4, 2, 2]
    expected_peak_fn = {
        'S':   lambda N: N // 3,
        'SB':  lambda N: 2 * N // 3,
        'SI':  lambda N: N + 1,
        'SC':  lambda N: N - 1,
        'SBI': lambda N: N + 1 + N // 3,
        'SBC': lambda N: N - 1 + N // 3,
        'SCI': lambda N: 2 * N,
        'SBCI': lambda N: 2 * N,
    }

    first = {}
    for N in range(11):
        targets = trees(N + 1, 'S')
        check(len(targets) == comb(2 * N, N) // (N + 1), 'Catalan', N)
        peaks = [0] * 8
        for t in targets:
            for j, v in enumerate(vertices):
                preds = list(inverse_head(t, v))
                unique = set(show(p) for p in preds)
                check(len(unique) == len(preds), 'distinct head preds', v, show(t))
                d = len(unique)
                if d > peaks[j]:
                    peaks[j] = d
                if d >= 2 and v not in first:
                    first[v] = N + 1
        for j, v in enumerate(vertices):
            exp = expected_peak_fn[v](N) if N > 0 else (1 if 'I' in v else 0)
            check(peaks[j] == exp, 'peak', v, N, peaks[j], exp)

    check([first[v] for v in vertices] == expected_first,
          'first collisions', [first[v] for v in vertices])
    print('peel-b first-collisions', *[first[v] for v in vertices])

    # Tagged vs untagged: verify that a tagged non-erasing rule is injective.
    # S f g z -> f z (g z) with distinct f,g,z: from output (f z) (g z),
    # we can read f = left-left, z = left-right = right-right, g = right-left.
    # This is unique. But untagged: S S S z and other terms can collide.
    # Verify: for output S S (2 leaves), SI has 2 head predecessors.
    t_ss = fold('S', 'S')
    preds_si = list(inverse_head(t_ss, 'SI'))
    check(len(set(show(p) for p in preds_si)) == 2, 'SI collision at SS',
          [show(p) for p in preds_si])
    print('peel-b tagged-vs-untagged: SI collision at S S:',
          sorted(show(p) for p in preds_si))

    # The information-theoretic obstruction: non-erasure preserves leaf
    # MULTISET but not tree STRUCTURE. Different bracketings can yield the
    # same output because the free tree algebra has nontrivial identities
    # under reduction (e.g., I (S S) and (I S) S both reduce to S S).
    # Verify: I (S S) -> S S and (I S) S -> S S.
    check(head_step(fold('I', fold('S', 'S'))) == fold('S', 'S'), 'I(SS)->SS')
    check(head_step(fold(fold('I', 'S'), 'S')) == fold('S', 'S'), '(IS)S->SS')
    print('peel-b obstruction: I(SS) and (IS)S both -> SS (structure collision)')
    print('peel-b PASS')


# ---------------------------------------------------------------------------
# PEEL (c): Formal Leibniz vs finite-difference defect; Witt carry bedrock
# ---------------------------------------------------------------------------

def tau(a, p):
    """Teichmüller lift: a^p mod p^2."""
    q = p * p
    return pow(a % q, p, q)


def carry(a, b, p):
    """Witt carry kappa(a,b) = (tau(a)+tau(b)-tau(a+b))/p mod p."""
    d = tau(a, p) + tau(b, p) - tau(a + b, p)
    check(d % p == 0, 'carry divisible by p', a, b, p, d)
    return (d // p) % p


def peel_c_algebra():
    """Bedrock: formal Leibniz is exact over A[eps]/(eps^2) because eps^2=0
    EXACTLY. The p-step finite difference has defect p*Df*Dg because p^2=0
    in A but the quotient (f(x+p)-f(x))/p maps the killed p^2 term to a
    nonzero p term. The Witt carry kappa is the cocycle measuring this.
    """
    for p in (2, 3, 5, 7):
        q = p * p

        # T2 test: Teichmüller lift is independent of integer lift.
        # If a === b (mod p), then a^p === b^p (mod p^2).
        for a in range(p):
            ta = tau(a, p)
            for k in range(p):
                check(tau(a + k * p, p) == ta, 'Teich lift independence',
                      p, a, k)
        # tau is multiplicative mod p^2.
        for a, b in product(range(p), repeat=2):
            check(tau(a * b, p) == (tau(a, p) * tau(b, p)) % q,
                  'Teich multiplicative', p, a, b)
        # Every element of Z/p^2 is uniquely tau(a) + p*u.
        elems = {(tau(a, p) + p * u) % q for a, u in product(range(p), repeat=2)}
        check(elems == set(range(q)), 'Teich decomposition', p)

        # Witt carry: not identically zero; telescoping sum = 1 mod p.
        nonzero = 0
        tele = 0
        for a, b in product(range(p), repeat=2):
            c = carry(a, b, p)
            nonzero += bool(c)
            # Cocycle identity (associativity of Witt addition)
            for d in range(p):
                lhs = (c + carry(a + b, d, p)) % p
                rhs = (carry(b, d, p) + carry(a, b + d, p)) % p
                check(lhs == rhs, 'cocycle', p, a, b, d)
        for a in range(p):
            tele += carry(a, 1, p)
        check(nonzero > 0, 'carry not identically zero', p)
        check(tele % p == 1, 'carry telescopes to 1', p, tele)

        # Formal Leibniz over dual numbers: f(a+pv) = f(a) + p*f'(a)*v mod p^2.
        # Test on monomials X^n.
        for n in range(1, 5):
            for a in range(q):
                for v in range(p):
                    lhs = pow(a + p * v, n, q)
                    rhs = (pow(a, n, q) + p * n * pow(a, n - 1, q) * v) % q
                    check(lhs == rhs, 'formal Leibniz', p, n, a, v)

        # Finite-difference defect: D(fg) - f*Dg - g*Df = p*Df*Dg.
        # where Df = (f(x+p)-f(x))/p over integers.
        for na in range(1, 4):
            for nb in range(1, 4):
                for x in range(q):
                    fa = x ** na
                    fb = x ** nb
                    fa1 = (x + p) ** na
                    fb1 = (x + p) ** nb
                    Df = (fa1 - fa) // p
                    Dg = (fb1 - fb) // p
                    Dfg = (fa1 * fb1 - fa * fb) // p
                    defect = Dfg - fa * Dg - fb * Df
                    check(defect == p * Df * Dg, 'FD defect', p, na, nb, x)

        # The bedrock distinction: eps^2 = 0 in A[eps]/(eps^2) EXACTLY,
        # but in A = Z/p^2, p^2 = 0 while (f(x+p)-f(x))/p "sees" the p^2
        # term as p*(something). Verify: (x+p)^2 = x^2 + 2px + p^2.
        # Mod p^2: (x+p)^2 = x^2 + 2px. But ((x+p)^2 - x^2)/p = 2x + p.
        # The extra p is the defect.
        for x in range(q):
            diff_quot = ((x + p) ** 2 - x ** 2) // p
            check(diff_quot == 2 * x + p, 'FD quotient sees p', p, x)
            check((diff_quot - 2 * x) % q == p % q, 'defect is p', p, x)

        print('peel-c ring', p, 'carry-nonzero', nonzero,
              'tele', tele % p, 'Leibniz-exact FD-defect-p*Df*Dg')

    # Proposition D: multilinear zero-carry test.
    # A scalar multilinear form has zero second Witt digit on all-Teichmüller
    # inputs iff at most one coefficient is nonzero and that coefficient is
    # a Teichmüller lift.
    for p in (2, 3):
        q = p * p
        # Test all 2-input linear forms: c1*x1 + c2*x2 on Teichmüller inputs.
        good = 0
        for c1, c2 in product(range(q), repeat=2):
            exact = all(
                (c1 * tau(x, p) + c2 * tau(y, p) - tau(c1 * x + c2 * y, p)) % q == 0
                for x, y in product(range(p), repeat=2)
            )
            expected = ((c1 == 0 or c2 == 0)
                        and (c1 == tau(c1, p) or c1 == 0)
                        and (c2 == tau(c2, p) or c2 == 0))
            # More precisely: at most one nonzero, and it must be Teichmüller.
            nonzero_coeffs = [c for c in (c1, c2) if c != 0]
            expected = (len(nonzero_coeffs) <= 1
                        and all(c == tau(c, p) for c in nonzero_coeffs))
            check(exact == expected, 'multilinear zero-carry', p, c1, c2)
            good += exact
        check(good == 2 * p - 1, 'multilinear count', p, good)
        print('peel-c multilinear', p, 'pass', good, 'of', q * q)

    print('peel-c PASS')


# ---------------------------------------------------------------------------
# PEEL (d): The 2q+1 fanout accounting for hidden S parents
# ---------------------------------------------------------------------------

def peel_d_fanout():
    """Bedrock: each hidden S parent at precision q requires a 'matched pair'
    in the output where the copied argument z has all color counts divisible
    by q. Minimum |z| = q (one color). The matched pair structure forces the
    second occurrence to be a proper application of the first (+1 leaf).
    So each hidden S parent costs at least q + (q+1) = 2q+1 leaves.
    Within a run of r consecutive matches, starting sizes strictly increase,
    giving total cost >= r(2q+1) + (r-1)(qr/2 - 1) >= r(2q+1).
    """
    for q in (2, 3):
        for n in range(1, 12):
            targets = trees(n, 'S')
            max_hidden = 0
            for t in targets:
                hidden = 0
                for p in inverse_head(t, 'S'):
                    h, args = split(p)
                    if h == 'S' and len(args) >= 3:
                        z = args[2]
                        if size(z) % q == 0:
                            hs = head_step(p)
                            if hs is not None and show(hs) == show(t):
                                hidden += 1
                if hidden > max_hidden:
                    max_hidden = hidden
            expected = (n - 1) // (2 * q + 1)
            check(max_hidden == expected, 'hidden bound', q, n,
                  max_hidden, expected)
        print('peel-d hidden-S q', q, 'bound floor((n-1)/(2q+1)) verified n=1..11')

    # First hidden tree has exactly 2q+2 leaves (head + q + (q+1)).
    for q in (2, 3):
        first_n = None
        for n in range(1, 16):
            for t in trees(n, 'S'):
                for p in inverse_head(t, 'S'):
                    h, args = split(p)
                    if h == 'S' and len(args) >= 3:
                        z = args[2]
                        if size(z) % q == 0:
                            hs = head_step(p)
                            if hs is not None and show(hs) == show(t):
                                first_n = n
                                break
                if first_n:
                    break
            if first_n:
                break
        check(first_n == 2 * q + 2, 'first hidden size', q, first_n)
        print('peel-d first-hidden q', q, 'at n =', first_n, '(= 2q+2)')

    # The 2q+1 accounting: verify that for a single hidden S parent,
    # the output must contain a matched pair costing >= 2q+1 leaves.
    # Construction: z of size q (all S), output = S z (S z) has the match.
    # Actually the minimal output is: head S, then args include z and (S z).
    # Let me verify: for q=2, the minimal hidden output has 6 leaves.
    # Build: z = S S (size 2). Output = S (S S) (S (S S))? No...
    # The S predecessor is S f g z where f z (g z) = output.
    # For the output to have a "match" a_j = (u a_{j-1}), we need the
    # S step to produce f z and g z where one is an application of the other.
    # Minimal: f = S, g = S, z = S S (size q=2).
    # S S S (S S) -> S (S S) (S (S S)).
    # Output: S (S S) (S (S S)) has leaves: S, S, S, S, S, S = 6. OK!
    for q in (2, 3):
        z = fold(*(['S'] * q))
        # Build S f g z where f = S, g = S (so f z = S z, g z = S z)
        # But we need f z and g z to be different positions in the output.
        # Actually the output of S f g z is f z (g z).
        # For a head predecessor, the output must be in head-normal form.
        # Let me just verify the size accounting directly.
        src = fold('S', 'S', 'S', z)  # S S S z
        out = head_step(src)
        check(out is not None, 'S step fires', q)
        # out = S z (S z) = fold('S', z, fold('S', z))
        expected_out = fold('S', z, fold('S', z))
        check(show(out) == show(expected_out), 'S S S z -> S z (S z)', q,
              show(out), show(expected_out))
        out_size = size(out)
        check(out_size == 2 * q + 2, 'output size 2q+2', q, out_size)
        # The copied z has size q, divisible by q. Hidden!
        check(size(z) % q == 0, 'z size divisible by q', q)
        print('peel-d fanout-accounting q', q,
              'src', show(src), '-> out', show(out),
              'out-size', out_size, '(= 2q+2)')

    print('peel-d PASS')


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

if __name__ == '__main__':
    peel_a_atomic_collapse()
    peel_b_collisions()
    peel_c_algebra()
    peel_d_fanout()
    print('SOP27-PEEL PASS')
