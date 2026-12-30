import sys

P = "[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_ship/studies/grothendieck-kg3-werner-threshold/verify_kg3_werner.py"
src = open(P).read()

def rep(old, new, count=1):
    global src
    n = src.count(old)
    if n != count:
        print("FAIL count=%d (expected %d): %r" % (n, count, old[:80]))
        sys.exit(1)
    src = src.replace(old, new)
    print("ok:", old[:60].replace("\n", "\\n"))

# pair_job: 6-tuple unpack + separation check
rep("""        (P1, D1, s1, al1, g1), (P2, D2, s2, al2, g2) = n
        a, b = deposit(A, P1, D1, P2, D2, w)""",
"""        (P1, D1, s1, al1, g1, S1), (P2, D2, s2, al2, g2, S2) = n
        # F5: enforce the endpoint separation on the 90-bit nodes.  Each
        # normalized node has norm error below 2^-56 (REPORT.md, numerical
        # envelope), so the true squared distance exceeds the tabulated one
        # by at most 8 * 2^-56 = 2^-53, i.e. 2^127 units of 2^-180.
        # 1 - |t| = min_+- ||x +- y||^2 / 2 must exceed 36219/10^14.
        sep2 = separation(S1, S2)
        need((sep2 - (1 << 127)) * 10**14 > 36219 * (1 << 181), "endpoint separation")
        a, b = deposit(A, P1, D1, P2, D2, w)""")

# cell_job / cell_bounds docstring lemma refs (F9)
rep('''    """L8: moments  sum_b Lambda_b(T_k), k odd <= N, for a list of cells."""''',
    '''    """L7/L8: moments  sum_b Lambda_b(T_k), k odd <= N, for a list of cells."""''')
rep('''    """Coverage of every bin and the coarse remainder of L5/L8."""''',
    '''    """Coverage of every bin and the coarse remainder of L6/L7."""''')

# load(): strict integer-only unique-key JSON, both digests (F2, F9)
rep('''def load(path):
    raw = gzip.decompress(path.read_bytes())
    return json.loads(raw), hashlib.sha256(raw).hexdigest()''',
'''def _unique_object(pairs):
    keys = [k for k, _ in pairs]
    need(len(set(keys)) == len(keys), "duplicate key in JSON")
    return dict(pairs)


def _reject_constant(x):
    raise ValueError("non-integral number in JSON: " + x)


def _integers_only(x):
    if type(x) is dict:
        return all(_integers_only(v) for v in x.values())
    if type(x) is list:
        return all(_integers_only(v) for v in x)
    return type(x) is int


def load(path):
    """F2: strict input parsing.  Rejects duplicate keys, booleans, nulls,
    floats and non-integral numbers before any computation, and returns the
    certificate with the gzip and decompressed JSON SHA-256 labelled
    separately (F9)."""
    stream = path.read_bytes()
    raw = gzip.decompress(stream)
    cert = json.loads(raw, object_pairs_hook=_unique_object,
                      parse_float=_reject_constant, parse_constant=_reject_constant)
    need(_integers_only(cert), "non-integer leaf in JSON")
    return cert, hashlib.sha256(raw).hexdigest(), hashlib.sha256(stream).hexdigest()''')

# structure(): full input domain checks (F2)
rep('''def structure(cert):
    need(set(cert) == {"N", "m", "root", "radii", "cells", "pairs", "v_cert"}, "keys")
    need(sum(p[0] for p in cert["pairs"]) == 1 << WB and all(type(p[0]) is int and p[0] > 0 for p in cert["pairs"]), "weights")
    need(all(len(p[1]) == 2 for p in cert["pairs"]), "pair")
    for p in cert["pairs"]:
        for c in p[1]:
            need(set(c) == {"coef", "M", "eta"} and all(type(x) is int for r in c["coef"] for x in r), "curve data")''',
'''def _rational(pair, name):
    """F2: an exact [numerator, denominator] pair with positive denominator."""
    need(type(pair) is list and len(pair) == 2
         and all(type(x) is int for x in pair), name + " format")
    need(pair[1] > 0, name + " denominator")
    return Q(pair[0], pair[1])


def structure(cert):
    """F2: explicit input domain checks.  Every index, length, denominator
    and envelope bound is validated here so that no Python indexing
    semantics (for example a negative level) can silently redirect the
    computation.  The envelope bounds are the domains proved in REPORT.md;
    the runtime guards in the lemmas check the tighter instance-specific
    conditions."""
    need(type(cert) is dict and set(cert) == {"N", "m", "root", "radii", "cells", "pairs", "v_cert"}, "keys")
    N, m = cert["N"], cert["m"]
    need(type(N) is int and type(m) is int, "degree types")
    need(m >= 2 and N == 2 * m - 3 and 3 <= N <= 4095, "degree envelope")
    q = _rational(cert["root"], "root")
    need(0 < q < 1, "root range")
    v = _rational(cert["v_cert"], "v_cert")
    need(0 < v < 1, "v_cert range")
    rad = cert["radii"]
    need(type(rad) is list and len(rad) == 3, "radii length")
    for r in rad:
        need(_rational(r, "radius") > 0, "radius positivity")
    cells = cert["cells"]
    need(type(cells) is list and len(cells) >= 1, "cells")
    for cell in cells:
        need(type(cell) is list and len(cell) == 5
             and all(type(x) is int for x in cell), "cell format")
        l, lo, hi, rn, rd = cell
        need(l in (0, 1, 2), "cell level")
        need(rn > rd > 0, "cell radius multiplier")
        need(LEVELS[l][1] <= lo <= hi <= LEVELS[l][2], "cell bin range")
    pairs = cert["pairs"]
    need(type(pairs) is list and len(pairs) >= 1, "pairs")
    need(all(type(p) is list and len(p) == 2 and type(p[1]) is list and len(p[1]) == 2 for p in pairs), "pair")
    need(sum(p[0] for p in pairs) == 1 << WB
         and all(type(p[0]) is int and 0 < p[0] < (1 << WB) // 16 for p in pairs), "weights")
    for p in pairs:
        for c in p[1]:
            need(type(c) is dict and set(c) == {"coef", "M", "eta"}, "curve keys")
            coef, M, eta = c["coef"], c["M"], c["eta"]
            need(type(M) is int and M % 2 == 0 and 3200 <= M <= 5600, "grid size")
            e = _rational(eta, "eta")
            need(0 < e < Q(1, 10), "strip width")
            need(type(coef) is list and len(coef) == 3, "curve coordinates")
            K = len(coef[0]) // 2 if type(coef[0]) is list else 0
            need(1 <= K <= 640, "frequency envelope")
            need(all(type(r) is list and len(r) == 2 * K for r in coef), "coefficient shape")
            need(all(type(x) is int and abs(x) < 1 << 62 for r in coef for x in r), "coefficient envelope")''')

# dec -> dec_down, add dec_up (F3)
rep('''def dec(x, n):
    s = (abs(x.numerator) * 10**n) // x.denominator
    return ("-" if x < 0 else "") + str(s // 10**n) + "." + str(s % 10**n).zfill(n)''',
'''def dec_down(x, n):
    """Directed floor decimal: safe for displaying lower bounds."""
    s = (abs(x.numerator) * 10**n) // x.denominator
    return ("-" if x < 0 else "") + str(s // 10**n) + "." + str(s % 10**n).zfill(n)


def dec_up(x, n):
    """F3: directed ceiling decimal: never rounds an upper bound downward."""
    s = -((-x.numerator * 10**n) // x.denominator)
    return ("-" if s < 0 else "") + str(abs(s) // 10**n) + "." + str(abs(s) % 10**n).zfill(n)''')

# main(): platform check, joinpath, both digests, directed displays (F2,F3,F8,F9)
rep('''def main():
    here = Path(__file__).resolve()
    div = purity(here)
    check_pi()
    check_krivine()
    cert, digest = load(here.parent / "kg3_certificate.json.gz")
    structure(cert)''',
'''def main():
    here = Path(__file__).resolve()
    platform_check()
    div = purity(here)
    check_pi()
    check_krivine()
    cert, digest, gzdigest = load(here.parent.joinpath("kg3_certificate.json.gz"))
    structure(cert)''')

rep('''    print("certificate sha256      ", digest)
    print("exact division sites    ", div)
    print("pairs, N, m             ", len(cert["pairs"]), cert["N"], cert["m"])
    print("node products           ", data[5])
    print("Legendre root bound q   ", dec(q, 15))
    print("c_1 lower bound         ", dec(c1, 15))
    print("sum |c_n| upper bound   ", dec(tail, 15))
    print("uniform functional error", dec(e, 15))
    print("aliasing part           ", dec(data[1], 18))
    print("v_c lower bound         ", dec(v, 15))
    print("claimed v_cert          ", claim)
    print("K_G(3) <= 1/v_cert      ", 1 / claim, "<", dec(1 / claim + Q(1, 10**15), 15))
    print("margin over v record    ", dec(claim - RECORD_V, 15))
    print("margin under K record   ", dec(RECORD_K - 1 / claim, 15))
    print("VERIFIED")''',
'''    print("certificate gzip sha256 ", gzdigest)
    print("certificate json sha256 ", digest)
    print("exact division sites    ", div)
    print("pairs, N, m             ", len(cert["pairs"]), cert["N"], cert["m"])
    print("node products           ", data[5])
    print("Legendre root bound q   ", dec_down(q, 15))
    print("c_1 lower bound         ", dec_down(c1, 15))
    print("sum |c_n| upper bound   ", dec_up(tail, 15))
    print("uniform functional error", dec_up(e, 15))
    print("aliasing part           ", dec_up(data[1], 18))
    print("v_c lower bound         ", dec_down(v, 15))
    print("claimed v_cert          ", claim)
    print("K_G(3) <= 1/v_cert      ", 1 / claim, "<", dec_up(1 / claim, 15))
    print("margin over v record    ", dec_down(claim - RECORD_V, 15))
    print("margin under K record   ", dec_down(RECORD_K - 1 / claim, 15))
    print("VERIFIED")''')

open(P, "w").write(src)
print("ALL EDITS APPLIED")
