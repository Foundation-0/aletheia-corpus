#!/usr/bin/env python3
"""Novel adversarial mutation families against the CANDIDATE verifier.

This script (unlike independent_audit_recheck.py) deliberately loads the
candidate's verify_spherical_codes.py -- from a writable COPY of the snapshot
passed as argv[1] -- because its purpose is to attack that code.

Each family states its expectation:
  REJECT  -> the candidate must raise its own `Invalid`
  ACCEPT  -> a mathematically valid variant that the candidate should accept
Any other exception, or the wrong outcome, is reported as a FINDING.
Several families are *identity-preserving*: the pair/triangle polynomial
identities remain exactly true and ONLY positive semidefiniteness is broken, so
the exact LDL check is the sole guard (these isolate the PSD criterion).
"""
import copy
import importlib.util
import json
import os
import sys
from fractions import Fraction as Fr

ROOT = os.path.abspath(sys.argv[1])
spec = importlib.util.spec_from_file_location("cand_verifier", os.path.join(ROOT, "verify_spherical_codes.py"))
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)

results = []


def outcome(fn):
    try:
        fn()
        return "ACCEPT", ""
    except v.Invalid as e:
        return "REJECT", str(e)
    except Exception as e:  # noqa: BLE001  -- a crash is itself a finding
        return "CRASH", "%s: %s" % (type(e).__name__, e)


def fam(label, expect, fn, note=""):
    got, msg = outcome(fn)
    ok = got == expect
    results.append((label, expect, got, msg, ok))
    print("%-4s %-62s expect=%-6s got=%-6s %s%s" % ("OK" if ok else "FIND", label, expect, got, msg,
                                                     (" | " + note) if note else ""))


def cert(name):
    with open(os.path.join(ROOT, "certificates", name + ".json"), "rb") as fh:
        return v.load(fh.read())


def lower(M):
    return [[str(M[i][j]) for j in range(i + 1)] for i in range(len(M))]


def full(rows):
    n = len(rows)
    M = [[None] * n for _ in range(n)]
    for i, r in enumerate(rows):
        for j, x in enumerate(r):
            M[i][j] = M[j][i] = Fr(x)
    return M


def reverify(o):
    v.verify(v.load(json.dumps(o).encode()))


def nullspace(cols, nvars):
    """Exact rational nullspace of the linear map given as list of dict-columns."""
    keys = sorted({k for c in cols for k in c})
    rows = [[Fr(c.get(k, 0)) for c in cols] for k in keys]
    piv = []
    r = 0
    for c in range(nvars):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        pr = rows[r]
        inv = 1 / pr[c]
        rows[r] = [x * inv for x in pr]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
        if r == len(rows):
            break
    free = [c for c in range(nvars) if c not in piv]
    basis = []
    for f in free:
        x = [Fr(0)] * nvars
        x[f] = Fr(1)
        for i, c in enumerate(piv):
            x[c] = -rows[i][f]
        basis.append(x)
    return basis


def my_psd(M):
    n = len(M)
    A = [[Fr(x) for x in r] for r in M]
    for k in range(n):
        p = A[k][k]
        if p < 0:
            return False
        if p == 0:
            if any(A[k][j] for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            f = A[i][k] / p
            for j in range(k + 1, n):
                A[i][j] -= f * A[k][j]
    return True


def main():
    c24 = cert("cell24")
    b4 = cert("b4")
    s13 = cert("s13")
    lp = v.load(open(os.path.join(ROOT, "lp_obstructions.json"), "rb").read())

    # sanity: baseline accepted
    fam("baseline cell24 accepted", "ACCEPT", lambda: reverify(c24))
    fam("baseline b4 accepted", "ACCEPT", lambda: reverify(b4))

    # ---- M1: B made indefinite, U lowered consistently -> FALSE claim A(4,1/2)<=23 (24-cell exists)
    o = copy.deepcopy(c24)
    U = Fr(o["U"])
    B = full(o["B"])
    delta = U - Fr(23) - Fr(1, 10 ** 6) - (U - 24)  # makes new U just below 24
    delta = U - Fr(239999, 10000)
    B[0][0] -= delta
    o["B"] = lower(B)
    o["U"] = str(U - delta)
    o["floor"] = 23
    fam("M1 B indefinite (b11 lowered, U,floor lowered: false A(4,1/2)<=23)", "REJECT", lambda: reverify(o),
        "identities untouched; only B-PSD guards")

    # ---- M2/M3: Hankel-kernel perturbation of P[0] and P[1] (pair identity preserved, PSD broken)
    for idx in (0, 1):
        o = copy.deepcopy(b4)
        P = full(o["P"][idx])
        K = [[Fr(0)] * len(P) for _ in P]
        # T1^2 = (T0+T2)/2 ; T0*T2 = T2  ->  K11=1, K02=K20=-1/4, K00=-1/2 maps to 0
        K[1][1] = Fr(1)
        K[0][2] = K[2][0] = Fr(-1, 4)
        K[0][0] = Fr(-1, 2)
        z = [{(i,): 1} for i in range(len(P))]
        assert_zero = v.gram(K, z)
        lam = Fr(10) * (abs(P[0][0]) + 1)
        P2 = [[P[i][j] + lam * K[i][j] for j in range(len(P))] for i in range(len(P))]
        o["P"][idx] = lower(P2)
        fam("M%d P[%d] + lam*K, K in kernel of Gram map (gram(K)==%s)" % (2 + idx, idx, assert_zero),
            "REJECT", lambda o=o: reverify(o), "pair identity exact; only P-PSD guards")

    # ---- M4: G-block kernel perturbation (triangle identity preserved, PSD broken)
    s = Fr(b4["s"])
    specs = {name: z for name, _, z in v.blocks(b4["D"], b4["style"], s)}
    found = None
    for name in sorted(specs, key=lambda k: len(specs[k])):
        z = specs[name]
        n = len(z)
        if n > 14:
            continue
        cols, idxs = [], []
        for i in range(n):
            for j in range(i + 1):
                E = [[Fr(0)] * n for _ in range(n)]
                E[i][j] = E[j][i] = Fr(1)
                cols.append(v.gram(E, z))
                idxs.append((i, j))
        ns = nullspace(cols, len(cols))
        if ns:
            found = (name, n, ns[0], idxs)
            break
    if found:
        name, n, vec, idxs = found
        K = [[Fr(0)] * n for _ in range(n)]
        for (i, j), c in zip(idxs, vec):
            K[i][j] = K[j][i] = c
        o = copy.deepcopy(b4)
        G = full(o["G"][name])
        zero = v.gram(K, specs[name])
        # choose lam large enough that G + lam K is not PSD (try both signs)
        for lam in [Fr(10) ** e * sg for e in range(1, 40) for sg in (1, -1)]:
            G2 = [[G[i][j] + lam * K[i][j] for j in range(n)] for i in range(n)]
            if not my_psd(G2):
                break
        o["G"][name] = lower(G2)
        fam("M4 %s + lam*K, K in kernel of Reynolds-Gram map (gram(K)=={})=%s" % (name, zero == {}),
            "REJECT", lambda: reverify(o), "triangle identity exact; only G-PSD guards")
    else:
        fam("M4 G-block kernel attack: map injective on blocks n<=14 (no identity-preserving PSD break)",
            "ACCEPT", lambda: None)

    # ---- M5: negative zero-index patch constant compensated in G00[0][0] (identity preserved)
    o = copy.deepcopy(b4)
    G = full(o["G"]["G00"])
    dlt = Fr(1, 1000)
    G[0][0] += dlt
    o["G"]["G00"] = lower(G)
    o["patch"] = [e for e in o["patch"]] + [[0, 0, 0, str(-dlt)]]
    fam("M5 zero-index patch = -1/1000 compensated by G00[0][0]+1/1000", "REJECT", lambda: reverify(o),
        "identity exact; only patch-sign guard")
    # positive control of the same compensation with + sign
    o = copy.deepcopy(b4)
    G = full(o["G"]["G00"])
    G[0][0] -= 0  # unchanged
    o["patch"] = [e for e in o["patch"]] + [[0, 0, 0, "1/1000"]]
    o["B"] = lower([[Fr(x) for x in r] for r in full(o["B"])])
    Bm = full(o["B"])
    # adding +1/1000 constant to corr requires b22 - 1/1000 ... b22 also in f2 -> expect REJECT (identity)
    fam("M5b unbalanced extra +constant patch (identity broken)", "REJECT", lambda: reverify(o))

    # ---- M6: patch index permutation semantics
    o = copy.deepcopy(b4)
    idx = {tuple(e[:3]) for e in o["patch"]}
    for n_, e in enumerate(o["patch"]):
        i, j, k = e[:3]
        if i != j and (j, i, k) not in idx:
            o["patch"][n_] = [j, i, k, e[3]]
            break
    fam("M6 bv patch index (i,j,k)->(j,i,k) (R-invariant, still valid)", "ACCEPT", lambda: reverify(o),
        "positive control of Reynolds semantics")
    o = copy.deepcopy(c24)
    idx = {tuple(e[:3]) for e in o["patch"]}
    pos = None
    for n_, e in enumerate(o["patch"]):
        i, j, k = e[:3]
        if j != k and (i, k, j) not in idx:
            pos = n_
            o["patch"][n_] = [i, k, j, e[3]]
            break
    fam("M6b contact patch (i,j,k)->(i,k,j) (fixes u; (s-u) invariant -> valid)", "ACCEPT",
        lambda: reverify(o))
    o = copy.deepcopy(c24)
    for n_, e in enumerate(o["patch"]):
        i, j, k = e[:3]
        if i != j and (j, i, k) not in idx:
            o["patch"][n_] = [j, i, k, e[3]]
            break
    fam("M6c contact patch (i,j,k)->(j,i,k) (moves the (s-u) variable -> identity breaks)", "REJECT",
        lambda: reverify(o))

    # ---- M7: asymmetric lower-triangle injection (row i given i+2 entries)
    o = copy.deepcopy(b4)
    o["G"]["G00"][3] = o["G"]["G00"][3] + [o["G"]["G00"][4][3]]
    fam("M7 lower-triangle row extended by upper entry", "REJECT", lambda: reverify(o))

    # ---- M8: swap same-shape blocks attached to different localizers (G20 <-> G40)
    o = copy.deepcopy(b4)
    o["G"]["G20"], o["G"]["G40"] = o["G"]["G40"], o["G"]["G20"]
    fam("M8 swap G20<->G40 (same basis, different localizer)", "REJECT", lambda: reverify(o))

    # ---- M9: rational edge cases in deep positions
    for lab, tok in [("leading-zero denominator", "1/02"), ("zero over one", "0/1"), ("neg zero ratio", "-0/5"),
                     ("hex", "0x1"), ("underscore digits", "1_0"), ("unicode minus", "\u22121"),
                     ("fullwidth slash", "1\uff0f2"), ("empty", "")]:
        o = copy.deepcopy(b4)
        o["G"]["G31"][0][0] = tok
        fam("M9 deep rational token '%s' (%s)" % (tok.encode("unicode_escape").decode(), lab), "REJECT",
            lambda o=o: reverify(o))

    # ---- M10: semantics-preserving variants the verifier SHOULD accept, but the catalog must bind
    o = copy.deepcopy(b4)
    o["a"] = o["a"] + ["0", "0"]
    r_old = max(o["D"], (len(o["a"]) - 2) // 2)
    r_new = max(o["D"], len(o["a"]) // 2)
    for t in (0, 1):
        P = full(o["P"][t])
        n_new = r_new + 1 - t
        P2 = [[P[i][j] if i < len(P) and j < len(P) else Fr(0) for j in range(n_new)] for i in range(n_new)]
        o["P"][t] = lower(P2)
    fam("M10a append zero Gegenbauer coeffs + zero-pad P (valid) -> verify()", "ACCEPT", lambda: reverify(o))
    fam("M10b ... same object through check_row (portfolio binds L)", "REJECT",
        lambda: v.check_row("b4", v.catalog()["b4"], json.dumps(o).encode()))
    o = copy.deepcopy(b4)
    Bm = full(o["B"])
    Bm[0][0] += Fr(1, 10000)
    o["B"] = lower(Bm)
    o["U"] = str(Fr(o["U"]) + Fr(1, 10000))
    fam("M10c raise b11 and U by 1/10000 (valid weaker cert) -> verify()", "ACCEPT", lambda: reverify(o))
    fam("M10d ... through check_row (portfolio binds U)", "REJECT",
        lambda: v.check_row("b4", v.catalog()["b4"], json.dumps(o).encode()))
    o = copy.deepcopy(b4)
    o["style"] = "extra"
    for name, _, z in v.blocks(o["D"], "extra", Fr(o["s"])):
        if name not in o["G"]:
            o["G"][name] = [["0"] * (i + 1) for i in range(len(z))]
    fam("M10e style->extra with zero extra-localizer blocks (valid) -> verify()", "ACCEPT", lambda: reverify(o))
    fam("M10f ... through check_row (portfolio binds style)", "REJECT",
        lambda: v.check_row("b4", v.catalog()["b4"], json.dumps(o).encode()))
    o = copy.deepcopy(cert("t15"))
    o["N"] = 0
    fam("M10g Tammes row N->0 through check_row", "REJECT",
        lambda: v.check_row("t15", v.catalog()["t15"], json.dumps(o).encode()))

    # ---- M11: s tightened without rebuilding (h(x) changes) -> identity must break
    o = copy.deepcopy(b4)
    o["s"] = "47/100"
    fam("M11 s 12/25 -> 47/100 with unchanged data", "REJECT", lambda: reverify(o))

    # ---- M12: JSON-level novel encodings
    raw = open(os.path.join(ROOT, "certificates", "e8.json"), "rb").read()
    fam("M12a UTF-8 BOM prefix", "REJECT", lambda: v.verify(v.load(b"\xef\xbb\xbf" + raw)))
    fam("M12b lone surrogate escape in id", "REJECT",
        lambda: v.verify(v.load(raw.replace(b'"e8"', b'"\\ud800"', 1))))
    fam("M12c overlong UTF-8 encoding of '/'", "REJECT",
        lambda: v.verify(v.load(raw.replace(b'"1/2"', b'"1\xc0\xaf2"', 1))))
    fam("M12d key reorder + whitespace (valid)", "ACCEPT",
        lambda: v.verify(v.load(json.dumps(dict(reversed(list(v.load(raw).items()))), indent=3).encode())))
    fam("M12e JSON int for rational field 'a'", "REJECT",
        lambda: v.verify(v.load(raw.replace(b'"8"', b'8', 1))))

    # ---- M13: LP obstruction novel attacks
    fam("M13a LP atom at -1 with weight 23 (odd moments fail)", "REJECT",
        lambda: v.obstruction([24, [["-1", "23"]]], 4, Fr(12, 25), 22))
    fam("M13b LP size == floor (no separation)", "REJECT",
        lambda: v.obstruction([22, [["0", "21"]]], 4, Fr(12, 25), 22))
    fam("M13c LP empty atom list", "REJECT", lambda: v.obstruction([24, []], 4, Fr(12, 25), 22))
    fam("M13d LP atom just above s", "REJECT",
        lambda: v.obstruction([24, [["12/25", "11"], ["12000001/25000000", "12"]]], 4, Fr(12, 25), 22))
    real = lp["b4"]
    split = [real[0], [[x, str(Fr(w) / 2)] for x, w in real[1]] + [[x, str(Fr(w) / 2)] for x, w in real[1]]]
    fam("M13e LP atoms split into duplicate halves (valid)", "ACCEPT",
        lambda: v.obstruction(split, 4, Fr(12, 25), 22))
    bumped = [real[0] + 1, [[real[1][0][0], str(Fr(real[1][0][1]) + 1)]] + real[1][1:]]
    fam("M13f LP M+1 with extra unit mass on first atom", "REJECT",
        lambda: v.obstruction(bumped, 4, Fr(12, 25), 22))

    # ---- M14: manifest symlink / CRLF
    import hashlib
    import tempfile
    from pathlib import Path
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        (base / "certificates").mkdir()
        tgt = base / "real.json"
        tgt.write_bytes(raw)
        (base / "certificates" / "e8.json").symlink_to(tgt)
        line = (hashlib.sha256(raw).hexdigest() + "  certificates/e8.json\n").encode()
        fam("M14a manifest entry that is a symlink", "REJECT",
            lambda: v.manifest(line, base=base, expected={"certificates/e8.json"}))
        (base / "certificates" / "e8.json").unlink()
        (base / "certificates" / "e8.json").write_bytes(raw)
        fam("M14b manifest with CRLF line ending (benign)", "ACCEPT",
            lambda: v.manifest(line.replace(b"\n", b"\r\n"), base=base, expected={"certificates/e8.json"}))

    # ---- M15: Bareiss LDL hand-crafted edge cases (candidate ldl vs truth)
    cases = [
        ("singular PSD [[1,1],[1,1]]", [[1, 1], [1, 1]], True),
        ("zero first pivot, PSD [[0,0],[0,1]]", [[0, 0], [0, 1]], True),
        ("indefinite zero diag [[0,1],[1,0]]", [[0, 1], [1, 0]], False),
        ("hidden zero pivot w/ nonzero row", [[1, 1, 1], [1, 1, 1], [1, 1, 0]], False),
        ("tiny negative eigenvalue", [[10 ** 40, 10 ** 40], [10 ** 40, 10 ** 40 - 1]], False),
        ("zero row in middle, PSD", [[2, 0, 2], [0, 0, 0], [2, 0, 3]], True),
        ("zero row in middle, indefinite", [[2, 0, 2], [0, 0, 0], [2, 0, 1]], False),
        ("rank-1 3x3 PSD", [[1, 2, 3], [2, 4, 6], [3, 6, 9]], True),
        ("rank-1 3x3 minus eps", [[1, 2, 3], [2, 4, 6], [3, 6, 9 - Fr(1, 10 ** 30)]], False),
        ("rank-deficient with later positive", [[4, 2, 0, 2], [2, 1, 0, 1], [0, 0, 3, 1], [2, 1, 1, 2]], True),
        ("negative diag only", [[-1]], False),
        ("zero 1x1", [[0]], True),
        ("rational PSD", [[Fr(1, 3), Fr(1, 6)], [Fr(1, 6), Fr(1, 12)]], True),
        ("rational PSD minus 1e-50", [[Fr(1, 3), Fr(1, 6)], [Fr(1, 6), Fr(1, 12) - Fr(1, 10 ** 50)]], False),
    ]
    for lab, M, truth in cases:
        Mq = [[Fr(x) for x in r] for r in M]
        need_truth = my_psd(Mq)
        assert need_truth == truth, lab
        fam("M15 ldl edge: " + lab, "ACCEPT" if truth else "REJECT", lambda Mq=Mq: v.ldl(Mq))

    # ---- M16: differential fuzz candidate ldl vs independent rational LDL
    st = [987654321]

    def rnd(m):
        st[0] = (st[0] * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (st[0] >> 33) % m

    mism = 0
    total = 0
    for trial in range(30000):
        n = 1 + rnd(5)
        kind = rnd(4)
        if kind == 0:
            M = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1):
                    M[i][j] = M[j][i] = rnd(7) - 3
        else:
            r = rnd(n + 1)
            A = [[rnd(5) - 2 for _ in range(r)] for _ in range(n)]
            M = [[sum(A[i][k] * A[j][k] for k in range(r)) for j in range(n)] for i in range(n)]
            if kind == 2 and n > 1:
                i = rnd(n)
                M[i][i] -= 1  # small perturbation, usually indefinite
            if kind == 3:
                z = rnd(n)
                for j in range(n):
                    M[z][j] = M[j][z] = 0  # interleaved zero row/col
                if rnd(2):
                    M[z][z] = 0
                    k = (z + 1) % n
                    if k != z:
                        M[z][k] = M[k][z] = 1  # zero diagonal, nonzero off-diagonal
        Mq = [[Fr(x) for x in r] for r in M]
        truth = my_psd(Mq)
        got, _ = outcome(lambda: v.ldl(Mq))
        total += 1
        if (got == "ACCEPT") != truth or got == "CRASH":
            mism += 1
    fam("M16 differential fuzz: candidate ldl vs independent LDL, %d matrices, mismatches=%d" % (total, mism),
        "ACCEPT", lambda: None if mism == 0 else (_ for _ in ()).throw(v.Invalid("mismatch")))

    nfind = sum(1 for r in results if not r[4])
    fams = sorted({r[0].split()[0] for r in results})
    print("SUMMARY tests=%d families=%d findings=%d" % (len(results), len(fams), nfind))


if __name__ == "__main__":
    main()
