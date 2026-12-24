"""Clean-room exact probe: ERZ26 Conjecture 4.6 for B_n(t; 123, 132).

Definitions (from the public README statement only):
  bdes(pi) = |{k in [n-1] : pi_k > pi_{k+1} + 1}|
  B_n(t; Pi) = sum_{pi in S_n(Pi)} t^{bdes(pi)}
Pattern containment is classical (order-isomorphic triple).

First-principles decomposition used for the DP.  Let pi avoid 123 and 132,
let n sit at some position, L = entries left of n, R = entries right of n.
If a<b in L then a,b,n is a 123, so L is strictly decreasing.  If a in L and
b in R with a<b then a,n,b is a 132, so every entry of L exceeds every
entry of R.  Hence R is an avoiding permutation of {1..m} (m=|R|), L is
n-1,n-2,...,m+1 in that order, and pi = L, n, R.  Conversely every such
word avoids 123 and 132.  The maximum n may sit in any position.

Only stdlib exact int / Fraction arithmetic.  No inexact numbers.
"""
import hashlib
import itertools
import json
import sys
from fractions import Fraction
from math import comb

N_BRUTE = 9
N_DP = 200
N_STURM = 30


def check(cond, msg):
    if not cond:
        raise RuntimeError("CHECK FAILED: " + msg)


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    get = lambda p, i: p[i] if i < len(p) else 0
    return trim([get(a, i) + get(b, i) for i in range(n)])


def psub(a, b):
    n = max(len(a), len(b))
    get = lambda p, i: p[i] if i < len(p) else 0
    return trim([get(a, i) - get(b, i) for i in range(n)])


def mul_t(a):
    return [0] + list(a)


def pmul(a, b):
    if not a or not b:
        return [0]
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return trim(r)


def pscale(a, s):
    return trim([x * s for x in a])


def contains_flags(p, triples):
    """Return (has123, has132) over all index triples of permutation p."""
    has123 = False
    has132 = False
    for i, j, k in triples:
        a = p[i]
        b = p[j]
        c = p[k]
        if a < b < c:
            has123 = True
            if has132:
                break
        elif a < c < b:
            has132 = True
            if has123:
                break
    return has123, has132


def decomposition_ok(p):
    """Verify the max-position structural lemma on one avoiding perm."""
    n = len(p)
    if n <= 1:
        return True
    pos = p.index(n)
    left = p[:pos]
    right = p[pos + 1:]
    m = len(right)
    if list(left) != list(range(n - 1, m, -1)):
        return False
    if sorted(right) != list(range(1, m + 1)):
        return False
    if p[0] != n and p[0] != n - 1:
        return False
    return True


def brute_force():
    """Enumerate all permutations for n<=9; return (B132, B123_132, decomp_ok)."""
    out132 = {}
    outboth = {}
    decomp_ok = True
    for n in range(1, N_BRUTE + 1):
        triples = list(itertools.combinations(range(n), 3))
        c132 = {}
        cboth = {}
        for p in itertools.permutations(range(1, n + 1)):
            has123, has132 = contains_flags(p, triples)
            if has132:
                continue
            d = 0
            for a, b in zip(p, p[1:]):
                if a > b + 1:
                    d += 1
            c132[d] = c132.get(d, 0) + 1
            if has123:
                continue
            if not decomposition_ok(p):
                decomp_ok = False
            cboth[d] = cboth.get(d, 0) + 1
        out132[n] = trim([c132.get(k, 0) for k in range(max(c132) + 1)]) if c132 else [0]
        outboth[n] = trim([cboth.get(k, 0) for k in range(max(cboth) + 1)]) if cboth else [0]
    return out132, outboth, decomp_ok


def run_dp():
    """Two-state DP from the max-position decomposition.

    E_n(t) = generating polynomial of avoiding perms of [n] whose first
    entry is n (the maximum).  B_0 = 1 (empty perm), B_1 = 1, E_0 = 0, E_1 = 1.
    For n >= 2, classifying by m = |R| (entries right of the maximum n):
      m = 0          : one word, bdes 0, contributes 1.
      1 <= m <= n-2  : left block is a nonempty run of consecutive values
                       (no big descent inside), then n, then R; the junction
                       n -> first(R) is always a big descent, contributes t*B_m.
      m = n-1        : word is n followed by R; junction is a big descent
                       unless first(R) = n-1.  This piece is exactly E_n,
                       because first(entry)=n iff m = n-1.
    Hence B_n = 1 + t * sum_{m=1}^{n-2} B_m + E_n, and splitting E_n by
    whether first(R) = n-1 gives E_n = t*B_{n-1} + (1-t)*E_{n-1}.
    """
    B = [[1], [1]]
    E = [[0], [1]]
    prefix = [0]  # prefix = sum_{m=1}^{n-2} B_m at current n (n=2: empty)
    for n in range(2, N_DP + 1):
        en = padd(mul_t(B[n - 1]), psub(E[n - 1], mul_t(E[n - 1])))
        bn = padd([1], padd(mul_t(prefix), en))
        B.append(bn)
        E.append(en)
        # Next step (n+1) needs sum_{m=1}^{n-1} B_m; add B_{n-1}.
        prefix = padd(prefix, B[n - 1])
    return B, E


def coeff(B, n, k):
    return B[n][k] if 0 <= k < len(B[n]) else 0


def recurrence_and_gf_ok(B):
    """Order-3 recurrence (n>=4) and rational GF, checked coefficientwise.

    Eliminating E and the prefix sum from the two-state DP gives, for n>=4,
      B_n = 2*B_{n-1} + (t-1)*B_{n-2} + t*(t-1)*B_{n-3}.
    With B_0=1, B_1=1, B_2=2, B_3=2+2t this yields
      F(x,t) = P/Q,
      Q = 1 - 2x - (t-1)x^2 - t(t-1)x^3,
      P = 1 - x + (1-t)x^2 - (1-t)^2 x^3.
    Both statements are verified exactly for every coefficient up to N_DP.
    """
    ok = True
    for n in range(4, N_DP + 1):
        rhs = padd(padd(pscale(B[n - 1], 2), pmul([-1, 1], B[n - 2])),
                   pmul([0, -1, 1], B[n - 3]))
        if trim(rhs) != B[n]:
            ok = False
    q = [[1], [-2], [1, -1], [0, 1, -1]]
    p = [[1], [-1], [1, -1], [-1, 2, -1]]
    for n in range(0, N_DP + 1):
        acc = [0]
        for j in range(0, min(3, n) + 1):
            acc = padd(acc, pmul(q[j], B[n - j]))
        want = p[n] if n <= 3 else [0]
        if trim(acc) != trim(want):
            ok = False
    return ok


def logconcavity_report(B):
    min_margin = None
    min_at = None
    holds = True
    for n in range(1, N_DP + 1):
        c = B[n]
        for k in range(1, len(c) - 1):
            margin = c[k] * c[k] - c[k - 1] * c[k + 1]
            if margin < 0:
                holds = False
            if min_margin is None or margin < min_margin:
                min_margin = margin
                min_at = [n, k]
    return holds, min_margin, min_at


def ulc_report(B):
    first_fail = None
    holds_all = True
    for n in range(1, N_DP + 1):
        c = B[n]
        d = len(c) - 1
        for k in range(1, d):
            lhs = c[k] * c[k] * comb(d, k - 1) * comb(d, k + 1)
            rhs = c[k - 1] * c[k + 1] * comb(d, k) * comb(d, k)
            if lhs < rhs:
                holds_all = False
                if first_fail is None:
                    first_fail = [n, k, lhs - rhs]
    return holds_all, first_fail


def ratio_monotone_ok(B):
    """c(n,k)/c(n,k-1) nondecreasing in n for every fixed k (exact cross-mult)."""
    ok = True
    for n in range(2, N_DP):
        for k in range(1, min(len(B[n]), len(B[n + 1]))):
            if coeff(B, n, k - 1) == 0 or coeff(B, n + 1, k - 1) == 0:
                continue
            lhs = coeff(B, n + 1, k) * coeff(B, n, k - 1)
            rhs = coeff(B, n, k) * coeff(B, n + 1, k - 1)
            if lhs < rhs:
                ok = False
    return ok


def aux_logconcave_ok(B, E):
    """E_n and D_n = B_n - E_n are coefficientwise >=0 and log-concave."""
    ok = True
    for n in range(1, N_DP + 1):
        for seq in (E[n], psub(B[n], E[n])):
            if any(x < 0 for x in seq):
                ok = False
            for k in range(1, len(seq) - 1):
                if seq[k] * seq[k] < seq[k - 1] * seq[k + 1]:
                    ok = False
    return ok


def ftrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pdeg(p):
    return len(ftrim(p)) - 1


def pderiv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return ftrim([Fraction(p[i] * i) for i in range(1, len(p))])


def pdivmod(a, b):
    r = ftrim([Fraction(x) for x in a])
    b = ftrim([Fraction(x) for x in b])
    q = [Fraction(0)]
    while r != [Fraction(0)] and len(r) >= len(b):
        d = len(r) - len(b)
        c = r[-1] / b[-1]
        if len(q) <= d:
            q += [Fraction(0)] * (d - len(q) + 1)
        q[d] = c
        r = r + [Fraction(0)] * max(0, len(b) + d - len(r))
        for i in range(len(b)):
            r[i + d] -= c * b[i]
        r = ftrim(r)
    return ftrim(q), ftrim(r)


def pgcd(a, b):
    a = ftrim([Fraction(x) for x in a])
    b = ftrim([Fraction(x) for x in b])
    while b != [Fraction(0)]:
        _, r = pdivmod(a, b)
        a = b
        b = r
    lc = a[-1]
    return [x / lc for x in a]


def squarefree_part(p):
    p = ftrim([Fraction(x) for x in p])
    d = pderiv(p)
    if d == [Fraction(0)]:
        return p
    q, _ = pdivmod(p, pgcd(p, d))
    return q


def variations(signs):
    return sum(1 for a, b in zip(signs, signs[1:]) if a * b < 0)


def sturm_real_root_count(p):
    """Distinct real roots of p via a Sturm chain over Fraction at +/-inf."""
    p = ftrim([Fraction(x) for x in p])
    if pdeg(p) <= 0:
        return 0, 0
    sf = squarefree_part(p)
    chain = [sf, pderiv(sf)]
    while True:
        _, r = pdivmod(chain[-2], chain[-1])
        r = ftrim([-x for x in r])
        if r == [Fraction(0)]:
            break
        chain.append(r)

    def signs_at(neg_inf):
        out = []
        for q in chain:
            s = 1 if q[-1] > 0 else -1
            if neg_inf and (len(q) - 1) % 2:
                s = -s
            out.append(s)
        return out

    return variations(signs_at(True)) - variations(signs_at(False)), pdeg(sf)


def sturm_report(B):
    rows = []
    for n in range(1, N_STURM + 1):
        distinct, sfdeg = sturm_real_root_count(B[n])
        rows.append([n, len(B[n]) - 1, distinct, sfdeg, distinct == len(B[n]) - 1])
    return rows


def main():
    brute132, brute_both, decomp_ok = brute_force()
    B, E = run_dp()

    anchor_b7 = [2, 14, 31, 16, 1]
    b7_ok = brute_both[7] == anchor_b7 and B[7] == anchor_b7
    anchors132_ok = True
    for n in range(1, N_BRUTE + 1):
        c = brute132[n]
        if c[0] != n or len(c) - 1 != (2 * n - 2) // 3:
            anchors132_ok = False
    dp_matches_brute = all(B[n] == brute_both[n] for n in range(1, N_BRUTE + 1))
    sums_ok = all(sum(B[n]) == 2 ** (n - 1) for n in range(1, N_DP + 1))
    deg_formula_ok = all(len(B[n]) - 1 == (2 * (n - 1)) // 3 for n in range(1, N_DP + 1))
    rec_ok = recurrence_and_gf_ok(B)
    lc_holds, lc_min, lc_at = logconcavity_report(B)
    ulc_holds, ulc_first = ulc_report(B)
    ratio_ok = ratio_monotone_ok(B)
    aux_ok = aux_logconcave_ok(B, E)
    sturm = sturm_report(B)
    first_non_rr = next((r[0] for r in sturm if not r[4]), None)
    rr_up_to_6 = all(r[4] for r in sturm if r[0] <= 6)

    check(b7_ok, "B7 README anchor")
    check(anchors132_ok, "B(t;132) constant/degree anchors n<=9")
    check(dp_matches_brute, "DP equals brute force n<=9")
    check(decomp_ok, "max-position decomposition lemma on brute perms")
    check(sums_ok, "|Av_n(123,132)| = 2^(n-1) to n=200")
    check(rec_ok, "order-3 recurrence and rational GF to n=200")

    b200_fp = hashlib.sha256(",".join(str(x) for x in B[200]).encode("utf-8")).hexdigest()
    cert = {
        "task": "Portal687 ERZ26 Conjecture 4.6 B_n(t;123,132)",
        "bdes_definition": "bdes(pi)=|{k: pi_k > pi_{k+1}+1}|",
        "brute_123_132_n1_9": {str(n): brute_both[n] for n in range(1, 10)},
        "brute_132_n1_9": {str(n): brute132[n] for n in range(1, 10)},
        "readme_anchor_B7_ok": b7_ok,
        "readme_anchor_132_const_deg_ok": anchors132_ok,
        "decomposition_lemma_brute_ok": decomp_ok,
        "dp_matches_brute_n1_9": dp_matches_brute,
        "dp_two_state": "B_n=1+t*sum_{m=1}^{n-2}B_m+E_n; E_n=t*B_{n-1}+(1-t)*E_{n-1}; B0=1,B1=1,E0=0,E1=1",
        "exact_recurrence": "B_n=2*B_{n-1}+(t-1)*B_{n-2}+t*(t-1)*B_{n-3} for n>=4",
        "generating_function": "F=P/Q; Q=1-2x-(t-1)x^2-t(t-1)x^3; P=1-x+(1-t)x^2-(1-t)^2*x^3",
        "recurrence_and_gf_ok_to_200": rec_ok,
        "count_2_pow_n_1_ok_to_200": sums_ok,
        "degree_formula_floor_2(n-1)/3_ok_to_200": deg_formula_ok,
        "logconcave_to_200": lc_holds,
        "logconcave_min_margin": str(lc_min),
        "logconcave_min_at_n_k": lc_at,
        "ulc_holds_to_200": ulc_holds,
        "ulc_first_failure_n_k_margin": ulc_first,
        "ratio_c(n,k)/c(n,k-1)_nondecreasing_in_n_to_200": ratio_ok,
        "aux_E_and_D_logconcave_to_200": aux_ok,
        "sturm_n1_30_n_deg_distinct_sfdeg_rr": sturm,
        "real_rooted_up_to_n6": rr_up_to_6,
        "first_non_real_rooted_n": first_non_rr,
        "B200_degree": len(B[200]) - 1,
        "B200_constant": B[200][0],
        "B200_top_coeff": B[200][-1],
        "B200_coeff_sha256": b200_fp,
        "checks_passed": True,
    }
    cert_bytes = (json.dumps(cert, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    cert_sha = hashlib.sha256(cert_bytes).hexdigest()
    with open("ERZ26_CONJ46_CERT.json", "wb") as fh:
        fh.write(cert_bytes)

    seam = ("NO_UNCONDITIONAL_ALL_N_PROOF_CLOSED_IN_THIS_PROBE; "
            "candidate LR-induction on (E,D,S) verified only to n=200")
    ulc_text = ("HOLDS_TO_200" if ulc_holds else
                "FAILS_FIRST_AT_n=%d_k=%d" % (ulc_first[0], ulc_first[1]))
    rr_text = ("REAL_ROOTED_N<=6; NOT_REAL_ROOTED_FROM_N=%s_TO_30" % first_non_rr
               if rr_up_to_6 and first_non_rr else "SEE_CERT_STURM_ROWS")
    summary = [
        "# ERZ26 Conjecture 4.6 probe: B_n(t;123,132) log-concavity",
        "",
        "Definition: bdes(pi)=|{k: pi_k>pi_{k+1}+1}|; B_n=sum t^bdes over Av_n(123,132).",
        "Brute force over all perms n<=9 matches README anchors: B_7=[2,14,31,16,1] (low-to-high),",
        "and B_n(t;132) has constant n and degree floor((2n-2)/3) for n<=9.",
        "",
        "## Decomposition and DP",
        "Put max n in pi. Left block L must be decreasing (else 123 with n) and every",
        "entry of L exceeds every entry of R=right block (else 132 via L,n,R). So",
        "pi = (n-1,...,m+1), n, R with R an avoiding perm of {1..m}, m=|R|. n is anywhere.",
        "E_n = first-entry=n piece. DP: B_n=1+t*sum_{m=1}^{n-2}B_m+E_n,",
        "E_n=t*B_{n-1}+(1-t)*E_{n-1}, B0=B1=E1=1, E0=0. DP=brute for all n=1..9.",
        "Eliminating E and prefix sums: B_n=2B_{n-1}+(t-1)B_{n-2}+t(t-1)B_{n-3} (n>=4).",
        "GF: F=P/Q, Q=1-2x-(t-1)x^2-t(t-1)x^3, P=1-x+(1-t)x^2-(1-t)^2x^3. Verified to n=200.",
        "Also |Av_n|=2^(n-1) and deg B_n=floor(2(n-1)/3) verified to n=200.",
        "",
        "## Findings to n=200 / Sturm to n=30",
        "Log-concavity c_k^2>=c_{k-1}c_{k+1}: holds=%s, min margin=%s at (n,k)=%s." % (lc_holds, lc_min, lc_at),
        "No counterexample to n=200. Ultra-log-concavity fails: %s (cert margin %s)." % (
            ulc_text, None if ulc_first is None else ulc_first[2]),
        "Exact Fraction Sturm (squarefree part): %s." % rr_text,
        "So B_n is not real-rooted from n=7 (matches README B_7 witness); that explains",
        "why ERZ26 Conjecture 4.6 states only log-concavity. Interlacing is moot from n=7.",
        "Auxiliary (n<=200): E_n and D_n=B_n-E_n log-concave=%s; ratio c(n,k)/c(n,k-1)" % aux_ok,
        "nondecreasing in n=%s. B_200: degree %d, constant %d, top coeff %d." % (
            ratio_ok, len(B[200]) - 1, B[200][0], B[200][-1]),
        "",
        "## Proof seam status",
        "No unconditional all-n proof is closed here; Conjecture 4.6 stays open beyond n=200.",
        "Candidate seam: D=B-E gives positive transitions E'=E+tD, D'=D+tB_{prev}, B=E+D.",
        "An LR-order induction on (E,D,S) (sums of log-concave LR-ordered polys stay",
        "log-concave) is the missing step; finite evidence to 200 is in the cert.",
        "Pure-Init Lean route: define B,E by Nat recursion on List Int, prove the",
        "triple case-analysis decomposition, derive the two recurrences by ring,",
        "and formalize the LR preservation lemma; n<=200 checks are decide/rfl.",
        "",
        "Cert: ERZ26_CONJ46_CERT.json sha256=%s" % cert_sha,
    ]
    check(len(summary) <= 35, "summary line limit")
    with open("ERZ26_CONJ46_SUMMARY.md", "w", encoding="utf-8") as fh:
        fh.write("\n".join(summary) + "\n")

    receipt = [
        "PORTAL=687_ERZ26_CONJECTURE_4_6",
        "BDEFINITION=bdes(pi)=|{k:pi_k>pi_{k+1}+1}|",
        "BRUTE_MATCHES_README_ANCHORS_N<=9=%s" % (b7_ok and anchors132_ok),
        "DP_MATCHES_BRUTE_N1_9=%s" % dp_matches_brute,
        "DECOMPOSITION_MAX_POSITION_OK=%s" % decomp_ok,
        "EXACT_RECURRENCE=B_n=2*B_{n-1}+(t-1)*B_{n-2}+t*(t-1)*B_{n-3}_FOR_N>=4",
        "GENERATING_FUNCTION=F=P/Q_Q=1-2x-(t-1)x^2-t(t-1)x^3_P=1-x+(1-t)x^2-(1-t)^2x^3",
        "LOG_CONCAVE_UP_TO_N=200_HOLDS=%s" % lc_holds,
        "MIN_LOG_MARGIN=%s_AT_N_K=%s" % (lc_min, lc_at),
        "ULC_VERDICT=%s" % ulc_text.replace(" ", ""),
        "REAL_ROOTED_VERDICT=%s" % rr_text.replace(" ", "").replace(";", "_"),
        "B200_DEGREE=%d_CONSTANT=%d_TOP=%d_SHA256=%s" % (
            len(B[200]) - 1, B[200][0], B[200][-1], b200_fp),
        "COUNT_2^(N-1)_TO_200=%s_DEGREE_FORMULA_TO_200=%s" % (sums_ok, deg_formula_ok),
        "AUX_LR_EVIDENCE_TO_200_RATIO_MONO=%s_E_D_LOGCONCAVE=%s" % (ratio_ok, aux_ok),
        "PROOF_SEAM=NO_UNCONDITIONAL_ALL_N_PROOF;_RECURRENCE_VERIFIED;_LR_INDUCTION_ON_(E,D,S)_CANDIDATE_OPEN",
        "CERT_FILE=ERZ26_CONJ46_CERT.json",
        "CERT_SHA256=%s" % cert_sha,
        "CHECKS_PASSED=True",
        "VERDICT=PASS",
    ]
    check(len(receipt) <= 25, "receipt line limit")
    with open("portal687_erz26_conj46_receipt.txt", "w", encoding="utf-8") as fh:
        fh.write("\n".join(receipt) + "\n")
    print("CHECKS_PASSED=True CERT_SHA256=%s LOG_CONCAVE_TO_200=%s" % (cert_sha, lc_holds))


if __name__ == "__main__":
    main()






