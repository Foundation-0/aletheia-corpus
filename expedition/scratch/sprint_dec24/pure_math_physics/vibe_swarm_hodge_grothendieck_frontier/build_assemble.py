#!/usr/bin/env python3
"""Dev-tool (NOT a deliverable): assemble verify_hg_frontier.py group sections.
Reads /tmp/g_v1.py /tmp/g_v2.py /tmp/g_v3.py (extracted group implementations),
applies fixes, appends them plus claim wrappers, artifact groups and the driver
to verify_hg_frontier.py. Re-runnable: truncates the file at the GROUP MARKER."""
import re
import sys

VF = "verify_hg_frontier.py"
MARKER = "# ===GROUP SECTIONS==="

src = open(VF).read()
idx = src.index(MARKER)
head = src[:idx]

g1 = open("/tmp/g_v1.py").read()
g2 = open("/tmp/g_v2.py").read()
g3 = open("/tmp/g_v3.py").read()

# ---- fix g_v3: Div nodes -> Fraction(a, b) form
g3 = g3.replace("c = -tr / F(k)", "c = Fraction(-tr, F(k))")
g3 = g3.replace("scale = F(1) / c", "scale = Fraction(F(1), c)")
g3 = g3.replace("S[i][j] / a for j in range(4)", "Fraction(S[i][j], a) for j in range(4)")
g3 = g3.replace("S2[i][j] / a for j in range(4)", "Fraction(S2[i][j], a) for j in range(4)")

# ---- remove the deprecated quotient_algebra cross-check block from build_w1_mine
qidx = g3.index("from quotient_algebra import build_quotient")
try_idx = g3.rindex("    try:", 0, qidx)
ret_idx = g3.index("    return (g, Phi, idx)", qidx)
g3 = g3[:try_idx] + g3[ret_idx:]

CLAIMS = [
    # (src fn, group, label)
    ("test_polpos", "v1_polpos", "V1 PolPos W1/W2: alternating J-compatible forms, identical pos, Q_S inertias (2,2)/(4,0) and (1,1)/(2,0)"),
    ("test_purity_witnesses", "v1_purity", "V1 purity bridge W3/W4/W5/W6: commutation, similitude q, charpoly two routes, corrected verdicts"),
    ("test_orthogonality_toys", "v1_orthotoys", "V1 orthogonality toys: trace/charpoly blindness, rho_0 not iso rho_1, rho_1 iso rho_2 via diag(2,1)"),
    ("test_strike3_dataset", "v1_strike3_data", "V1 strike-3 separation: 20 numbers agree, 84-dataset 12 diffs at documented indices, -12 vs -8 at entry 22"),
    ("test_strike3_stratum", "v1_stratum", "V1 strike-3 stratum p0: Q8=0, |G8|^2=24, slopes +/-4 exact on grid, quadratic deltas, c_18=-2, even/odd collision pairs"),
    ("test_t6", "v1_t6", "V1 T6 Glennie obstruction: H8 word identity exact, G8=0 free ring, Q8=-4, T(G8,C)=-12, |G8|^2=72=bound extremal, Sym_3 controls"),
    ("test_b1_seidel_cubic", "v1_seidel", "B1 Seidel cubic wall: (S^3)_ii identity, switching invariance, t_i formula exhaustive, mod-4 congruence, no <=6-pt local PSD obstruction, det proliferation 3/7/16"),
    ("test_b1_violator", "v2_violator", "V2 gamma=tr violator: tr(Y o Y)>=0 identity, tr(b_i) in {0,1}, c2.f(m)=12(1+m^2) exact, hess(ONE) inertia (1,26,0), RR mod 12"),
    ("test_A_lattices", "v2_rrlock", "V2 RR lock: 4 lattices exactly FANO-closed, unitality, Gram dets, index [D8*:E8]=2"),
    ("test_B_integrality", "v2_rrlock", "V2 c2 in 12*Lambda^v lattice-independently"),
    ("test_C_mod23", "v2_rrlock", "V2 N mod 2 and mod 3 non-linearity witnesses on all 4 lattices"),
    ("test_D_kappa", "v2_rrlock", "V2 admissible kappa {6,12,18,24}: one-line B=1 diagonal witness + CRT criterion"),
    ("test_E_dictionary_arc", "v2_rankdict", "V2 rank dictionary + arc identity + quadric cone X(a,m,b)^#=(ab-m^2)D3 exact"),
    ("test_F_reorder", "v2_rankdict", "V2 Re-term order 2Re((x1x2)x3) confirmed, swapped order falsified"),
    ("test_G_gram", "v2_rankdict", "V2 trace-form Gram det = 2^18 (rank-dictionary nondegeneracy)"),
    ("test_H_j3Z", "v2_rrlock", "V2 J3(Z) rank-6 sanity reproduces E3 (kappa in {6,12}, c2=0)"),
    ("test_good", "v3_truthtable", "V3 GOOD (P1)^4: all axioms hold (dims, assoc, PD, HL, Hdg1/Hdg2, C, D, sim, W pure)"),
    ("test_w1", "v3_truthtable", "V3 W1 witness from relations Q[l,x]/(l^3+lx^2, x^3+2l^2x): Hdg1 holds, Hdg2 fails, D fails via nilpotent, W fails on degrees [1,2,3]"),
    ("test_w2", "v3_truthtable", "V3 W2 hyperbolic witness: Hdg1 fails, D holds, W fails on A^1 (corrected purity test)"),
    ("test_seidel", "v3_seidel3a", "V3 Target 3A: exactly 3 iso classes / 8 labeled at a=7, det Gram in {2048,2112,2160}/2401 one per class"),
    ("test_disjointness", "v3_seidel3a", "V3 pair-disjointness spectrum {-(n-3), +1} on primitive subspace, n=4..7"),
    ("test_switching_invariance_random", "v3_seidel3a", "V3 det-Gram switching invariance on random rational Gram matrices (16 flip patterns)"),
]

out = [head, MARKER, "\n"]
out.append("# ---------------------------------------------------------------- group implementations")
out.append("# (extracted from the oracle dev attack harnesses; prints stripped; fail-closed)")
out.append(g1)
out.append(g2)
out.append(g3)
out.append("")
out.append("# ---------------------------------------------------------------- item counter wrapper")
out.append("_RAW_CHECK = check")
out.append("ITEM_COUNT = [0]")
out.append("")
out.append("")
out.append("def check(cond, msg):")
out.append("    ITEM_COUNT[0] += 1")
out.append("    _RAW_CHECK(cond, msg)")
out.append("")
out.append("")
out.append("# ---------------------------------------------------------------- claim wrappers")
for i, (fn, group, label) in enumerate(CLAIMS):
    out.append("")
    out.append("@claim(%r, %r)" % (group, label))
    out.append("def _claim_%02d():" % i)
    out.append("    ITEM_COUNT[0] = 0")
    out.append("    %s()" % fn)
    out.append("    n = ITEM_COUNT[0]")
    out.append("    if n < 1:")
    out.append("        raise ValueError('no items verified')")
    out.append("    return n")
    out.append("")

open(VF, "w").write("\n".join(out))
print("assembled groups; file now %d lines" % len(open(VF).read().splitlines()))
