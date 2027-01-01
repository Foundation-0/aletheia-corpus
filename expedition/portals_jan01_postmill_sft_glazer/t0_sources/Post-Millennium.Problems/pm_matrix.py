"""Render the Post-Millennium Problems matrix chart.

Usage:  python3 pm_matrix.py [output.png]
Defaults to post-millennium-matrix.png in the current directory, which is the
file README.md embeds. Edit ROWS below when a row's status changes, then rerun.

Requires Pillow and the DejaVu fonts (fonts-dejavu-core on Debian/Ubuntu).
"""
from PIL import Image, ImageDraw, ImageFont

W = 2420
M = 40
FD = "/usr/share/fonts/truetype/dejavu/"
def F(name, size): return ImageFont.truetype(FD + name, size)

f_title  = F("DejaVuSans-Bold.ttf", 44)
f_sub    = F("DejaVuSans.ttf", 21)
f_head   = F("DejaVuSans-Bold.ttf", 16)
f_field  = F("DejaVuSans.ttf", 18)
f_field2 = F("DejaVuSans.ttf", 16)
f_name   = F("DejaVuSans-Bold.ttf", 20)
f_name2  = F("DejaVuSans-Oblique.ttf", 17)
f_cell   = F("DejaVuSans.ttf", 18)
f_status = F("DejaVuSans-Bold.ttf", 18)
f_note   = F("DejaVuSans.ttf", 16)
f_footb  = F("DejaVuSans-Bold.ttf", 16)
f_foot   = F("DejaVuSans.ttf", 16)

COLS = [(40, 245), (285, 520), (805, 390), (1195, 1185)]

ROWS = [
 ("Number theory", "automorphic L-functions",
  "Langlands Reciprocity and the Grand\nRiemann Hypothesis", "reciprocity plus GRH for automorphic L-functions",
  "Riemann Hypothesis", "Statement formalised",
  "riemannZetaModel over riemannZeta, grh_riemannZetaModel_iff, and grh_riemannZetaModel_iff_riemannHypothesis against Mathlib's RiemannHypothesis, plus critical_line_symm, critical_strip_symm, grh_functional_eq_iff, dirichletCharModel and dirichletCharModel_reciprocity (Dirichlet series vs Euler product for 1 < Re s), LanglandsReciprocityOnConvergence with dirichletCharModel_reciprocityOnConvergence and dirichletCharLFunction_eq_eulerProduct, plus dirichletLZeroSet, DirichletGRH, dirichletLZeroSet_changeLevel, dirichletLZeroSet_eq_primitive, dirichletLZeroSet_symm_general, dirichletLZeroSet_symm_self, dirichletGRH_inv_iff, and dirichletGRH_of_half_le"),
 ("Arithmetic geometry", "L-functions of motives",
  "Bloch-Kato Conjecture", "Tamagawa numbers at every integer point",
  "Birch and Swinnerton-Dyer\nconjecture", "Statement shape formalised",
  "The statement, with the rank and leading-coefficient clauses stated as conjectures"),
 ("Algebraic geometry", "algebraic cycles",
  "Grothendieck's Pure Motives", "Hodge, Tate and the Standard Conjectures",
  "Hodge Conjecture", "Supporting formalisation complete",
  "WeilDivisorClassGroup QuadricCone ≃+ ZMod 2 proved sorry-free (class_eq_zsmul_coneP, weilDivisorClassGroup_quadricCone_equiv_zmod2)"),
 ("Mathematical physics", "rigorous QFT",
  "Confinement and Chiral Symmetry\nBreaking", "QCD with SU(3) and two massless quark flavors",
  "Yang-Mills Existence and\nMass Gap", "Statement shape formalised",
  "The statement plus the abstract Goldstone step, with a counterexample showing its stabilisation hypothesis is necessary"),
 ("Analysis", "fluid dynamics",
  "The Zeroth Law of Turbulence", "typical flows stay smooth and dissipate anomalously",
  "Navier-Stokes Existence\nand Smoothness", "Statement shape formalised",
  "The statement plus zeroth_law_implies_enstrophy_blowup, kolmogorovScaleUpper4_tendsto_zero, and the energy, dissipation and Leray-Hopf bounds"),
 ("Topology", "smooth 4-manifolds",
  "Geography and Botany of Smooth\n4-Manifolds", "the 11/8 conjecture, then classification up to diffeomorphism",
  "Poincar\u00e9 Conjecture", "Statement shape formalised",
  "The statement plus 11/8 sharpness on k*K3, Rokhlin b2 parity, and the b2 inequalities it forces"),
 ("Complexity theory", "computational complexity",
  "Which Computational Universe\nDo We Live In?", "which of Impagliazzo's five worlds we inhabit",
  "P vs NP", "Statement formalised",
  "ImpagliazzoModel, five worlds (Algorithmica..Cryptomania) exhaustive & disjoint, NP⊈P/poly & Shannon bounds, plus FinTM2 InP/InNP/InPPoly, inP_subset_inPPoly, tm2ComplexityModel, tm2_not_avgCaseNP_implies_pNeNP, and tm2ImpagliazzoModel"),
 ("Topology", "surgery & K-theory",
  "Novikov Conjecture", "higher signatures are homotopy invariants",
  "—", "Statement shape formalised",
  "HigherSignatureModel, NovikovConjecture, and novikov_implies_signature_homotopy_invariant plus novikov_implies_fourManifold_signature_homotopy_invariant"),
 ("Topology", "smooth 4-manifolds",
  "Smooth Poincaré Conjecture in 4D", "every smooth 4-manifold homeomorphic to S^4 is S^4",
  "Poincaré Conjecture", "Statement formalised",
  "SmoothPoincare4DStandard via Homeomorph and Diffeomorph on S^4, plus Smooth4ManifoldModel"),
 ("Combinatorics", "Diophantine approximation",
  "Lonely Runner Conjecture", "k moving runners, bound 1/(k+1) from 0",
  "—", "Statement formalised",
  "The statement plus lonelyRunner_one (k = 1), lonelyRunner_two (k = 2 moving runners), exists_rat_of_exists_real (a real witness yields a rational one), exists_rat_bounded (denominator divides (k+1) * v i), lonelyRunner_rational_cert (a checkable condition on (p, q)), lonelyRunner_three_bounded (a k = 3 instance at q = 12), and lonelyRunner_seven_le_10 (k = 7 for injective 1 ≤ v i ≤ 10)"),
 ("Combinatorics", "extremal combinatorics",
  "Union-Closed Sets (Frankl)", "some element in at least half of sets",
  "—", "Statement formalised",
  "Universe-polymorphic statement plus frankl_of_singleton_mem, frankl_singleton, and frankl_of_pair_mem"),
 ("Number theory", "discrete dynamics",
  "Collatz Conjecture", "every n >= 1 reaches 1",
  "—", "Statement formalised",
  "The statement plus collatz_pow_two, collatz_range_extend, and collatz_verified_le_50 and collatz_verified_le_100 (finite checks by decide)"),
 ("Combinatorics", "geometric graph theory",
  "Hadwiger-Nelson Problem", "chromatic number of unit-distance R^2",
  "—", "Statement formalised",
  "4 <= chi <= 7 proved: not_three_colorable (Moser spindle), seven_colorable (hexagonal lattice), five_le_of_finite_non_four_colorable, RUP/DRAT checkers checkRUP_unsat and checkDRAT_unsat, Z[zeta_42] unit-distance bridge unitDist_embedZ42_of_normSqEq, and G449.lean g449_five_le_chromatic (conditional on hnf)"),
 ("Number theory", "Diophantine equations",
  "Fermat's Last Theorem", "a^n + b^n != c^n for n >= 3",
  "—", "Statement formalised",
  "Solved 1995; flt_of_four_and_odd_prime and flt_of_odd_prime reduction proved (odd primes remain)"),
 ("Algebraic complexity", "bilinear complexity",
  "Matrix Multiplication Exponent", "is omega = 2?",
  "—", "Statement formalised",
  "MatMulRank, matrixMulExponent, MatrixMultiplicationConjecture (omega = 2), strassenMul_eq_mul, matMulRank_two_seven, matMulRank_pow_two, matrixMulExponent_le_log2_7, matrixMulExponent_lt_three, matMulRank_ge_sq, two_le_matrixMulExponent, and matrixMulExponent_bounds (2 <= omega <= log 7 / log 2 < 3 formalised, current record 2.372 not formalised)"),
 ("Combinatorics", "graph minors",
  "Hadwiger's Conjecture", "non-(k-1)-colorable graph has K_k minor",
  "—", "Statement formalised",
  "hadwiger_two, odd_cycle_of_odd_closed_walk, and hadwiger_three proved (distinct from row 13)"),
 ("Analysis", "geometric measure theory",
  "Kakeya Conjecture", "Kakeya sets in R^n have dimension n",
  "—", "Statement formalised",
  "Solved in R^3 (Wang-Zahl 2025); KakeyaConjecture via Mathlib dimH; kakeya_one_contains_unit_interval proved"),
 ("Geometry", "plane topology",
  "Inscribed Square Problem", "every Jordan curve contains a square",
  "—", "Statement formalised",
  "IsSquare and InscribedSquareConjecture formalised"),
 ("Combinatorics", "percolation (refuted)",
  "Bunkbed Conjecture", "P(u0 <-> v0) >= P(u0 <-> v1)",
  "—", "Statement formalised",
  "Refuted PNAS 2025; bunkbedGraph and finite percolation connProb formalised (connProb_self, connProb_nonneg, connProb_le_one)"),
]

def wrap(text, font, width, draw):
    out = []
    for para in text.split("\n"):
        words, line = para.split(), ""
        for w in words:
            t = (line + " " + w).strip()
            if draw.textlength(t, font=font) <= width:
                line = t
            else:
                if line: out.append(line)
                line = w
        out.append(line)
    return out

probe = ImageDraw.Draw(Image.new("RGB", (10, 10)))
PAD_T, PAD_B = 20, 22
row_h = []
for r in ROWS:
    h = max(
        len(wrap(r[0], f_field, COLS[0][1], probe)) * 24 + len(wrap(r[1], f_field2, COLS[0][1], probe)) * 21,
        len(wrap(r[2], f_name, COLS[1][1], probe)) * 26 + 4 + len(wrap(r[3], f_name2, COLS[1][1], probe)) * 23,
        len(wrap(r[4], f_cell, COLS[2][1], probe)) * 25,
        len(wrap(r[5], f_status, COLS[3][1], probe)) * 25 + ((4 + len(wrap(r[6], f_note, COLS[3][1], probe)) * 22) if r[6] else 0),
    )
    row_h.append(h + PAD_T + PAD_B)

FOOT = [
 ("Baez's rule. ", "A Lean proof alone does not solve a Post-Millennium Problem: the proof needs a refereed, freely available paper that experts accept and can follow. This repository formalises statements and supporting results; it claims no solutions."),
 ("Scope. ", "This list is open, not closed: new Post-Millennium Problems are appended to this repository as they are published, and each one adds a row here. Rows are independent, so the chart grows without being redesigned."),
 ("Sources. ", "johncarlosbaez.wordpress.com, the Post-Millennium Problems announcement (21 Dec 2026) and problems 1-7 (25-31 Dec 2026); this repository's README.md and problems/*.md."),
]

TITLE_Y = 44
SUB1_Y = TITLE_Y + 62
SUB2_Y = SUB1_Y + 30
HEAD_Y = SUB2_Y + 52
TABLE_TOP = HEAD_Y + 34
foot_y = TABLE_TOP + sum(row_h) + 34

fy = foot_y
for lead, body in FOOT:
    fy += len(wrap(lead + body, f_foot, W - 2*M, probe)) * 24 + 16
H = fy + 16

img = Image.new("RGB", (W, H), "white")
d = ImageDraw.Draw(img)

d.text((M, TITLE_Y), "Post-Millennium Problems", font=f_title, fill="#111111")
d.text((M, SUB1_Y), "Successors to the Clay Millennium Prize Problems, published by John Baez in Azimuth, 21 and 25-31 December 2026.", font=f_sub, fill="#555555")
d.text((M, SUB2_Y), "Status column: formalisation status in this repository, not the state of the problem itself.", font=f_sub, fill="#555555")

for (x, w), label in zip(COLS, ["FIELD", "POST-MILLENNIUM PROBLEM", "SUCCEEDS", "STATUS IN THIS REPO"]):
    d.text((x, HEAD_Y), label, font=f_head, fill="#444444")
d.line([(M, TABLE_TOP - 14), (W - M, TABLE_TOP - 14)], fill="#222222", width=3)

y = TABLE_TOP
for i, r in enumerate(ROWS):
    h = row_h[i]
    if i % 2 == 1:
        d.rectangle([M - 8, y, W - M + 8, y + h], fill="#F4F4F4")
    cy = y + PAD_T
    for ln in wrap(r[0], f_field, COLS[0][1], d):
        d.text((COLS[0][0], cy), ln, font=f_field, fill="#222222"); cy += 24
    for ln in wrap(r[1], f_field2, COLS[0][1], d):
        d.text((COLS[0][0], cy), ln, font=f_field2, fill="#666666"); cy += 21

    cy = y + PAD_T
    for ln in wrap(r[2], f_name, COLS[1][1], d):
        d.text((COLS[1][0], cy), ln, font=f_name, fill="#111111"); cy += 26
    cy += 4
    for ln in wrap(r[3], f_name2, COLS[1][1], d):
        d.text((COLS[1][0], cy), ln, font=f_name2, fill="#555555"); cy += 23

    cy = y + PAD_T
    for ln in wrap(r[4], f_cell, COLS[2][1], d):
        d.text((COLS[2][0], cy), ln, font=f_cell, fill="#222222"); cy += 25

    cy = y + PAD_T
    for ln in wrap(r[5], f_status, COLS[3][1], d):
        d.text((COLS[3][0], cy), ln, font=f_status, fill="#111111"); cy += 25
    if r[6]:
        cy += 4
        for ln in wrap(r[6], f_note, COLS[3][1], d):
            d.text((COLS[3][0], cy), ln, font=f_note, fill="#555555"); cy += 22

    y += h
    d.line([(M, y), (W - M, y)], fill="#D8D8D8", width=1)

fy = foot_y
for lead, body in FOOT:
    lines = wrap(lead + body, f_foot, W - 2*M, d)
    d.text((M, fy), lead, font=f_footb, fill="#111111")
    lx = M + d.textlength(lead, font=f_footb)
    rest = lines[0][len(lead):] if lines[0].startswith(lead) else lines[0]
    d.text((lx, fy), rest, font=f_foot, fill="#333333")
    ry = fy + 24
    for ln in lines[1:]:
        d.text((M, ry), ln, font=f_foot, fill="#333333"); ry += 24
    fy = ry + 16

import sys
OUT = sys.argv[1] if len(sys.argv) > 1 else "post-millennium-matrix.png"
img.save(OUT)
print("saved", OUT, img.size)
