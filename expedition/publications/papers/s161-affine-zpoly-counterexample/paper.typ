#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#let code_sm(s) = text(font: ("DejaVu Sans Mono", "Liberation Mono"), size: 7.1pt, s)
#let int_sm(s) = text(font: ("DejaVu Sans Mono", "Liberation Mono"), size: 7.0pt, s)

#show: aletheia_paper.with(
  title: [Sub-Million Affine $op("AG")(4, q)$ Counterexamples to $Z$-Polynomial Log-Concavity of Matroids],
  subtitle: [Independent EPW Kazhdan–Lusztig Audit, `28.04×` Smaller Elementary Affine Gabidulin Families, Explicit `651`-Spread Packings of $op("PG")(3, 25)$ at $|E| = 782,242$ (`38.15×`), and `62` Pure-`Init` Lean `4.36.0` Theorems],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 26, 2026],
  track_id: "TRACK-S161",
  novelty_grade: "N1 (28.04×–38.15× Smaller Affine AG(4, q) Family, Explicit 651-Spread PG(3, 25) Packing & Pure-Init Lean 4.36.0 Suite; credits PXY 2017, BCEL 2026, CL 2026, Guo 2026, Denniston 1973)",
  oracle_class: "Exact (Pure Python 3 stdlib Z/Q + Pure-Init Lean 4.36.0, 0 floats, 0 sorry)",
  repository_url: "https://github.com/Foundation-0/math0/pull/51",
  source_paper_url: "https://arxiv.org/abs/1706.05575",
  certificate_sha256: "b04f0a40765bd0b1644ac823888f42f122a84b084223ca924e318f53b337cc91",
  abstract: [
    Proudfoot, Xu, and Young (`arXiv:1706.05575`, 2017; _Electron. J. Combin._, 2018) introduced the palindromic $Z$-polynomial $Z_M (t) = sum_(F in cal(L)(M)) t^(op("rk")_M (F)) P_(M\/F)(t)$ of a matroid and conjectured that $Z_M (t)$ is always real-rooted (hence log-concave and unimodal). While Cheng and Liu (`arXiv:2607.24186`) disproved unimodality (and hence log-concavity and real-rootedness) of the Kazhdan–Lusztig polynomial $P_M (t)$ itself—noting that $Z_M (t)$ on their point-deleted projective spaces still agrees with the full projective geometry—and Bérczi, Coron, Eur, and Li (`arXiv:2610.17135`) disproved Chow and chain log-concavity via hyperplane coalescence, Mingfei Guo (`guoriyue/z123 @ 0b23a1c9d4`) recently constructed a rank-7 counterexample $M_q = T(G_(4,q) plus.o G_(4,q))$ in $op("PG")(5, q)$ failing $z_2^2 gt.eq z_1 z_3$ at $q = 27$ (`|E| = 29,840,942`, $z_2^2 \/ (z_1 z_3) approx 0.896151$).

    We establish an independently verified, zero-floating-point pure-$ZZ\/QQ$ and pure-`Init` Lean `4.36.0` counterexample suite shrinking the minimal rank-7 counterexample beneath the million-element barrier via two affine constructions in $op("AG")(4, q)$ (for prime powers $q$): (1) an independent zero-shared-code EPW recurrence audit across ranks `3, 4, 5, 7` ($K_4$, $A_(4,2)$, $T(K_4 plus.o K_4)$, $T(K_4 plus.o K_4 plus.o U_(2,3))$), plus a $op("PG")(5, 25)$ coset-subset counterexample at $m = 13,000\/15,625$ (`|E| = 20,371,052`, whereas full $m = 15,625$ stays log-concave); (2) exhaustive finite matroid axiom and flag verification on $A_(4,2)$ (`|E| = 20`, `1,140/1,140` unique triples, `336` hyperplanes) and $A_(4,3)$ (`|E| = 90`, `4,005/4,005` unique rank-2 pairs, `5,142` hyperplanes); (3) an _elementary_ affine Gabidulin family $A_(4,q)$ in $op("AG")(4, q)$ requiring zero spread-packing existence assumptions, failing for all `269/269` integers $m in [461, 729]$ at $q = 27$ (`|E| = 1,064,340` at $m = 729$, `1,064,118` at $m = 618$, *`28.04×` smaller*, and threshold `1,063,804` at $m = 461$), while asymmetric $T(A_(4,27)^((510)) plus.o A_(4,25)^((456)))$ breaks one million at *`|E| = 923,032`* (*`32.33×` smaller*); (4) an explicit overlap-free algebraic construction of all `651/651` spreads of $op("PG")(3, 25)$ over $FF_625$ (`407,526` distinct lines, `0` overlaps, all `651/651` spreads directly point-partition verified over all `16,276` points), yielding sub-million symmetric failure across all `56/56` integers $m in [510, 565]$ with *`|E| = 782,324`* at $m = 537$ (*`38.14×` smaller*), `|E| = 782,270` at $m = 510$, and parallel-connection *`|E| = 782,242`* (*`38.15×` smaller*); and (5) `62` pure-`Init` Lean `4.36.0` theorems (`propext`, `Quot.sound` only, zero `sorry`) certifying universal flag-polynomial disproofs for all integers $q gt.eq 27$ (applying to all prime-power geometries $q gt.eq 27$) via degree-`46` and degree-`34` shifted polynomial certificates, ground-set dominance for all $q gt.eq 2$, concrete witnesses and controls, and the algebraic $FF_625$ good-set axioms.
  ],
  epistemic_summary: [
    Every mathematical theorem and witness below is verified over exact pure-$ZZ\/QQ$ arithmetic (`s161_z123_zpoly_certificate.json`, `payload_sha256: b04f0a40...`) and/or kernel-checked in `ZPolyCounterexample.lean` (`62` pure-`Init` Lean `4.36.0` theorems, zero Mathlib, zero `sorry`, axioms $subset.eq$ `{propext, Quot.sound}`). Lean proves the universal algebraic flag-polynomial inequalities $z_2^2 < z_1 z_3$ for all integers $q gt.eq 27$ (applying to every prime-power geometry $op("PG")(5, q)$ and $op("AG")(4, q)$ with $q gt.eq 27$), universal ground-set dominance for all $q gt.eq 2$, concrete exact-integer witnesses and boundary controls, and the algebraic `26`-triple $FF_625$ good-set axioms; the matroid/EPW poset recurrence bridge, finite matroid axiom checks on $A_(4,2)$ and $A_(4,3)$, full `17/17`-orbit parallel-connection verification across $m in {1, 2, 3, 4}$ (`41/41 × 4` rank-4 pairing tuples) and explicit rank-7 bitmask flat lattices $L(P(M_(2,1), M_(2,1)))$ & $L(P(M_(2,1), M_(2,2)))$ (`41/41 × 2` rank tuples), exact range sweeps and negative controls, and full enumeration plus `651/651` point-partition verification of all `651` spreads (`407,526` lines) of $op("PG")(3, 25)$ are verified in the standalone zero-float Python `3` stdlib oracle and verifier. Under Aletheia Law 4, this work is graded *N1* (`0` N2 claims): matroid KL/$Z$-polynomials belong to Elias–Proudfoot–Wakefield (2016) and Proudfoot–Xu–Young (`arXiv:1706.05575`); hyperplane coalescence on Gabidulin codes to Bérczi–Coron–Eur–Li (`arXiv:2610.17135`); KL unimodality disproofs to Cheng–Liu (`arXiv:2607.24186`); the rank-7 $T(G_(4,q) plus.o G_(4,q))$ $Z$-polynomial disproof in $op("PG")(5, q)$ to Mingfei Guo (`guoriyue/z123 @ 0b23a1c9d4`); and $op("PG")(3, q)$ spread packings to Denniston (1973) and Pavese–Santonastaso (`arXiv:2506.16271`).
  ],
)

= Introduction and Prior-Art Attribution (`N1`)

Let $M$ be a loopless finite matroid of rank $r = op("rk")(M)$ with flat lattice $cal(L)(M)$ and restriction/contraction lattices $[hat(0), F]$ and $[F, hat(1)]$. In Elias, Proudfoot, and Wakefield (2016), the Kazhdan–Lusztig polynomial $P_M (t) in ZZ[t]$ is uniquely determined by $P_M (t) = 1$ for $r = 0$, $deg P_M < r\/2$ for $r gt.eq 1$, and the antisymmetric recurrence
$ t^r P_M (t^(-1)) - P_M (t) = sum_(emptyset != F in cal(L)(M)) chi_(M|_F) (t) thin P_(M\/F) (t), $ <eq:epw>
where $chi_(M|_F)(t) = sum_(G lt.eq F) mu(hat(0), G) thin t^(op("rk")(F) - op("rk")(G))$ is the characteristic polynomial of $M|_F$. Proudfoot, Xu, and Young (2017, 2018) defined the $Z$-polynomial
$ Z_M (t) := sum_(F in cal(L)(M)) t^(op("rk")_M (F)) thin P_(M\/F) (t), $ <eq:zpoly>
proved its palindromic symmetry $t^r Z_M (t^(-1)) = Z_M (t)$ ($Z_M (t) = sum_(k=0)^r z_k t^k$ with $z_(r-k) = z_k$, $z_0 = z_r = 1$), and conjectured that $Z_M (t)$ is always real-rooted—hence log-concave ($z_k^2 gt.eq z_(k-1) z_(k+1)$ for all $1 lt.eq k lt.eq r - 1$) and unimodal.

Three contemporaneous developments frame the exact boundaries of this paper:
1. *Cheng–Liu (`arXiv:2607.24186`, Jul 2026):* Disproved unimodality (and hence log-concavity and real-rootedness) of $P_M (t)$ itself by deleting points from finite projective geometries, while proving that under their half-rank degree condition $Z_M (t)$ remains equal to the $Z$-polynomial of the full projective space (and thus stays log-concave).
2. *Bérczi–Coron–Eur–Li (`arXiv:2610.17135`, Oct 2026, Prop. `3.11` & `§4`):* Introduced hyperplane coalescence / Gabidulin rank-metric codes in $op("PG")(n-1, q)$ to disprove log-concavity of Chow, augmented Chow, chain, and $h$-polynomials across low ranks. A full-text audit confirms `arXiv:2610.17135` contains `0` mentions of $Z$-polynomials, and public `solved-conjectures` benchmarks held `0` matroid $Z$-polynomial entries.
3. *Mingfei Guo (`guoriyue/z123 @ 0b23a1c9d4`, Nov 2026):* Observed that for the rank-7 truncation $M_q = T(G_(4,q) plus.o G_(4,q))$ of two copies of the rank-4 projective Gabidulin matroid $G_(4,q)$ in $op("PG")(5, q)$ ($m = q^3$ auxiliary points, $b = q^9$ coalesced hyperplanes, $|E(M_q)| = 2([6]_q + q^3)$), $Z_(M_q) (t)$ fails log-concavity at index $2$ ($z_2^2 < z_1 z_3$) for $q = 27$ (`|E| = 29,840,942`, $z_2^2 \/ (z_1 z_3) approx 0.896151$).

Under Aletheia Law 4, we claim *N1* novelty on top of these prior constructions: (i) an independent zero-shared-code EPW poset audit validating the rank-7 flag functionals plus a coset-subset counterexample in $op("PG")(5, 25)$ (`|E| = 20,371,052`); (ii) exhaustive finite matroid axiom checks on $A_(4,2)$ (`|E| = 20`) and $A_(4,3)$ (`|E| = 90`); (iii) replacing $op("PG")(5, q)$ by our elementary affine Gabidulin family $A_(4,q)$ in $op("AG")(4, q)$ (`|E| = 1,064,118`, *`28.04×` smaller* at $q = 27$, and *`|E| = 923,032`*, *`32.33×` smaller* asymmetrically with zero spread packing); (iv) an explicit overlap-free algebraic construction of all `651/651` spreads of $op("PG")(3, 25)$ (every spread directly point-partition verified) yielding sub-million symmetric `|E| = 782,324` (*`38.14×` smaller*) and parallel-connection *`|E| = 782,242`* (*`38.15×` smaller*); and (v) `62` kernel-checked pure-`Init` Lean `4.36.0` theorems proving $z_2^2 < z_1 z_3$ for all integers $q gt.eq 27$ on both closed-form flag families (applying to all prime-power geometries $q gt.eq 27$) and certifying concrete witnesses and boundary controls.

= Independent EPW Audit and Rank-7 Bilinear Flag Algebra (Pillar 1)

For any loopless matroid $N$ of rank $r lt.eq 5$ with rank-$i$ flat counts $W_i$ and flag $f$-vector entries $alpha_N (S) = |{(F_1 < dots.c < F_k) : {op("rk")(F_j)} = S}|$, solving @eq:epw inductively yields
$ P_N (t) = 1 quad (op("rk") N lt.eq 2), #h(1.4em) [t] P_N = W_2 - W_1 quad (op("rk") N = 3), #h(1.4em) [t] P_N = W_3 - W_1 quad (op("rk") N = 4), $ <eq:kl_small>
and at rank $5$:
$ [t^2] P_N = W_3 - W_2 + alpha_N (2, 4) - alpha_N (2, 3) - alpha_N (1, 4) + alpha_N (1, 2). $ <eq:kl_rk5>
For a rank-7 truncated direct sum $M = T(G_1 plus.o G_2)$ of two rank-4 matroids $G_1, G_2$, every proper chain of flats of $M$ with rank set $S subset.eq {1, dots, 6}$ corresponds bijectively to a pair of weakly increasing multichains in $cal(L)(G_1)$ and $cal(L)(G_2)$ whose entries sum pointwise to $S$. Evaluating @eq:zpoly by palindromicity ($z_k = [t^(7-k)] Z_M (t)$) converts sums over flats $F$ of rank $lt.eq 5$ into rank-7 flag numbers of $M$:
$ z_1 = alpha_M (6), #h(1.4em) z_2 = alpha_M (5) + alpha_M (4, 6) - alpha_M (4, 5), $ <eq:z12>
$ z_3 &= alpha_M (4) + alpha_M (3, 6) - alpha_M (3, 4) + alpha_M (2, 5) - alpha_M (2, 4) \
      &quad + alpha_M (2, 4, 6) - alpha_M (2, 4, 5) - alpha_M (2, 3, 6) + alpha_M (2, 3, 4). $ <eq:z3>
Expanding the multichain enumeration (`alphaPair`) over the 8-component rank-4 flag vectors $A = (a_0, a_1, a_2, a_3, a_12, a_13, a_23, a_123)$ and $B$ of $G_1, G_2$ collapses $z_1, z_2, z_3$ to exact `3`-term, `12`-term, and `36`-term bilinear forms `z1Bilin`, `z2Bilin`, `z3Bilin`:
$ z_1 (A, B) = a_0 b_2 + a_2 b_0 + a_3 b_3, $ <eq:z1_bilin>
$ z_2 (A, B) = a_0 b_2 + a_2 b_0 + 2 a_2 b_2 + (a_13 - a_1) b_3 + a_3 (b_13 - b_1) + (a_3 - a_23) b_2 + a_2 (b_3 - b_23) + a_23 b_23. $ <eq:z2_bilin>
(All three bilinear identities—including the 36-term `z3Bilin`—are kernel-certified identically in Lean theorems `z1Pair_eq_bilin`, `z2Pair_eq_bilin`, and `z3Pair_eq_bilin`.)

#theorem(title: [Zero-Shared-Code EPW Poset Verification Across Ranks `3, 4, 5, 7`], tag: "PROVEN — EXACT Z")[
  Constructing the full lattice of flats downward from hyperplanes (`Oxley` Prop. `2.1.24` upward cover-partition axioms verified at every rank) and evaluating the defining antisymmetric EPW recurrence @eq:epw and @eq:zpoly directly on the incidence poset confirms exact integer equality with @eq:kl_small–@eq:z3 on four non-uniform matroids across ranks `3, 4, 5, 7` (Table 1; injecting `+1` into antisymmetry, palindromicity, or any closed-form prediction triggers immediate fail-closed rejection).
]

#figure(
  booktabs_table(
    columns: (1.55fr, 0.45fr, 0.45fr, 1.35fr, 2.05fr),
    align: (left, right, right, left, left),
    header: ([Matroid], [Rank], [$|E|$], [Exact $P_M (t)$], [Exact $Z_M (t)$ (Palindromic)]),
    [$K_4$ (graphic)], [3], [6], [`[1, 1]`], [`[1, 7, 7, 1]`],
    [$A_(4,2)$ (affine Gabidulin)], [4], [20], [`[1, 316]`], [`[1, 336, 1022, 336, 1]`],
    [$T(K_4 plus.o K_4)$], [5], [12], [`[1, 49, 72]`], [`[1, 61, 350, 350, 61, 1]`],
    [$T(K_4 plus.o K_4 plus.o U_(2,3))$], [7], [15], [`[1, 89, 709, 360]`], [`[1, 104, 1546, 5429, 5429, 1546, 104, 1]`],
  ),
  caption: [Independent zero-shared-code EPW Kazhdan–Lusztig and $Z$-polynomial poset audit across ranks `3, 4, 5, 7` (`pillar1_epw_kl_zpoly_audit`). All coefficients are listed little-endian $[c_0, c_1, dots]$.],
)

= The Affine Coalesced Family $A_(4,q) (m, s)$ in $op("AG")(4, q)$ (Pillar 2)

Let $q$ be a prime power, $V = FF_q^4$ the 4-dimensional affine space $op("AG")(4, q)$ ($N_1 = q^4$ points), with $N_2 = q^3 [4]_q = q^3 (q^3 + q^2 + q + 1)$ affine lines and $N_3 = q^2 binom(4, 2)_q = q^2 (q^2 + 1)(q^2 + q + 1)$ affine planes. Suppose $cal(S)_1, dots, cal(S)_m$ are $m$ collections of $s$ linear 2-subspaces of $FF_q^4$ satisfying the two coalescence hypotheses of Bérczi–Coron–Eur–Li (Prop. `3.11`, requiring pairwise hyperplane intersections to have rank $lt.eq r - 2 = 2$):
1. *Intra-family linear disjointness:* Within each $cal(S)_c$, distinct 2-spaces meet only at ${0}$ (a partial spread of size $s$), so distinct parallel affine translates of the same $W$ are disjoint, while affine translates of distinct $W, W' in cal(S)_c$ intersect in exactly one point (rank $1 lt.eq 2$).
2. *Inter-family intersection bound:* For $c != c'$, any $W in cal(S)_c$ and $W' in cal(S)_(c')$ satisfy $dim(W inter W') lt.eq 1$, so cross-coset affine 2-planes can intersect in size $0$, $1$, or $q$—at most a rank-2 affine line ($op("rk")(F inter F') lt.eq 2 = r - 2$, never a shared rank-3 hyperplane; e.g., over $FF_4$ in $A_(4,2)$, $phi_(1,0)(x) = x$ and $phi_(0,1)(x) = x^2$ meet along the $2$-point affine line ${(0, 0), (1, 1)}$).

Adjoining $m$ auxiliary points ${p_1, dots, p_m}$ on ground set $E = V union.sq {p_1, dots, p_m}$ ($|E| = q^4 + m$) and coalescing every affine plane $v_0 + W$ ($W in cal(S)_c$, $v_0 in V$) with $p_c$ produces a rank-4 matroid $A_(4,q) (m, s)$ with $b = m q^2 s$ coalesced hyperplanes and four disjoint hyperplane classes:
- *(H) Auxiliary triples and point-pairs:* $n_H = q^4 binom(m, 2) + binom(m, 3)$ flats (size `3`, `3` rank-2 subflats, `6` flags).
- *(B) Coalesced hyperplanes ($P union {p_c}$):* $n_B = b = m q^2 s$ flats (size $q^2 + 1$, $2 q^2 + q$ rank-2 subflats, $q^3 + 3 q^2$ flags).
- *(U) Unabsorbed affine-line extensions ($L union {p_c}$):* $n_U = m N_2 - b q (q + 1)$ flats (size $q + 1$, $q + 1$ rank-2 subflats, $3 q$ flags). Notice $N_2 = q^3 (q^3 + q^2 + q + 1) = q^2 (q^2 + 1) dot.c q(q + 1)$, so $n_U = m q^3 (q + 1)$ in the elementary regime $s = q^2$ and *$n_U equiv 0$ identically* when $s = q^2 + 1$ (every affine line direction lies in a complete spread).
- *(N) Uncoalesced affine planes:* $n_N = N_3 - b$ flats (size $q^2$, $q(q + 1)$ rank-2 subflats, $q^2 (q + 1)$ flags).

Two concrete realizations supply $cal(S)_1, dots, cal(S)_m$ without any existence heuristics:
- *Elementary Affine Gabidulin Regime ($s = q^2$, $m lt.eq q^2$, zero spread packing):* Identify $FF_q^4 = FF_(q^2) plus.o FF_(q^2)$ and set $cal(S)_a = { {(x, u x + a x^q) : x in FF_(q^2)} : u in FF_(q^2) }$ for $a in FF_(q^2)$. Distinct $u != u'$ in the same $a$ have invertible difference $(u - u') x$, while distinct $a != a'$ give a nonzero linearized polynomial $(u - u') x + (a - a') x^q$ of $q$-degree `1`, whose kernel has $FF_q$-dimension at most `1`.
- *Complete Spread-Packed Regime ($s = q^2 + 1$, $m lt.eq q^2 + q + 1$):* Any family of $m$ pairwise-disjoint spreads of $op("PG")(3, q)$ gives $s = q^2 + 1$ directions per auxiliary point.

#proposition(title: [Exhaustive Finite Axiom & Flag Verification of $A_(4,2)$ and $A_(4,3)$], tag: "PROVEN — EXACT Z")[
  Constructing all hyperplanes and flats explicitly over $FF_4$ and $FF_9$ certifies both small elementary affine Gabidulin matroids from first principles (`pillar2_finite_gabidulin_ground_truth`):
  - *$A_(4,2)$ (`|E| = 20`, $m = s = 4$):* `190` rank-2 flats, `336` hyperplanes (`100` size-`3`, `64` size-`5`, `96` size-`3`, `76` size-`4`), covering all `1,140/1,140` ($= binom(20, 3)$) 3-element subsets _uniquely_ (`max = 1`); full lattice cover-partition axioms hold at every rank, matching closed-form flags with $alpha(1, 2, 3) = 3,368$ and $Z_(A_(4,2))(t) = 1 + 336 t + 1022 t^2 + 336 t^3 + t^4$.
  - *$A_(4,3)$ (`|E| = 90`, $m = s = 9$):* `1,845` rank-2 flats (exact pair partition `4,005/4,005` $= binom(90, 2)$), `5,142` hyperplanes (`3,000` size-`3`, `729` size-`10`, `972` size-`4`, `441` size-`9`), all `1,845` rank-2 upward hyperplane cover partitions exact (`0` failures), matching closed-form flags with $alpha(1, 2, 3) = 81,990$ and $Z_(A_(4,3))(t) = 1 + 5142 t + 21222 t^2 + 5142 t^3 + t^4$.
]

= Universal $q gt.eq 27$ Disproofs and `28.04×` / `32.33×` Elementary Shrinkage

Scaling each rank-4 flag vector by $6$ (`scaleFlag 6`) clears the $1\/2$ and $1\/6$ denominators in $binom(m, 2)$ and $binom(m, 3)$, turning $6 F$ into exact integer polynomials in $q$. By bilinearity of @eq:z1_bilin–@eq:z2_bilin, $z_k (6 A, 6 B) = 36 thin z_k (A, B)$ and therefore
$ 1296 (z_2 (F, F)^2 - z_1 (F, F) z_3 (F, F)) = (z_2 (6 F, 6 F))^2 - z_1 (6 F, 6 F) z_3 (6 F, 6 F) in ZZ[q]. $ <eq:defect1296>
For both Guo's projective family $G_(4,q)$ ($m = q^3$) and our elementary affine family $A_(4,q)$ ($m = s = q^2$), $z_1$ and $z_2$ grow with lower $q$-degree than $z_3$: specifically, in $op("PG")(5, q)$ ($6^2 z_1 tilde.op 9 q^22$, $6^2 z_2 tilde.op 531 q^22$, $6^2 z_3 tilde.op 36 q^24$), $z_2^2$ has degree `44` while $z_1 z_3$ has degree `46`; in elementary $op("AG")(4, q)$ ($6^2 z_1 tilde.op 9 q^16$, $6^2 z_2 tilde.op 531 q^16$, $6^2 z_3 tilde.op 36 q^18$), $z_2^2$ has degree `32` while $z_1 z_3$ has degree `34`. Thus both defect polynomials become strictly negative once $q$ clears the positive degree-$44$ / degree-$32$ coefficients.

#theorem(title: [Universal Rank-7 Flag-Polynomial Disproofs for All $q gt.eq 27$ & Ground-Set Dominance (Lean `4.36.0`)], tag: "PROVEN — LEAN 4 + Z")[
  For every integer $q gt.eq 27$ (and hence for every prime-power geometry $op("PG")(5, q)$ and $op("AG")(4, q)$ with $q gt.eq 27$, where the geometric matroids exist and realize `projGabFlag` / `affGabFlag`):
  1. *Projective $op("PG")(5, q)$ Family (`guoriyue/z123`):* The degree-`46` scaled defect polynomial `pg5GabDefect1296` $= -324 q^46 - 4212 q^45 + 240435 q^44 + dots.c + 5184$ satisfies $-1296 thin Delta_"pg" (27 + s) = sum_(k=0)^46 c_k s^k$ with all `47/47` coefficients strictly positive (`min = lead = 324`), proving $z_2^2 < z_1 z_3$ for `projGabFlag q (q^3)` (`pg5_zpoly_not_log_concave_for_all_q_ge_27`).
  2. *Elementary Affine $op("AG")(4, q)$ Family:* The degree-`34` scaled defect polynomial `ag4ElemDefect1296` $= -324 q^34 - 2916 q^33 + 256635 q^32 + dots.c + 2592 q^2$ satisfies $-1296 thin Delta_"el" (27 + s) = sum_(k=0)^34 c_k s^k$ with all `35/35` coefficients strictly positive (`min = lead = 324`), proving $z_2^2 < z_1 z_3$ for `affGabFlag q (q^2) (q^2)` (`ag4_elem_zpoly_not_log_concave_for_all_q_ge_27`).
  3. *Universal Ground-Set Dominance:* For every integer $q gt.eq 2$, $2(q^4 + q^2) < 2([6]_q + q^3)$ (`ag4_ground_set_strictly_smaller_than_pg5`).
]

Subsetting the auxiliary points $m$ uncovers two sharp phenomena without requiring spread packings:
- *Projective $op("PG")(5, 25)$ Subset Counterexample:* At $q = 25$, the full projective family ($m = 15,625$, $|E| = 20,376,302$) remains log-concave ($z_2^2 \/ (z_1 z_3) approx 1.019699 > 1$), whereas selecting a subset of $m = 13,000$ cosets breaks log-concavity at *`|E| = 20,371,052`* ($z_2^2 \/ (z_1 z_3) approx 0.984416 < 1$).
- *Elementary `28.04×` & `32.33×` Affine Counterexamples:* At $q = 27$ ($s = 729$), an exhaustive exact sweep over all $m in [0, 729]$ proves $T(A_(4,27)^((m)) plus.o A_(4,27)^((m)))$ fails log-concavity for all `269/269` integers $m in [461, 729]$: full $m = 729$ (`|E| = 1,064,340`, ratio `0.927243`), deepest violation $m = 618$ (*`|E| = 1,064,118`*, exact shrinkage `14920471/532059` $approx$ `28.042888×` smaller, $z_2^2 \/ (z_1 z_3) approx 0.897780$), and sharp threshold $m = 461$ (*`|E| = 1,063,804`*, ratio `0.999340 < 1`, whereas $m = 460$ is log-concave, certified in `ag4_elem_q27_m461_threshold_witness`). Combining asymmetric elementary blocks $T(A_(4,27)^((510)) plus.o A_(4,25)^((456)))$ breaks one million at *`|E| = 923,032`* (exact shrinkage `14920471/461516` $approx$ `32.329261×`, ratio `0.999986 < 1`) with _zero spread packing_.

= Explicit `651`-Spread Packing of $op("PG")(3, 25)$ and `|E| = 782,242` (`38.15×`) (Pillar 3)

At $q = 25$, an exact sweep over all $m in [1, 625]$ confirms the elementary partial-spread $s = 625$ family stays strictly log-concave throughout (`fail_count = 0`, global minimum ratio `1.029858` at $m = 537$, `1.057819` at full $m = 625$). Raising the direction count per auxiliary point from $q^2 = 625$ to a full spread ($s = q^2 + 1 = 626$) eliminates all type-`(U)` hyperplanes and increases coalesced hyperplane density enough to break log-concavity at $q = 25$ across all `56/56` integers $m in [510, 565]$—provided at least $m = 510$ (or optimal $m = 537$) _explicit pairwise-disjoint spreads_ of $op("PG")(3, 25)$ are constructed without existence assumptions.

Following Denniston (1972, 1973) and Pavese–Santonastaso (`arXiv:2506.16271`, `§3`), we construct a complete _line-parallelism_ (packing of all $651 = 25^2 + 25 + 1$ pairwise-disjoint spreads, each of $626 = 25^2 + 1$ skew lines partitioning all $16,276 = [4]_25$ points) explicitly over the finite field tower
$ FF_25 = FF_5 [w] \/ (w^2 - 2), #h(2.0em) FF_625 = FF_25 [z] \/ (z^2 - w), $ <eq:f625>
where $w$ is a non-square in $FF_25$, Frobenius is $x mapsto x^25$, and the relative norm is $N(x) = x dot.c x^25 in FF_25$. Inside the norm-1 unit circle $U = {v in FF_625^times : N(v) = 1}$ (`|U| = 26`), we verify the closed-form `26`-triple good set
$ cal(P) = {(w, 1, v) : v in U} $ <eq:good_set>
against the two disjointness criteria `(3.2)` and `(3.3)` of Pavese–Santonastaso across all `325` unordered pairs:
$ u_1 v_2 != v_1 u_2, #h(2.2em) (a_1 u_1)(a_2 v_2)^25 != (a_1 v_1)^25 (a_2 u_2), $ <eq:good_conds>
and verify $N(w) = 2$ lies in the `12`-element subset `allowedNorms25` $= {2, 4, 5, 6, 7, 8, 10, 12, 13, 16, 19, 21} subset.eq FF_25^times without {1}$ (norm membership, unit-circle norms, and pairwise `(3.2)`–`(3.3)` checks verified in Lean theorem `f625_closed_form_good_set_valid`, with the $11$-reciprocal-pair partition of $FF_25^times without {1}$ including $-1 = 4$ and $2^2 = 4 != 1$ verified in the Python oracle). Mapping Baer subplanes via $x_(plus.minus) = p_1 plus.minus p_3^25$ (multiplied by $z$ on the minus branch), we construct the Desarguesian spread $cal(D)_1$ (`626` lines), switch each regulus $R_l = cal(D)_1 inter cal(S)_l$ to its opposite regulus to form `26` base Hall spreads, and apply the `25` affine shifts $lambda in FF_25$ to enumerate all $1 + 26 times 25 = 651$ spreads in canonical Plücker coordinates.

#theorem(title: [Explicit `651`-Spread Packing of $op("PG")(3, 25)$ & `38.14×`–`38.15×` Sub-Million Counterexamples], tag: "PROVEN — EXACT Z + LEAN 4")[
  1. *Overlap-Free Spread Packing (`pillar3_explicit_pg3_25_spread_packing`):* Explicit enumeration constructs `651/651` spreads of `626` lines each, totaling *`407,526`* distinct lines of $op("PG")(3, 25)$ with *`0` pairwise line overlaps* (exact prefix checkpoints: `319,260` distinct lines at $m = 510$ and `336,162` distinct lines at $m = 537$), with *all `651/651` spreads directly verified to partition all `16,276` points* of $op("PG")(3, 25)$.
  2. *Sub-Million Symmetric & Threshold Counterexamples:* Lifting $m in [510, 565]$ (`56/56` failing values) gives $T(A_(4,25)^((537)) plus.o A_(4,25)^((537)))$ at *`|E| = 782,324`* (exact shrinkage `14920471/391162` $approx$ `38.143968×`, $z_2^2 \/ (z_1 z_3) approx 0.996696 < 1$) and sharp threshold $m = 510$ (*`|E| = 782,270`*, ratio `0.999891 < 1`; whereas $m = 509$ and $m in [566, 651]$ are log-concave). Exact negative-control sweeps confirm strict log-concavity for $q = 23$ (`|E| = 560,604`, $T$ min `1.151786` at $m = 461$ — certified in `ag4_spread_q23_m461_control_witness` — and $P$ min `1.146531` at $m = 462$), mixed $P(25, 23)$ (`1.066826` at `(538, 461)`), $3$-connected $T^7(M plus.o M plus.o U_(1,1))$ (`1.034964` at $m = 537$), and rank-$6$ $T^6(M plus.o M)$ (min `11.639961` at $m = 651$, `11.826325` at $m = 626$).
  3. *Parallel-Connection Frontier (`|E| = 782,242`, `38.15×`):* Identifying one shared auxiliary basepoint $p_0$ across two $A_(4,25)$ summands via parallel connection $P(M_1, M_2)$ (computed by an exact `17`-orbit stabilizer DAG independently cross-checked over an explicit `7`-spread parallelism of $op("PG")(3, 2)$ across all `41/41` rank tuples $k lt.eq 3$ both against rank-`4` basepoint-typed flat-pairing sums on $L(M_(2,m))$ for all $m in {1, 2, 3, 4}$ — `17/17` orbits active at $m = 4$, `164/164` checks, `0` mismatches — and directly against the explicit un-quotiented rank-`7` bitmask flat lattices $L(P(M_(2,1), M_(2,1)))$ (`|E| = 33`, `14,440` hyperplanes) and asymmetric $L(P(M_(2,1), M_(2,2)))$ (`|E| = 34`, `14,456` hyperplanes) verified via Oxley Prop. `2.1.24` cover-partition checks across all ranks `0..6`, `82/82` checks, `0` mismatches) reduces $|E|$ by `1` to `782,323` at $m = 537$ (`0.992366 < 1`) and reaches *`|E| = 782,242`* for asymmetric $P(A_(4,25)^((496)), A_(4,25)^((497)))$ (exact shrinkage `14920471/391121` $approx$ `38.147967×`, $z_2^2 \/ (z_1 z_3) approx 0.999979 < 1$).
]

= Exact Witness Comparison and Verbatim Certificate Integers

Table 2 compares all `12` certified configurations (`10` counterexamples and `2` log-concave controls), and Tables 3–4 record every exact integer $(z_1, z_2, z_3, z_2^2 - z_1 z_3)$ verbatim from `s161_z123_zpoly_certificate.json`.

#figure(
  booktabs_table(
    columns: (2.05in, 1.60in, 0.78in, 0.62in, 0.68in, 0.68in),
    align: (left, left, right, right, right, center),
    header: ([Witness ID], [Construction $(q, m, s)$], [$|E|$], [Shrinkage], [$z_2^2 \/ (z_1 z_3)$], [Log-Conc.?]),
    code_sm("pg5_q27_m19683_guoriyue"), [$op("PG")(5, 27)$ full (`m=19683`)], [`29,840,942`], [`1.00×`], [`0.896151`], [*FAIL*],
    code_sm("pg5_q25_m15625_full_control"), [$op("PG")(5, 25)$ full (`m=15625`)], [`20,376,302`], [`1.46×`], [`1.019699`], [Pass (ctrl)],
    code_sm("pg5_q25_m13000_subset"), [$op("PG")(5, 25)$ subset (`m=13000`)], [`20,371,052`], [`1.46×`], [`0.984416`], [*FAIL*],
    code_sm("ag4_elem_q27_m729"), [$op("AG")(4, 27)$ elem (`m=729, s=729`)], [`1,064,340`], [`28.04×`], [`0.927243`], [*FAIL*],
    code_sm("ag4_elem_q27_m618"), [$op("AG")(4, 27)$ elem (`m=618, s=729`)], [`1,064,118`], [*`28.04×`*], [`0.897780`], [*FAIL*],
    code_sm("ag4_elem_q27_m461_threshold"), [$op("AG")(4, 27)$ elem (`m=461, s=729`)], [`1,063,804`], [`28.05×`], [`0.999340`], [*FAIL*],
    code_sm("ag4_elem_asym_q27m510_q25m456"), [$op("AG")(4, 27) plus.o (25)$ (`0` pack)], [*`923,032`*], [*`32.33×`*], [`0.999986`], [*FAIL*],
    code_sm("ag4_spread_q25_m537_submillion"), [$op("AG")(4, 25)$ spread (`537, 626`)], [*`782,324`*], [*`38.14×`*], [`0.996696`], [*FAIL*],
    code_sm("ag4_spread_q25_m510_threshold"), [$op("AG")(4, 25)$ spread (`510, 626`)], [`782,270`], [`38.15×`], [`0.999891`], [*FAIL*],
    code_sm("ag4_pconn_q25_m537"), [$P(A_(4,25), A_(4,25))$ (`m=537`)], [`782,323`], [`38.14×`], [`0.992366`], [*FAIL*],
    code_sm("ag4_pconn_asym_q25_m496_m497"), [$P(A_(4,25), A_(4,25))$ (`496, 497`)], [*`782,242`*], [*`38.15×`*], [`0.999979`], [*FAIL*],
    code_sm("ag4_spread_q23_m461_control"), [$op("AG")(4, 23)$ spread (`461, 530`)], [`560,604`], [`53.23×`], [`1.151786`], [Pass (ctrl)],
  ),
  caption: [Certified rank-7 witnesses and controls (`s161_z123_zpoly_certificate.json`). Exact rational shrinkage factors vs. `guoriyue/z123`: `14920471/532059` (`m=618`), `14920471/461516` (`asym`), `14920471/391162` (`m=537`), and `14920471/391121` (`pconn`).],
)

#figure(
  booktabs_table(
    columns: (1.90in, 0.74in, 4.00in),
    align: (left, center, left),
    header: ([Witness ID], [Coeff.], [Exact Integer Value (`s161_z123_zpoly_certificate.json`)]),
    code_sm("pg5_q27_m19683_guoriyue"), [$z_1$], int_sm("8431544402365682340068164569237"),
    code_sm("pg5_q27_m19683_guoriyue"), [$z_2$], int_sm("514110463898890370094084334091774"),
    code_sm("pg5_q27_m19683_guoriyue"), [$z_3$], int_sm("34980380235456818779149506079944992"),
    code_sm("pg5_q27_m19683_guoriyue"), [$z_2^2 - z_1 z_3$], int_sm("-30629060076556831072416516750219744007195842510749495518880944028"),
    code_sm("pg5_q25_m13000_subset"), [$z_1$], int_sm("752212853681423181862276817478"),
    code_sm("pg5_q25_m13000_subset"), [$z_2$], int_sm("62859918605774717838710291627880"),
    code_sm("pg5_q25_m13000_subset"), [$z_3$], int_sm("5336152140712405965413003963645357"),
    code_sm("pg5_q25_m13000_subset"), [$z_2^2 - z_1 z_3$], int_sm("-62552862318891567771041511842682217527109820025018625017855246"),
    code_sm("pg5_q25_m15625_full_control"), [$z_1$], int_sm("1563596598902867166738982036978"),
    code_sm("pg5_q25_m15625_full_control"), [$z_2$], int_sm("95530373237766454850056201080255"),
    code_sm("pg5_q25_m15625_full_control"), [$z_3$], int_sm("5723826255280704324364600636620357"),
    code_sm("pg5_q25_m15625_full_control"), [$z_2^2 - z_1 z_3$], int_sm("176296945479121683328078071976611294901757170031472831429303879"),
    code_sm("ag4_elem_q27_m729"), [$z_1$], int_sm("20132767754194894531326"),
    code_sm("ag4_elem_q27_m729"), [$z_2$], int_sm("1248811142479877108379195"),
    code_sm("ag4_elem_q27_m729"), [$z_3$], int_sm("83540350815109687943949305"),
    code_sm("ag4_elem_q27_m729"), [$z_2^2 - z_1 z_3$], int_sm("-122369211482673575230222958698071418275569580405"),
    code_sm("ag4_elem_q27_m618"), [$z_1$], int_sm("10425107499854743518943"),
    code_sm("ag4_elem_q27_m618"), [$z_2$], int_sm("858453738654576634094565"),
    code_sm("ag4_elem_q27_m618"), [$z_3$], int_sm("78737849352155363158988139"),
    code_sm("ag4_elem_q27_m618"), [$z_2^2 - z_1 z_3$], int_sm("-83907722393567673590754955698607948910696277852"),
    code_sm("ag4_elem_q27_m461_threshold"), [$z_1$], int_sm("3251489401502948831978"),
    code_sm("ag4_elem_q27_m461_threshold"), [$z_2$], int_sm("487600240420171389171379"),
    code_sm("ag4_elem_q27_m461_threshold"), [$z_3$], int_sm("73169826746884184040901461"),
    code_sm("ag4_elem_q27_m461_threshold"), [$z_2^2 - z_1 z_3$], int_sm("-156921719491972503162875401001413007910958217"),
  ),
  caption: [Verbatim exact integers $(z_1, z_2, z_3, z_2^2 - z_1 z_3)$ for the `3` projective $op("PG")(5, q)$ and `3` symmetric elementary $op("AG")(4, 27)$ configurations.],
)

#figure(
  booktabs_table(
    columns: (1.90in, 0.74in, 4.00in),
    align: (left, center, left),
    header: ([Witness ID], [Coeff.], [Exact Integer Value (`s161_z123_zpoly_certificate.json`)]),
    code_sm("ag4_elem_asym_q27m510_q25m456"), [$z_1$], int_sm("2855598796180128889115"),
    code_sm("ag4_elem_asym_q27m510_q25m456"), [$z_2$], int_sm("329428453546637837716000"),
    code_sm("ag4_elem_asym_q27m510_q25m456"), [$z_3$], int_sm("38004148272807624182669574"),
    code_sm("ag4_elem_asym_q27m510_q25m456"), [$z_2^2 - z_1 z_3$], int_sm("-1494051551252406887510567535632103074287010"),
    code_sm("ag4_spread_q25_m537_submillion"), [$z_1$], int_sm("3191973864482744756982"),
    code_sm("ag4_spread_q25_m537_submillion"), [$z_2$], int_sm("253480161908650863999184"),
    code_sm("ag4_spread_q25_m537_submillion"), [$z_3$], int_sm("20196019777347438080005209"),
    code_sm("ag4_spread_q25_m537_submillion"), [$z_2^2 - z_1 z_3$], int_sm("-212974814633787833903301832658405502046453382"),
    code_sm("ag4_spread_q25_m510_threshold"), [$z_1$], int_sm("2598741623425371842115"),
    code_sm("ag4_spread_q25_m510_threshold"), [$z_2$], int_sm("227161623290663526163765"),
    code_sm("ag4_spread_q25_m510_threshold"), [$z_3$], int_sm("19858856511923251196142567"),
    code_sm("ag4_spread_q25_m510_threshold"), [$z_2^2 - z_1 z_3$], int_sm("-5633915117621256661554904625581209355833980"),
    code_sm("ag4_pconn_q25_m537"), [$z_1$], int_sm("3168299164269923108860"),
    code_sm("ag4_pconn_q25_m537"), [$z_2$], int_sm("251508309156304851853680"),
    code_sm("ag4_pconn_q25_m537"), [$z_3$], int_sm("20119011490512542381250284"),
    code_sm("ag4_pconn_q25_m537"), [$z_2^2 - z_1 z_3$], int_sm("-486617716664449105878700739091307898908373840"),
    code_sm("ag4_pconn_asym_q25_m496_m497"), [$z_1$], int_sm("2316575250305946410100"),
    code_sm("ag4_pconn_asym_q25_m496_m497"), [$z_2$], int_sm("213198780426791395310260"),
    code_sm("ag4_pconn_asym_q25_m496_m497"), [$z_3$], int_sm("19621495865732613024953632"),
    code_sm("ag4_pconn_asym_q25_m496_m497"), [$z_2^2 - z_1 z_3$], int_sm("-951721065410900906898773806443907695215600"),
    code_sm("ag4_spread_q23_m461_control"), [$z_1$], int_sm("890593214990246818842"),
    code_sm("ag4_spread_q23_m461_control"), [$z_2$], int_sm("69157387733215661233444"),
    code_sm("ag4_spread_q23_m461_control"), [$z_3$], int_sm("4662575082491573660142589"),
    code_sm("ag4_spread_q23_m461_control"), [$z_2^2 - z_1 z_3$], int_sm("630286545232742157416185395634751382092239198"),
  ),
  caption: [Verbatim exact integers $(z_1, z_2, z_3, z_2^2 - z_1 z_3)$ for the asymmetric elementary, spread-packed $op("AG")(4, 25)$, parallel-connection, and $q = 23$ control configurations.],
)

= Pure-`Init` Lean `4.36.0` Formalization & Verification Receipts

All algebraic and universal flag-polynomial disproof components are formalized in `ZPolyCounterexample.lean` (`1,071` lines, `leanprover/lean4:v4.36.0`, zero external dependencies, zero Mathlib, zero `sorry`, zero `Classical.choice`). Live execution of `verify_s161_z123_zpoly.py --check --live-lean` runs `lake build` (`0` warnings) and inspects all `62` `#print axioms` commands, verifying every public theorem depends strictly on a subset of `{propext, Quot.sound}` (`PASS s161.q44a.z123_affine_zpoly.v1`).

#figure(
  booktabs_table(
    columns: (1.5fr, 0.5fr, 3.7fr),
    align: (left, right, left),
    header: ([Lean Section], [Count], [Certified Theorem Scope (`ZPolyCounterexample.lean`)]),
    [§1 Ring & Horner Shift], [16], [`isZeroInt_eq_true`, `evalP_{addP, scaleP, negP, subP, mulP, consTrim, trimP, shiftAdd, shiftStep, shiftFast}`, `evalP_nonneg_of_coeffs_nonneg`, `evalP_pos_of_coeffs_pos`, `all_pos_of_all_gt_zero`, `neg_of_shiftFast_neg_coeffs_pos`, `pos_of_mul_pos_left`],
    [§2 Binomials & `gaussQ`], [8], [`mul_two_three`, `mul_three_two`, `two_mul_choose2`, `six_mul_choose3`, `gaussQ_zero_right`, `gaussQ_one_mul`, `evalP_qPowPoly`, `evalP_gaussPoly`],
    [§3 Rank-7 Bilinear Forms], [3], [`z1Pair_eq_bilin`, `z2Pair_eq_bilin`, `z3Pair_eq_bilin` (multichain sum = 3/12/36-term bilinear forms)],
    [§4 Scaling Homogeneity], [3], [`z1Bilin_scale6`, `z2Bilin_scale6`, `z3Bilin_scale6` ($6 times 6 arrow.r 36$ scaling)],
    [§5 Polynomial Bridges], [8], [`evalFlagPoly_trimFlagPoly`, `evalP_z1Poly`, `evalP_z2Poly`, `evalP_z3Poly`, `evalP_sixChoose2Poly`, `evalP_sixChoose3Poly`, `evalFlagPoly_projGabPoly6`, `evalFlagPoly_affElemPoly6`],
    [§6 Universal $q gt.eq 27$], [15], [`pg5FlagTrim_eq`, `pg5Z{1,2,3}Trim_eq`, `pg5Defect_eq`, `ag4FlagTrim_eq`, `ag4Z{1,2,3}Trim_eq`, `ag4Defect_eq`, `trimmed_defect_bridge`, `pg5_defect_eval_neg_for_all_q_ge_27`, `ag4_elem_defect_eval_neg_for_all_q_ge_27`, `pg5_zpoly_not_log_concave_for_all_q_ge_27`, `ag4_elem_zpoly_not_log_concave_for_all_q_ge_27`],
    [§7 Ground Set & Witnesses], [8], [`ag4_ground_set_strictly_smaller_than_pg5` ($forall q gt.eq 2$), `pg5_q27_guoriyue_witness`, `pg5_q25_m13000_witness`, `ag4_elem_q27_witnesses`, `ag4_elem_asym_submillion_witness`, `ag4_elem_q27_m461_threshold_witness`, `ag4_spread_q25_submillion_witnesses`, `ag4_spread_q23_m461_control_witness`],
    [§8 $FF_625$ Good Set], [1], [`f625_closed_form_good_set_valid` (`26` triples $(w, 1, v)$, norm membership in `allowedNorms25`, `(3.2)`–`(3.3)` pairwise checks)],
  ),
  caption: [Complete `62`-theorem inventory of `ZPolyCounterexample.lean` (`lean_sha256: 44a0891fa188d392b350006a05c0211e33cd3c301f36b946532023e33508bb26`).],
)

#set par(justify: false)
*Cryptographic Certificate & Reproducibility Receipts:*
- *Canonical Certificate (`s161_z123_zpoly_certificate.json`):* File SHA-256 `f6996e69afbf071aa99c1879a00be9b0c039d77d67c185ecff43e682b4dd8382`, `payload_sha256: b04f0a40765bd0b1644ac823888f42f122a84b084223ca924e318f53b337cc91`.
- *Pinned Lean Environment (`leanprover/lean4:v4.36.0`):* `ZPolyCounterexample.lean` (`44a0891fa188d392b350006a05c0211e33cd3c301f36b946532023e33508bb26`), `lean-toolchain` (`582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`), `lakefile.toml` (`6e26024feb14dba53e43bc1303258b134809855e80e3973270bc0355c9248446`), and `lake-manifest.json` (`50e534cfda6b85b96c09dd488e7178d1fbabc2bf9c56307e697a9c8012f0457c`).
- *Public Archive & Reproducibility:* Pull Request #link("https://github.com/Foundation-0/math0/pull/51")[https://github.com/Foundation-0/math0/pull/51] (commit `7f380701a2d37548b9bc3ae4db55b049849ae355`), browsable study tree #link("https://github.com/Foundation-0/math0/tree/feat/study-affine-zpoly-counterexample/studies/affine-zpoly-counterexample")[https://github.com/Foundation-0/math0/tree/feat/study-affine-zpoly-counterexample/studies/affine-zpoly-counterexample], reproducing deterministically via `python3 -I -B verify_s161_z123_zpoly.py --check --live-lean`.
- *External Audit Receipt:* Independent read-only verification report SHA-256 `892be56d6ebdeeb601fb9a71810589d909f6dde94a1eeb13f048fb0599a26355` (`PASS`, `0` high / `0` medium findings).
#set par(justify: true)

= AI Track Disclosure and Reproducibility

This manuscript is prepared for alphaXiv's *AI Track* with explicit disclosure of human direction and AI system roles:
- *Human Direction (`Shahid Arifuddin, Ahraz Arifuddin`):* Research direction, problem formulation, methodology stewardship (`Foundation-0` / Aletheia), and publication approval.
- *AI Derivation, Formalization & Manuscript Drafting (`Antigravity CLI Aletheia Swarm`):* Constructed and verified the elementary affine Gabidulin family $A_(4,q)$ (`28.04×` / `32.33×` shrinkage), explicit `651`-spread packing of $op("PG")(3, 25)$ and parallel-connection witnesses (`38.14×` / `38.15×`), independent EPW poset audit, `62` pure-`Init` Lean `4.36.0` theorems, pure-Python stdlib oracle/verifier suite, and this Typst manuscript.

= References

#set par(justify: false, hanging-indent: 1.5em, first-line-indent: 0pt)
#set text(size: 8.9pt)

Bérczi, G., Coron, B., Eur, C., & Li, S. (2026). _Chow polynomials and chain polynomials of matroids are not log-concave_. Preprint, `arXiv:2610.17135`.

Cheng, R., & Liu, S. (2026). _Kazhdan–Lusztig polynomials of matroids need not be unimodal_. Preprint, `arXiv:2607.24186`.

Denniston, R. H. F. (1972). Some packings of projective spaces. _Atti della Accademia Nazionale dei Lincei. Rendiconti_, (8) 52, 36–40.

Denniston, R. H. F. (1973). Packings of $op("PG")(3, q)$. In _Finite Geometric Structures and their Applications_ (C.I.M.E. Vol. 60), Edizioni Cremonese, Rome, 193–199.

Elias, B., Proudfoot, N., & Wakefield, M. (2016). The Kazhdan–Lusztig polynomial of a matroid. _Advances in Mathematics_, 299, 36–70 (`arXiv:1412.7408`).

Guo, M. (`guoriyue`). (2026). _z123: Rank-7 Z-polynomial log-concavity counterexamples from truncated projective Gabidulin matroids_. GitHub repository, commit `0b23a1c9d4618df8af1f454e917ff4ac0b1e171f`, #link("https://github.com/guoriyue/z123")[`github.com/guoriyue/z123`].

Oxley, J. (2011). _Matroid Theory_ (2nd ed.). Oxford University Press.

Pavese, F., & Santonastaso, P. (2025). _On line-parallelisms of $op("PG")(3, q)$_. Preprint, `arXiv:2506.16271`.

Proudfoot, N., Xu, Y., & Young, B. (2018). The $Z$-polynomial of a matroid. _Electronic Journal of Combinatorics_, 25(1), `#P1.26` (`arXiv:1706.05575`, 2017).
