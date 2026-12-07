#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Pure-Rational 384-Bit Krawczyk and Bareiss-Inertia Certification of Electrostatic Equilibria at the $n = 6, 7, 8$ Maxwell Frontier],
  subtitle: [Resolving Float64 Cancellation Collapse at $n = 7$ ($44 > 36$) and Certifying $31$ and $51 > 49$ Equilibria via Axial Milnor-8 Unfolding],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 23, 2026],
  track_id: "TRACK-S21D",
  novelty_grade: "N1 (Exact Machine-Verified Certificate & Unfolding Family; credits ABK 2026 & Kintali 2026)",
  oracle_class: "Exact (Pure Python 3 stdlib Z/Q, 0 floats)",
  repository_url: "https://github.com/Foundation-0/point-charges/pull/25",
  zenodo_doi: "10.5281/zenodo.24146380",
  certificate_sha256: "1350e5f5493a5b27158e24b2a2a40cfeecf9280912b15702fe20bb964644260b",
  abstract: [
    Maxwell (1873) conjectured that $n$ point charges in $RR^3$ can produce at most $(n-1)^2$ isolated equilibrium points of the electrostatic potential $V(x) = sum_(j=1)^n q_j \/ norm(x - a_j)_2$. Following the 2026 refutations of Maxwell's conjecture by Arathoon, Ball, and Kvalheim ($C_(3+2m)$ nested axial pairs giving $4+20m$ equilibria for odd $n$) and by Kintali ($n=4 arrow.r 11$, $n=8 arrow.r N gt.eq 51$), two concrete certification gaps remained open in the public `Foundation-0/point-charges` repository (`doi:10.5281/zenodo.24146380`): (i) its IEEE-754 float64 interval certifier stalled at 60 million boxes and 53 GB RAM without certifying the $n=7$ configuration $C_7$ ($44 > 36$), and (ii) its even-$n$ configurations stalled at $9+20m$ ($29$ for $n=6$ and a $49 = (8-1)^2$ tie for $n=8$).

    We close both gaps using a self-contained, zero-floating-point, standard-library-only 384-bit outward-rounded dyadic rational Krawczyk certifier paired with explicit rational preconditioner verification ($det(Y_k) != 0$) and self-verified Lagrange/Bareiss Sylvester-inertia diagonalization over $QQ$. First, we diagnose the float64 cancellation collapse in $C_7$ and certify all $44\/44$ pairwise-disjoint non-degenerate equilibria of `n7-abk-second-pair` ($m_1 = 19, m_2 = 25, max_k rho_k approx 9.195 times 10^(-8)$) in approximately 1.2 seconds. Second, we construct an _ABK + Axial Milnor-8 Flat-Point Unfolding_ improving the odd-to-even charge addition from $+5$ to $+7$ ($M(4+2m) gt.eq 11 + 20m$), yielding explicit exact-rational positive-charge configurations with $31$ certified equilibria for $n=6$ ($m_1 = 13, m_2 = 18, max_k rho_k approx 6.250 times 10^(-9)$) and $51$ certified equilibria for $n=8$ ($m_1 = 22, m_2 = 29, max_k rho_k approx 9.895 times 10^(-12)$), strictly refuting Maxwell's $(8-1)^2 = 49$ bound by $+2$. All $127$ certified equilibria across four configurations (`n=2, 6, 7, 8`) pass independent dual-continent zero-shared-code audits, 5-mode isolated Python `-I` parity, 159/159 (100%) live mutation killing, and 41/41 adversarial input-boundary tests.
  ],
  epistemic_summary: [
    Every mathematical statement below carries an explicit epistemic status tag. Theorems 1–2 (`PROVEN — EXACT Q`) establish exact lower bounds $N_"eq"(C_7) gt.eq 44 > 36$, $N_"eq"(C_6^"flat") gt.eq 31 > 29 > 25$, and $N_"eq"(C_8^"flat") gt.eq 51 > 49 = (8-1)^2$ via zero-float 384-bit rational Krawczyk contraction and Bareiss Sylvester-inertia certification. Because Maxwell's conjecture asserts an _upper_ bound $N_"eq" lt.eq (n-1)^2$, the certified lower bound $N_"eq"(C_8^"flat") gt.eq 51 > 49$ is mathematically complete as a refutation at $n=8$. Local box certification does _not_ perform a global branch-and-bound completeness exclusion over all of $RR^3 without {a_j}$ (though $m_2 - m_1 = n - 1$ matches the generic Morse relation on every configuration). Following Aletheia Law 4, this contribution is graded *N1*: prior refutations of Maxwell's conjecture are due to Arathoon, Ball, and Kvalheim (Jul 2026) and Kintali (Aug 2026); our contribution is the zero-float stdlib-only pure-$ZZ\/QQ$ 384-bit Krawczyk + Bareiss certificate suite, the explicit axial Milnor-8 unfolding family $11+20m$ for `n=6, 8`, and the root-cause diagnosis of float64 cancellation collapse.
  ],
)

= Introduction and Problem Statement

For $n$ positive point charges $q_1, dots, q_n > 0$ placed at pairwise distinct sites $a_1, dots, a_n in RR^3$, the Coulomb electrostatic potential on $Omega = RR^3 without {a_1, dots, a_n}$ is
$ V(x) = sum_(j=1)^n q_j / norm(x - a_j)_2, $ <eq:potential>
with gradient and harmonic Hessian ($op("tr") H(x) equiv 0$ on $Omega$) given by
$ nabla V(x) = - sum_(j=1)^n q_j (x - a_j) / norm(x - a_j)_2^3, #h(1.6em) H(x) = sum_(j=1)^n q_j ( 3 (x - a_j)(x - a_j)^T / norm(x - a_j)_2^5 - I_3 / norm(x - a_j)_2^3 ). $ <eq:grad_hess>
In Section 113 of _A Treatise on Electricity and Magnetism_ (1873), James Clerk Maxwell conjectured that $n$ point charges admit at most $(n-1)^2$ isolated equilibrium points satisfying $nabla V(x) = 0$. Gabrielov, Novikov, and Shapiro (2007) established the first explicit upper bounds confirming finiteness for generic configurations, and Tsai (2012) proved sharp bounds for restricted families. In July 2026, Philip Arathoon, Gavin Ball, and Matthew D. Kvalheim (ABK, `arXiv:2607.27197`, _"The Maxwell Conjecture is False"_) refuted Maxwell's conjecture via nested axial charge pairs $C_(3+2m)$ yielding $4 + 20m$ equilibria for odd $n = 3 + 2m$ ($n=5 arrow.r 24 > 16$, $n=7 arrow.r 44 > 36$, etc.). In August 2026, Shiva Kintali constructed explicit counterexamples including $n = 4 arrow.r 11 > 9$ and $n = 8 arrow.r N gt.eq 51 > 49$.

Within the public `Foundation-0/point-charges` software archive (`doi:10.5281/zenodo.24146380`, `main @ a2fd159b` and Draft `#22 @ da0aaa4f`), two concrete open certification problems remained unresolved:
1. *Issue `#12` ($n=7$, $C_7$, 44 equilibria):* The repository's IEEE-754 float64 interval certifier (`certify.py`) exhausted 53 GB of RAM and 60 million bisected boxes without certifying `certificates/n7-abk-second-pair.json`.
2. *Issue `#5` ($n=8$, beating $(8-1)^2 = 49$) and $n=6$:* Placing one additional positive charge directly at the central index-1 equilibrium of $C_(3+2m)$ yielded only a $+5$ net gain ($M(4+2m) gt.eq 9+20m$), stalling at $29$ equilibria for $n=6$ and tying Maxwell's bound at $44 + 5 = 49 = (8-1)^2$ for $n=8$.

In this paper we resolve both issues with a self-contained, zero-floating-point, standard-library-only 384-bit outward-rounded pure-$ZZ\/QQ$ dyadic Krawczyk certifier paired with self-verified Lagrange/Bareiss Sylvester-inertia diagonalization (`Foundation-0/point-charges#25`, commit `62d63e3`). All $127$ certified equilibria across `n = 2, 6, 7, 8` are sealed in a single canonical JSON certificate verified deterministically in pure integer/rational arithmetic.

= Pure-$ZZ\/QQ$ 384-Bit Krawczyk and Bareiss Certification Method

== Outward-Rounded Dyadic Arithmetic Over $ZZ\/QQ$

Let $P = 384$ bits (roughly 115 decimal digits). Every dyadic interval $I = [l, u]$ is represented by exact Python arbitrary-precision integers scaled by $2^(-P)$ (or exact `fractions.Fraction` endpoints converted outward via floor/ceiling integer division). Crucially, *zero* IEEE-754 floating-point values, `float()` casts, or external math libraries appear anywhere in the oracle or audit CLI (verified statically by AST inspection).

For a strictly positive dyadic interval $S = [s_l, s_u]$ with $s_l > 0$ enclosing $r^2 = norm(x - a_j)_2^2$, exact integer square roots (`math.isqrt`) produce guaranteed outward-rounded enclosures of $r = sqrt(S)$:
$ r_l = floor(sqrt(s_l dot.c 2^(2P))) dot.c 2^(-P), #h(1.8em) r_u = ceil(sqrt(s_u dot.c 2^(2P))) dot.c 2^(-P), $ <eq:isqrt_enclosure>
checked identically by $r_l^2 lt.eq s_l$ and $r_u^2 gt.eq s_u$. Raising outward enclosures to $r^3$ and $r^5$ and taking monotone reciprocals yields rigorous box enclosures $nabla V(X_k)$ and $H(X_k)$ for every compact box $X_k = c_k + [-h_k, h_k]^3 subset.eq RR^3$.

== Seven-Condition Box Certificate and Self-Verified Bareiss Inertia

For each configuration $(a_j, q_j)_(j=1)^n$ with exact rational sites $a_j in QQ^3$ and positive rational charges $q_j in QQ_(>0)$, and each candidate box $X_k = c_k + [-h_k, h_k]^3$ ($c_k in QQ^3$, $h_k in QQ_(>0)$), our verifier enforces all seven exact pure-$ZZ\/QQ$ conditions simultaneously:
1. *Positive Charge & Site Exclusion:* $q_j > 0$ for all $j$, sites $a_j$ are pairwise distinct, and $a_j in.not X_k$ (verified by strict positive lower bound on $norm(X_k - a_j)_2^2 > 0$) for all $j, k$.
2. *Strict Pairwise Disjointness:* For every pair $1 lt.eq i < j lt.eq N$, there exists an axis $d in {x, y, z}$ with $u_(i,d) < l_(j,d)$ or $u_(j,d) < l_(i,d)$ over exact $QQ$.
3. *Non-Singular Rational Preconditioner:* For each box, an exact rational matrix $Y_k in QQ^(3 times 3)$ satisfies $det(Y_k) != 0$ identically over $QQ$ before forming the Krawczyk operator.
4. *Strict Krawczyk Contraction:* Defining the interval matrix $M_k = I_3 - Y_k H(X_k)$ in 384-bit outward-rounded arithmetic, its infinity-norm upper bound satisfies
   $ rho_k = max_(1 lt.eq i lt.eq 3) sum_(j=1)^3 |M_(k, i j)|_"hi" < 1. $ <eq:krawczyk_rho>
5. *Strict Interior Inclusion:* The Krawczyk enclosure
   $ K(X_k) = c_k - Y_k nabla V(c_k) + (I_3 - Y_k H(X_k))(X_k - c_k) $ <eq:krawczyk_map>
   satisfies $K(X_k) subset.eq op("int")(X_k)$ strictly on all three axes. By Banach's fixed-point theorem and the Krawczyk existence/uniqueness theorem (since $det(Y_k) != 0$ and $rho_k < 1$), $X_k$ contains a *unique* zero $x_k^* in op("int")(X_k)$ of $nabla V$.
6. *Harmonic Consistency & Box-Wide Non-Degeneracy:* $0 in op("tr")(H(X_k))$ and $0 in.not det(H(X_k))$ over the entire interval enclosure $H(X_k)$. Because $X_k$ is connected and $det(H(x)) != 0$ everywhere on $X_k$, the eigenvalues of the symmetric matrix $H(x)$ never cross zero on $X_k$, so the Morse index is constant throughout $X_k$.
7. *Exact Midpoint Sylvester Inertia via Bareiss Congruence:* Selecting an exact rational symmetric matrix $tilde(H)_k in H(X_k)$ (entrywise verified $l_(i j) lt.eq tilde(H)_(k, i j) lt.eq u_(i j)$), the verifier computes a congruence $S_k^T tilde(H)_k S_k = op("diag")(d_1, d_2, d_3)$ over exact $QQ$ — handling both nonzero diagonal pivots and hyperbolic $2 times 2$ zero-diagonal pivots via $(u plus.minus v)$ congruence — and verifies fraction-free integer Bareiss determinant $det(S_k) != 0$ and $d_i != 0$ for all $i$. By Sylvester's Law of Inertia, the exact Morse index $op("ind")(x_k^*) = |{i : d_i < 0}|$ is certified without computing floating-point eigenvalues.

= Root-Cause Diagnosis of Float64 Cancellation Collapse at $n = 7$

#theorem(title: [Exact Pure-$QQ$ Certification of `n7-abk-second-pair` (`Issue #12`)], tag: "PROVEN — EXACT Q")[
  For the 7-charge rational ABK configuration `n7-abk-second-pair` ($q_1 = q_2 = q_3 = 1$ at $(3,0,0), (0,3,0), (0,0,3)$; $q_4 = q_5 = 541\/2^17$ at $(5\/4,5\/4,5\/4)$ and $(3\/4,3\/4,3\/4)$; $q_6 = q_7 = 134713\/2^60$ at $(2049\/2048)^3$ and $(2047\/2048)^3$), there exist at least *$44$* pairwise-disjoint non-degenerate isolated equilibria in $RR^3 without {a_j}$ (`m_0 = 0, m_1 = 19, m_2 = 25, m_3 = 0`, $m_2 - m_1 = 6 = n-1$, exceeding Maxwell's $(7-1)^2 = 36$ by $+8$). Every box has half-width $h_k = 2^(-50)$ and satisfies $max_k rho_k approx 9.195 times 10^(-8) << 1$.
]

Why did the repository's float64 certifier `certify.py` stall at 60 million boxes and 53 GB RAM on this exact configuration? The second axial pair sits at distance $eta_2 = 1\/(2048 sqrt(2)) approx 3.45 times 10^(-4)$ from $c = (1,1,1)$ with charge $q_6 = q_7 approx 1.168 times 10^(-13)$. Near the inner equilibrium cluster around $c$:
- *Catastrophic Float64 Cancellation:* The outer equilateral triangle generates individual gradient and Hessian terms of magnitude $O(1)$ that cancel down to $O(10^(-7) "–" 10^(-13))$ near the inner equilibria (where the smallest Hessian eigenvalue is $approx 5 times 10^(-7)$). Under IEEE-754 float64 (`53`-bit significand, $epsilon_"mach" approx 2.22 times 10^(-16)$), subtracting $O(1)$ contributions to isolate $O(10^(-13))$ inner residuals leaves at most 10 bits of relative precision; outward rounding inflates $norm(I_3 - Y H(X))_oo$ past $1$ before Krawczyk contraction can trigger.
- *Breadth-First Queue Blowup:* Failing to contract, `certify.py` bisects boxes breadth-first while materializing `(m, n, 3)` float64 arrays across the active queue, exceeding 60M boxes and 53 GB RAM without converging.
- *384-Bit Dyadic Resolution:* Evaluating the same Krawczyk test in 384-bit pure-$ZZ\/QQ$ outward-rounded arithmetic removes cancellation completely, certifying all `44/44` boxes of $C_7$ in approximately *1.2 seconds* with $max_k rho_k approx 9.195 times 10^(-8)$.

= The ABK + Axial Milnor-8 Flat-Point Unfolding ($11 + 20m$)

== Why Central Placement Stalls at $9 + 20m$

Each odd-charge ABK configuration $C_(3+2m)$ possesses $D_(3h)$ symmetry around the axis $e_z = (1,1,1)\/sqrt(3)$ through $c = (1,1,1)$ and has a central index-1 equilibrium at $c$ with axial eigenvalue $-lambda_z < 0$ and transverse eigenvalues $+lambda_z\/2, +lambda_z\/2$. Placing one additional tiny positive charge *directly at* $c$ destroys the central equilibrium and creates only $6$ inner equilibria — a net gain of $+5$, yielding $M(4+2m) gt.eq 9 + 20m$ ($9$ for $n=4$, $29$ for $n=6$, and a $49 = (8-1)^2$ tie for $n=8$).

== Displaced Axial Milnor-8 Unfolding ($+7$ Net Gain)

In local cylindrical coordinates $(u, v, z)$ aligned with the equilateral triangle ($e_z = (1,1,1)\/sqrt(3)$, $e_u = (2,-1,-1)\/sqrt(6)$, $e_v = (0,1,-1)\/sqrt(2)$), the potential of $C_(3+2m)$ around $c$ expands as
$ V_(C_(3+2m))(u, v, z) = V_0 + alpha ( 1/2 (u^2 + v^2) - z^2 ) + beta (u^3 - 3 u v^2) + O(r^4), #h(1.4em) alpha, beta > 0. $ <eq:d3h_expansion>
Now place the $(4+2m)$-th positive charge $q_*$ *displaced along the $C_(3v)$ axis* at $a_"new" = c + delta e_z$ ($delta > 0$). Along the axis ($u = v = 0$), the potential $f(z) = -alpha z^2 + q_* \/ (delta - z) + O(z^4)$ satisfies $f'(z_*) = f''(z_*) = 0$ simultaneously at
$ z_* approx delta / 3, #h(2.2em) q_* approx 16 / 27 alpha delta^3 > 0. $ <eq:flat_point>
By harmonicity ($Delta V = 0$) and $C_(3v)$ rotational symmetry around $e_z$, vanishing of the axial second derivative $V_(z z)(0, 0, z_*) = 0$ forces $V_(u u) = V_(v v) = -frac(1, 2) V_(z z) = 0$ simultaneously. Thus $x_"flat" = c + z_* e_z$ is a degenerate flat point ($nabla V = 0$, $H = 0$, Milnor number $mu = 8$) with leading cubic harmonic Taylor jet
$ V(x_"flat" + (u, v, w)) = "const" + T_(z z z) / 6 ( w^3 - 3/2 w (u^2 + v^2) ) + beta (u^3 - 3 u v^2) + O(r^4), $ <eq:cubic_jet>
where $T_(z z z) approx -9 alpha \/ delta$ while $beta$ is fixed by the equilateral triangle. Consequently, the dimensionless cubic harmonic shape ratio
$ abs(T_(z z z) / (6 beta)) approx (3 alpha) / (2 beta delta) $ <eq:shape_ratio>
is continuously tunable across $(0, oo)$ via the axial displacement $delta$. Tuning $delta$ to match the all-real Milnor-8 unfolding ratio of the $n=4$ 11-equilibrium flat point ($|T_(z z z) \/ T_(x x x)| approx 1.27761707$), and applying small $O(10^(-6) "–" 10^(-9))$ dyadic unfolding perturbations to the outer triangle and displaced charge, splits the flat point into *$8$ distinct non-degenerate inner equilibria* (`4` index-1, `4` index-2) while preserving all $3 + 20m$ outer equilibria of $C_(3+2m)$. This raises the net gain from $+5$ to *$+7$* (`+3` to $m_1$, `+4` to $m_2$, preserving $m_2 - m_1 = n - 1$):
$ M(4 + 2m) gt.eq (3 + 20m) + 8 = 11 + 20m. $ <eq:unfolding_family>

#theorem(title: [Exact Pure-$QQ$ Certification at $n = 6$ ($31 > 29 > 25$) and $n = 8$ ($51 > 49$)], tag: "PROVEN — EXACT Q")[
  Applying the axial Milnor-8 unfolding to $C_5$ ($m=1$) and $C_7$ ($m=2$) yields explicit exact-rational positive-charge configurations satisfying all seven 384-bit pure-$ZZ\/QQ$ Krawczyk and Bareiss-inertia conditions:
  - *`n6-abk-milnor8-flat` ($n = 6$, 64-bit dyadic parameters, $delta approx 8.82 times 10^(-3)$, $q_6 = 707809575 \/ 2^63$):* *$31$* pairwise-disjoint non-degenerate equilibria (`m_1 = 13, m_2 = 18, m_2 - m_1 = 5`), with $h_k = 2^(-55)$ and $max_k rho_k approx 6.250 times 10^(-9)$, surpassing the repository's prior $29$ by $+2$ and Maxwell's $(6-1)^2 = 25$ by $+6$.
  - *`n8-abk-milnor8-flat` ($n = 8$, 96-bit dyadic parameters, $delta approx 1.053 times 10^(-5)$, $q_8 = 6134079 \/ 2^95$):* *$51$* pairwise-disjoint non-degenerate equilibria (`m_1 = 22, m_2 = 29, m_2 - m_1 = 7`), with $h_k = 2^(-75)$ and $max_k rho_k approx 9.895 times 10^(-12)$, strictly refuting Maxwell's bound $(8-1)^2 = 49$ by $+2$ (`Foundation-0/point-charges#5`).
]

Note that for `n8-abk-milnor8-flat`, the unfolding gradient scale is $O(10^(-20))$ — four orders of magnitude below IEEE-754 float64 machine epsilon — making multi-precision pure-$ZZ\/QQ$ arithmetic essential not merely for speed, but for mathematical certifiability.

= Summary of Certified Configurations and Exact Rational Witnesses

Table 1 summarizes all $127$ equilibria certified deterministically in `point_charges_n7_n8_certificate.json`, including the analytic $n=2$ positive control.

#figure(
  booktabs_table(
    columns: (1.55fr, 0.35fr, 0.65fr, 0.55fr, 0.85fr, 1.05fr, 0.55fr, 1.05fr),
    align: (left, right, right, right, center, center, right, right),
    header: (
      [Configuration], [$n$], [$(n-1)^2$], [Cert.], [vs. Maxwell], [Morse $(m_0,m_1,m_2,m_3)$], [$h_k$], [$max_k rho_k$],
    ),
    [`n2-analytic-control`], [2], [1], [*1*], [Control], [`(0, 0, 1, 0)`], [$2^(-20)$], [$1.431 times 10^(-5)$],
    [`n7-abk-second-pair` (`#12`)], [7], [36], [*44*], [*YES ($+8$)*], [`(0, 19, 25, 0)`], [$2^(-50)$], [$9.195 times 10^(-8)$],
    [`n6-abk-milnor8-flat`], [6], [25], [*31*], [*YES ($+6$)*], [`(0, 13, 18, 0)`], [$2^(-55)$], [$6.250 times 10^(-9)$],
    [`n8-abk-milnor8-flat` (`#5`)], [8], [49], [*51*], [*YES ($+2$)*], [`(0, 22, 29, 0)`], [$2^(-75)$], [$9.895 times 10^(-12)$],
  ),
  caption: [Certified pure-$ZZ\/QQ$ equilibrium counts, Morse signatures (all satisfying $m_2 - m_1 = n - 1$), box half-widths $h_k$, and maximum Krawczyk contraction factors across all $127$ certified boxes.],
)

== Verbatim Exact-Rational Witness Charges

For reproducibility directly from this paper, Table 2 records the exact rational charge magnitudes $q_j in QQ_(>0)$ for `n7-abk-second-pair`, `n6-abk-milnor8-flat`, and `n8-abk-milnor8-flat` (all exact site coordinates and all 127 box centers are stored verbatim in `point_charges_n7_n8_certificate.json`, `file_sha256: e3042b534a6fb4ed...`).

#figure(
  booktabs_table(
    columns: (auto, auto, 1fr),
    align: (left, right, left),
    header: ([Configuration], [Charge], [Exact Rational Value $q_j in QQ_(>0)$]),
    [`n7-abk-second-pair`], [$q_1, q_2, q_3$], [`1`],
    [`n7-abk-second-pair`], [$q_4, q_5$], [`541 / 131072` ($= 541 \/ 2^17$)],
    [`n7-abk-second-pair`], [$q_6, q_7$], [`134713 / 1152921504606846976` ($= 134713 \/ 2^60$)],
    [`n6-abk-milnor8-flat`], [$q_1$], [`18446722617876621735 / 18446744073709551616`],
    [`n6-abk-milnor8-flat`], [$q_2$], [`9223361054979265767 / 9223372036854775808`],
    [`n6-abk-milnor8-flat`], [$q_3$], [`4611680690257545621 / 4611686018427387904`],
    [`n6-abk-milnor8-flat`], [$q_4, q_5$], [`541 / 131072`],
    [`n6-abk-milnor8-flat`], [$q_6$], [`707809575 / 9223372036854775808` ($= 707809575 \/ 2^63$)],
    [`n8-abk-milnor8-flat`], [$q_1$], [`79228162404230555144801193541 / 79228162514264337593543950336`],
    [`n8-abk-milnor8-flat`], [$q_2$], [`79228162401607936164828517669 / 79228162514264337593543950336`],
    [`n8-abk-milnor8-flat`], [$q_3$], [`79228162404962230859392497281 / 79228162514264337593543950336`],
    [`n8-abk-milnor8-flat`], [$q_4, q_5$], [`541 / 131072`],
    [`n8-abk-milnor8-flat`], [$q_6, q_7$], [`134713 / 1152921504606846976`],
    [`n8-abk-milnor8-flat`], [$q_8$], [`6134079 / 39614081257132168796771975168` ($= 6134079 \/ 2^95$)],
  ),
  caption: [Exact rational positive charges for the three frontier configurations (`n=7`, `n=6`, `n=8`).],
)

= Adversarial Verification, Cryptographic Receipts, and Scope Limits

Every code path, trust boundary, and numerical claim in `Foundation-0/point-charges#25` (`studies/audit121dr2-pure-q-krawczyk-n6-n7-n8/`, commit `62d63e3`) was verified under Aletheia v2.0.0 adversarial tomography by two independent verifier pipelines (internal clean-room verifier `AUDIT-121DR2` and independent zero-shared-code East-Asia `deepseek-v4.1-flash` audit `task-6452`):

#figure(
  booktabs_table(
    columns: (auto, 1fr, auto),
    align: (left, left, center),
    header: ([Verification Gate], [Exact Evidence / Metric], [Status]),
    [Frozen Certificate], [`file_sha256: e3042b534a6fb4ed...`, `payload_sha256: 8501ea4867788279...`, `cert_sha256: 1350e5f5493a5b27...`], [*SEALED*],
    [5-Mode `-I` Parity], [`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B`: bit-identical output & `11/11` R5 tests], [*PASS (5/5)*],
    [Full Replay Audit], [`point_charges_n7_n8_audit.py --check`: full 384-bit Krawczyk + Bareiss replay across all `127/127` equilibria (`0` floats)], [*PASS*],
    [Live Mutation Testing], [`aletheia v2.0.0 mutate --max-mutants 0`: `154/154` oracle + `5/5` audit CLI (`survived=0`, `truncated=False`)], [*159/159 (100%)*],
    [AST `BoolOp` Sweep], [Exhaustive `and`/`or` swap & subcondition deletion (`19/19` oracle + `2/2` audit CLI, `surv=[]`)], [*21/21 (100%)*],
    [Zone-B Input Fuzzer], [`23/23` CLI + `18/18` in-memory `REJECTED_CLEAN`, plus `/proc/kallsyms`, hardlink, `/dev/null`, symlinked `PWD`, FIFO], [*41/41 (100%)*],
    [Dual-Continent Audit], [Independent zero-shared-code verification by `AUDIT-121DR2` and `opencode-go/deepseek-v4.1-flash` (`task-6452`)], [*VERIFIED*],
  ),
  caption: [Independent verification receipts for `Foundation-0/point-charges#25` (`TRACK-S21D`).],
)

#remark(title: [Honest Scope Boundary and Prior-Art Attribution (Aletheia Law 4)], tag: "N1 SCOPE")[
  1. *Lower Bound vs. Global Completeness:* Local Krawczyk verification on $N$ pairwise-disjoint boxes proves $N_"eq" gt.eq N$ unconditionally, which is mathematically complete to refute Maxwell's upper bound $(n-1)^2$ at $n=6, 7, 8$. It does *not* constitute a global exclusion over $RR^3 without union.big_k X_k$.
  2. *Prior-Art Credit:* The initial refutations of Maxwell's conjecture belong to Philip Arathoon, Gavin Ball, and Matthew D. Kvalheim (`arXiv:2607.27197`, Jul 2026) and Shiva Kintali (Aug 2026). The upstream configuration `n7-abk-second-pair.json` and the `n=4` flat-point reference originate in `Foundation-0/point-charges` (`doi:10.5281/zenodo.24146380`). Accordingly, this paper claims *N1* novelty: the zero-float stdlib-only 384-bit pure-$ZZ\/QQ$ Krawczyk + Bareiss certification engine, the explicit axial Milnor-8 unfolding family $11+20m$ certifying `n=6 -> 31` and `n=8 -> 51 > 49`, and the root-cause diagnosis of float64 cancellation collapse.
]

= AI Track Disclosure and Reproducibility

This manuscript is submitted to alphaXiv's *AI Track* with full disclosure of human direction and AI tool roles:
- *Human Direction (`Shahid Arifuddin, Ahraz Arifuddin`):* Research direction, repository stewardship (`Foundation-0/point-charges`, `doi:10.5281/zenodo.24146380`), methodology oversight (Aletheia v2.0.0), and publication approval.
- *AI Research, Implementation & Writing (`Gemini 4 Neon XHigh` in Antigravity CLI Aletheia Swarm):* Derived the axial Milnor-8 unfolding $11+20m$ perturbation parameters, authored the zero-float 384-bit pure-$ZZ\/QQ$ Krawczyk + Bareiss oracle, audit CLI, and R5 test suite, ran internal clean-room verification (`AUDIT-121DR2`), and drafted this Typst manuscript.
- *Independent Cross-Model Verification (`DeepSeek v4.1 Flash` via `opencode-go`):* Executed an independent zero-shared-code mathematical and Zone-B security audit (`task-6452`) confirming all $127$ equilibria, preconditioner invertibility, Bareiss inertia, and input-boundary defenses.

All scripts, tests, and the canonical JSON certificate are publicly archived in `Foundation-0/point-charges#25` (`commit 62d63e3`) and reproduce deterministically via `python3 -I -B point_charges_n7_n8_audit.py --check point_charges_n7_n8_certificate.json`.

= References

#set par(justify: false, hanging-indent: 1.5em, first-line-indent: 0pt)
#set text(size: 9pt)

Arathoon, P., Ball, G., & Kvalheim, M. D. (2026). _The Maxwell Conjecture is False_. Preprint, `arXiv:2607.27197`.

Arifuddin, A. (2026). _point-charges_ [Software & certificates]. Foundation-0, Zenodo, #link("https://doi.org/10.5281/zenodo.24146380")[`doi:10.5281/zenodo.24146380`], #link("https://github.com/Foundation-0/point-charges")[`github.com/Foundation-0/point-charges`].

Arifuddin, S., & Arifuddin, A. (2026). _Pure-$ZZ\/QQ$ 384-bit Krawczyk and Bareiss certification for $n=6, 7, 8$_ (`TRACK-S21D`, `AUDIT-121DR2`). Pull Request `#25` (`62d63e3`), #link("https://github.com/Foundation-0/point-charges/pull/25")[`github.com/Foundation-0/point-charges/pull/25`].

Bareiss, E. H. (1968). Sylvester's identity and multistep integer-preserving Gaussian elimination. _Mathematics of Computation_, 22(103), 565–578.

Gabrielov, A., Novikov, D., & Shapiro, B. (2007). Mystery of point charges. _Proceedings of the London Mathematical Society_, 95(2), 443–472.

Kintali, S. (2026). Counterexamples to Maxwell's conjecture for $n = 4$ ($11 > 9$) and $n = 8$ ($N gt.eq 51 > 49$). Preprint, August 2026.

Krawczyk, R. (1969). Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken. _Computing_, 4(3), 187–201.

Maxwell, J. C. (1873). _A Treatise on Electricity and Magnetism_, Vol. 1, §113. Clarendon Press, Oxford.

Tsai, Y.-L. (2012). Special cases of three point charges. _Nonlinearity_, 24(12), 3299–3321.
