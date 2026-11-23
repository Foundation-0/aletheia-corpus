#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Zero-Float Exact Algebraic Certification of Abelian Magnetic Helicity, Non-Abelian $op("SU(2)")_k$ Chern-Simons Invariants, and Multi-Prime NTT+CRT Spectral Convolutions],
  subtitle: [Chandrasekhar-Kendall Beltrami States, the Borromean Abelian-vs-Non-Abelian Obstruction, Cayley Poincare-Disk Modularity, and Bit-Exact Divisor-Sigma Convolutions in Pure Standard-Library Arithmetic],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 23, 2026],
  track_id: "TRACK-S23A + TRACK-S23B",
  novelty_grade: "N1 (Unified Zero-Float Pure-Z/Q/Q[i]/Q[zeta] Certificate Engine & Law-5 Borromean Obstruction atop N0 Classical Foundations)",
  oracle_class: "Exact (Pure Python 3 stdlib Z/Q/Q[i]/Q[zeta], 0 floats, 0 external deps)",
  repository_url: none,
  zenodo_doi: none,
  certificate_sha256: "0ba996aaea3dfad160172eaae722e76fa385e77b1461b1ffe81c0053fd165df1",
  abstract: [
    Topological fluid dynamics, Chern-Simons quantum field theory, hyperbolic modular geometry, and spectral convolution algorithms are routinely linked through shared informal vocabulary while being verified numerically with floating-point approximations that obscure exact algebraic cancellations and obstructions. We unify these four structures into a pair of standalone, zero-float, zero-dependency pure-Python certificate engines (`Track S23a` and `Track S23b`) operating exclusively over $ZZ$, $QQ$, Gaussian rationals $QQ[i]$, cyclotomic fields $QQ(zeta_N) = QQ[x] \/ (Phi_N (x))$, and multi-prime finite-field Number-Theoretic Transforms (NTT + CRT).

    On the Abelian $U(1)$ magnetohydrodynamic side (`Track S23a`), we certify Moffatt's knotted flux-tube helicity decomposition with Reidemeister I framing invariance across `8` canonical links, exact formal power-series Chandrasekhar-Kendall force-free Beltrami eigenstates ($nabla dot.c bold(B) equiv 0$, $nabla times bold(B) equiv lambda bold(B)$), exact $6 times 6$ real-symmetric Pythagorean-norm helical projectors on $TT^3$, exact Woltjer-Arnold saturation ($2 E - lambda_1 |H| = 0$) and strict slack ($4558\/27$), exact 3D polynomial integration of the Chandrasekhar-Fermi virial obstruction ($cal(M) = 149\/9 > 0$ on $[-1,1]^3$), exact Waleffe triad-by-triad ideal helicity conservation (including a compressible `(7,3,6)` velocity witness and resistive `-177/5` breaking), and bit-exact 3D $QQ[i]$-FFT ($4^3$) / dual-prime NTT+CRT ($4^3, 8^3$) cross-product convolution parity. On the non-Abelian side (`Track S23b`), we certify exact planar-diagram Kauffman brackets and Jones polynomials $V_L (t)$, Reidemeister I-III invariance, Rosso-Jones torus-knot parity, Kac-Peterson $S, T$ modular identities and all `224` integer Verlinde fusion coefficients for $op("SU(2)")_k$ ($k in {1,2,3,4}$), the exact $QQ[i]\/QQ(zeta_12)$ Cayley isomorphism $cal(C): HH arrow.r DD$ conjugating $op("SL")(2, ZZ)$ into $op("PSU")(1,1)$, and 2- and 3-prime NTT+CRT verification of `4,800` Hecke multiplicativity identities, $E_2 arrow.l.r E_4$, $E_4^2 = E_8$, and Ramanujan's discriminant $Delta$. Together, the paired certificates establish an explicit *Borromean Law-5 obstruction*: `L6a4` has identically zero pairwise linking ($op("Lk") = 0_(3 times 3)$) and collapses to the 3-unlink under both Abelian $U(1)$ helicity and Abelian $op("SU(2)")_1$ Chern-Simons, yet separates strictly at every certified non-Abelian level $k in {2,3,4}$. Both engines pass dual-continent independent verification with `0` defects, `100%` mutation kill (`121/121` and `122/122`), `100%` AST `BoolOp` kill, `41/41` Zone-B adversarial fuzzing, and live concurrent `renameat2` / hardlink races (`0` leaks, `0` clobbers).
  ],
  epistemic_summary: [
    Every mathematical identity reported below is proved over exact pure-$ZZ\/QQ\/QQ[i]\/QQ(zeta_N)$ arithmetic (`0` floats, `0` bare asserts, `0` RNG) and independently audited across two verification continents (`AUDIT-123AR2` & `AUDIT-123A-DS` for `Track S23a`; `AUDIT-123BR3` & `AUDIT-123BR2-DS` for `Track S23b`, `0` remaining defects). All underlying mathematical theorems are classical (`N0`: Gauss 1833, Chandrasekhar-Fermi 1953, Milnor 1954, Chandrasekhar-Kendall 1957, Woltjer 1958, Calugareanu-White-Fuller 1959-1971, Cooley-Tukey 1965, Moffatt 1969, Pollard 1971, Arnold 1974, Kac-Peterson 1984, Jones 1985, Kauffman 1987, Verlinde 1988, Witten 1989, Waleffe 1992, Rosso-Jones 1993, Ramanujan 1916); our contribution (`N1`) is their unification into a self-verifying, zero-float, Zone-B-hardened pure-stdlib executable certificate pair with explicit Law-5 Borromean Abelian-vs-non-Abelian separation on certified finite domains.
  ],
)

= Introduction: Beyond Shared Vocabulary to Exact Algebraic Obstructions

Abelian Chern-Simons theory (magnetic helicity $H = integral bold(A) dot.c bold(B) \, d^3 x$), non-Abelian $op("SU(2)")_k$ Chern-Simons knot invariants, $op("SL")(2, ZZ)$ modular geometry on the Poincare disk, and discrete Fourier/number-theoretic spectral convolutions frequently appear side by side in mathematical physics. Yet without exact operator certificates, cross-domain analogies risk degenerating into vocabulary matching — and floating-point solvers hide both exact conservation laws (e.g., triad helicity cancellation or Verlinde integrality) and sharp algebraic boundaries where two domains fail to commute.

Applying strict zero-float pure-stdlib certification across two paired tracks (`Track S23a` and `Track S23b`), we strip each structure to its exact algebraic invariants over $ZZ$, $QQ$, $QQ[i]$, $QQ(zeta_N)$, and finite prime fields $FF_p$:
1. *Exact Abelian $U(1)$ Helicity, Beltrami States & Virial Obstruction (`Track S23a`):* Combinatorial knotted flux tubes, cylindrical Chandrasekhar-Kendall (CK) power series, Pythagorean-norm $6 times 6$ helical projectors on $TT^3$, Woltjer-Arnold bounds, exact 3D polynomial integration of the Chandrasekhar-Fermi virial obstruction, Waleffe helical triad conservation, and bit-exact 3D $QQ[i]$-FFT / dual-prime NTT+CRT parity.
2. *Exact Non-Abelian $op("SU(2)")_k$ Chern-Simons, Cayley Modularity & Divisor-Sigma NTT+CRT (`Track S23b`):* Planar-diagram Kauffman bracket and Jones polynomials, Kac-Peterson modular matrices $S, T$ and `224` Verlinde fusion integers inside $QQ(zeta_N)$, exact $QQ[i]\/QQ(zeta_12)$ Cayley conjugation $HH arrow.r DD$, and 2-/3-prime NTT+CRT certification of Ramanujan's modular identities.
3. *Explicit Law-5 Boundary — The Borromean Separation Theorem:* Proving constructively from the same 6-crossing diagram `L6a4` why Abelian $U(1)$ mutual helicity and Abelian $op("SU(2)")_1$ Chern-Simons collapse identically to the 3-unlink, while non-Abelian $op("SU(2)")_k$ at all certified levels $k in {2,3,4}$ separates them strictly.

= Part I: Abelian Magnetic Helicity, Beltrami Eigenstates & 3D Spectral Convolutions (`Track S23a`)

== Knotted Flux Tubes, Framing Invariance, and the Abelian Collapse of `L6a4`

For closed magnetic flux tubes carrying fluxes $Phi_i in QQ$, Moffatt's (1969) topological helicity decomposes via exact signed crossing sums ($op("Lk")_(i j) = frac(1, 2) sum_(c in (i,j)) epsilon(c) in ZZ$, $op("Wr")_i = sum_(c in (i,i)) epsilon(c) in ZZ$) as
$ H = sum_(i != j) Phi_i Phi_j op("Lk")_(i j) + sum_i Phi_i^2 (op("Tw")_i + op("Wr")_i), $ <eq:moffatt>
invariant under Calugareanu-White-Fuller Reidemeister I twists ($op("Wr")_i arrow.r.bar op("Wr")_i + k$, $op("Tw")_i arrow.r.bar op("Tw")_i - k$).

#theorem(title: [Knotted Flux-Tube Helicity, Torus-Surface Framing & Abelian Borromean Collapse], tag: "PROVEN — EXACT Q")[
  Over pure $ZZ\/QQ$ (`ck_helicity_fft_certificate.json`), all `8` topological witnesses preserve RI framing identically:
  - *Chiral Anti-Symmetry:* Positive and negative Hopf links with fluxes `[3/2, 5/3]` satisfy $H_"mutual" ("Hopf"_+) = +5 = -H_"mutual" ("Hopf"_-)$.
  - *Torus-Surface Framing:* Every positive $(p, q)$ torus braid $(sigma_1 dots.c sigma_(p-1))^q$ for $(2,3)$, $(2,5)$, and $(3,4)$ satisfies $op("Wr") = (p-1) q$, $op("Tw")_"torus" = q$, and parallel-cable linking $op("Lk")(C_1, C_2) = p q = op("Wr") + op("Tw")_"torus"$ (`6`, `10`, `12`), yielding total helicities `54`, `40`, and `64/3`.
  - *Abelian Brunnian Collapse:* Both the Whitehead link (`5` crossings) and the 6-crossing Borromean rings `L6a4` (fluxes `[2, 3, 5]`) yield $op("Lk")_(i j) = 0$ for every pair, forcing $H_"mutual" = 0$ identically for all fluxes. An invalid odd inter-component crossing sum (`[(0, 1, +1)]`) fails closed with `ODD_CROSSING_SUM`.
]

#figure(
  booktabs_table(
    columns: (1.45fr, 0.75fr, 0.95fr, 0.85fr, 0.8fr, 0.8fr),
    align: (left, right, center, center, right, right),
    header: ([Topology Witness], [Comp. / Xings], [Fluxes $Phi$], [$op("Lk")$ / Self], [$H_"mut"$], [$H_"tot"$]),
    [Unknot (`RI +2/-2`)], [`1 / 0`], [`[3/2]`], [`0` / `0`], [`0`], [`0`],
    [Positive / Negative Hopf], [`2 / 2`], [`[3/2, 5/3]`], [`+-1` / `0`], [`+-5`], [`+-5`],
    [`T(2,3)` Trefoil Cable], [`2 / 18`], [`[1, 2]`], [`6` / `6`], [`24`], [`54`],
    [`T(2,5)` Cinquefoil Cable], [`2 / 30`], [`[1/2, 3/2]`], [`10` / `10`], [`15`], [`40`],
    [`T(3,4)` Torus Cable], [`2 / 40`], [`[1, 1/3]`], [`12` / `12`], [`8`], [`64/3`],
    [Whitehead Link], [`2 / 5`], [`[2, 3]`], [`0` / `0`], [`0`], [`0`],
    [*Borromean Rings `L6a4`*], [`3 / 6`], [`[2, 3, 5]`], [*`0` (all pairs)*], [*`0`*], [*`0`*],
  ),
  caption: [Exact pure-$QQ$ Abelian $U(1)$ flux-tube helicities and Reidemeister I framing invariance (`Track S23a`).],
)

== Chandrasekhar-Kendall Beltrami States, Woltjer-Arnold Bound & Virial Obstruction

#theorem(title: [Exact Cylindrical CK Series, $TT^3$ Pythagorean Helical Projectors & Virial Obstruction], tag: "PROVEN — EXACT Q")[
  1. *Cylindrical CK Power-Series Eigenstates:* For radial Bessel series $f(r) = sum_(j=0)^D c_j r^(m+2 j)$ with $c_0 = 1$, $c_j = -frac(gamma^2, 4 j (m+j)) c_(j-1)$, $gamma^2 = lambda^2 - k_z^2$, and $bold(B) = lambda nabla times (psi hat(bold(z))) + nabla times nabla times (psi hat(bold(z)))$, exact polynomial differentiation certifies $nabla dot.c bold(B) equiv 0$ and $nabla times bold(B) equiv lambda bold(B)$ through $r^13$–$r^14$ on spheromak `(5, 3, 0)`, helical kink `(13/2, 5/2, 1)`, and quadrupole `(-10, 6, 2)` modes, while breaking dispersion ($gamma^2 = 17 != 16$) fails closed immediately.
  2. *Pythagorean Helical Projectors & Woltjer-Arnold Bound ($2 E gt.eq lambda_1 |H|$):* Across all `7` integer-norm Pythagorean wavevectors $bold(k) in {(1,0,0), (0,1,0), (0,0,1), (1,2,2), (2,3,6), (1,4,8), (4,4,7)}$ ($norm(bold(k)) in {1, 3, 7, 9}$), exact $QQ[i]^(3 times 3)$ projectors $P_0 = hat(bold(k)) hat(bold(k))^T$ and $P_(plus.minus) = frac(1, 2)((I_3 - P_0) plus.minus i K_times)$ satisfy $P_0 + P_+ + P_- = I_3$, idempotence, mutual orthogonality, Hermiticity, $i bold(k) times (P_(plus.minus) bold(e)_j) = plus.minus norm(bold(k)) (P_(plus.minus) bold(e)_j)$, and real-symmetric $6 times 6$ embedding ($M^T = M$, $op("Tr")(M_(plus.minus)) = 2$). Dual-formula helicity parity (Coulomb gauge vs. helical spectrum) certifies exact Woltjer-Arnold saturation ($E = 15\/2$, $H = 15$, $lambda_1 = 1$, slack `0`) on the minimal Beltrami shell and strict positive slack $2 E - lambda_1 |H| = 4558\/27 > 0$ on a mixed-shell state ($E = 1625\/18$, $H = -317\/27$).
  3. *Exact 3D Polynomial Chandrasekhar-Fermi Virial Obstruction:* For an explicit degree-3 polynomial potential $bold(A) in QQ[x,y,z]^3$ ($bold(B) = nabla times bold(A)$), exact symbolic polynomial algebra verifies the pointwise Maxwell stress divergence identity $partial_j (x_i T_(i j)) + frac(1, 2) |bold(B)|^2 - bold(x) dot.c ((nabla times bold(B)) times bold(B)) equiv 0$ and exact Gauss integration over $[-1, 1]^3$:
     $ cal(M) = 149 / 9, quad integral_V bold(x) dot.c (bold(J) times bold(B)) = -428 / 9, quad integral.cont_(partial V) (bold(x) dot.c bold(T)) dot.c d bold(S) = -577 / 9, $ <eq:virial>
     closing $(-577\/9) + (149\/9) - (-428\/9) = 0$. Consequently, a purely self-confined force-free field ($T = U = Omega = Sigma_S = 0$) leaves an irreducible positive residual `149/9` (*obstructed*), whereas gravity-confined ($Omega = -239\/9$) or wall-confined ($Sigma_S = 149\/9$) equilibria close identically to `0`.
]

== Exact Waleffe Triad Conservation & 3D $QQ[i]$-FFT / Dual-Prime NTT+CRT Parity

#proposition(title: [Exact Helical Triad Conservation and Zero-Float 3D Spectral Convolution Parity], tag: "PROVEN — EXACT Q")[
  1. *Waleffe Helical Triad Ideal Conservation ($d H_"triad" \/ d t equiv 0$):* On exact Pythagorean triads $bold(k) + bold(p) + bold(q) = bold(0)$ with integer norms `(3, 3, 4)` (solenoidal) and `(7, 3, 6)` (explicitly *compressible* non-solenoidal velocity, per-leg transfers `[-14746/21, 1178/3, 6500/21]`), total ideal helicity transfer vanishes identically (`0`). Adding finite resistivity $eta = 1\/10$ on the `(3, 4, 5)` triad breaks conservation identically to `-177/5` across both direct and helical formulas.
  2. *Zero-Float 3D $QQ[i]$-FFT ($4^3$) & Dual-Prime NTT+CRT ($4^3, 8^3$) Parity:* On $ZZ_4^3$ using exact $omega_4 = i in QQ[i]$, 3D radix-2 FFT certifies exact roundtrip, exact Parseval ($64 times 2688 = 172032$), and `0/192` mismatches between $op("FFT")_3 (bold(u) times bold(B))$ and $frac(1, 64)(hat(bold(u)) *_times hat(bold(B)))$. Dual-prime NTT + signed CRT ($p_1 = 998244353$, $p_2 = 167772161$, $g = 3$, $M = 167477612308856833$) matches direct $O(N^6)$ integer 3D circular cross-product convolution across all `192/192` entries on $4^3$ (`max_abs = 310`), plus exact $8^3$ (`512`-node) roundtrip, modular Parseval over $FF_(p_1)$, and direct spot-checks at `(0,0,0)` and `(3,5,7)`.
]

= Part II: Non-Abelian $op("SU(2)")_k$ Chern-Simons, Cayley Modularity & NTT+CRT Divisor Convolutions (`Track S23b`)

== Exact PD-Code Jones Polynomials and the Borromean Separation Theorem

From oriented planar diagram (PD) codes alone, `Track S23b` computes the exact Kauffman bracket state sum $chevron.l D chevron.r (A) in ZZ[A, A^(-1)]$ and writhe-normalized Jones polynomial $V_L (t) = (-A^3)^(-w(D)) chevron.l D chevron.r (A) |_(A = t^(-1\/4)) in ZZ[t^(plus.minus 1\/2)]$, evaluating Chern-Simons level-$k$ roots of unity inside exact cyclotomic quotient rings $ZZ[x] \/ (Phi_(2(k+2)) (x))$.

#theorem(title: [Exact Jones Polynomials, $op("SU(2)")_k$ Levels & Law-5 Borromean Separation Obstruction], tag: "PROVEN — EXACT Q")[
  1. *Reidemeister, Symmetry & Rosso-Jones Parity:* Explicit state-sum certification proves Reidemeister I, II, and III invariance across canonical diagrams, matches Rosso-Jones closed forms for torus knots $T(2,3)$ ($t + t^3 - t^4$), $T(2,5)$ ($t^2 + t^4 - t^5 + t^6 - t^7$), and $T(3,4)$ ($t^3 + t^5 - t^8$), proves chirality of $3_1$ ($V_(overline(3_1)) (t) = V_(3_1) (t^(-1)) != V_(3_1) (t)$), and proves amphichirality of the figure-eight $4_1$ ($V_(4_1) (t) = t^(-2) - t^(-1) + 1 - t + t^2$).
  2. *Borromean Law-5 Obstruction (`L6a4` vs. 3-Unlink):* From braid $(sigma_1 sigma_2^(-1))^3$, `L6a4` has $op("Lk") = 0_(3 times 3)$ (matching `Track S23a`'s Abelian helicity collapse) yet full Jones polynomial
     $ V_"Borr" (t) = -t^(-3) + 3 t^(-2) - 2 t^(-1) + 4 - 2 t + 3 t^2 - t^3 != t^(-1) + 2 + t = V_"3-unlink" (t). $ <eq:borr>
     At Abelian level $k = 1$ ($ZZ[x] \/ (Phi_6)$), $V_"Borr" (zeta) = 1 = V_"3-unlink" (zeta)$ (*Abelian semion collapse*). At every certified non-Abelian level $k in {2, 3, 4\}$, `L6a4` strictly separates from the 3-unlink inside $ZZ[x] \/ (Phi_(2(k+2)))$: $k = 2$ (Ising: `-2` vs. `+2`), $k = 3$ (Fibonacci: $4 - 2 sqrt(5)$ vs. 3-unlink), and $k = 4$ (`1` vs. `3`).
]

#figure(
  booktabs_table(
    columns: (0.65fr, 1.05fr, 1.1fr, 1.1fr, 1.35fr, 0.95fr),
    align: (center, left, left, left, left, left),
    header: ([Level $k$], [Ring], [$V_(3_1) (zeta)$ ($|V|^2$)], [$V_(4_1) (zeta)$ ($|V|^2$)], [$V_"Borr" (zeta)$ ($|V|^2$)], [Regime]),
    [`k = 1`], [$ZZ[x] \/ (Phi_6)$], [`1` (`1`)], [`1` (`1`)], [*`1` (`1`, equals 3-unlink)*], [Abelian collapse],
    [`k = 2`], [$ZZ[x] \/ (Phi_8)$], [`-1` (`1`)], [`-1` (`1`)], [*`-2` (`4`, vs. `+2`)*], [Ising ($c=3\/2$)],
    [`k = 3`], [$ZZ[x] \/ (Phi_10)$], [$-x + x^2 + x^3$], [$1 - sqrt(5)$], [*$4 - 2 sqrt(5)$*], [Fibonacci ($c=9\/5$)],
    [`k = 4`], [$ZZ[x] \/ (Phi_12)$], [$i sqrt(3)$ (`3`)], [`-1` (`1`)], [*`1` (`1`, vs. `3`)*], [$op("SU(2)")_4$ ($c=2$)],
  ),
  caption: [Exact cyclotomic $op("SU(2)")_k$ Chern-Simons evaluations separating Borromean rings `L6a4` from the 3-unlink at $k in {2,3,4}$ after Abelian collapse at $k = 1$ (`Track S23b`).],
)

== Exact Cyclotomic Kac-Peterson Modularity and Cayley Poincare-Disk Isomorphism

#theorem(title: [Exact $op("SU(2)")_k$ Modular Data ($224$ Verlinde Triples) & Cayley $HH arrow.r DD$ Conjugation], tag: "PROVEN — EXACT Q")[
  1. *Kac-Peterson Modular Representation in $QQ(zeta_N)$:* For $k in {1, 2, 3, 4}$ (central charges $c = 3 k \/ (k+2) in {1, 3\/2, 9\/5, 2}$), exact Gauss-sum construction inside $QQ(zeta_N)$ ($N in {24, 16, 40, 24}$, $phi.alt(N) lt.eq 16$) certifies $S^T = S$, $S^* = S$, $S^2 = I$, $S^dagger S = I$, $(S T)^3 = I$, and all $8 + 27 + 64 + 125 = 224$ exact integer Verlinde fusion coefficients $N_(a b)^c in {0, 1}$ (including Fibonacci fusion $tau times.o tau = 1 plus.o tau$ at $k = 3$).
  2. *Exact Cayley Isomorphism $cal(C)(tau) = frac(tau - i, tau + i): HH arrow.r DD$ over $QQ[i]$ and $QQ(zeta_12)$:* Conjugating $op("SL")(2, ZZ)$ by $C = mat(1, -i; 1, i)$ gives exact $op("SU")(1,1)$ generators $S_D = op("diag")(-i, i)$ ($w arrow.r.bar -w$) and
     $ T_D (w) = ((2 i - 1) w + 1) / (-w + (1 + 2 i)), quad T_D^(-1) (w) = ((1 + 2 i) w - 1) / (w + (2 i - 1)), $ <eq:cayley>
     certifying $M^dagger J M = J$ ($J = op("diag")(1, -1)$), $det(M) = 1$, $S_D^2 = -I$, $(S_D T_D)^3 = -I$, $T_D (T_D^(-1) (w)) equiv w$ across exact rational points ($T_D (0) = (1-2 i)\/5$, $T_D^(-1) (0) = (1+2 i)\/5$, $T_D (1) = T_D^(-1) (1) = 1$), exact pseudo-hyperbolic distance-squared invariance, and elliptic fixed points $cal(C)(i) = 0$ and $cal(C)(e^(i pi\/3)) = -i(2 - sqrt(3)) in QQ(zeta_12)$ ($|w|^2 = 7 - 4 sqrt(3) < 1$).
]

== Zero-Float 2- and 3-Prime NTT+CRT Divisor-Sigma Convolutions

#proposition(title: [Hecke Multiplicativity & Bit-Exact Multi-Prime NTT+CRT Modular Identities], tag: "PROVEN — EXACT Q")[
  Using three NTT primes ($p_1 = 998244353$, $p_2 = 469762049$, $p_3 = 1004535809$, primitive root $g = 3$) with fail-closed dynamic-range guard $2 norm(a)_1 norm(b)_infinity < product p_i$ and exact signed Garner/CRT reconstruction, `Track S23b` certifies:
  - All `4,800` Hecke multiplicativity identities $sigma_k (m) sigma_k (n) = sum_(d | gcd(m,n)) d^k sigma_k (m n \/ d^2)$ for $1 lt.eq m, n lt.eq 40$, $k in {1, 3, 5}$;
  - Ramanujan's $E_2 arrow.l.r E_4$ convolution $5 sigma_3 (n) + (1 - 6 n) sigma_1 (n) = 12 (sigma_1 * sigma_1)[n]$ ($N = 128$, 2-prime CRT, `conv[128] = 982345`) and $E_4^2 = E_8$ ($N = 128$, 2-prime CRT, `[q^128] E_8 = 272343662505554400`), bit-identical to naive $O(N^2)$ arithmetic;
  - Ramanujan's discriminant $Delta = (E_4^3 - E_6^2) \/ 1728$ ($N = 64$, 3-prime CRT): exact divisibility by `1728`, exact $tau(1..12)$ and $tau(64) = 2699296768$, exact multiplicativity $tau(m n) = tau(m) tau(n)$ across all `106` coprime pairs $m n lt.eq 64$, and exact prime-power Hecke recurrence $tau(p^(r+1)) = tau(p) tau(p^r) - p^11 tau(p^(r-1))$ across all `9` prime powers $p^(r+1) lt.eq 64$.
]

= Dual-Continent Verification Receipts and Honest Scope Boundaries

#set par(justify: false)
Both engines were independently audited across two verification continents (`@verifier-2` + `@verifier` + independent zero-shared-code East-Asia `DeepSeek v4.1 Flash`), closing every security, concurrency, and prose finding prior to publication (`0` remaining defects):
- *`Track S23a` R2 (`AUDIT-123AR2` + `AUDIT-123A-DS` `271/271` math, `VERIFIED`):* `ck_helicity_fft_certificate.json` file SHA-256 `b55631b1be71e8e46c5f6d153015c83b65bdf73bde7788933053e84b64aa6d31` (`payload_sha256: 58ac1991...`, `certificate_sha256: 0ba996aa...`, bit-identical across 5 isolated `-I` modes); live `aletheia v2.0.0 mutate` `121/121` (`100.0%`, `0` survivors); AST `BoolOp` `38/38` (`100.0%`); `S19c` Zone-B fuzzer `41/41`; live concurrent `renameat2(RENAME_EXCHANGE)` (`7,214` swaps, `0` leaks, `0` clobbers) & `os.link` atomic `os.replace` hardlink race (`466` swaps, `0` clobbers, `0` leftover temps); `audit-check PASS`.
- *`Track S23b` R3 (`AUDIT-123BR3` + `AUDIT-123BR2-DS`, `VERIFIED`):* `jones_cs_poincare_ntt_certificate.json` file SHA-256 `04f1d454a96a4090dedf2c8a47c377c5e78d3724423761d8d359667bc87b0bd1` (`payload_sha256: b486548b...`, `certificate_sha256: cb336e8c...`, bit-identical across 5 isolated `-I` modes and across R1-R3); live `aletheia v2.0.0 mutate` `122/122` (`100.0%`, `0` survivors); AST `BoolOp` `17/17` (`100.0%`); `S19c` Zone-B fuzzer `41/41`; live `renameat2` (`10,747` swaps, `0` leaks, `0` clobbers) & `7 KB` / `256 KB` hardlink races (`0` clobbers, `0` temps); `audit-check PASS`.
- *Honest Finite-Domain Scope (`Law 4`):* All identities are machine-certified strictly on the stated finite domains (`8` links, `D <= 8` Bessel series, `7` Pythagorean wavevectors, `[-1, 1]^3`, `4^3`/`8^3` grids, $k in {1..4}$, $N <= 128$ for $E_2\/E_4\/E_8$, $N <= 64$ for $Delta\/tau$, `1 <= m, n <= 40` Hecke); general all-$n$, all-$k$, and continuum PDE regularity proofs belong to the cited classical literature.
#set par(justify: true)

= References
#set par(justify: false)
- V. I. Arnold (1974), _The asymptotic Hopf invariant and its applications_, Proc. Summer School in Differential Equations, Yerevan (English transl. Sel. Math. Sov. 5, 1986).
- M. A. Berger & G. B. Field (1984), _The topological properties of magnetic helicity_, J. Fluid Mech. 147, 133-148.
- G. Calugareanu (1959), _L'integrale de Gauss et l'analyse des noeuds tridimensionnels_, Rev. Math. Pures Appl. 4, 5-20; J. H. White (1969), Amer. J. Math. 91, 693-728.
- S. Chandrasekhar & E. Fermi (1953), _Problems of gravitational stability in the presence of a magnetic field_, Astrophys. J. 118, 116-141.
- S. Chandrasekhar & P. C. Kendall (1957), _On force-free magnetic fields_, Astrophys. J. 126, 457-460.
- J. W. Cooley & J. W. Tukey (1965), _An algorithm for the machine calculation of complex Fourier series_, Math. Comp. 19, 297-301.
- C. F. Gauss (1833), _Zur mathematischen Theorie der electrodynamischen Wirkungen_, Werke 5, 605.
- V. F. R. Jones (1985), _A polynomial invariant for knots via von Neumann algebras_, Bull. AMS 12, 103-111.
- V. G. Kac & D. H. Peterson (1984), _Infinite-dimensional Lie algebras, theta functions and modular forms_, Adv. Math. 53, 125-264.
- L. H. Kauffman (1987), _State models and the Jones polynomial_, Topology 26, 395-407.
- J. Milnor (1954), _Link groups_, Ann. of Math. 59, 177-195.
- H. K. Moffatt (1969), _The degree of knottedness of tangled vortex lines_, J. Fluid Mech. 35, 117-129.
- J. M. Pollard (1971), _The fast Fourier transform in a finite field_, Math. Comp. 25, 365-374.
- S. Ramanujan (1916), _On certain arithmetical functions_, Trans. Cambridge Philos. Soc. 22, 159-184.
- M. Rosso & V. F. R. Jones (1993), _On the invariants of torus knots derived from quantum groups_, J. Knot Theory Ramifications 2, 97-112.
- E. Verlinde (1988), _Fusion rules and modular transformations in 2D conformal field theory_, Nucl. Phys. B 300, 360-376.
- F. Waleffe (1992), _The nature of triad interactions in homogeneous turbulence_, Phys. Fluids A 4, 350-363.
- E. Witten (1989), _Quantum field theory and the Jones polynomial_, Commun. Math. Phys. 121, 351-399.
- L. Woltjer (1958), _A theorem on force-free magnetic fields_, Proc. Natl. Acad. Sci. USA 44, 489-491.
