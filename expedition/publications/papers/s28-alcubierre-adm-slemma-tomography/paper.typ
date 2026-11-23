#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Zero-Float Exact-Rational 4D ADM, S-Lemma Krein-Inertia, Hawking-Ellis, Horizon, and Physical-Shell Tomography of Warp-Drive Spacetimes],
  subtitle: [Arbitrary-Lapse Divergence-Enstrophy Identities, Two-Annulus Type-IV Obstructions, Observer-Robust S-Lemma Certificates, Beltrami-Natario Helicity, Killing Horizons, and Boosted Positive-Energy Shells],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 23, 2026],
  track_id: "TRACK-S28",
  novelty_grade: "N1 (Zero-Float 4D GR Jet + Exact-Q S-Lemma/Krein-Inertia Engine, Boundary/Blind-Spot Witnesses & Beltrami-Natario Bridge atop N0 Warp-Metric Theory)",
  oracle_class: "Exact (Pure Python 3 stdlib Z/Q, 4D Christoffel-Ricci-Einstein engine, 0 floats)",
  repository_url: none,
  zenodo_doi: none,
  certificate_sha256: "be9f1ab60fd7b242420331ff452961a2f00f0a0a9deccc6e5aab6f3d9a5bcacb",
  abstract: [
    Recent analyses of Alcubierre and Natario warp-drive spacetimes -- spanning arbitrary-shift ADM energy bounds, Hawking-Ellis Type-IV energy-momentum classifications, observer-robust semidefinite programs (SDPs) for energy conditions, Stokes-flow energy minima, superluminal Killing horizon instabilities, and subluminal physical shells -- predominantly rely on floating-point numerical solvers or unit-lapse restrictions. We construct a standalone, zero-float, zero-dependency pure-Python 4D General Relativity certificate engine (`Track S28`) operating strictly over $ZZ$ and $QQ$ (`fractions.Fraction`), uniting an exact 4D Christoffel-to-Einstein jet engine, an exact multivariate polynomial ring $QQ[x, y, z]$, and an exact rational Bunch-Kaufman congruence-inertia solver (`krein_inertia_exact`).

    Across five unified pillars, we certify from first principles: (1) exact arbitrary-lapse ($N(t, bold(x)) > 0$) flat-slice 4D ADM divergence-enstrophy ($16 pi N^2 rho_E equiv nabla dot.c bold(J)_"ADM" (bold(beta)) - frac(1, 2) |bold(omega)|^2$) and momentum ($16 pi j_i equiv -frac(1, N)(nabla times bold(omega))_i - frac(2, N^2)(partial_j N)(S_(i j) - delta_(i j) op("tr") S)$) identities (zero residual across generic jets), Gullstrand-Painleve Schwarzschild flux $16 pi M$, compact-bubble sign-flip duality $integral (-2 G^0_0) = -integral 16 pi rho_E = +32768\/7875$, and an explicit irrotational non-unit-lapse Type-IV witness ($G_(hat(0) hat(0)) = 4\/3 > 0$, $Delta_(0,1) = -6400\/81 < 0$) demarcating the unit-lapse hypothesis of Rodal's irrotational Type-I theorem; (2) exact off-equatorial Alcubierre equation of state $w_x equiv +3$ and mandatory two-annulus equatorial Type-IV coverage climbing monotonically `14/19 -> 19/19` as $v arrow.r 0^+$; (3) zero-float exact-$QQ$ S-lemma / Krein-inertia certificates proving all-observer NEC, WEC, SEC, and DEC satisfaction (`(4, 0, 0)`) on non-diagonal boosted perfect fluids alongside exact Pythagorean-quadruple null witnesses (`-13489/512`) and an explicit irrotational Type-I Eulerian blind-spot jet ($G_(hat(0) hat(0)) = +3 > 0$, null `-6`, Pythagorean `-255`, timelike `-69`); (4) exact Natario Stokes-flow $1\/4$ minimizer, finite-aspect concentric-sphere resistances, an exact Chandrasekhar-Kendall Beltrami-Natario helicity bridge ($bold(k) = (3, 4, 0)$, $lambda = 5$, $16 pi rho_E = -25\/2 = -frac(lambda, 2)(bold(beta) dot.c bold(omega))$), and direct 4D comoving Christoffel $Gamma^0_(00)$ certification of front white-hole blueshift ($kappa_"front" = -35\/16$) and rear black-hole Hawking ($kappa_"rear" = +35\/16$) Killing horizons at $v = 2$; and (5) exact Lichnerowicz conformal Hamiltonian certification and observer-robust all-condition `(4, 0, 0)` S-lemma certificates for both smooth conformally flat and Israel thin subluminal shells boosted at $v = 3\/5$, paired with a sharp sub-threshold DEC violation witness at $s = 1\/6$ ($R\/M = 72\/35 < 25\/12$). Dual-continent independent verification (`AUDIT-128R2` and East-Asia zero-shared-code `AUDIT-128R2-DS`, `247/247 PASS`, `132/132` mutation kill, `60/60` AST `BoolOp` kill, `41/41` Zone-B fuzzing, `17,156` combined live `renameat2` + `7,352` hardlink races `0` leaks/`0` clobbers) passes with `0` math, code, or security defects.
  ],
  epistemic_summary: [
    All underlying warp-drive no-go theorems, Type-IV classifications, Stokes minima, Killing-horizon instabilities, and subluminal physical-shell constructions are credited honestly to classical and 2021-2026 prior art (`N0`: Alcubierre 1994, Pfenning & Ford 1997, Van Den Broeck 1999, Natario 2002, Finazzi-Liberati-Barcelo `0904.0141`, Santiago-Schuster-Visser `2105.03079`/`2205.15950`, Fuchs et al. `2405.02709`, Rodal `2512.18008`, `2602.16495`, `2602.18023`, `2609.36211`, `2610.17629`). Our contribution (`N1`) is a zero-float, zero-dependency pure-$ZZ\/QQ$ 4D GR certificate engine (`alcubierre_adm_certificate.json`, file SHA-256 `6d5579f5...`, bit-identical across 5 isolated `-I` modes) upgrading float64 S-lemma SDPs to exact rational Bunch-Kaufman Krein inertia, contributing explicit rational boundary/blind-spot witnesses, and establishing the exact Beltrami-Natario helicity bridge to `Track S23a`.
  ],
)

= Introduction: Zero-Float 4D GR Tomography of Warp Metrics

Warp-drive spacetimes provide an exceptionally rich laboratory for the exact algebraic and differential structure of Einstein's equations: flat-slice ADM constraints link energy density to shift enstrophy, compact shift profiles trigger non-diagonalizable Hawking-Ellis Type-IV stress-energy zones, observer-dependent energy conditions require global matrix-cone separation rather than Eulerian point checks, zero-expansion shifts satisfy viscous Stokes variational principles, superluminal profiles generate causal Killing horizons, and nonzero ADM mass restores strictly positive-energy subluminal shells. Yet computational verifications across the 2021-2026 warp-metric literature typically rely on IEEE-754 floating-point numerics or numerical SDP solvers (`arXiv:2602.18023v6`), where near-singular eigenvalues and borderline Hawking-Ellis discriminants can lose rigor.

We unify all five physical and geometric layers into a single standalone pure-Python standard-library certificate engine (`Track S28`, zero external libraries, zero floats, zero bare `assert`s), computing every 4D Christoffel symbol, Ricci component, Einstein tensor, multivariate polynomial integral, and congruence-inertia certificate identically over $QQ$.

= Pillar 1: Arbitrary-Lapse 4D ADM Identities, Sign-Flip Duality & Type-IV Trigger

Consider a $(3+1)$ Lorentzian spacetime with flat spatial metric $gamma_(i j) = delta_(i j)$, arbitrary positive lapse $N(t, bold(x)) > 0$, and arbitrary $C^2$ shift $bold(beta)(t, bold(x))$:
$ d s^2 = -N^2 d t^2 + delta_(i j) (d x^i + beta^i d t)(d x^j + beta^j d t), $ <eq:adm>
with extrinsic curvature $K_(i j) = -frac(1, N) S_(i j)$, symmetric strain $S_(i j) = frac(1, 2)(partial_i beta_j + partial_j beta_i)$, shift vorticity $bold(omega) = nabla times bold(beta)$, and ADM flux vector $bold(J)_"ADM" (bold(beta)) := (nabla dot.c bold(beta)) bold(beta) - (bold(beta) dot.c nabla) bold(beta)$.

#theorem(title: [Exact Arbitrary-Lapse 4D ADM Identities, GP Flux, Sign-Flip Duality & Irrotational Type-IV Trigger], tag: "PROVEN — EXACT Q")[
  Evaluating the full 4D Einstein tensor from first principles via exact rational Christoffel symbols certifies with `0` residual (independently confirmed across the committed jet plus 3 fresh generic jets):
  1. *Arbitrary-Lapse Hamiltonian & Momentum Identities:*
     $ 16 pi N^2 rho_E equiv nabla dot.c bold(J)_"ADM" (bold(beta)) - frac(1, 2) |bold(omega)|^2, $ <eq:ham>
     $ 16 pi j_i equiv -frac(1, N)(nabla times bold(omega))_i - frac(2, N^2)(partial_j N)(S_(i j) - delta_(i j) op("tr") S), $ <eq:mom>
     where $16 pi j_i = -2 G_(hat(0) hat(i))$. Consequently, for any localized shift ($bold(J)_"ADM" = o(r^(-2))$) and *arbitrary* positive clock dilation $N(t, bold(x)) > 0$, $16 pi integral_(RR^3) N^2 rho_E thin d^3 x = -frac(1, 2) integral_(RR^3) |bold(omega)|^2 thin d^3 x lt.eq 0$, extending the Eulerian WEC no-go law beyond unit-lapse studies to all speeds and arbitrary lapse profiles.
  2. *Gullstrand-Painleve Schwarzschild Boundary:* For $M = 2$ and $r in {1, 4, 9, 16}$, $beta_r = sqrt(2 M \/ r) in {2, 1, 2\/3, 1\/2} subset QQ$ satisfies vacuum $G_(mu nu) equiv 0$, $rho_E equiv 0$, $bold(omega) equiv 0$, and radius-independent boundary flux $integral.cont_(S_r^2) bold(J)_"ADM" dot.c d bold(S) \/ pi = 32 = 16 M$.
  3. *Unit-Lapse Sign-Flip Duality:* Pointwise $-G^0_0 equiv 8 pi (rho_E - bold(beta) dot.c bold(j)_E)$ (`0` residual). Exact 3D integration in $QQ[x, y, z]$ on $[-1, 1]^3$ for the compact bubble $beta_x = (1 - x^2)(1 - y^2)(1 - z^2)$, $beta_y = x beta_x$, $beta_z = 0$ proves $integral nabla dot.c bold(J)_"ADM" = 0$, $integral |bold(omega)|^2 = 65536\/7875$, $integral 16 pi rho_E = -32768\/7875$, and $integral (-2 G^0_0) = +32768\/7875 = -integral 16 pi rho_E$.
  4. *Irrotational Non-Unit-Lapse Type-IV Boundary Witness (`N1`):* For $N = 3\/2$, $partial_x N = 5$, $S = I_3$, and $bold(omega) = 0$ (100% irrotational), the orthonormal Einstein tensor is block-diagonal with $G_(hat(0) hat(0)) = 4\/3 > 0$, $G_(hat(0) hat(1)) = -40\/9$, $G_(hat(1) hat(1)) = -4\/3$, and mixed-tensor discriminant $Delta_(0,1) = (G_(hat(0) hat(0)) + G_(hat(1) hat(1)))^2 - 4 G_(hat(0) hat(1))^2 = -6400\/81 < 0$ (*Hawking-Ellis Type IV*), with null NEC violation $k = (1, 1, 0, 0) arrow.r.double G(k, k) = -80\/9 < 0$. Setting $nabla N = 0$ on the identical shift jet forces $G_(hat(0) hat(i)) equiv 0$ (Type I), sharply demarcating the unit-lapse hypothesis of Rodal's irrotational Type-I theorem (`2512.18008v1`).
]

= Pillar 2: Alcubierre $w_x equiv +3$ EOS & Mandatory Two-Annulus Type-IV Wall

For any constant-velocity Alcubierre shift $bold(beta) = (-v f(x - v t, y, z), 0, 0)$ with unit lapse, full 4D computation at a generic off-equatorial jet ($v = 7\/5$, all mixed second partials nonzero) certifies $G_(hat(0) hat(0)) equiv -frac(1, 4) v^2 (f_y^2 + f_z^2)$ and $G_(hat(1) hat(1)) equiv 3 G_(hat(0) hat(0))$ ($w_x = p_x \/ rho_E equiv +3$, hence $rho_E + p_x = 4 rho_E lt.eq 0$). On the equatorial plane ($f_x = f_(x y) = f_(x z) = 0$), $G_(hat(0) hat(1)) = frac(1, 2) v Delta_perp f$, giving exact discriminant $Delta_(0,1) = v^2 (v^2 |nabla_perp f|^4 - (Delta_perp f)^2)$ (`2602.16495v1`).

#proposition(title: [Two-Annulus Equatorial Type-IV Obstruction & Subluminal Expansion ($C^3$ Septic Wall)], tag: "PROVEN — EXACT Q")[
  Evaluating the exact $C^3$ septic Hermite wall $h(u) = 1 - 35 u^4 + 84 u^5 - 70 u^6 + 20 u^7$ ($R = 4$, $Delta = 2$, $rho = R + Delta u$) certifies:
  - At $v = 2$, the inner shoulder $u = 1\/10$ ($Delta_(0,1) = -11989959449182909119 \/ 6250000000000000000 < 0$) and outer shoulder $u = 9\/10$ ($Delta_(0,1) = -9482732321762826569079 \/ 5256250000000000000000 < 0$) are strictly *Type IV*, separated by the Type-I inflection core $u = 1\/2$ ($G_(hat(0) hat(0)) = -1225\/1024$, $G_(hat(1) hat(1)) = -3675\/1024$, $G_(hat(0) hat(1)) = -7\/32$, $Delta_(0,1) = +1488081\/65536 > 0$, still NEC/WEC violated).
  - Across all 19 interior wall stations $u = k\/20$, decreasing velocity $v in {2, 1, 1\/2, 1\/5, 1\/10}$ strictly expands the two concentric Type-IV annuli: `14/19 -> 16/19 -> 17/19 -> 18/19 -> 19/19 (100%)` (pattern `IV^7 - I^5 - IV^7` at $v = 2$). Slowing an Alcubierre bubble makes its wall *more* Type-IV, not less.
]

= Pillar 3: Zero-Float Exact-$QQ$ S-Lemma / Krein Inertia & Eulerian Blind Spot

Checking energy conditions only for Eulerian observers ($T_(hat(0) hat(0)) gt.eq 0$) misses boosted causal violations across roughly 73% of smooth warp-metric parameter space (`2602.18023v6`). By Yakubovich's S-lemma on the Lorentzian quadratic cone $eta(u, u) lt.eq 0$ ($op("in")(eta) = (3, 0, 1)$), global satisfaction over *all* $infinity$ causal observers reduces to exact positive semidefiniteness of a single shifted $4 times 4$ symmetric rational matrix.

#theorem(title: [Exact Rational Bunch-Kaufman S-Lemma Certification & Eulerian Blind-Spot Witness], tag: "PROVEN — EXACT Q")[
  Using exact pure-`Fraction` Bunch-Kaufman congruence reduction `krein_inertia_exact` returning `(n_+, n_0, n_-)` (cross-checked independently on 655 matrices and guarded against raw-`int` float loss at $10^17$):
  1. *All-Observer Satisfaction on Boosted Perfect Fluid:* Boosting rest-frame $op("diag")(5, 1, 1, 1)$ by exact Pythagorean velocity $v = 3\/5$ ($gamma = 5\/4$) produces nonzero off-diagonal momentum flux $T_(0 1) != 0$, yet exact multipliers $(lambda_"NEC", lambda_"WEC", lambda_"SEC", mu_"DEC") = (2, 2, 2, 10)$ certify inertia `(4, 0, 0)` (strictly positive definite) across all four conditions: $T + lambda_"NEC" eta succ 0$, $T + lambda_"WEC" eta succ 0$ ($lambda_"WEC" gt.eq 0$), $T - frac(1, 2)(op("tr")_eta T) eta + lambda_"SEC" eta succ 0$, and $mu_"DEC" (-eta) - T eta T succ 0$ ($mu_"DEC" gt.eq 0$, plus future-pointing WEC).
  2. *Exact Pythagorean-Quadruple Violation Witness:* At the Alcubierre inflection core ($u = 1\/2, v = 2$), the exact null vector $k = (3, 2, 2, 1)$ ($eta(k, k) = 0$) certifies $G_"core" (k, k) = -13489\/512 < 0$.
  3. *Irrotational Type-I Eulerian Blind Spot (`N1`):* A unit-lapse irrotational jet produces diagonal $G_(hat(a) hat(b)) = op("diag")(3, -9, -6, -6)$: it passes Eulerian WEC ($G_(hat(0) hat(0)) = +3 > 0$, $G_(hat(0) hat(i)) = 0$), yet violates NEC/WEC along null $k = (1, 1, 0, 0)$ (`-6`), Pythagorean null $k = (7, 6, 3, 2)$ (`-255`), and boosted timelike $u = (5, 4, 0, 0)$ ($eta = -9$, $G(u, u) = -69$).
]

= Pillar 4: Natario Stokes-Flow Minimum, Beltrami Helicity & Killing Horizons

In zero-expansion (Natario) warp drives ($nabla dot.c bold(beta) = 0$), minimizing $|integral rho_E|$ reduces to a viscous Stokes dissipation problem (`2609.36211v1`), while force-free Beltrami eigenmodes establish an exact Law-5 algebraic operator bridge to our verified magnetohydrodynamic helicity suite (`Track S23a`). For superluminal speeds ($v > 1$), the comoving Killing vector $xi = partial_t$ becomes null on both bubble walls (`0904.0141v2`).

#theorem(title: [Natario Stokes `1/4` Minimum, Beltrami-`S23a` Helicity Bridge & 4D Christoffel Killing Horizons], tag: "PROVEN — EXACT Q")[
  1. *Sharp Thin-Wall Stokes Minimizer & Finite-Aspect Resistance:* $f^*(x) = frac(3, 2) x^2 - x^3$ achieves exact constant $c^* = 1\/4$, strictly below the smooth $C^2$ quintic competitor $f_5 (x) = frac(1, 2)(10 x^3 - 15 x^4 + 6 x^5)$ ($c_5 = 5\/14$), with exact Euler-Lagrange cross-term `0` and sum-of-squares gap $J(f_5) - J(f^*) = norm(f''_5 - (f^*)'' )^2_(L^2) = 9\/7$ (`0` residual). Exact finite-aspect concentric-sphere resistances $|E_"Stokes"|\/(v^2 R)$ satisfy $epsilon.alt^3 E > 1\/4$ across all four certified ratios (Table 1).
  2. *Exact Beltrami-Natario-`S23a` Helicity Bridge (`N1`):* The Pythagorean Chandrasekhar-Kendall mode $bold(k) = (3, 4, 0)$, $lambda = 5$ at rational phase $(3\/5, 4\/5)$ satisfies $nabla dot.c bold(beta) = 0$ (exact Natario drive), $nabla times bold(beta) = 5 bold(beta)$, force-free momentum $16 pi bold(j)_E = -25 bold(beta)$, helicity density $bold(beta) dot.c bold(omega) = 5$, Coulomb norm $|bold(beta)|^2 \/ lambda = 1\/5$, and exact pointwise energy $16 pi rho_E = -25\/2 = -frac(lambda, 2)(bold(beta) dot.c bold(omega))$.
  3. *Comoving 4D Christoffel Killing Horizons (`v = 2` vs. `v = 3/5`):* In comoving coordinates $d s^2 = -d t^2 + (d x' + v(1 - f) d t)^2 + d y^2 + d z^2$ with Killing field $xi = partial_t$ ($xi^nu nabla_nu xi^mu = Gamma^mu_(00) = kappa xi^mu$), direct 4D Christoffel evaluation at $u_H = 1\/2$ ($r_H = 5$, $f(r_H) = 1\/2 = 1 - 1\/v$, $g'_(t t) = 0$) certifies:
     - *Front wall* ($x' = +5$, $partial_(x') f = -35\/32 < 0$): *white-hole / blueshift horizon* with $Gamma^0_(00) = kappa_"front" = +v f'(r_H) = -35\/16 < 0$ (exponential RSET pileup, matching Finazzi-Liberati-Barcelo `0904.0141v2` Sec. II.A Eqs. (6),(13));
     - *Rear wall* ($x' = -5$, $partial_(x') f = +35\/32 > 0$): *black-hole / Hawking horizon* with $Gamma^0_(00) = kappa_"rear" = -v f'(r_H) = +35\/16 > 0$;
     - $Gamma^(1,2,3)_(00) = 0$ identically at both walls, Pfenning-Ford wall scaling exponent $v^2$, while subluminal $v = 3\/5$ is strictly horizon-free ($max g'_(t t) = -16\/25 < 0$).
]

#figure(
  booktabs_table(
    columns: (0.9fr, 1.3fr, 1.3fr, 1.2fr),
    align: (right, right, right, left),
    header: ([Aspect $Delta\/R$], [$|E_"Stokes"|\/(v^2 R)$], [Scaled $epsilon.alt^3 E$], [Vs. Thin-Wall `1/4`]),
    [`1/10`], [`2014683/6616`], [`2014683/6616000`], [`> 1/4` (`0.3045...`)],
    [`1/5`], [`41859/908`], [`41859/113500`], [`> 1/4` (`0.3688...`)],
    [`1/2`], [`1899/376`], [`1899/3008`], [`> 1/4` (`0.6313...`)],
    [`1`], [`93/68`], [`93/68`], [`> 1/4` (`1.3676...`)],
  ),
  caption: [Exact rational finite-aspect concentric-sphere Natario Stokes resistances certified in `Track S28` (all strictly above the sharp thin-wall asymptotic limit $c^* = 1\/4$).],
)

= Pillar 5: Law-2 Steelman — Conformally Flat Positive-Energy Subluminal Shells

Under Aletheia Law 2 (Steelman Before Falsifying), breaking the flat-slice no-go theorem requires activating spatial scalar curvature $R^((3)) = -8 psi^(-5) Delta psi > 0$ via a conformally flat metric $gamma_(i j) = psi^4 delta_(i j)$ carrying positive ADM mass $M_"ADM" > 0$ (`2405.02709`, `2610.17629`).

#theorem(title: [Lichnerowicz Closure, Van Den Broeck Boundary, and Observer-Robust Physical Shells], tag: "PROVEN — EXACT Q")[
  1. *Lichnerowicz Constraint & Van Den Broeck Collar:* Full 4D conformal Einstein evaluation verifies $16 pi rho_E equiv -8 psi^(-5) Delta psi + K^2 - K_(i j) K^(i j)$ (`0` residual on 4 generic jets). A compact Van Den Broeck collar $psi = 1 + (1-x^2)^2(1-y^2)^2(1-z^2)^2$ on $[-1, 1]^3$ yields $integral psi^5 R^((3)) = -8 integral Delta psi = 0$ (no global escape), whereas the isotropic Schwarzschild tail $psi = 1 + M\/(2 r)$ ($M = 2$) carries $16 pi M_"ADM" = 32 pi > 0$.
  2. *Boosted Smooth Conformally Flat Shell (`v = 3/5`, `PASS` All Observers):* Direct 4D conformal jet evaluation ($r = 10$, $psi = 21\/20$, $psi' = -1\/200$, $psi'' = -1\/100$, $N = 19\/20$, $N' = 1\/200$, $N'' = 1\/2000$) gives rest-frame $G_(hat(0) hat(0)) = 140800\/4084101$, $G_(hat(1) hat(1)) = -60800\/85766121$, $G_(hat(2) hat(2)) = -25462400\/1629556299$; boosted at $v = 3\/5$ ($G_(0 1) != 0$), exact S-lemma multipliers `(70400/4084101, 70400/4084101, 48800/77597919, 9912320000/16679880978201)` certify `(4, 0, 0)` across *NEC, WEC, SEC, and DEC* for all observers.
  3. *Boosted Israel Thin Shell & Sharp DEC Threshold (`s = 4/5` vs. `s = 1/6`):* For Minkowski interior / Schwarzschild exterior with $s = sqrt(1 - 2 M\/R) = 4\/5$ ($R\/M = 50\/9 > 9\/4 > 25\/12$, $8 pi R sigma = 2\/5$, $8 pi R p_theta = 1\/40$), boosted at $v = 3\/5$, exact multipliers `(1/5, 1/5, 1/5, 1/10)` certify `(4, 0, 0)` across all four energy conditions. Conversely, below the sharp DEC threshold at $s = 1\/6$ ($R\/M = 72\/35 < 25\/12$, $8 pi R sigma = 5\/3 < 8 pi R p_theta = 25\/12$), the timelike observer $u = (6, 0, 5, 0)$ ($eta(u, u) = -11 < 0$) certifies spacelike energy flux $J^2 = 1225\/144 > 0$ (DEC violation; boundary $u = (5, 0, 4, 0)$ satisfies $J^2 = 0$ exactly).
]

= Dual-Continent Verification Receipts

#set par(justify: false)
`Track S28` R2 cleared independent adversarial verification across two verification continents (`@verifier` `#1424` `AUDIT-128R2` and East-Asia zero-shared-code `DeepSeek v4.1 Flash` `AUDIT-128R2-DS`, `0` math, code, or security defects):
- *Frozen Canonical Certificate (`alcubierre_adm_certificate.json`):* File SHA-256 `6d5579f52d176f39d6f160a405873843ff616ca7d1d76c95f1a3d340237bbc9f` (`payload_sha256: 4f05e6c9...`, `certificate_sha256: be9f1ab6...`), bit-identical across all 5 isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B`). Note: `--check` enforces authoritative full pure-$QQ$ replay (`REPLAY_MISMATCH`) paired with secondary algebraic invariant spot checks (`AUDIT-128R2-DS` low-severity prose clarification incorporated cleanly here).
- *Independent First-Principles 4D GR Engine (`AUDIT-128R2-DS`):* `247/247 PASS, 0 FAIL` (`89/89` five-pillar GR math, `29/29` isotropic Schwarzschild + 3 fresh generic jets + leading-principal-minor PD checks, `69/69` exported helpers incl. 655 inertia matrices, `60/60` Zone-B), plus `70/70` (`14/14` across 5 `-I` modes) R5 suite passes.
- *Mutation, Fuzzing & Live Races (`AUDIT-128R2`):* Live default-CLI `aletheia v2.0.0 mutate` `132/132` (`54/54` oracle + `78/78` audit, `100.0%`, `0` survivors); exhaustive `SWAP+SUBCOND_DEL` AST `BoolOp` `60/60` (`100.0%`, `surv=[]`); `S19c` Zone-B fuzzer `41/41`; atomic per-component `dir_fd` `openat` + `O_CREAT|O_EXCL` + `os.replace` verified across `6,009` (`@verifier`) + `11,147` (`DeepSeek`) live `renameat2(RENAME_EXCHANGE)` swaps and `4,216` + `3,136` concurrent `os.link` hardlink races (`0` leaks, `0` clobbers, `0` leftover temps); `0` AST floats, `0` bare `assert`s, `audit-check PASS`.
#set par(justify: true)

= References
#set par(justify: false)
- M. Alcubierre (1994), _The warp drive: hyper-fast travel within general relativity_, Class. Quantum Grav. 11, L73-L77.
- M. J. Pfenning & L. H. Ford (1997), _The unphysical nature of 'warp drive'_, Class. Quantum Grav. 14, 1743-1751.
- C. Van Den Broeck (1999), _A 'warp drive' with more reasonable total energy requirements_, Class. Quantum Grav. 16, 3973-3979.
- J. Natario (2002), _Warp drive with zero expansion_, Class. Quantum Grav. 19, 1157-1165.
- S. Finazzi, S. Liberati & C. Barcelo (2009), _Semiclassical instability of dynamical warp drives_, Phys. Rev. D 79, 124017 (`arXiv:0904.0141`).
- J. Santiago, S. Schuster & M. Visser (2022), _Generic warp drives violate the null energy condition_, Phys. Rev. D 105, 064038 (`arXiv:2105.03079`; see also `arXiv:2205.15950`).
- J. Fuchs, C. Helmerich, A. Bobrick, L. Sellers, B. Melcher & G. Martire (2024), _Constant velocity physical warp drive solution_, Class. Quantum Grav. 41, 095013 (`arXiv:2405.02709`).
- J. Rodal (2025), _Irrotational warp drives and Hawking-Ellis classification_, `arXiv:2512.18008`.
- Recent 2026 warp-drive analyses engaged in `CS-13` tomography: `arXiv:2602.16495` (two-annulus Hawking-Ellis Type-IV structure), `arXiv:2602.18023` (observer-robust S-lemma energy-condition SDPs & Eulerian blind spot), `arXiv:2609.36211` (Natario Stokes-flow `1/4` variational minimum), and `arXiv:2610.17629` (subluminal physical warp-shell bounds).
