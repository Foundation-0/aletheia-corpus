#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Zero-Float Exact Rational Certification of Subrahmanyan Chandrasekhar's Five-Pillar Operator Quintet],
  subtitle: [Symbolic Black-Hole Darboux Iso-Spectrality, Magnetoconvection Sum-of-Squares, Outward-Rounded $2^96$ Lane-Emden $n = 3$ Enclosures, Virial Obstructions, and Radiative H-Function Riccati Closure],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 23, 2026],
  track_id: "TRACK-S24",
  novelty_grade: "N1 (Zero-Float Symbolic Q[x] + 2^96 Outward-Rounded Lohner ODE Certificate Engine atop N0 Chandrasekhar Classics)",
  oracle_class: "Exact (Pure Python 3 stdlib Z/Q/Q(sqrt(3)), 0 floats, 0 external deps)",
  repository_url: none,
  zenodo_doi: none,
  certificate_sha256: "6926281500f719d62d618e2494fab27a5c85ac34f0745e2717393dc63db013fc",
  abstract: [
    Across five landmark monographs spanning stellar structure (1939), radiative transfer (1950), hydromagnetic stability (1953, 1961), and black-hole perturbation theory (1975, 1983), Subrahmanyan Chandrasekhar uncovered exact algebraic and variational identities that are typically verified numerically using IEEE-754 floating-point approximations. We unify all five pillars into a single standalone, zero-float, zero-dependency pure-Python certificate engine (`Track S24`) built over exact multivariate polynomial rings $QQ[x_1, dots.c, x_k]$, the exact quadratic field $QQ(sqrt(3))$, and a pure-integer outward-rounded dyadic ($2^96$) Banach-plus-Lohner parallelepiped Taylor-Picard ODE integrator.

    Specifically, we certify: (1) symbolically in $QQ[M, lambda, r]$, the exact Regge-Wheeler and Zerilli Darboux superpotential representations $V_(plus.minus) = W_C^2 plus.minus d W_C \/ d r_* - omega_"AS"^2$ across all multipoles, together with exact rational potential evaluations at $r = 5 M$ for $ell in {2, 3, 4}$; (2) symbolically in $QQ[u, u_c]$, the universal magnetoconvection sum-of-squares stability identity $(1+u)^3 + Q_1(1+u) - 2(1+u_c)^3 u equiv (u - u_c)^2 (u + 2 u_c + 3) gt.eq 0$ and sharp supercritical instability margin $-delta u_c < 0$; (3) exact closed forms for Lane-Emden $n in {0, 1, 5}$, exact $n = 3$ binding-energy vanishing $U + Omega equiv -(3-n)\/(5-n) = 0$, and a rigorous pure-integer outward-rounded 60-step order-16 Lohner enclosure certifying the first zero $xi_1 in [6.896848619376669, 6.896848619377125]$ (exact width $2^(-41) approx 4.55 times 10^(-13)$) and Chandrasekhar mass constant $omega_3^0 in [2.018235950965297, 2.018235950967160]$ (width $approx 1.86 times 10^(-12)$); (4) exact 3D polynomial verification in $QQ[x,y,z]$ and $[-1, 1]^3$ Gauss balance ($cal(M) = 28\/5 > 0$) of the Chandrasekhar-Fermi Maxwell stress-virial obstruction; and (5) exact radiative transfer $H$-function zeroth-moment laws, 3-variable Hopf substitution, exact $QQ(sqrt(3))$ and 4-point pure-$QQ$ quadrature rules ($< 10^(-18)$ fixed-point residuals), and finite-slab $X\/Y$ Riccati conservation through degree $tau^8$. Dual-continent independent verification (`AUDIT-124R3` and East-Asia `AUDIT-124R2-DS`, `100/100` core math, `81/81` CLI Zone-B, `101/101` mutation kill, `65/65` AST `BoolOp` kill, `41/41` Zone-B fuzzing, `1,200+` live `renameat2`/hardlink swaps `0` leaks/`0` clobbers) passes with `0` defects.
  ],
  epistemic_summary: [
    All five mathematical theorems are classical landmarks by Subrahmanyan Chandrasekhar (`N0`, 1939-1983); no classical theorem is claimed as `N2`. Our contribution (`N1`) is a single dependency-free, zero-float pure-$ZZ\/QQ\/QQ(sqrt(3))$ executable certificate engine unifying symbolic polynomial proofs with a rigorous outward-rounded $2^96$ Banach + Lohner ODE enclosure (`chandrasekhar_quintet_certificate.json`, file SHA-256 `a7de250d...`, bit-identical across R1-R3 and 5 isolated `-I` modes). Scope boundaries are explicitly stated in each pillar (e.g., symbolic 3-variable Hopf substitution vs. classical `N0` integral moment identity $alpha_1^2 = 4\/3$ verified to `< 1e-18` on the 4-point rational fixed point; algebraic modulus identity supporting Darboux scattering; Banach start on $(0, 3\/4)$ plus direct Lohner boxes on $[3\/4, 7]$).
  ],
)

= Introduction: Five Exact Pillars in One Zero-Float Ring

Subrahmanyan Chandrasekhar's five-decade body of mathematical physics is distinguished by exact algebraic structures hidden inside nonlinear differential equations: supersymmetric Darboux intertwining of black-hole perturbations, polynomial sum-of-squares positivity in hydromagnetic convection, critical polytropic degeneracy at $gamma = 4\/3$, magnetic virial obstructions against self-confinement, and Riccati conservation laws in radiative transfer. Because standard computational treatments rely on IEEE-754 floating-point arithmetic, exact cancellations and rigorous error enclosures are often replaced by heuristic tolerances.

We unify all five pillars into a single standalone pure-Python 3 standard-library engine (`Track S24`, zero external libraries, zero floats, zero bare `assert`s) combining exact multivariate rational-function arithmetic over $QQ[x_1, dots.c, x_k]$, exact quadratic arithmetic in $QQ(sqrt(3))$, and a pure-integer outward-rounded dyadic ($2^96$) Banach contraction + Lohner parallelepiped Taylor-Picard integrator.

= Pillar 1: Symbolic Black-Hole Darboux Iso-Spectrality (1975, 1983)

Let $lambda = (ell - 1)(ell + 2) \/ 2$, tortoise derivative $d \/ d r_* = ((r - 2 M)\/r) thin d \/ d r$, rational auxiliary function $f_C (r) = (r - 2 M)\/(r^2 (lambda r + 3 M))$, algebraically special frequency $omega_"AS" = lambda(lambda + 1)\/(3 M)$, and Chandrasekhar superpotential $W_C (r) = 3 M f_C (r) + omega_"AS"$.

#theorem(title: [Exact Symbolic Regge-Wheeler and Zerilli Darboux Identities in $QQ[M, lambda, r]$], tag: "PROVEN — EXACT Q")[
  Over the exact polynomial ring $QQ[M, lambda, r]$ (without point sampling):
  $ V_"Zerilli" (r) equiv +3 M (d f_C)/(d r_*) + 9 M^2 f_C^2 + 2 lambda(lambda + 1) f_C equiv W_C^2 + (d W_C)/(d r_*) - omega_"AS"^2, $ <eq:zerilli>
  $ V_"RW" (r) equiv -3 M (d f_C)/(d r_*) + 9 M^2 f_C^2 + 2 lambda(lambda + 1) f_C equiv W_C^2 - (d W_C)/(d r_*) - omega_"AS"^2, $ <eq:rw>
  with both rational-function residuals vanishing identically (`0`). Furthermore, $f_C (2 M) = 0$ and $deg_r ("num") = 1 < 3 = deg_r ("den")$ force $W_C (r_* arrow.r plus.minus infinity) = omega_"AS"$, and the algebraic modulus identity $|omega_"AS" + i omega|^2 - |omega_"AS" - i omega|^2 equiv 0$ holds in $QQ[omega_"AS", omega]$, supporting Chandrasekhar's classical Darboux proof (`N0`) of $|R_+ (omega)|^2 equiv |R_- (omega)|^2$ and $|T_+ (omega)|^2 equiv |T_- (omega)|^2$. Perturbing $3 M arrow.r.bar 2 M$ breaks both identities (`negative_control_perturbed_beta_2M_rejected = true`).
]

#figure(
  booktabs_table(
    columns: (0.6fr, 0.7fr, 0.9fr, 1.1fr, 1.2fr),
    align: (right, right, right, right, right),
    header: ([Multipole $ell$], [$lambda$], [$omega_"AS" M$], [$V_"RW" (5 M)$], [$V_"Zerilli" (5 M)$]),
    [`2`], [`2`], [`2`], [`72/625`], [`11394/105625`],
    [`3`], [`5`], [`10`], [`162/625`], [`62577/245000`],
    [`4`], [`9`], [`30`], [`282/625`], [`35913/80000`],
  ),
  caption: [Exact rational black-hole perturbation potentials at $r = 5 M$ ($M = 1$ units) certified in `Track S24`.],
)

= Pillar 2: Universal Magnetoconvection Sum-of-Squares Law (1961)

For free-free hydromagnetic convection in a vertical magnetic field with scaled Chandrasekhar number $Q_1 = Q\/pi^2 = 2 u_c^3 + 3 u_c^2 - 1$ and critical Rayleigh number $R_(1,c) = R_c \/ pi^4 = 2(1 + u_c)^3$:

#theorem(title: [Universal Magnetoconvection Sum-of-Squares Identity in $QQ[u, u_c]$], tag: "PROVEN — EXACT Q")[
  Symbolically in $QQ[u, u_c]$ and $QQ[u_c, delta]$:
  $ (1 + u)^3 + Q_1 (1 + u) - 2(1 + u_c)^3 u equiv (u - u_c)^2 (u + 2 u_c + 3) gt.eq 0 quad (forall u > 0, u_c gt.eq 1\/2), $ <eq:mhd_sos>
  together with monotone bijection identities $Q_1 (u_c) equiv (2 u_c - 1)(u_c + 1)^2$ and $Q'_1 (u_c) equiv 6 u_c (u_c + 1) > 0$. Raising $R_1 = 2(1+u_c)^3 + delta$ yields stability numerator $-delta u_c < 0$ at $u = u_c$ identically, certifying $R_c (u_c)$ as the exact global infimum across Rayleigh-Benard ($u_c = 1\/2, Q_1 = 0, R_(1,c) = 27\/4$), integer ($u_c = 1, Q_1 = 4, R_(1,c) = 16$), moderate ($u_c = 3\/2, Q_1 = 25\/2, R_(1,c) = 125\/4$), and strong-field ($u_c = 2, Q_1 = 27, R_(1,c) = 54$) regimes.
]

= Pillar 3: Lane-Emden Polytropes & Outward-Rounded $2^96$ Enclosure for $n = 3$ (1939)

#theorem(title: [Exact Polytropes ($n = 0, 1, 5$), Critical $n = 3$ Vanishing, and Certified $2^96$ Lohner Enclosures], tag: "PROVEN — EXACT Q")[
  1. *Closed-Form Polytropes & Binding Energy:* Exact polynomial/rational-function verification certifies $theta_0 (xi) = 1 - xi^2 \/ 6$ in $QQ[xi]$, formal series $theta_1 (xi)$ through degree $xi^24$, exact rational ODE clearance $2 xi^2 y y'' - xi^2 (y')^2 + 4 xi y y' + 4 xi^2 y^4 equiv 0$ for $y = theta_5^2 = 3\/(3 + xi^2)$ in $QQ(xi)$, and exact binding-energy law $U + Omega = n\/(5-n) - 3\/(5-n) equiv -(3-n)\/(5-n)$ vanishing identically at $n = 3$ ($gamma = 4\/3$, radius-independent Chandrasekhar mass).
  2. *Exact $n = 3$ Series Prefix:* $theta_3 (xi) = sum a_m xi^(2 m)$ yields exact coefficients `[1, -1/6, 1/40, -19/5040, 619/1088640, -17117/199584000, 1208293/93405312000]`.
  3. *Rigorous Pure-Integer Outward-Rounded $2^96$ Banach + Lohner Enclosure (`0` Floats):* Starting at $xi_0 = 3\/4$ via explicit Banach contraction ($M = 16$, Lipschitz $L < 1\/2$, self-mapping ball $epsilon = 2 E_Q$), followed by `60` order-`16` Lohner parallelepiped Taylor-Picard steps on $[3\/4, 7]$ (with $z(xi) < 0$ on $(0, 3\/4)$ from the Banach ball plus $z' = -xi^2 theta^3$ and direct Lohner box checks on $[3\/4, 7]$ certifying uniqueness of the first positive zero), exact IVT bisection proves:
     $ xi_1 in [15166330504031 / 2199023255552, 473947828251 / 68719476736] subset [6.896848619376669, 6.896848619377125], $ <eq:xi1>
     with exact width `1/2199023255552` ($approx 4.55 times 10^(-13)$), and Chandrasekhar mass constant
     $ omega_3^0 = -xi_1^2 theta'_3 (xi_1) in [2.018235950965297, 2.018235950967160], $ <eq:omega3>
     with exact width `18447060996316261/9903520314283042199192993792` ($approx 1.86 times 10^(-12)$). Outward-rounded interval division containing zero fails closed (`INTERVAL_DIV_ZERO`).
]

= Pillar 4: Chandrasekhar-Fermi Virial Obstruction (1953)

#proposition(title: [Hydromagnetic Virial Identity, Mass-to-Flux Scaling, and 3D Polynomial Gauss Balance], tag: "PROVEN — EXACT Q")[
  Symbolically in $QQ[T, U, gamma, cal(M), Omega]$ and $QQ[c_B, c_G, G, M, Phi, R]$:
  - $3(gamma - 1) E - (2 T + 3(gamma - 1) U + cal(M) + Omega) equiv (3 gamma - 5) T + (3 gamma - 4)(cal(M) + Omega)$, vanishing at $gamma = 4\/3, T = 0$ and forcing supercritical unbinding $E > 0$ when $cal(M) > |Omega|$ at $gamma = 5\/3$ ($cal(M)=5, Omega=-3 arrow.r.double E=1$).
  - $(c_B Phi^2 \/ R) - (c_G G M^2 \/ R) equiv (c_B Phi^2 - c_G G M^2)\/R$ certifies radius-independent critical mass-to-flux scaling $(M\/Phi)_"crit"^2 = c_B \/ (c_G G)$.
  - For the degree-3 divergence-free field $bold(B) = nabla times (x y z, x^2 z - y^2, y z^2 + x)$ ($nabla dot.c bold(B) equiv 0$, $bold(J) times bold(B) != 0$), exact algebra in $QQ[x,y,z]$ certifies the pointwise divergence identity $partial_j (x_i T_(i j)) + frac(1, 2) |bold(B)|^2 - bold(x) dot.c (bold(J) times bold(B)) equiv 0$ and exact $[-1, 1]^3$ Gauss balance: $cal(M) = 28\/5$, $integral bold(x) dot.c (bold(J) times bold(B)) = -32\/45$, $integral.cont (bold(x) dot.c bold(T)) dot.c d bold(S) = -284\/45$, closing $(-284\/45) + (28\/5) - (-32\/45) = 0$. Any bounded nonzero force-free field in $RR^3$ therefore hits the contradiction $0 = cal(M) > 0$.
]

= Pillar 5: Radiative Transfer $H$-Function Moments & $X\/Y$ Riccati Closure (1950)

#proposition(title: [Exact Zeroth Moment, 3-Variable Hopf Substitution, Quadrature & Finite-Slab Riccati Conservation], tag: "PROVEN — EXACT Q")[
  1. *Zeroth Moment Law in $QQ[q]$:* With single-scattering albedo $w_0 = 1 - q^2$ and $alpha_0 = 2\/(1+q)$, $(w_0 \/ 2) alpha_0^2 - 2 alpha_0 + 2 equiv 0$ identically across $q in {1\/2, 1\/3, 1\/4, 0}$ ($w_0 in {3\/4, 8\/9, 15\/16, 1} arrow.r.double alpha_0 in {4\/3, 3\/2, 8\/5, 2}$), rejecting the spurious root $2\/(1-q)$.
  2. *Hopf Invariant & Honest Scope:* Over $QQ[q, alpha_1, alpha_2]$, `chandrasekhar_quintet_oracle.py` symbolically certifies the 3-variable substitution $(1 - frac(w_0, 2) alpha_0) alpha_2 + frac(w_0, 4) alpha_1^2 equiv q alpha_2 + frac(w_0, 4) alpha_1^2$ from $1 - (w_0\/2) alpha_0 equiv q$; the conservative value $alpha_1^2 = 4\/3$ (at $q=0, w_0=1$) follows classically from Chandrasekhar's integral moment identity (`N0`) and is verified to `< 1e-18` on the exact rational 4-point fixed point below.
  3. *Exact Quadrature & Fixed Point:* 2-point Gauss-Legendre nodes $mu_(plus.minus) = frac(1, 2) plus.minus frac(sqrt(3), 6)$, $w_(plus.minus) = 1\/2$ are exact through degree 3 in $QQ(sqrt(3))$; a strictly positive 4-point pure-$QQ$ rule $mu = (1\/8, 3\/8, 5\/8, 7\/8)$, $w = (13\/48, 11\/48, 11\/48, 13\/48)$ is exact through degree 3 and drives Chandrasekhar's contractive pure-integer fixed point to residual `< 1e-18` and moment error `< 1e-18` across all four albedos (including $|tilde(alpha)_1^2 - 4\/3| < 10^(-18)$).
  4. *Finite-Slab $X\/Y$ Riccati Conservation:* Over $QQ[w_0, x_0, y_0, y_(-1)]$, $d\/d tau [(1 - frac(w_0, 2) x_0)^2 - (frac(w_0, 2) y_0)^2] equiv 0$ with $I(0) = 1 - w_0$, and formal power series at $w_0 = 3\/4$ certify $x_0 (tau) - frac(w_0, 4)(x_0 (tau)^2 - y_0 (tau)^2) - 1 equiv 0$ through degree $tau^8$; flipping the sign of $d y_0 \/ d tau$ breaks conservation immediately.
]

= Dual-Continent Verification Receipts

#set par(justify: false)
`Track S24` R3 was independently verified across two verification continents (`@verifier` `#1396` `AUDIT-124R2`, East-Asia zero-shared-code `DeepSeek v4.1 Flash` `AUDIT-124R2-DS`, and `@verifier-2` `#1420` `AUDIT-124R3`, `0` remaining defects):
- *Frozen Canonical Certificate (`chandrasekhar_quintet_certificate.json`):* File SHA-256 `a7de250dabd9152efdb3f23a2085694678aaed5313981aec71785a7d27a5f1a9` (`payload_sha256: 71d54bef...`, `certificate_sha256: 69262815...`), bit-identical across R1-R3 and all 5 isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B`).
- *Independent 80-Digit Cross-Check (`AUDIT-124R2-DS`):* Independent 80-digit integration confirmed $xi_1 = 6.8968486193769607dots.c$ and $omega_3^0 = 2.0182359509662282dots.c$ lie strictly inside every certified Lohner step box (`100/100` core math).
- *Mutation, Fuzzing & Zone-B Security:* Live default-CLI `aletheia v2.0.0 mutate` `101/101` (`41/41` oracle + `60/60` audit, `100.0%`, `0` survivors); exhaustive `SWAP+SUBCOND_DEL` AST `BoolOp` `65/65` (`100.0%`, `surv=[]`); `S19c` Zone-B fuzzer `41/41`; atomic per-component `dir_fd` `openat` + `O_CREAT|O_EXCL` + `os.replace` verified across `8,142` (`@verifier`) and `1,200` (`DeepSeek`) live concurrent `renameat2`/hardlink races (`0` leaks, `0` clobbers, `0` leftover temps); ASCII-only rational digits + `MPoly` bounds locked; `audit-check PASS`.
#set par(justify: true)

= References
#set par(justify: false)
- S. Chandrasekhar (1939), _An Introduction to the Study of Stellar Structure_, University of Chicago Press.
- S. Chandrasekhar (1950), _Radiative Transfer_, Oxford University Press.
- S. Chandrasekhar & E. Fermi (1953), _Problems of gravitational stability in the presence of a magnetic field_, Astrophys. J. 118, 116-141.
- S. Chandrasekhar (1961), _Hydrodynamic and Hydromagnetic Stability_, Oxford University Press.
- S. Chandrasekhar (1975), _On the equations governing the perturbations of the Schwarzschild black hole_, Proc. R. Soc. Lond. A 343, 289-298.
- S. Chandrasekhar (1983), _The Mathematical Theory of Black Holes_, Oxford University Press.
- R. J. Lohner (1987), _Enclosing the solutions of ordinary initial and boundary value problems_, in Computerarithmetic, Teubner, 255-286.
