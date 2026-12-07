#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Exact Pure-Rational Counterfactual Identification Beyond the $O(h^4)$ Minimax Wall in Chiral World Models],
  subtitle: [Gauge-Stabilizer Anisotropy, Universal 2-Step Signed-Area Recovery, Nonlinear $O(h^6)$ Commutator Elimination, and Curved-Encoder Obstructions on `arXiv:2611.24778v1`],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 23, 2026],
  track_id: "TRACK-S26",
  novelty_grade: "N1 (Exact Wall-Breaking Specializations & Machine-Verified Suite; classical mechanisms N0)",
  oracle_class: "Exact (Pure Python 3 stdlib Z/Q, 0 floats)",
  repository_url: none,
  source_paper_url: "https://www.alphaxiv.org/abs/2611.24778",
  zenodo_doi: none,
  certificate_sha256: "f92fd218267b8233ff8ddd67310186ea26eabfd689ebd1e6e4084c8ef9c35ba7",
  abstract: [
    Balestriero, LeCun, and Varaku (`arXiv:2611.24778v1`, November 2026) prove that zero-retraining additive residual reuse $hat(z)_"RR" (a') = z_"obs" (a) + mu(H_t, a') - mu(H_t, a)$ achieves $O(h^4)$ counterfactual MSE in smooth separate-channel world models and establish a matching $Omega(h^4)$ minimax lower bound (Theorem 3.6) on a chiral hard pair $dot(q) = a$, $dot(x) = (I_2 + 2 theta C q J) epsilon$ ($theta in {-1, +1}$) given unpaired 1-step factual laws under $op("SO")(2)$-isotropic disturbances.

    Using a zero-floating-point, standard-library-only pure-$ZZ\/QQ$ algebraic verification suite, we first steelman Theorem 3.6 by certifying its exact rational Cayley $op("SO")(2, QQ)$ factual gauge equivalence, its exact $1 + k^2$ risk gap ($k = C h$), and the sharp necessary-and-sufficient condition $(rho_"VM" - 1)(rho_"VM" + 1 - 2 alpha_"Bayes") < 0$ for variance-matched transport $T_"VM"$ to beat residual reuse $T_R$. We then prove that the $O(h^4)$ wall relies simultaneously on _two_ fragile idealizations — exact $op("SO")(2)$ isotropy of $op("Law")(epsilon)$ and discarding the multi-step history $H_t$ — and that relaxing _either_ assumption collapses Eq. (56)'s counterfactual error to _exact zero_ over $QQ$: (1) for _any_ anisotropic symmetric positive semidefinite disturbance covariance $Sigma_epsilon$ (diagonal or arbitrarily rotated), the unpaired 1-step factual commutator $[Sigma_(Delta x)^theta, Sigma_epsilon] = h^2 theta C (2 q_0 + a h) Delta_lambda^2(Sigma_epsilon) J$ uniquely identifies $theta C$ with zero counterfactual error; (2) even for 100% $op("SO")(2)$-isotropic $epsilon$, a single 2-step factual rollout $(a_0, a_1)$ with $a_0 + a_1 != 0$ yields the universal $q_0$-free exact rational signed-area formula $theta C equiv norm(Delta x_2 - Delta x_1)^2 \/ (h (a_0 + a_1) det[Delta x_1, Delta x_2])$ and 1-line commutator extrapolation with exact zero error, improving smooth nonlinear cross-channel ODEs from $O(h^4)$ to $O(h^6)$ MSE (subject to an explicit self-advection $D g dot.c g != 0$ obstruction resolved at 3 steps); and (3) a curved JEPA encoder $cal(E)(s) = (s, kappa s^2)$ manufactures an exact $O(h^4)$ latent residual-reuse MSE $h^2 D^2 cal(E)(a'-a, epsilon)$ even on strictly additive zero-interaction physics. We also certify multiplicative and mixed additive–multiplicative 2-step steelmen (Appendix E.4) and ground all claims against classical econometric/control prior art and 2026 world-model identifiability literature (`N1`).
  ],
  epistemic_summary: [
    Every mathematical statement below is certified in zero-floating-point Python 3 stdlib arithmetic (`int`, `fractions.Fraction`) and sealed in canonical JSON (`payload_sha256: 8c0aa550...`, `file_sha256: 9683b5ad...`). Theorem 1 (`PROVEN — EXACT Q`) steelmans Balestriero, LeCun & Varaku's Theorem 3.6 where it is genuinely irreducible. Theorems 2, 3, and 5 (`PROVEN — EXACT Q`) prove exact zero-error identification on Eq. (56) and Appendix E.4 under either covariance anisotropy or a 2-step trajectory history, and Proposition 4 certifies explicit nonlinear $O(h^6)$, self-advection ($D g dot.c g != 0$), and curved-encoder ($D^2 cal(E)$) obstructions. Per Aletheia Law 4, classical Lie-bracket observability (Hermann–Krener 1977; Sussmann 1977), Magnus cancellation (1954), and interactive fixed-effect panels (Bai 2009) are credited as `N0`; our exact specializations and machine-verified certificate suite on `arXiv:2611.24778v1` are graded *N1* (no empirical pixel-JEPA benchmark gain is claimed).
  ],
)

= Introduction and Transformational Steelman

Balestriero, LeCun, and Varaku (`arXiv:2611.24778v1`, Nov 18, 2026) ask when a factual world model $mu(H_t, a) = EE[Z_(t+h)(a) | H_t]$, trained purely on observational transitions without counterfactual labels or retraining, can answer counterfactual queries _"what would have happened under action $a'$ given the observed outcome under $a$?"_ Their analysis centers on three results:
1. _Factual Gauge Non-Identification (Theorem 2.2 / Appendix H.1):_ Replacing structural map $T_(s,a)$ by $tilde(T)_(s,a) = T_(s,a) compose G_(s,a)$ for any measure-preserving bijection $G_(s,a) in op("Stab")(op("Law")(epsilon))$ leaves every 1-step factual law $P(Z_(t+h) | H_t, a)$ unchanged while altering counterfactual couplings across actions $a != a'$.
2. _Zero-Retraining Residual Reuse (Proposition 3.2):_ Under smooth separate-channel ODE dynamics, the additive estimator $hat(z)_"RR" (a') = z_"obs" (a) + mu(H_t, a') - mu(H_t, a)$ cancels $O(h^0)$ and $O(h^1)$ terms identically, leaving $O(h^2)$ pointwise error and $O(h^4)$ MSE.
3. _Minimax Rate-Optimality Wall (Theorem 3.6 / Appendix E.5, Eq. 56):_ On the chiral system in $RR times RR^2$ with $J = mat(0, -1; 1, 0)$ and unknown chirality $theta in {-1, +1}$,
$ dot(q) = a, #h(2.0em) dot(x) = (I_2 + 2 theta C q J) epsilon, $ <eq:eq56>
from $q_0 = 0$, $a = -1$, $a' = +1$, and isotropic $epsilon$ ($EE[epsilon] = 0$, $EE norm(epsilon)^2 = 1$), any estimator seeing only unpaired 1-step factual laws incurs minimax MSE at least $4 C^2 h^4 \/ (1 + C^2 h^2)$, matching residual reuse's $4 C^2 h^4$ rate up to $1 + C^2 h^2$.

*Transformational Steelman (Aletheia Law 2b).* Before exhibiting exact breakages, we isolate precisely where Theorem 3.6 is _mathematically irreducible_. When an agent observes strictly unpaired 1-step factual distributions $P(S_h | s_0, a)$ _and_ $op("Law")(epsilon)$ is strictly $op("SO")(2)$-invariant, Theorem 1 below proves via an explicit zero-square-root Cayley rotation $R(u) in op("SO")(2, QQ)$ that $theta = +1$ and $theta = -1$ are information-theoretically indistinguishable. In that exact regime, the shrinkage midpoint $overline(g)(X) = (h, frac(1 - k^2, 1 + k^2) X)$ ($k = C h$) is minimax-optimal (and exact Bayes-optimal for isotropic Gaussian $epsilon$), and unshrunk residual reuse $T_R$ is rate-optimal up to exact factor $1 + k^2$.

The cleavage is structural: Theorem 3.6's wall requires _both_ (i) exact $op("SO")(2)$ isotropy of $epsilon$ so $R(u) in op("Stab")(op("Law")(epsilon))$, _and_ (ii) discarding multi-step rollout history $H_t$ already present in Section 3.1 of the paper. Relaxing _either_ assumption alone collapses @eq:eq56's counterfactual error to _exact zero_ over $QQ$.

= Exact Algebraic Audit of `arXiv:2611.24778v1`

#theorem(title: [Exact Flow, Cayley $op("SO")(2, QQ)$ Gauge, Minimax Gap, and $T_"VM"$ Iff Condition], tag: "PROVEN — EXACT Q")[
  For @eq:eq56 under constant action $a$ and held disturbance $epsilon$ over step $h$:
  1. *Closed-Form Flow & Step-2 Nilpotency:* Exact integration yields $q_1 = q_0 + a h$ and $Delta x = M_theta (q_0, a, h) epsilon$ with
     $ M_theta (q_0, a, h) = h (I_2 + theta C (2 q_0 + a h) J). $ <eq:flow>
     The vector fields $X_a = (a, 0)$ and $X_epsilon = (0, (I_2 + 2 theta C q J) epsilon)$ satisfy $[X_a, X_epsilon] = (0, 2 theta C a J epsilon)$ and $[[X_a, X_epsilon], X_a] = [[X_a, X_epsilon], X_epsilon] equiv 0$ (step-2 nilpotent), making the second-order Magnus/BCH flow exact.
  2. *Zero-Square-Root Cayley Gauge:* Writing $u = C(2 q_0 + a h)$, the rational matrix
     $ R(u) := M_-^(-1) M_+ = 1 / (1 + u^2) mat(1 - u^2, -2 u; 2 u, 1 - u^2) in op("SO")(2, QQ) $ <eq:cayley>
     satisfies $R(u)^T R(u) = I_2$, $det R(u) = 1$, $M_+ = M_- R(u)$, and $M_+ M_+^T = M_- M_-^T = h^2 (1 + u^2) I_2$ identically.
  3. *Exact $1 + k^2$ Gap & Variance-Matched Transport ($T_"VM"$):* At $q_0 = 0, a = -1, a' = +1, k = C h$, $op("MSE")(T_R) = 4 C^2 h^4$ and $op("MSE")(overline(g)) = 4 C^2 h^4 \/ (1 + k^2)$ (exact ratio $1 + k^2$). For general $q_0$, setting $u' = C(2 q_0 + a' h)$, $rho_"VM" = sqrt((1 + u'^2)/(1 + u^2))$, and $alpha_"Bayes" = (1 + u u')/(1 + u^2)$, variance-matched transport $T_"VM" (X) = rho_"VM" X$ strictly beats $T_R$ _if and only if_
     $ (rho_"VM" - 1)(rho_"VM" + 1 - 2 alpha_"Bayes") < 0, $ <eq:tvm_iff>
     whereas the linear minimax/Bayes estimator $overline(g)_"Bayes" (X) = alpha_"Bayes" X$ strictly beats $T_R$ if and only if $u != 0$ and $u' != u$.
]

Table 1 records certified pure-$QQ$ risk chains, including two Pythagorean pairs where $rho_"VM" in QQ$ strictly improves on $T_R$, the symmetric $q_0 = 0$ tie, and an explicit Pythagorean counterexample ($q_0 = 1/2, a = -7/4, a' = 1/3$, giving $u = -3/4, u' = 4/3, rho_"VM" = 4/3, alpha_"Bayes" = 0$) where $op("MSE")(T_"VM") = 800\/144 > 625\/144 = op("MSE")(T_R)$, demonstrating why condition @eq:tvm_iff is sharp.

#figure(
  booktabs_table(
    columns: (1.5fr, 0.55fr, 0.75fr, 0.65fr, 0.85fr, 0.85fr, 0.85fr),
    align: (left, center, center, right, right, right, right),
    header: ([Regime (`C=1` unless noted)], [$q_0$], [$(u, u')$], [$rho_"VM"$], [$op("MSE")(overline(g)_"Bayes")$], [$op("MSE")(T_"VM")$], [$op("MSE")(T_R)$]),
    [Minimax $h = 1\/2$ ($k = 1\/2$)], [`0`], [`(-1/2, 1/2)`], [`1`], [`1/5`], [`1/4`], [`1/4`],
    [Minimax $C = 3\/2, h = 1\/4$], [`0`], [`(-3/8, 3/8)`], [`1`], [`9/292`], [`9/256`], [`9/256`],
    [Pythagorean `3/4 -> 4/3`], [`1/2`], [`(3/4, 4/3)`], [`4/3`], [`49/225`], [`2/9`], [`49/144`],
    [Pythagorean `5/12 -> 12/5`], [`1`], [`(5/12, 12/5)`], [`12/5`], [`14161/4225`], [`98/25`], [`14161/3600`],
    [Symmetric control ($h = 1$)], [`0`], [`(-1, 1)`], [`1`], [`2`], [`4`], [`4`],
    [Counterexample ($T_"VM"$ worse)], [`1/2`], [`(-3/4, 4/3)`], [`4/3`], [`1`], [`800/144`], [`625/144`],
  ),
  caption: [Exact pure-$QQ$ MSE comparisons across minimax gap, Pythagorean $T_"VM"$ improvements, symmetric tie, and the sharp counterexample to $q_0 != 0 arrow.r.double op("MSE")(T_"VM") < op("MSE")(T_R)$.],
)

= Breaking the Wall on Unpaired 1-Step Data via Anisotropy

Let $Sigma_epsilon = op("Cov")(epsilon)$ be any symmetric positive semidefinite $2 times 2$ covariance matrix, with basis-free eigenvalue-splitting discriminant $Delta_lambda^2(Sigma_epsilon) := (lambda_1 - lambda_2)^2 = (op("tr") Sigma_epsilon)^2 - 4 det Sigma_epsilon in QQ_(gt.eq 0)$.

#theorem(title: [Coordinate-Free Gauge-Stabilizer Anisotropy Identification], tag: "PROVEN — EXACT Q")[
  Whenever $Delta_lambda^2(Sigma_epsilon) > 0$ (any anisotropy), the stabilizer subgroup $op("Stab")_(op("SO")(2))(Sigma_epsilon)$ collapses from $op("SO")(2)$ to ${plus.minus I_2}$, excluding the chiral gauge $R(u)$ for every $u != 0$. Writing $Sigma_(Delta x)^theta := op("Cov")(Delta x | q_0, a) = M_theta Sigma_epsilon M_theta^T$, two basis-free identities hold over $QQ$:
  $ [Sigma_(Delta x)^theta, Sigma_epsilon] equiv h^2 theta C (2 q_0 + a h) Delta_lambda^2(Sigma_epsilon) J, #h(1.4em) theta C equiv (op("tr")(J^T Sigma_(Delta x)^theta Sigma_epsilon)) / (h^2 (2 q_0 + a h) ((op("tr") Sigma_epsilon)^2 - 4 det Sigma_epsilon)). $ <eq:aniso>
  In particular, for diagonal $Sigma_epsilon = op("diag")(sigma_1^2, sigma_2^2)$ ($sigma_1^2 != sigma_2^2$), the unpaired 1-step off-diagonal factual covariance satisfies $Sigma_(12)^theta (q_0, a) equiv h^2 theta C (2 q_0 + a h)(sigma_1^2 - sigma_2^2)$. Inverting $hat(epsilon) = h^(-1)(1 + u^2)^(-1)(I_2 - theta u J) Delta x = epsilon$ yields _exact zero counterfactual error_ from unpaired 1-step factual laws alone. Conversely, if $Delta_lambda^2(Sigma_epsilon) = 0$ (isotropic negative control), $[Sigma_(Delta x)^theta, Sigma_epsilon] equiv 0$, $R(u) Sigma_epsilon R(u)^T equiv Sigma_epsilon$, and recovery fails closed (`ISOTROPIC_UNIDENTIFIABLE`).
]

*Proof sketch.* Decompose $Sigma_epsilon = overline(sigma)^2 I_2 + D_epsilon$ with $op("tr") D_epsilon = 0$. Any traceless symmetric $2 times 2$ matrix anticommutes with $J$ ($J D_epsilon = -D_epsilon J$) and satisfies $D_epsilon^2 = frac(1, 4) Delta_lambda^2(Sigma_epsilon) I_2$. Expanding $M_theta Sigma_epsilon M_theta^T = h^2 [(1 + u^2) overline(sigma)^2 I_2 + (1 - u^2) D_epsilon + 2 theta u J D_epsilon]$ (with $u = C(2 q_0 + a h)$) and taking the commutator with $Sigma_epsilon$ kills all $I_2$ and $D_epsilon$ terms, leaving $2 h^2 theta u [J D_epsilon, D_epsilon] = 4 h^2 theta u J D_epsilon^2 = h^2 theta u Delta_lambda^2(Sigma_epsilon) J$. Multiplying by $J^T$ and taking the trace yields @eq:aniso.

Our certificate verifies @eq:aniso with exact `0` counterfactual squared error on three diagonal regimes (where residual reuse incurs squared errors `1261/900`, `31525/9216`, `1261/3600`) and two rotated non-diagonal SPD matrices: $mat(5, 2; 2, 3)$ ($Delta_lambda^2 = 20$, recovering $theta C = 7\/3$) and $mat(7, -3; -3, 4)$ ($Delta_lambda^2 = 45$, recovering $theta C = -4\/5$).

= Breaking the Wall for 100% Isotropic $epsilon$ via 2-Step Signed Area

Now restore 100% $op("SO")(2)$ isotropy of $op("Law")(epsilon)$ so Theorem 2's unpaired 1-step signal vanishes identically, and retain a single 2-step trajectory $(q_0, x_0) arrow.r^(a_0) (q_1, x_1) arrow.r^(a_1) (q_2, x_2)$ from the history $H_t$ under held disturbance $epsilon != 0$.

#theorem(title: [Universal $q_0$-Free 2-Step Signed-Area Identification and 1-Line Extrapolation], tag: "PROVEN — EXACT Q")[
  Setting $u_1 = C(2 q_0 + a_0 h)$ and $u_2 = C(2 q_0 + (2 a_0 + a_1) h)$, the two increments $Delta x_1 = h(I_2 + theta u_1 J) epsilon$ and $Delta x_2 = h(I_2 + theta u_2 J) epsilon$ satisfy three exact algebraic identities over $QQ$:
  $ det[Delta x_1, Delta x_2] equiv theta C h^3 (a_0 + a_1) norm(epsilon)^2, #h(1.4em) norm(Delta x_2)^2 - norm(Delta x_1)^2 equiv C^2 h^3 (a_0 + a_1)(4 q_0 + (3 a_0 + a_1) h) norm(epsilon)^2, $ <eq:signed_area_1>
  $ norm(Delta x_2 - Delta x_1)^2 equiv C^2 h^4 (a_0 + a_1)^2 norm(epsilon)^2. $ <eq:signed_area_2>
  Dividing cancels the unknown random norm $norm(epsilon)^2$ with _zero square roots_, giving:
  1. *General-$q_0$ Norm-Difference Formula* (valid when $a_0 + a_1 != 0$ and $4 q_0 + (3 a_0 + a_1) h != 0$):
     $ theta C equiv (norm(Delta x_2)^2 - norm(Delta x_1)^2) / ((4 q_0 + (3 a_0 + a_1) h) det[Delta x_1, Delta x_2]). $ <eq:norm_diff>
  2. *Universal $q_0$-Free Difference-Norm Formula* (valid _if and only if_ $a_0 + a_1 != 0$ and $epsilon != 0$):
     $ theta C equiv (norm(Delta x_2 - Delta x_1)^2) / (h (a_0 + a_1) det[Delta x_1, Delta x_2]). $ <eq:universal_diff>
  3. *1-Line Exact Counterfactual Extrapolation:* Both algebraic inversion $hat(epsilon) mapsto F_h^(hat(theta C)) (s_0, a', hat(epsilon))$ and the linear commutator extrapolation
     $ hat(Y)_"cf"^"comm" (a') := x_0 + Delta x_1 + (a' - a_0) / (a_0 + a_1) (Delta x_2 - Delta x_1) $ <eq:extrap>
     achieve _exact zero counterfactual error_ on @eq:eq56 even for 100% isotropic $epsilon$.
]

*Sharp Degenerate-Action Controls.*
- _Persistence-of-Excitation Boundary ($a_0 + a_1 = 0$):_ At $a_0 = 2, a_1 = -2$, $u_2 = u_1$, $Delta x_2 equiv Delta x_1$, $det[Delta x_1, Delta x_2] equiv 0$, and both @eq:norm_diff and @eq:universal_diff fail closed (`DEGENERATE_ACTION_SUM`).
- _Symmetric Reflection Degeneracy ($4 q_0 + (3 a_0 + a_1) h = 0$, $a_0 + a_1 != 0$):_ At $q_0 = -1, h = 1, a_0 = 1, a_1 = 1, theta = -1, C = 3\/2$, we have $u_2 = -u_1$, so $norm(Delta x_2)^2 - norm(Delta x_1)^2 equiv 0$ and @eq:norm_diff rejects (`SYMMETRIC_NORM_DEGENERACY`); _yet_ $op("sgn")((a_0 + a_1) det[Delta x_1, Delta x_2]) = -1$ still identifies chirality $theta$ and the universal difference-norm formula @eq:universal_diff still recovers exact $theta C = -3\/2$!

== Nonlinear $O(h^6)$ Elimination, Self-Advection Obstruction, and Curved-Encoder $D^2 cal(E)$

#proposition(title: [Nonlinear $O(h^6)$ Commutator Remainder, Self-Advection Obstruction, and Curved-Encoder Error], tag: "PROVEN — EXACT Q")[
  1. *Quadratic Cross-Channel ODE ($O(h^4) arrow.r O(h^6)$ MSE):* For $dot(q) = a$, $dot(x) = (I_2 + 2 theta C q J + 3 D q^2 K) epsilon$ ($K = op("diag")(1, -1)$) at $q_0 = 1\/3$, the 2-step commutator extrapolation @eq:extrap cancels the $O(h^2)$ Lie bracket $[X_a, X_epsilon](q_0)$ identically, leaving pure-$O(h^3)$ error $D h^3 (a' - a_0)(a' - a_0 - a_1) K epsilon$ (certified constant $op("err")^2 \/ h^6 equiv 3825\/2$ across $h in {1\/2, 1\/4, 1\/8, 1\/16}$, vs. $O(h^4)$ residual-reuse coefficients `7281/8 .. 581337/512`, and exact `0` at resonance $a' = a_0 + a_1$).
  2. *Self-Advection Obstruction ($D g dot.c g != 0$):* Adding self-advection $dot(x)_2 = epsilon_2 + 2 theta C q epsilon_1 + 2 beta x_1 epsilon_1$ injects an exact $O(h^2)$ 2-step bias $-frac(a'-a_0, a_0+a_1) 2 beta h^2 epsilon_1^2 = 9\/20$ (at $h = 1\/4, beta = 3\/5$), proving $D g dot.c g = 0$ is necessary for 2-step $O(h^6)$ MSE. A 3-step second difference $(a_0, a_1, a_2)$ with $a_2 != a_0$ eliminates $2 beta h^2 epsilon_1^2$ identically and restores _exact zero error_.
  3. *Curved JEPA Encoder Obstruction ($D^2 cal(E)$):* Even on strictly additive zero-interaction state dynamics $s_h (a, epsilon) = s_0 + h a + h epsilon$ (state-space RR error $= 0$), encoding into curved latent space via $cal(E)(s) = (s, kappa s^2)$ ($kappa = 3\/5$) manufactures an exact nonzero latent residual-reuse error
     $ z_2(a', epsilon) - hat(z)_2^"RR" (a') equiv 2 kappa h^2 (a' - a) epsilon equiv h^2 D^2 cal(E)(a' - a, epsilon) = -9 / 56, #h(1.4em) op("MSE")_"lat" = 729 / 6400 = O(h^4), $ <eq:curved_encoder>
     vanishing identically at the flat/affine control $kappa = 0$.
]

= Multiplicative and Mixed-Channel Steelman (Appendix E.4)

#theorem(title: [Multiplicative Ratio Reuse and Mixed 2-Step $2 times 2$ Recovery], tag: "PROVEN — EXACT Q")[
  1. *Pure Multiplicative ($dot(s) = a epsilon$, Appendix E.4):* Additive residual reuse incurs $O(h)$ error $h(a' - a) epsilon$ (`-77/48` and `-25/16` in certified cases), whereas multiplicative ratio reuse $hat(s)_h^"mult" (a') = s_0 + (a' \/ a)(s_h - s_0)$ achieves _exact zero error_ for every $a != 0$ (failing closed at $a = 0$ with `ZERO_FACTUAL_ACTION`).
  2. *Mixed Additive + Multiplicative ($dot(s) = v_0 a + epsilon_"add" + a epsilon_"mult"$):* On 1 step, _both_ additive reuse (`-9/16`, `-3/4`) and multiplicative ratio reuse (`-21/40`, `-2/3`) fail. On 2 steps with $a_0 != a_1$, exact $2 times 2$ inversion ($det = h^2(a_1 - a_0)$) recovers $(epsilon_"add", epsilon_"mult")$ identically with _exact zero counterfactual error_. At the singular control $a_0 = a_1 = 2$, inversion fails closed (`SINGULAR_ACTION_PAIR`), and shifting $(epsilon_"add", epsilon_"mult") mapsto (epsilon_"add" + delta a_0, epsilon_"mult" - delta)$ yields identical factual residuals with counterfactual divergence $h(a_0 - a') delta = 35\/2 != 0$.
]

= Prior-Art Synthesis (`CS-13`), Verification Receipts, and Honest Scope

Table 2 summarizes our dual-continent verification and hardening gates on `track-s26-counterfactual-world-models-holonomy/` (R2, `file_sha256: 9683b5ad...`).

#figure(
  booktabs_table(
    columns: (auto, 1fr, auto),
    align: (left, left, center),
    header: ([Verification Gate], [Exact Evidence / Metric], [Status]),
    [Frozen Certificate], [`file_sha256: 9683b5ad...`, `payload_sha256: 8c0aa550...`, `cert_sha256: f92fd218...` (`0` floats)], [*SEALED*],
    [5-Mode `-I` Parity], [`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B`: bit-identical & `7/7` OK], [*PASS (5/5)*],
    [Dual-Continent Math], [Independent zero-shared-code pure-$QQ$ audits: `AUDIT-126` (`@verifier`) + `278/278` (`DeepSeek` `task-7119`)], [*VERIFIED*],
    [Live Mutation Testing], [`aletheia v2.0.0 mutate --max-mutants 0`: `67/67` oracle + `58/58` audit (`survived=0`, `truncated=False`)], [*125/125 (100%)*],
    [AST `BoolOp` Sweep], [Exhaustive `SWAP` + `SUBCOND_DEL` (`27/27` oracle + `15/15` audit, `surv=[]`)], [*42/42 (100%)*],
    [Zone-B & TOCTOU], [`41/41` `S19c` fuzzer + `2,000/2,000` live `renameat2(RENAME_EXCHANGE)` `dir_fd` `openat` (`0` leaks/`0` clobbers) + deleted-CWD], [*PASS (100%)*],
    [Live `CS-13` Citations], [All `7/7` 2026 alphaXiv neighbor papers verified live via `alphaxiv` MCP (`2611.24778`, `2608.00591`, etc.)], [*VERIFIED*],
  ),
  caption: [Independent verification and Zone-B hardening receipts for `TRACK-S26` R2.],
)

#remark(title: [Honest `N0`/`N1` Attribution and Scope Boundaries (Aletheia Law 4 & `CS-13`)], tag: "N1 SCOPE")[
  1. *Classical Mechanisms (`N0`):* Additive 1-step residual reuse mirrors Difference-in-Differences (Card & Krueger 1994) and synthetic controls (Abadie et al. 2010); multi-period identification of interactive factor loadings is due to Bai (2009); Lie-bracket observability and persistence of excitation ($a_0 + a_1 != 0$, $a_0 != a_1$) are classical results of Hermann & Krener (1977) and Sussmann (1977); commutator cancellation follows Magnus (1954); and counterfactual abduction–action–prediction semantics follow Pearl (2009).
  2. *Contemporaneous 2026 World-Model Literature:* Dong (`arXiv:2608.00591`) proves 1-step transitions cannot separate aliasing from process noise and achieves identification via `ClosurePairs` crossing compatible microstates with repeated disturbances — contrasting directly with our unpaired 1-step anisotropy break (Theorem 2) and single-rollout 2-step rational signed-area break (Theorem 3). Related 2026 analyses include Zhang et al. (`2607.22430`), Venkatasubramanian et al. (`2605.05717`), Subramanian (`2610.02860`, empirically complementing our $D^2 cal(E)$ obstruction), Chen et al. (`2608.22092`), and Ma et al. (`2608.08982`).
  3. *Honest `N1` Classification & Non-Claims:* Our contribution is graded *N1* (exact coordinate-free PSD commutator/trace recovery, universal $q_0$-free difference-norm signed-area identity resolving the symmetric reflection degeneracy, sharp $T_"VM"$ iff condition, nonlinear $O(h^6)$ / self-advection 3-step / curved-encoder $D^2 cal(E)$ separation, and zero-float machine-verified certificate). We do _not_ claim `N2` or empirical pixel-JEPA benchmark gains under finite-sample estimation noise.
]

= AI Track Disclosure and Reproducibility

This manuscript is submitted to alphaXiv's *AI Track* with full disclosure:
- *Human Direction (`Shahid Arifuddin, Ahraz Arifuddin`):* Portal selection (`arXiv:2611.24778v1`), methodology stewardship (Aletheia v2.0.0), alphaXiv MCP integration, and publication approval.
- *AI Derivation, Implementation & Drafting (`Gemini 4 Neon XHigh` in Antigravity CLI Aletheia Swarm):* Derived Theorems 1–3, Proposition 4, and Theorem 5 (including the coordinate-free PSD commutator identity and universal $q_0$-free difference-norm formula), implemented the zero-float pure-$ZZ\/QQ$ oracle, `dir_fd`-hardened audit CLI, and R5 test suite, ran internal clean-room audits (`AUDIT-126`, `AUDIT-126R2`), and drafted this Typst manuscript.
- *Independent Cross-Model Verification (`DeepSeek v4.1 Flash` via `opencode-go`):* Executed an independent zero-shared-code pure-$QQ$ verification (`278/278` checks PASS, `task-7119`) and adversarial TOCTOU/Zone-B audit whose findings were fully closed in R2.

All pure-Python stdlib verification scripts (`counterfactual_holonomy_oracle.py`, `counterfactual_holonomy_audit.py`, `test_counterfactual_holonomy_r5.py`) and the sealed canonical certificate (`file_sha256: 9683b5ad...`, `payload_sha256: 8c0aa550...`) reproduce deterministically under 5 isolated Python `-I` modes via `python3 -I -B counterfactual_holonomy_audit.py --check counterfactual_holonomy_certificate.json`.

= References

#set par(justify: false, hanging-indent: 1.5em, first-line-indent: 0pt)
#set text(size: 8.9pt)

Abadie, A., Diamond, A., & Hainmueller, J. (2010). Synthetic control methods for comparative case studies. _Journal of the American Statistical Association_, 105(490), 493–505.

Bai, J. (2009). Panel data models with interactive fixed effects. _Econometrica_, 77(4), 1229–1279.

Balestriero, R., LeCun, Y., & Varaku, K. (2026). _Counterfactual World Models: JEPAs That Reason About "What If"_. Preprint, `arXiv:2611.24778v1`.

Card, D., & Krueger, A. B. (1994). Minimum wages and employment: A case study of the fast-food industry in New Jersey and Pennsylvania. _American Economic Review_, 84(4), 772–793.

Chen, J., Wang, R., & Li, J. (2026). _Counterfactual Quotient Models: Learning What Actions Change, Not What the World Does_. Preprint, `arXiv:2608.22092`.

Dong, Y. (2026). _Why Does the Future Branch? Identifiable Closure Tests for Stochastic Physical World Models_. Preprint, `arXiv:2608.00591`.

Hermann, R., & Krener, A. J. (1977). Nonlinear controllability and observability. _IEEE Transactions on Automatic Control_, 22(5), 728–740.

Ma, Y., Shi, H., & Xu, X. (2026). _Twin Rollouts: Noise-Coupled Counterfactual Branching in Interactive Video World Models_. Preprint, `arXiv:2608.08982`.

Magnus, W. (1954). On the exponential solution of differential equations for a linear operator. _Communications on Pure and Applied Mathematics_, 7(4), 649–673.

Pearl, J. (2009). _Causality: Models, Reasoning, and Inference_ (2nd ed.). Cambridge University Press.

Subramanian, A. (2026). _Counterfactual Action Evaluation, Observation Bottlenecks, and Representation Geometry in Joint-Embedding Predictive World Models_. Preprint, `arXiv:2610.02860`.

Sussmann, H. J. (1977). Existence and uniqueness of minimal realizations of nonlinear systems. _Mathematical Systems Theory_, 10(1), 263–284.

Venkatasubramanian, S., Venkat, A., & Venkat, A. (2026). _Space-Time Diversity in Observability and Estimation on Product Lie Groups_. Preprint, `arXiv:2605.05717`.

Zhang, X., Guan, Y., Zhang, B., Li, H., Zhang, Y.-Q., & Li, S. E. (2026). _On the Identifiability of Controlled World Models_. Preprint, `arXiv:2607.22430`.
