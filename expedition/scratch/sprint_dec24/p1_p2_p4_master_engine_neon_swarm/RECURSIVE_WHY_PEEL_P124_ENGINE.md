# Recursive Why-Peel: P1 + P2 + P4 Master Cluster-Collapse Engine

This companion to [P124_MASTER_ENGINE_MONOGRAPH.md](P124_MASTER_ENGINE_MONOGRAPH.md) applies four fixed tests at each descent. **T1** fixes the claim, domain, and control. **T2** extracts the operative algebraic identity and checks representation invariance. **T3** holds the advertised observable fixed and breaks the proposed inference. **T4** records the strongest surviving statement and its exact boundary.

## Pass 1. Why does tightening one triple sharpen several conjecture clusters together?

**T1.** Fix an indexed family of domain couplings $c_k(t) = (s_{\omega,k}\omega, s_{\gamma,k}\gamma, s_{\varepsilon,k}\varepsilon)$ with positive scales and positive budgets $B_k$, sharing one core triple $t = (\omega, \gamma, \varepsilon)$ with $M(t) = \omega\gamma - \varepsilon > 0$. The control is constant identity coupling ($s = 1$) across a single domain.

**T2.** On any active scale ($\mathrm{dist} > 0$), combining $\omega_k \gamma_k\,\mathrm{dist} \le \mathrm{obs}$ with $\mathrm{obs} \le \mathrm{budget}_k + \varepsilon_k\,\mathrm{dist}$ yields $M_k\,\mathrm{dist} \le \mathrm{budget}_k$, hence $\mathrm{dist} \le \mathrm{budget}_k / M_k$.

Strictly increasing $\omega$ or $\gamma$ or strictly decreasing $\varepsilon$ raises every $M_k$ simultaneously because $s_{\omega,k}, s_{\gamma,k}, s_{\varepsilon,k} > 0$, strictly lowering every ratio $B_k / M_k$.

**T3.** Replace the shared collector with two uncoupled collectors, or set $\varepsilon = \omega\gamma$ (`drop_P4_thinTail_countermodel`). Even with positive $\omega$ and $\gamma$, $M$ collapses to zero and `dist` is unconstrained. Equally, if a domain lacks an explicit monotone coupling back to the shared triple, sharpening the bare core improves nothing downstream.

**T4.** Simultaneous sharpening is an exact theorem (`multi_cluster_simultaneous_sharpen`) whenever each domain consumes the same typed `(ω, γ, ε)` input through positive monotone couplings. Downstream transfer to global conjectures remains conditional on proving those couplings exist for the real objects.

## Pass 2. Why does modular contraction collapse envelope blow-up in L1 but not L2?

**T1.** Fix a valued modular lattice with $G$-Lipschitz local fall $T$ and finite envelope $H_\Lambda(x) = \inf_{(\xi, c)} (c - T(\xi) + \Lambda d(\xi, x))$. Control: $T = 0$ and $\Lambda = \Lambda' = 1$ on the modular diamond $M_3$.

**T2.** Substituting witnesses $(\xi, c)$ and $(\eta, d)$ into $H_\Lambda(x \sqcap y) + H_{\Lambda'}(x \sqcup y) + T(x) + T(y) - T(x \sqcup y) - T(x \sqcap y)$ cancels the slope terms via $c_{\sqcap} + c_{\sqcup} \le c + d$ and leaves $(\Lambda + G) u + (\Lambda' + G) v + G(a + b)$.

Here $u = d(x \sqcap y, \xi \sqcap \eta)$ and $v = d(x \sqcup y, \xi \sqcup \eta)$. In $L^1$, $u + v \le a + b$ factors out $\max(\Lambda, \Lambda') + 2G$, turning $k$-fold iteration from $2^k$ into $1 + 2k$.

**T3.** Move to the $L^2$ Euclidean product metric where only $u^2 + v^2 \le a^2 + b^2$ holds. Take $x = (1, 1)$, $\xi = (0, 0)$, and $y = \eta = (0, 1)$. Then $u = v = 1$, $a = \sqrt{2}$, $b = 0$, so $u^2 + v^2 = 2 = a^2 + b^2$ while $(u + v)^2 = 4 > 2$, falsifying $\max(\Lambda, \Lambda') + 2G$.

Even in $L^1$, the 3-bit XOR function on $\{0, 1\}^3$ attains zero slack ($6 = 6$) at $3G$, ruling out any smaller coefficient.

**T4.** `envelope_L1_sharpen` is optimal in $L^1$ (verified on $M_3$ and $\{0, 1\}^3$). In $L^2$, `max + 2G` is a `NO_FORCED_LINK` obstruction, while exact rational Cauchy-Schwarz (`envelope_L2_cs_sharpen`) unconditionally survives with $q + G$ ($q^2 \ge (\Lambda + G)^2 + (\Lambda' + G)^2$, giving $23/6 < 5$ at $\Lambda = \Lambda' = G = 1$).

## Pass 3. Why does `truncatedIndex` obey discrete concavity with zero extra axioms?

**T1.** Fix an integral matrix $t$ in a `BareIntegralStructure` with ray $\mathrm{lat}(S, n)$ and index $I(n) = \mathrm{val}(\mathrm{lat}(tS, n)) - \mathrm{val}(t\,\mathrm{lat}(S, n) + B_n)$. Control: $1 \times 1$ multiplication by $p^e$, giving $I(n) = \min(e, n)$ and $\Delta(n) = 1_{n < e}$.

**T2.** Applying `truncatedIndex_add_sub` at step $n = 1$ gives $\Delta(k) = I(k + 1) - I(k) = \mathrm{val}(Y_{k+1} + B_1) - \mathrm{val}(\mathrm{lat}(S \cap \ker t, 1))$, where $Y_m = \mathrm{lat}(S, m) \cap t^{-1} B_m$.

Both $\mathrm{lat}(S, m)$ and $B_m$ shrink with $m$, so $Y_{k+2} \le Y_{k+1}$. Monotonicity of $\mathrm{val}$ forces $\Delta(k+1) \le \Delta(k)$, implying one-step saturation (`plateau_implies_zero_tail`) and $n \Delta(n) \le I(n)$ (`uniform_budget_caps_increment`).

**T3.** Drop `IsRay` and define $I = (0, 0, 2)$. The sequence is nonnegative and monotone, yet $\Delta = (0, 2)$ rises at step 1, breaking concavity and one-step plateau saturation. Keeping concavity across infinitely many primes with increments decaying like $2^{-n}$ and dropping $\delta > 0$ also breaks uniform saturation.

**T4.** Discrete concavity, one-step plateau zero-tail, and the exceptional-place measure bound $B / (n\delta)$ are unconditional consequences of `BareIntegralStructure` (`ConcaveIndexSeq`), confirmed on 2,076 non-diagonal $2 \times 2$ integer matrices and the Gram-$25I$ split ($5I$ versus `[[3,-4],[4,3]]`).

## Pass 4. Why do two-stage Schur complements behave oppositely for indefinite and definite blocks?

**T1.** Partition a symmetric quadratic form $Q$ over $E_1 \oplus E_2 \oplus P$ with invertible leading blocks $B_1$ and $S_2 = B_2 - B_{12}^t B_1^{-1} B_{12}$. Control: uncoupled diagonal blocks ($B_{12} = 0$, $T_1 = T_2 = 0$).

**T2.** Completing the square twice (`HierBlock2.complete_square2`) writes $Q(x, y, p) = B_1[e_1] + S_2[e_2] + S^{(2)}[p]$. When $B_1 < 0$ and $S_2 < 0$, subtracting $-B_1[N_{1P} p]$ and $-S_2[N_{2P} p]$ lifts $D \le D_1 \le S^{(2)}$ (`neg_two_stage_boost`).

When $B_1 > 0$ and $S_2 > 0$, both squares are nonnegative, so $Q \ge S^{(2)}[p]$ (`pos_two_stage_lower`). Young's inequality with $s = \alpha(1 + \tau) / \beta$ then extracts the exact rational floor $\alpha\beta / (\alpha + \beta + \alpha\tau)$ (`schur_dim_free_margin`).

**T3.** Hold the negative pivot count fixed at one on the 3x3 Stage-13 matrix $B = A - I$, and tilt the complement $n_t = (1, t, 0)$. The slice loses $3(t + 1/3)^2 y^2$, hitting zero at $t = 1/3$ and $-3/4$ at $t = 1/2$ while $A[n_t] < 0$. On the 5x5 two-pivot form, dropping stage 2 leaves $(1/2, 1, 0, 0, 0)$ at $-5/2 < 0$.

**T4.** `HierBlock2` unifies indefinite Stage-13 / Hodge-Riemann slicing and definite Hessian coercivity in one exact rational identity. Codimension count alone is insufficient: alignment within the exact budget $J^t (-B) J \prec S$ is required, and finite matrix certificates do not establish exterior continuum estimates.

## Pass 5. Why does Dyson dyadic geometry double the concentration margin without proving ultrametricity?

**T1.** Compare the finite-level Dyson hierarchical variance matrix $V^{(n)}_{ij} = q^{d(i,j)} - q^{n+1}$ ($q = 2^{-\rho}$, $1 < \rho < 2$) against the 1D long-range ring with variance $r^{-\rho}$. Control: $q = 3/8$, $n = 4$.

**T2.** Because dyadic blocks form a nested tree, the averaging operators $K_{2^{a+1}}$ are mutually commuting projections. Expanding $V^{(n)} + D_n I = \sum_{a=0}^{n-1} w_a K_{2^{a+1}}$ with $w_a = b^2(1 - p) p^a$ diagonalises the matrix in the Haar basis, giving $R_n = S_\infty - b^2 p^n + q^{n+1} < S_\infty$ (`dyson_haar_row_sum_identity`) and scale-$K$ tail $< b^2 p^K$.

Summing dyadic shells yields $2 + 2 S_\infty^{\mathrm{Dyson}} < 2\zeta(\rho) < 2 + 4 S_\infty^{\mathrm{Dyson}}$, expanding the concentration region in $\beta^2$ by over $2\times$.

**T3.** Keep RSB overlap fluctuations strictly positive on a 4-spin Ising ensemble supported uniformly on $\{(+,+,+,+), (+,+,+,-), (+,+,-,-)\}$. Both $S_{\mathrm{th}} = 11/81 > 0$ and $W = 53/324 > 0$ hold, yet 6 of 27 triples break ultrametricity with gap $1/2$.

On the 4-site ring $\mathbb{Z}/4\mathbb{Z}$, $d(0, 2) = 2 > 1$ and $\|(K_2^{\mathrm{ring}})^2 - K_2^{\mathrm{ring}}\|_F^2 = 1/8$, refuting Haar projection transfer.

**T4.** The dyadic coupling tree yields an exact, transferable `P1 + P4` thin-tail operator matching `P124System`. Gibbs overlap ultrametricity is explicitly unproved in `arXiv:2612.47081v1` and remains `NO_FORCED_LINK`.

## Pass 6. Why do deconstructed-field global sections collapse at finite scale and sharpen tensor continuity?

**T1.** Work in a deconstructed field $(\mathcal{L}, \mathrm{rk})$ with smooth action of $G = \mathrm{Aut}(\Omega)$ and multiplicative rank $\mathrm{rk}(X \otimes Y) = \mathrm{rk}(X)\mathrm{rk}(Y)$ on independent pairs. Control: finite subspace lattice of $\mathbb{F}_2^2$.

**T2.** A global section $U \in \Gamma(\mathcal{L}_1)$ is independent of itself, so $\mathrm{rk}(U) = \mathrm{rk}(U \otimes U) = \mathrm{rk}(U)^2$, forcing $\mathrm{rk}(U) \in \{0, 1\}$ (`idempotent_rank_binary`).

Distinct global sections thus satisfy $d \ge 1$, turning `budget < M` into immediate equality (`finite_scale_quantum_collapse`) and $2\varepsilon$ Galois approximation into collapse for $\varepsilon < 1/4$ (`galois_fixed_collapse`).

For independent $(X, X')$ and $(Y, Y')$, $(X \otimes Y) \cap (X' \otimes Y) = (X \cap X') \otimes Y$ gives $d(X \otimes Y, X' \otimes Y') \le \mathrm{rk}(Y) d(X, X') + \mathrm{rk}(X') d(Y, Y')$ (`weissman_tensor_dist_le`).

**T3.** Drop independence and test same-support $X \otimes X = X \cap X = X$ ($\mathrm{rk}(X) = 1/2$) against $0$: the distance is $1/2$, strictly exceeding the independent formula $\mathrm{rk}(X) d(X, 0) + \mathrm{rk}(0) d(X, 0) = 1/4$. Drop discreteness on $X$ and let $d(x, y) \to 0$: finite-scale `budget < M` no longer excludes distinct pairs.

**T4.** Discrete quantum collapse and independent tensor Lipschitz sharpening are unconditional algebraic theorems. Their application outside global sections or disjoint supports is blocked by the explicit same-support counterexample.

## Pass 7. Why do linear elimination rounds and $\omega^2$ rank drops still fail to collapse SAT and Fraïssé?

**T1.** Examine (a) `PolySatElim` (`10.5281/zenodo.25848114`), which eliminates variables in `fsize cs` rounds with per-round bound $m \mapsto m + m^2$, and (b) Chopra's signed-tree proof (`arXiv:2612.47880v1`) that $\mathsf{ATR}_0 \nvdash \mathrm{FRA}$. Control: 4-clause unsatisfiable 2-variable CNF and finite well-orders below $\omega^2$.

**T2.** In `PolySatElim`, `decide_iff` is proved with zero axioms at declaration scope. Yet composing $m \mapsto m + m^2$ over $r$ rounds obeys $m^{2^r} \le \mathrm{envM}_r(m)$ (`polySatEnvM_ge_double_exp`), hitting 168 decimal digits in 8 rounds from 4 clauses, while `roundFuel` counts only $m + S + 1$ rather than the $O(m^2)$ resolvent loop.

In `arXiv:2612.47880v1`, dependent-sequence unfoldings drop locally in $\omega^2$ (`(#x, |x|)`), while adaptive pigeonhole compression (`k >= |y|`) reflects $\Gamma_0$ and $\vartheta\Omega^\omega$ into $\mathsf{ST}_{\omega^2}$.

**T3.** Feed `PolySatElim` the satisfiable CNF $\Phi_k = \{(s_1 \lor \dots \lor s_k)\} \cup \{(\neg s_i \lor a_i), (\neg s_i \lor b_i)\}$ ($2k + 1$ clauses, $5k$ literals). Eliminating in `varList` order yields exact $2^k$ distinct irredundant prime implicates ($k 2^k$ literals, zero duplicates or subsumptions).

Reordering to pure literals $a_i, b_i$ first yields 0 resolvents, while `PHP` enforces order-independent growth. For Chopra's Lemma 14, shrinking the threshold from $|y|$ to $|y| - 1$ breaks pigeonhole reflection.

**T4.** `PolySatElim` is a valid zero-axiom formalisation of Davis-Putnam soundness and completeness, not a polynomial-time SAT bound. Chopra's signed-tree wall proves a genuine reverse-mathematics boundary above $\mathsf{ATR}_0$ with `NO_FORCED_LINK` to analytic or linear `P1 + P2 + P4` operators.

## Pass 8. Why does viscous dissipation block reversible lifts, and where is the boundary sharp?

**T1.** Consider a step $T : X \to X$ with rational energy readout $E : X \to \mathbb{Q}$ and a proposed lift $i : X \to Y$ intertwining $T$ with $U : Y \to Y$ and readout $H \circ i = E$. Control: scalar halving $x \mapsto x/2$ with $E(x) = x^2$.

**T2.** If $H \circ U = H$, then $E(Tx) = H(U(ix)) = H(ix) = E(x)$, excluding any strict loss (`no_conserved_lift`). If $S$ is a non-increasing left inverse ($S(U(ix)) = ix$ and $H(Sy) \le H(y)$), substitution forces $E(x) \le E(Tx)$, contradicting $E(Tx) < E(x)$ (`reversible_dissipative_split`).

For unit modes attenuated by $2^{-k^2}$ (periodic unforced Navier-Stokes shears), no constant $C \ge 0$ can satisfy $E(Sy) \le C E(y)$ (`no_bounded_left_inverse`).

**T3.** Restrict to the single-mode control $x \mapsto x/2$. Strict energy decay $(x/2)^2 < x^2$ still holds for $x \ne 0$, yet $y \mapsto 2y$ is an exact two-sided inverse and a pairing-preserving dual (`reversible_halving_control`, `dual_must_expand`). Separately, $F_+ = 3I$ and $F_- = 3(I + E_{12})$ share all power traces for $k = 1 \dots 10$ while $F_-$ has a nonzero nilpotent radical.

**T4.** `P5` is a strict `NO_FORCED_LINK` boundary separating conservative or uniformly invertible symmetries from dissipative parabolic evolution with arbitrarily attenuated high-frequency modes. It rules out neither finite-mode algebraic inverses nor auxiliary trace invariants that do not control energy.
