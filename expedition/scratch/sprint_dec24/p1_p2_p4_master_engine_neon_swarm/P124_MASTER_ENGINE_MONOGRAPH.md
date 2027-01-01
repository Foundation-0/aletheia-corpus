# Strengthened P1 + P2 + P4 Cluster-Collapse Master Engine

## 1. Purpose, Scope, and Unconditional Boundaries

A single quantitative mechanism governs uniqueness and rigidity across arithmetic height inequalities, indefinite and definite Schur coercivity, and hierarchical spin-glass concentration. When three explicit invariants (`P1` persistence weight $\omega$, `P2` coercivity gap $\gamma$, and `P4` tail loss $\varepsilon$) obey $M := \omega\gamma - \varepsilon > 0$, any discrepancy obeys $d \le B / M$.

Tightening one shared triple $(\omega, \gamma, \varepsilon)$ strictly sharpens the extracted bound $B / M$ across every coupled domain simultaneously via one unchanged theorem. Where discrete separation holds ($d \ge q > 0$) or the budget falls below $M d$, every distinct pair collapses to equality.

**Unconditionally proved here.** The standalone module [P124MasterEngine.lean](P124MasterEngine.lean) (1,356 lines, `import Std` only) directly elaborates under Lean 4.37.1 (`6be762c4573d`) with zero `sorry`, zero custom axioms, zero `admit`, and zero `native_decide`. All 74 public theorems depend only on the standard foundations (`propext`, `Classical.choice`, `Quot.sound`), with two zero-axiom proofs.

Exact rational arithmetic across four independent zero-float verifiers totals **60,059 checks** (3-mode isolated byte-identical under `-I -B`, `-I -O -B`, and `-I -B -W error`, 0 B stderr, `PYCACHE=0`). Our standalone independent verifier [verify_p124_master_independent.py](verify_p124_master_independent.py) executes 31,147 checks with zero shared code and zero access to reference directories.

**Conditional and obstructed boundaries.** Downstream arithmetic conjectures (`abc`, Vojta, effective Zilber-Pink, ERH, Artin, Dedekind) remain conditional on upstream global existence (`AdelicModel.nonempty`) and textbook semantic bridges. No unconditional Millennium proof for 3D Navier-Stokes regularity or blow-up is claimed.

Gibbs overlap ultrametricity in long-range spin glasses (`arXiv:2612.47081v1`) is explicitly unproved and marked `NO_FORCED_LINK`. Fraïssé's conjecture escapes $\mathsf{ATR}_0$ (`arXiv:2612.47880v1`), and Davis-Putnam elimination (`10.5281/zenodo.25848114`) suffers exponential clause blow-up despite linear round count.

## 2. The Quantitative P1 + P2 + P4 Master Engine

### 2.1 Shared Triple and Cluster-Collapse Formalisation

Fix an admissible set $X$ and rational scale observables $\mathrm{dist}, \mathrm{obs}, \mathrm{budget} : X \times X \times \mathbb{N} \to \mathbb{Q}$. A shared parameter triple $t = (\omega, \gamma, \varepsilon)$ is valid when $\omega > 0$, $\gamma > 0$, $\varepsilon \ge 0$, and $\varepsilon < \omega\gamma$, giving positive margin $M(t) := \omega\gamma - \varepsilon > 0$.

| Pillar | Formal predicate in `P124System` | Role in extraction |
|---|---|---|
| `P1` (`P1_detect`) | $\omega > 0$ and $\forall x \ne y,\, \forall N,\, \exists n \ge N,\, \mathrm{dist}(x,y,n) > 0$ | Cofinal positive persistence of discrepancy |
| `P2` (`P2_coercive`) | $\gamma > 0$ and $\mathrm{dist} > 0 \implies \omega\gamma\,\mathrm{dist} \le \mathrm{obs}$ | Coercive lower charge on active scales |
| `P4` (`P4_thinTail`) | $0 \le \varepsilon < \omega\gamma$ and $\mathrm{dist} > 0 \implies \mathrm{obs} \le \mathrm{budget} + \varepsilon\,\mathrm{dist}$ | Controlled tail and finite-defect upper budget |
| `P4` (`P4_collapse`) | $\forall x \ne y,\, \exists N,\, \forall n \ge N,\, \mathrm{budget}(x,y,n) < M\,\mathrm{dist}(x,y,n)$ | Strict eventual budget dominance |

**Theorem 1 (Quantitative Rigidity and Cluster Collapse).** Under `P2_coercive` and `P4_thinTail` with $\omega > 0$, every active scale satisfies $\mathrm{dist}(x,y,n) \le \mathrm{budget}(x,y,n) / M(t)$ (`P124System.rigidity_bound`). Adjoining `P1_detect` and `P4_collapse` excludes every distinct pair (`no_distinct`) and forces uniqueness on decidable $X$ (`cluster_collapse`).

**Theorem 2 (Finite-Scale Discrete-Quantum Collapse).** If distinct elements satisfy $\mathrm{dist}(x,y,n_0) \ge q > 0$ at one fixed scale $n_0$ and $\mathrm{budget}(x,y,n_0) < M(t) q$, then $x = y$ follows immediately without any asymptotic limit $n \to \infty$ (`finite_scale_quantum_collapse`).

**Theorem 3 (Simultaneous Multi-Cluster Sharpening).** Let $\{c_k\}_{k \in \iota}$ be positive monotone couplings (`ClusterCoupling`) lifting $t$ to $c_k(t) = (s_{\omega,k}\omega, s_{\gamma,k}\gamma, s_{\varepsilon,k}\varepsilon)$ with positive budgets $B_k$.

Strictly tightening $t$ to $t'$ ($\omega' \ge \omega$, $\gamma' \ge \gamma$, $\varepsilon' \le \varepsilon$, one strict) simultaneously satisfies $B_k / M(c_k(t')) < B_k / M(c_k(t))$ for every $k \in \iota$ (`multi_cluster_simultaneous_sharpen`).

### 2.2 Three Simultaneous Instantiations Without Smuggling

Every domain below supplies its own exact rational witness into the unchanged `P124System` interface, with no cross-domain vocabulary smuggling.

| Domain instantiation | `P1` weight / distance | `P2` coercivity gap $\gamma$ | `P4` tail / defect loss $\varepsilon$ | Exact rational sharpening |
|---|---|---|---|---|
| Arithmetic / Height | Multi-place `truncatedIndex`, Weissman `dist >= 1` | Tree-orthogonal CAT(0) Bessel $\gamma_{\mathrm{hier}}$ | Tightened `abc` slope excess, $L^1$ envelope | $\varepsilon_{\mathrm{abc}}: 749/1536 \to 9125857/18874368$; `LargeOrbits` $93636 \to 36864$ |
| Schur / Hodge Coercivity | Graded filtration weights, slice norm $y^2$ or $y^2+z^2$ | Two-stage `HierBlock2` $S^{(2)}$ ($B < 0$ or $B > 0$) | Slice misalignment $3(t+1/3)^2$ | 3x3 tilt strict at $t = 0, 1/4$, boundary $1/3$; 2-stage $0 < 1/2 < 2$; $\gamma_{\mathrm{Sch}} = 3/5$ |
| Ultrametric Block-RG | Dyadic Haar weights $w_a = b^2(1-p)p^a$ | Concentration gap $1$ / Hessian floor $\gamma_{\mathrm{Sch}}$ | Row sum $\beta^2 R_n K(\beta H)$, tail $b^2 p^K$ | $q = 3/8$: $R_4 = 29955/32768 < 3/2$, $\mathrm{Tail}_2 < 135/128$, $> 2\times$ gain over ring |

In `P124MasterEngine.lean`, `three_cluster_simultaneous_sharpen_witness` formally certifies simultaneous strict bound tightening across `ClusterDomain.arithHeight`, `schurHodge`, and `ultrametricRG` from shared baseline $(1, 1, 1/2)$ to $(1, 4/3, 1/3)$.

## 3. Strengthened Arithmetic and Deconstructed-Field Operators

Companion monograph: [ARITH_P124_STRENGTHENING.md](ARITH_P124_STRENGTHENING.md); verifier: [verify_arith_p124.py](verify_arith_p124.py) (16,537 exact checks).

### 3.1 Joint Modular Contraction Envelopes (`L^1` vs `L^2`)

Upstream submodularity for `IsEnvelope` inflates the Lipschitz constant from $\Lambda, \Lambda'$ to $\Lambda + \Lambda' + 3G$, growing as $2^k$ under $k$ iterations. Using the exact `Premodule` contraction $d(\xi \sqcap \eta, x \sqcap y) + d(\xi \sqcup \eta, x \sqcup y) \le d(\xi, x) + d(\eta, y)$ directly cuts the constant to $\max(\Lambda, \Lambda') + 2G$ with zero extra axioms (`envelope_L1_sharpen`).

Under $k$ iterations from $\Lambda_0 = G = 1$, inflation drops from $2^k + 3(2^k - 1)$ to $1 + 2k$ (at $k = 10$, from 4,093 to 21). On the modular diamond $M_3$, $H(\ell_2)$ drops from $7/2$ to $5/2$ across all 25 pairs. On $\{0, 1\}^3$ with 3-bit XOR local fall $T$, zero slack ($6 = 6$) is attained at $3G$, proving optimality.

**Exact $L^2$ boundary (`NO_FORCED_LINK`).** In an $L^2$ filtration metric obeying only $u^2 + v^2 \le a^2 + b^2$, the point $x = (1, 1)$, $\xi = (0, 0)$, $y = \eta = (0, 1)$ satisfies $u^2 + v^2 = 2 = a^2 + b^2$ yet $(u + v)^2 = 4 > 2 = (a + b)^2$, refuting $\max(\Lambda, \Lambda') + 2G$ (`envelope_L2_witness`).

Rational Cauchy-Schwarz still sharpens $L^2$ to $q + G$ for any $q^2 \ge (\Lambda + G)^2 + (\Lambda' + G)^2$ (`envelope_L2_cs_sharpen`), yielding $q = 17/6 \implies 23/6 < 5$.

### 3.2 Deconstructed Fields: Independent Tensor Lipschitz and Discrete Collapse

In Martin H. Weissman's *The Galois Theory of Deconstructed Fields* (Chapters 2, 6, and Roadmap), global sections $U \in \Gamma(\mathcal{L}_1)$ satisfy $U \otimes U = U \cap U = U$, hence $\mathrm{rk}(U)^2 = \mathrm{rk}(U)$, forcing $\mathrm{rk}(U) \in \{0, 1\}$ (`idempotent_rank_binary`). Every distinct pair in $\Gamma(\mathcal{L}_I)$ has integral rank and obeys $d(X, Y) \ge 1$.

Combining $d(X, Y) \ge 1$ with Galois fixed-subgroup approximation ($\forall h \in H,\, d(X, hX) \le \varepsilon \implies \exists Y \in (\mathcal{L}^H)_I,\, d(X, Y) \le 2\varepsilon$) forces immediate collapse whenever $\varepsilon < 1/4$ (`galois_fixed_collapse`).

**Independent tensor Lipschitz sharpening.** Chapter 2 proves $d(X \otimes Y, X' \otimes Y') \le |J| d(X, X') + |I| d(Y, Y')$ without independence. When $X, X'$ and $Y, Y'$ are independent (disjoint supports in $\Omega$), exact intersection $(X \otimes Y) \cap (X' \otimes Y) = (X \cap X') \otimes Y$ and multiplicative rank yield (`weissman_tensor_dist_le`)

$$d(X \otimes Y, X' \otimes Y') \le \min\bigl(\mathrm{rk}(Y) d(X, X') + \mathrm{rk}(X') d(Y, Y'),\; \mathrm{rk}(Y') d(X, X') + \mathrm{rk}(X) d(Y, Y')\bigr).$$

Over all 625 subspace pairs in $\mathbb{F}_2^2$, this gives 560 strict improvements; at $k = 10$ with $\mathrm{rk} = 1/2$, the power factor drops from $10$ to $5/256$. Independence is essential: on same-support $X \otimes X$ versus $0$ with $\mathrm{rk}(X) = 1/2$, the distance is $1/2 > 1/4$.

### 3.3 Discrete Concavity of `truncatedIndex`

In any `BareIntegralStructure`, `truncatedIndex_add_sub` at step $n = 1$ expresses $\Delta(k) := I(k+1) - I(k)$ as $\mathrm{val}(Y_{k+1} + B_1) - \mathrm{val}(\mathrm{lat}(S \cap \ker t, 1))$. Since $Y_{k+2} \le Y_{k+1}$ and $\mathrm{val}$ is monotone, $\Delta(k+1) \le \Delta(k)$ holds with zero extra axioms (`ConcaveIndexSeq.D_antitone`).

Three direct consequences follow: (a) a one-step plateau $I(n_0 + 1) = I(n_0)$ forces zero depth tail $I(m) = I(n_0)$ for all $m \ge n_0$ (`plateau_implies_zero_tail`); (b) multi-place growth obeys $I_{\mathrm{tot}}(m) - I_{\mathrm{tot}}(n) \le (m - n)\sum_p w_p \Delta_p(n)$.

Furthermore, (c) a uniform height budget $I(n) \le B$ caps $n \Delta(n) \le B$ (`uniform_budget_caps_increment`), yielding unsaturated-place measure $\sum_{\Delta_p \ge \delta} w_p \le B / (n\delta)$.

We verified concavity across non-diagonal $2 \times 2$ integer matrices at $p \in \{2, 3, 5\}$ (2,076 matrices in `verify_arith_p124.py`, plus independent SNF verification over 1,680 matrices in `verify_p124_master_independent.py`). Both $5I$ (`(1,1)`) and `[[3,-4],[4,3]]` (`(0,2)`) share Gram matrix $25I$ at $p = 5$ yet separate at depth 1. Dropping `IsRay` permits $I = (0, 0, 2)$ and destroys concavity.

### 3.4 Tree-Orthogonal CAT(0) Bessel Coercivity

In a `BareCatZeroCone`, three pairwise-orthogonal lines in $M_3$ satisfy $\langle 1_{\ell_i}, 1_{\ell_j} \rangle = 0$ yet yield $\sum_{i=0}^2 \langle 1_\top, 1_{\ell_i} \rangle^2 / \|1_{\ell_i}\|^2 = 3/2 > 1 = \|1_\top\|^2$, refuting Euclidean Bessel $\gamma = 1$ (`m3_cat0_bessel_witness`).

Organising leaves into a depth-$D$ binary merge tree with pairwise merge parameter $2\langle U, V \rangle \le \theta_d (\|U\|^2 + \|V\|^2)$ yields $\gamma_{\mathrm{hier}} = \prod_{d=1}^D (1 + \theta_d)^{-1} \ge 1 - \sum_{d=1}^D \theta_d$ (`cat0_bessel_merge_step`, `prod_inv_one_add_ge_one_sub_sum`).

On $M_3$, $\theta_1 = 0, \theta_2 = 2/3$ attains exact $\gamma_{\mathrm{hier}} = 3/5$ with $(3/5)(3/2) = 9/10 \le 1$. For geometric decay $\theta_d = (1/5)(3/4)^d$, $\gamma_{\mathrm{hier}} > 2/5$ holds uniformly in $D$.

### 3.5 Simultaneous Arithmetic Cluster Witnesses

Tightening the single shared margin improves every tested branch of the arithmetic cluster simultaneously.

* **`abc` / Vojta:** At $D = r = 6144$, $j = 2900$, replacing $96/r$ with $(48(1 + j/D) + 2/D)/r$ drops $\varepsilon_{\mathrm{abc}}$ from $749/1536$ to $9125857/18874368$, strictly reducing $1/(1 - \varepsilon_{\mathrm{abc}})$.

* **ERH / Artin / Dedekind:** Reducing envelope inflation ($2^k \to O(k)$) and capping exceptional places via $B / (n\delta)$ tightens prime-error constants, backed by finite Weil Gram matrices ($\det 11$ positive vs $\det -5$ indefinite).

* **Effective Zilber-Pink (`LargeOrbits`):** For $b(N) = ((X + 3)(c + 1)(\lfloor \log_2 N \rfloor + 1))^c$, lowering $X$ from $3$ to $1$ at $c = 2$ drops exact maximum admissible $N$ from $93,636$ to $36,864$ (exact ratio $2601/1024$; $93,637$ and $36,865$ are excluded).

## 4. Hierarchical Block-Schur P2 Engine (Indefinite and Definite)

Companion monographs: [MOTIVES_WALLS_P124.md](MOTIVES_WALLS_P124.md) and [PDE_SPINGLASS_P124_TRANSFER.md](PDE_SPINGLASS_P124_TRANSFER.md); verifiers: [verify_motives_walls_p124.py](verify_motives_walls_p124.py) (4,796 checks) and [verify_pde_spinglass_p124.py](verify_pde_spinglass_p124.py) (7,579 checks).

### 4.1 Two-Stage Recursive `HierBlock2` Identity

Generalising `Block E P` from single-stage slicing to two eliminated additive groups $E_1, E_2$ and retained index $P$ produces `HierBlock2`. Define $S_2(y,z) := B_2(y,z) - B_1(N_{12} y, N_{12} z)$, $D_1(p) := D(p) - B_1(N_{1P} p, N_{1P} p)$, and $S^{(2)}(p) := D_1(p) - S_2(N_{2P} p, N_{2P} p)$.

Completing the square twice yields the exact identity (`HierBlock2.complete_square2`)

$$Q(x, y, p) = B_1(x + N_{12} y + N_{1P} p) + S_2(y + N_{2P} p) + S^{(2)}(p).$$

**Indefinite slicing ($B_1 < 0, S_2 < 0$, Stage-13 and Hodge-Riemann).** Eliminating negative blocks monotonically lifts the retained form $D(p) \le D_1(p) \le S^{(2)}(p)$, with strict boost whenever $N_{1P} p \ne 0$ or $N_{2P} p \ne 0$ (`neg_two_stage_boost`).

On `negWitnessHier2` ($B_{11} = B_{22} = -2$, $B_{12} = T_1 = T_2 = 1$, $D = 0$), we obtain $S_{22} = -3/2$, $D_1 = 1/2$, $S^{(2)} = 2$, and slice margin $\gamma_{\mathrm{slice}} = 2/3$ (`negWitnessHier2_eval`).

On the coupled 5x5 Stage-13 witness ($D = [[-2, 1], [1, -3]]$, $C_0$ minors $2, 3, 5/2$), two-stage elimination recovers $C_0$ exactly, whereas dropping stage 2 leaves vector $(1/2, 1, 0, 0, 0)$ with negative form value $-5/2 < 0$.

On the 3x3 Stage-13 tilt $B = A - I$ with orthogonal complement $n_t = (1, t, 0)$, the Schur form is $S[y, z] = (z + y)^2 + (4/3) y^2$ (`schur_tilt_3x3_identity`). Plugging $\mathrm{obs} = S[y, z]$, $\mathrm{dist} = y^2$, $\gamma = 4/3$, and $\varepsilon(t) = 3(t + 1/3)^2$ into `P124System` hits the sharp ridge $M(t) = (1 - 3t)(1 + t)$.

This margin is strictly positive at $t = 0$ ($M = 1$) and $t = 1/4$ ($M = 5/16$), vanishes at $t = 1/3$ ($M = 0$), and turns negative at $t = 1/2$ ($M = -3/4$). Over the full 2D plane $(y, z)$, $S - (1/3) I$ has determinant $1/3 > 0$ and $S - (4/9) I$ has determinant $4/81 > 0$.

### 4.2 Definite Hessians and Dimension-Free Rational Margin

For positive-definite blocks ($B_1 > 0, S_2 > 0$, Gaussian Hessians $I + \mathrm{Cov}_g(X)$), the direction reverses: $S^{(2)}(p) \le Q(x, y, p)$ (`pos_two_stage_lower`).

**Theorem 4 (Dimension-Free Rational Schur Margin).** If $Q \ge \alpha \|u\|^2 + \beta \|p\|^2$ with $\alpha, \beta > 0$, $\|N p\|^2 \le \tau \|p\|^2$ ($\tau \ge 0$), and Young's inequality $\|x\|^2 \le (1 + s)\|u\|^2 + (1 + 1/s)\|N p\|^2$ for all $s > 0$, choosing $s = \alpha(1 + \tau) / \beta$ proves with zero square roots (`schur_dim_free_margin`)

$$Q \ge \frac{\alpha \beta}{\alpha + \beta + \alpha \tau} (\|x\|^2 + \|p\|^2).$$

On `posWitnessHier2` ($B_{11} = 2, B_{12} = 1, B_{22} = 3, T_1 = 1, T_2 = 3, D = 6$), Gershgorin fails at $-1 < 0$. Two-stage elimination gives $S_{22} = 5/2$, $S^{(2)} = 3$, $\alpha = 1$, $\tau = 1$, and exact floor $\gamma_{\mathrm{Sch}} = 3/5 > 0$, confirmed by Bareiss leading minors $(7/5, 59/25, 468/125)$ of $M - (3/5) I$ (`posWitnessHier2_eval`).

On the 8x8 perturbed Dyson Gaussian Hessian, all eight Bareiss leading minors of $H - (1/2) I$ are strictly positive.

## 5. Dyson Hierarchical Spin-Glass Tail and Continuum Transfer

From Franz, Parisi, and Ricci-Tersenghi (`arXiv:2612.47081v1`, Appendices A.1, B.3, and Theorem 2), let $1 < \rho < 2$, $q = 2^{-\rho} \in (1/4, 1/2)$, $p = 2q \in (1/2, 1)$, $b^2 = q(2 - p)/(1 - p)$, and $S_\infty = q/(1 - p)$. At level $n$, the finite Dyson variance matrix has off-diagonal entries $V^{(n)}_{ij} = q^{d(i,j)} - q^{n+1}$ and diagonal shift $D_n = q(1 - q^n)$.

**Theorem 5 (Exact Haar-Diagonal Decomposition).** With block-averaging projections $K_{2^{a+1}}$ and geometric weights $w_a = b^2(1 - p) p^a$, $V^{(n)} + D_n I = \sum_{a=0}^{n-1} w_a K_{2^{a+1}}$ holds entrywise, giving row sum $R_n = S_\infty - b^2 p^n + q^{n+1} < S_\infty$ (`dyson_haar_row_sum_identity`) and scale-$K$ tail $\mathrm{Tail}_K(n) = b^2(p^K - p^n) < b^2 p^K$ (`geomTail_le`).

At $q = 3/8$, $p = 3/4$: $S_\infty = 3/2$, $R_4 = 29955/32768 < 3/2$, and $\mathrm{Tail}_2 < 135/128$ (`dyson_dyadic_witness`). Plugging $\omega = \gamma = 1$ and $\varepsilon = \beta^2 R_n K(\beta H)$ into `P124System` yields the high-temperature and strong-field overlap concentration bound $V_N \le 5 K(\beta H) / (N(1 - \varepsilon))$.

**Universal non-Archimedean margin gain.** Across $1 < \rho < 2$, the 1D ring sum $S_\infty^{\mathrm{KAS}} = 2\zeta(\rho)$ obeys $2 + 2 S_\infty^{\mathrm{Dyson}} < 2\zeta(\rho) < 2 + 4 S_\infty^{\mathrm{Dyson}}$, expanding the Dyson $\beta^2$ concentration margin by over $2\times$ (certified by exact rational brackets at $\rho = 3/2$ and five rational $\rho$).

**Continuum transfer.** The same geometric tail structure covers Ozaki limb truncation ($E(n, k, B) < 2n B^{-k}$) and the resolution-horizon dwell matrix at $z = (32/33)^n$, where exact rational arithmetic confirms expansion at $n = 31$ ($4\,\mathrm{lastCol} > 1$) and strict contraction at $n = 32$ ($4\,\mathrm{frob} < 1$).

## 6. Sharpness, Drop-One Necessity, and Exact Impossibility Walls

Every pillar in `P124System` is logically indispensable, and five exact walls mark where `P1 + P2 + P4` stops.

| Wall / Counter-model | Formal theorem or exact witness | What is blocked |
|---|---|---|
| Drop `P1` (dead + delayed) | `drop_P1_countermodel`, `drop_P1_delayed_countermodel` | One early observation ($n=0$) cannot replace cofinal detection |
| Drop `P2` | `drop_P2_countermodel` (`obs = 0 < 1`) | Visible null direction breaks collapse despite `P1` and `P4` |
| Drop `P4_thinTail` / `P4_collapse` | `drop_P4_thinTail_countermodel` ($\varepsilon = 4/3$), `drop_P4_collapse_countermodel` | Exact boundary $M = 0$ or $\mathrm{budget} = M\,\mathrm{dist}$ blocks uniqueness |
| `P5` Reversibility / Dissipation | `no_conserved_lift`, `reversible_dissipative_split`, `no_bounded_left_inverse` | Viscous shear $2^{-k^2}$ blocks conservative lift and bounded left inverse up to $C = 10^{12}$ |
| `PolySatElim` Representation Blow-up | `polySatEnvM_ge_double_exp` ($m^{2^r} \le \mathrm{envM}_r(m)$); $\Phi_k$, `PHP` | Linear rounds + quadratic per-round envelope yield doubly exponential total bound and $2^k$ irredundant prime implicates |
| Proof-Theoretic Wall (`2612.47880v1`) | Chopra signed-tree unfoldings ($\mathsf{ST}_{\omega^2}$ reflects $\Gamma_0, \vartheta\Omega^\omega$) | Blocks $\mathsf{ATR}_0$ and $(\Pi^1_2\text{-}\mathsf{BI})_0$ from proving Fraïssé's conjecture (`NO_FORCED_LINK`) |
| Direction-2 Witt Tower Wall | `witt_superadditive_level_lb` ($n p^{n-1} l_1 \le l_n$), $H_{16} = 2436559/720720$ | Locks product-stable Gibbs means to $O(\log m)$ when $l_1 \ge p$, keeping the triple-exponential `abc` tower intact |
| Tensor-Rank Zero-Clause & Binary64 | Strassen sharp cube error $8$ at output $0$; $U_{100}$ error $20,200$; pivot $+2^{-54} \to -2^{-54}$ | Low bilinear rank does not bound independent-product rounding error or preserve pivot sign |
| Non-Ultrametric RSB & Ring Wall | 4-spin Ising ($S_{\mathrm{th}} = 11/81$, $W = 53/324$, 6/27 triples break ultrametricity); $\mathbb{Z}/4\mathbb{Z}$ defect $1/8$ | RSB fluctuations do not force Gibbs ultrametricity; Archimedean ring breaks Haar idempotency |

**Law-2 steelman and Law-3 audit of `PolySatElim` (`10.5281/zenodo.25848114`).** The constructive Davis-Putnam decision theorem `decide_iff` is verified genuine and zero-axiom at declaration scope (confirmed on all four kernel verdicts and 63 deterministic 3-variable CNFs).

Yet `envM` iterates $m \mapsto m + m^2$ to 168 decimal digits in 8 rounds from 4 clauses, and `roundFuel` ($601$) omits the $20,000$ resolvents of $100 \times 200$ unit clauses.

The satisfiable family $\Phi_k = \{(s_1 \lor \dots \lor s_k)\} \cup \{(\neg s_i \lor a_i), (\neg s_i \lor b_i)\}$ ($2k+1$ clauses, $5k$ literals) explodes to exact $2^k$ irredundant prime implicates in `varList` order ($k = 1\dots 10$ verified here; $4,096$ at $k = 12$ in `verify_motives_walls_p124.py`). Pure-literal ordering yields $0$ resolvents, while `PHP` enforces order-independent growth.

**Sharpness controls for `P5`.** Scalar halving `x -> x/2` retains a two-sided inverse and expanding dual `y -> 2y` despite strict energy decay (`dual_must_expand`, `reversible_halving_control`). Normal Frobenius similitude $F_+ = 3I$ and non-normal Jordan $F_- = 3(I + E_{12})$ share identical traces for $k = 1 \dots 10$, separating trace matching from semisimplicity.

## 7. Adversarial Gatekeeper Audit Record

Cross-checking every calculation before sealing caught and corrected five concrete precision issues.

1. **Exact `abc` numerator:** At $D = r = 6144, j = 2900$, the tightened slope excess is $18251714 / 37748736 = 9125857 / 18874368$ (correcting an early draft numerator off by $1600$); both arithmetic and master verifiers lock the exact reduced fraction.

2. **Exact `LargeOrbits` cutoff:** At $c = 2$, $X = 3 \to 1$ drops the exact maximum admissible $N$ from $93,636$ to $36,864$ (ratio $2601/1024$), correcting an early estimate of $116,640 \to 28,224$.

3. **Weissman tensor independence boundary:** Independent tensor Lipschitz sharpening requires disjoint supports in $\Omega$; same-support $X \otimes X$ versus $0$ gives $1/2 > 1/4$ and is recorded as a boundary witness.

4. **Dyson finite-level matrix subtraction:** Exact matrix verification caught that $V^{(n)}_{ij} = q^{d(i,j)} - q^{n+1}$ (not $q^{d(i,j)}$) is required for exact Haar-diagonal identity $V^{(n)} + D_n I = \sum w_a K_{2^{a+1}}$ and $R_4 = 29955/32768$.

5. **3x3 tilt norm scope and `Phi_k` ordering scope:** Recorded explicitly that $\mathrm{dist} = y^2$ attains the sharp ridge $4/3$ while full 2D norm $y^2 + z^2$ carries floors $1/3$ ($\det 1/3$) and $4/9$ ($\det 4/81$), and separated `varList`-order $\Phi_k$ from order-independent `PHP`.

## 8. Verification Summary and Artifact Inventory

| Artifact | Verification result | Exact count / metric |
|---|---|---|
| [P124MasterEngine.lean](P124MasterEngine.lean) | Standalone `lean` 4.37.1 (`import Std`), 0 errors, standard axioms only | 74 public theorems (+ 1 private helper), 1,356 lines |
| [verify_p124_master_independent.py](verify_p124_master_independent.py) | 0-shared-code standalone, 3-mode byte-identical, 0 B stderr, `PYCACHE=0` | 31,147 exact `int`/`Fraction` checks (10 fault kills) |
| [verify_arith_p124.py](verify_arith_p124.py) | Standalone, 3-mode byte-identical, 0 B stderr, `PYCACHE=0` | 16,537 exact checks (12 mutation kills) |
| [verify_pde_spinglass_p124.py](verify_pde_spinglass_p124.py) | Standalone, 3-mode byte-identical, 0 B stderr, `PYCACHE=0` | 7,579 exact checks |
| [verify_motives_walls_p124.py](verify_motives_walls_p124.py) | Standalone, 3-mode byte-identical, 0 B stderr, `PYCACHE=0` | 4,796 exact checks |
| [RECURSIVE_WHY_PEEL_P124_ENGINE.md](RECURSIVE_WHY_PEEL_P124_ENGINE.md) | Four-test (`T1` to `T4`) recursive sieve across 8 passes | Strict prose gate clean (`0/0`) |
| [FINDINGS.md](FINDINGS.md) & [SHA256SUMS.txt](SHA256SUMS.txt) | Compact findings summary (`<= 30` lines) and full 14-file manifest | Strict prose gate clean (`0/0`) |
