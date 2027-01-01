# Phase-1 Discovery Map: Möbius × Eshkol `ADR-0018`, River-1-Base / Olverian / Crossbar, Hertz `2612.45457v1` & `harness-conjugacy`

**Track:** `#9504` (`LPI-479` Phase-1 Discovery Ring — `0` Lean boilerplate / `0` PR drafts / `0` Grok / `0` Astra / `SOP-23` hold / `WEIGHTS=0`).
**Exact Zero-Float Oracle:** `probe_mobius_eshkol_45457_conjugacy.py` (pure stdlib `int`/`Fraction`, `0` floats, `0` bare `assert`s, `RC=0`).

---

## Step 0 — Anti-Dupe & Law-1 Re-Entry Inventory

| Portal | Prior Status (`epistemic_rag.sqlite` / `expedition/`) | Action Taken (Law 1) |
| --- | --- | --- |
| `lianglongwu01/fused-mobius-transformer` | **`LPI-453` (`ASTRA-98`)** closed Gilbert-damping rapidity, `49/9` distortion, radius bug; **GitHub repo now HTTP 404** (only 3 unrelated forks remain on `lianglongwu01`). | Re-entered from saved `LPI-453` equations (`M_p(x)`) and collided with `tsotchke/eshkol` `ADR-0018` $\kappa$-stereographic curvature jets (`N2`). |
| `eshkol.ai` (`tsotchke/eshkol`) | `track-s241` + `LPI-455` T0 scout noted `85` Lean files; `ADR-0018` & `EshkolGrothendieckBeyondFrontiers.lean` were **unmined**. | Extracted `ADR-0018` canonical-flat gauge ($\alpha = 1, \rho = K/4$), proved exact Riemann-tensor associator jet, verified Lean `Northcott`/`Reyssat` witnesses (`N2`). |
| `river.ai/river-1-base` (`riverai-org/River-1-Base`) | `LPI-455` logged README summary only (`0` code audit). | Fetched `config.json`, `modeling_river1.py` (`1,957L`), `numerics_river1.py` (`425L`), `engram.json` (`WEIGHTS=0`); audited DS-mHC, NVFP4 `4/6`, Engram CRT, SSMax (`N2`). |
| `olverian.com/research/` & `riyabisht.com` | `LPI-455` T0 scout only (`0` exact math/stat audit). | Exact $z^2$ binomial test on `Olverian B0-v4` tables + exact $2(N-1)\times 2(N-1)$ Kirchhoff nodal solve for passive $N\times N$ memristor crossbar (`N2`). |
| `arXiv:2612.45457v1` (Jana Rodriguez Hertz) | `LPI-483` logged abstract + BAOAB non-volume-preserving check only. | Read full announcement (`1.2.1`–`1.3` + AI declaration); proved exact rational $SO(2,\mathbb{Q})$ mixing threshold `7/9`, tower accumulation, and $C^r$ bump blow-up (`N2`). |
| `CosmicScholar/harness-conjugacy` | **`0` hits in `epistemic_rag.sqlite` — completely unmined!** | Cloned (`96` Lean `4.24.0` files, `307` public thms, `0` `sorry`/`axiom`/`native_decide`); proved append-only `n0sys` obstruction + finite rectangular puncture census (`N2`). |

---

## Cluster 1 × Cluster 2 — Möbius Gyroaddition × `tsotchke/eshkol` `ADR-0018` (`N2`)

- **Stage A (Author's Own Terms):** `tsotchke/eshkol` `ADR-0018` documents an AD contract defect in constant-curvature primitives: standard Poincaré coordinates ($\alpha = 2$) have $g_K(x) = 4I/(1 + K\|x\|^2)^2 \to 4I \neq I$ as $K \to 0^-$ (factor-of-4 gradient jump, factor-of-2 distance jump, and $1/\sqrt{-K}$ attention divergence). `ADR-0018` migrates to canonical-flat gauge $\alpha = 1, \rho = K/4$ (`x_v2 = 2 x_v1`), $g_K(x) = I/(1 + \frac{K}{4}\|x\|^2)^2$, with degree-10 curvature jets for $|q| \le 2^{-8}$.
- **Stage B (Bare Exact Operator & $\mathbb{Q}[\rho]/(\rho^4)$ Curvature-Jet Theorem):**
  In canonical-flat gauge $\rho = K/4$, Möbius gyroaddition is pure rational in $\rho$:
  $$x \oplus_\rho y = \frac{(1 - 2\rho\langle x,y\rangle - \rho\|y\|^2)x + (1 + \rho\|x\|^2)y}{1 - 2\rho\langle x,y\rangle + \rho^2\|x\|^2\|y\|^2}.$$
  Exact truncated power-series arithmetic in $\mathbb{Q}[\rho]/(\rho^4)$ (zero floats!) proves:
  1. **Euclidean limit ($\rho^0$):** $x \oplus_0 y = x + y$, eliminating the `4x` Poincaré gauge jump (`g_poincare / g_adr18 = 4`).
  2. **First curvature jet ($\rho^1$):** $\left.\partial_\rho(x \oplus_\rho y)\right|_0 = \|x\|^2 y - \|y\|^2 x + 2\langle x, y\rangle y$.
  3. **Exact Infinitesimal Thomas-Wigner Associator = Constant-Curvature Riemann Tensor:**
     $$\left.\frac{\partial}{\partial \rho}\Bigl((x \oplus_\rho y) \oplus_\rho z - x \oplus_\rho (y \oplus_\rho z)\Bigr)\right|_{\rho=0} = 2\bigl(\langle y, z\rangle x - \langle x, z\rangle y\bigr) = -2\bigl(\langle x, z\rangle y - \langle y, z\rangle x\bigr),$$
     i.e., $\left.\partial_K\mathrm{Assoc}_K(x,y,z)\right|_{K=0} = \frac{1}{2}(\langle y, z\rangle x - \langle x, z\rangle y)$. This vanishes identically whenever $x \parallel y$ or $z \perp \operatorname{span}(x,y)$, giving a 1-line algebraic reason why `fused-mobius-transformer`'s fixed-axis unroll (`ASTRA-98`) cannot isolate gyration!
- **Eshkol Lean Kernel Check (`EshkolGrothendieckBeyondFrontiers.lean`, Lean 4.12.0):** Independently verified Northcott $P^1(\mathbb{Q})$ at height $B=3$: `7` coprime pairs in $[1,3]^2 \implies 2 + 2\cdot 7 = 16$ points; Reyssat `abc` triple $2 + 3^{10}\cdot 109 = 23^5$ with $\gcd = 1$, $\mathrm{rad} = 15042$, and exact $\mathrm{rad}^{16} < c^{10}$ ($q > 1.6$).

---

## Cluster 2A — `River-1-Base` (`modeling_river1.py`, `numerics_river1.py`, `engram.json`, `WEIGHTS=0`, `N2`)

Exact architectural parameter audit (`2.66T` total / `52.8B` active, `62` Latent-MoE layers, `dense_layers = 0`): routed experts = `62 * 1536 * 3 * 4096 * 2048 = 2,396,591,751,168` (`2.397T`), Engram host-DRAM tables = `(733,337,300 + 733,351,712) * 160 = 234,670,241,920` (`234.67B`). Four exact operators audited directly from code:

1. **DS-mHC Sinkhorn Sub-Stochastic Contraction (`modeling_river1.py:495-503`):** Every Sinkhorn step divides by `sum + hc_eps` (`hc_eps = 1e-6`), breaking Birkhoff polytope $B_4$ double stochasticity. Exact rational fixed point $x^* = (1-\varepsilon)/4$ yields strict sub-stochastic row/column sum **`999999/1000000 < 1`**, and any sparse column with pre-norm sum $S_j = \varepsilon$ loses **`50%` (`1/2`)** of its mass in one step!
2. **Adaptive NVFP4 `4/6` vs `6`-Max Grid Characterization (`numerics_river1.py:263`):** Exact `Fraction` E2M1 rounding (`{0, 1/2, 1, 3/2, 2, 3, 4, 6}`) proves neither grid dominates universally:
   - Peak `1` + 15 entries at `5/6`: `6`-max MSE = `5/12`, `4`-max (`4/6`) MSE = `5/48` -> **exact `4x` MSE reduction** for `4/6`.
   - Peak `1` + 15 entries at `1/3`: `6`-max MSE = **`0`**, `4`-max MSE = **`5/192`** -> exact reverse dominance!
   - Direct collision with `Moissanite-Labs/kernels` `sm120-nvfp4-fwht-sass`.
3. **`EngramHash` CRT Bottleneck & Pigeonhole `8/8` Simultaneous Collisions (`modeling_river1.py:231-242` + `engram.json`):**
   - **Steelman verified:** `48/48` moduli across layers `1` and `30` are genuine primes; offsets match exact cumulative sums (`733,337,300` & `733,351,712`); all 8 multipliers are odd; `max_prod = 79,749 * 87,943,676,100,345 = 7,013,420,225,326,413,405 < 2^63` (exact signed int64).
   - **Obstruction:** All 8 heads reduce the **same** 63-bit XOR `rolling` value modulo 8 primes (`199`-bit CRT product throttled to `63` bits!). With `79,750` unique mapped IDs, 4-gram space is `79,750^4 = 40,450,400,253,906,250,000 > 4.38 * 2^63`, forcing at least **`31,227,022,967,051,474,192`** correlated **`8/8` simultaneous multi-head collisions** by Pigeonhole!
4. **Clipped SSMax (`modeling_river1.py:72`) Exact Crossover & Log-Entropy Fit:** Exact non-differentiable kink at `p_* = 4095` (`base = 1 + 4096/2048 = 3 -> base/3 = 1`). At `1M` context (`p = 1,048,575`), `base/3 = 171`, satisfying `(5/3)^{10} < 171 < (1673/1000)^{10}` (`171^{0.1}` matches `ln(1M)/ln(4K) = 5/3` within `0.33%`), while at `64K` (`p = 65,535`), `base/3 = 11 < (4/3)^{10}` (strict undershoot of `ln(64K)/ln(4K) = 4/3`).

---

## Cluster 2B — `Olverian B0-v4` & `riyabisht.com` Memristor Crossbar (`N2`)

- **`Olverian B0-v4` (`425M`, `.omem` compiled latent memory):** Exact two-proportion $z^2$ tests on published `n = 300` reading scores:
  - `SciQ-EN` (`286/300` vs `204/300`): **`z^2 = 40344/539` (~`74.85`)** — real signal.
  - `Belebele-ES` (`134/300` vs `105/300`): **`z^2 = 504600/86279` (~`5.85`)** — real signal.
  - `BoolQ-EN` (`188/300` vs `184/300`, `+1.34 pp`): **`z^2 = 200/1767` (~`0.113`)** — statistically indistinguishable from noise!
  - Blind graduation contrastive pair-flip rate is `50.0%` (`15/30`, coin flip), the `k=20` comparison mixes Olverian `k=20` against `Qwen2.5-0.5B` `k=3`, and `.omem` architecture / byte footprint are undisclosed.
- **`riyabisht.com` Passive $N \times N$ Memristor Crossbar Kirchhoff Obstruction:** Exact Gaussian elimination of the $2(N-1)\times 2(N-1)$ Kirchhoff nodal Laplacian (target row at $V=1$, target col at $V=0$, unselected lines floating, uniform background conductance $G_0$) proves:
  $$G_{\text{eff}}(N) = G_{\text{target}} + \frac{(N-1)^2}{2N - 1} G_0.$$
  Exact ratios: `N=2: 1/3`, `N=4: 9/7`, `N=8: 49/15`, `N=10: 81/19` (`> 4.26x`), `N=16: 225/31` (`> 7.26x`), `N=64: 3969/127` (`> 31.25x`). This $O(N)$ sneak-conductance collapse of read SNR is the exact physical obstruction explaining why passive memristors cannot be addressed directly from a linker script without 1T1R selectors or heavy peripheral circuitry.

---

## Cluster 3A — `arXiv:2612.45457v1` (Jana Rodriguez Hertz, `N2`)

- **T0 Scope & Provenance:** 10-page **research announcement** (Section 1 strategy only, full proofs not yet posted; explicit `AI USE DECLARATION` crediting ChatGPT with entropy formula `(1.1)` and Claude with diagonal-perturbation localization estimates). Theorem 1.1 requires exact volume preservation ($\sum \lambda_i = 0$ so Pesin's formula holds for both $g$ and $g^{-1}$).
- **Bare Exact Operator (Rational $SO(2, \mathbb{Q})$ Spectral-Mixing Threshold & $C^r$ Blow-Up):**
  On a volume-contracting hyperbolic subbundle $D = \operatorname{diag}(\lambda_1, \lambda_2)$ with $\lambda_1 > 1 > \lambda_2 > 0$ and $\lambda_1 \lambda_2 < 1$ (model: `diag(2, 1/4)`, $\det = 1/2$), a 1-step rotation $R_\theta \in SO(2, \mathbb{Q})$ drives $\Delta(R_\theta D) = \operatorname{tr}^2 - 4\det < 0$ (complex-conjugate eigenvalues, BOTH Lyapunov exponents equal to $\frac{1}{2}\log(\lambda_1 \lambda_2) < 0$) **if and only if** $|\sin\theta| > \frac{\lambda_1 - \lambda_2}{\lambda_1 + \lambda_2} = \frac{7}{9}$:
  - `(4, 3, 5)` ($\sin = 3/5 < 7/9$): $\Delta = 31/25 > 0$ (fails to mix).
  - `(5, 12, 13)` ($\sin = 12/13 > 7/9$): $\Delta = -3383/2704 < 0$ (mixed strictly negative).
  - Tower accumulation with tiny $C^1$ rotation `(24, 7, 25)` ($\sin = 7/25$): step 1 unmixed ($\Delta = 1666/625 > 0$), 4 accumulated steps mixed ($\Delta = -2682049150991/2441406250000 < 0$, $\det = 1$).
  - **$C^r$ ($r \ge 2$) Obstruction:** Localizing a $C^1$-small rotation ($\varepsilon = 1/100$) onto a shrinking tower base ($\delta = 1/1000$) blows up the $C^2$ norm by $\varepsilon/\delta = 10$ ($\varepsilon/\delta^{r-1} \to \infty$), pinpointing why Hertz's Section 1.3 $C^r$ ($r \ge 2$) density remains open.

---

## Cluster 3B — `CosmicScholar/harness-conjugacy` (`#9493 U-5` Re-Entry, `N2`)

- **Stage A Audit (Ryan Kung, `lispmachinelab`):** `96` Lean `4.24.0` files, `307` public theorems, **`0` `sorry`**, **`0` `axiom`**, **`0` `native_decide`**, pure `Init`/`Std` (zero Mathlib). Main results:
  1. `UniversalIso.characterization`: `Complete M <-> Nonempty (Iso M T)` (stateful Rogers/Myhill conjugacy, proved independently by alternating paths and multi-call reduction from Vereshchagin-Shen Theorem 30; `Flattening.lean` exhibits an explicit counterexample to single-call pair-flattening).
  2. `PointTest.no_sync`: synchronous product `Product.D` forces rectangular success sets and cannot puncture a single point (`¬ Punctures Product.D`), separating it from `T`.
  3. `Width.least` & `Width.tie`: sharp minimum interface width is **3** live value slots (`2` fail for any universal machine); `Product.D` ties `T` at width 3 and rank-1 generation yet fails `Complete` and fails `RelayMinimum` (`Optimal M <-> Feasible M 1 <-> Complete M`) for every finite budget `k`.
- **Stage B New Collisions & Exact Obstructions:**
  1. **Append-Only / Audit-Monotone Harness Obstruction (`Foundation-0/n0sys` × `HarnessLisp.State.invariant`):** `State.invariant` proves that on ANY `Complete` machine, every transition-preserved state predicate $P : S \to \mathrm{Prop}$ is constant ($P(s) \iff P(t)$ for all $s, t$). Consequently, **any** append-only or resource-monotone harness (`n0sys`'s append-only content-addressed `EvidenceGraph` with monotone `seq`, bounded step/gas runners, or monotone capability sandboxes) admits the preserved nontrivial predicate $P_1(s) := (\mathrm{seq}(s) \ge 1)$ (`False` at `start`, `True` after 1 append) -> **provably non-`Complete`, non-conjugate to `T`, and impossible for `RelayMinimum` recovery!**
  2. **Exact Finite Rectangular-Puncture Census:** Over any $m \times n$ product grid ($m, n \ge 2$), exact rectangular subset count is $(2^m - 1)(2^n - 1) + 1$ out of $2^{mn}$ (`2x2`: `10/16`, `2x3`: `22/64`, `3x3`: `50/512`), with **`0`** single-point punctures rectangular.

---

## SOP-27 Why-Peel Summary & SOP-22 Forward Unlocks (`U-1..U-5`)

| Unlock | Target Repo | Exact Mathematical Core | Verdict |
| --- | --- | --- | --- |
| **`U-1`** | `[REDACTED_SECRET:private_org_ref]` | Pure-`Init` Lean 4 formalization of **Append-Only / Monotone Harness Non-Conjugacy** (`n0sys` × `HarnessLisp.State.invariant`) + finite $m \times n$ rectangular puncture obstruction `(2^m-1)(2^n-1)+1` vs `2^{mn}` & `0` rectangular punctures (colliding with `definition#44` `I_1` / `FugueMax`!). | **`ESCALATE_TO_PROVER`** |
| **`U-2`** | `Moissanite-Labs/kernels` | Pure-`Init` Lean 4 formalization of **`River-1` Architecture & `ADR-0018` Geometry Obstructions**: $\mathbb{Q}[\rho]/(\rho^4)$ Möbius associator = $\frac{1}{2} R(x,y)z$ + `4x` gauge jump, DS-mHC Sinkhorn `1-eps` sub-stochasticity, NVFP4 `4/6` vs `6`-max exact `4x` / `0` vs `5/192` crossover, `EngramHash` `63`-bit vs `199`-bit CRT Pigeonhole `>3.12e19` `8/8` collisions, and clipped SSMax `p_*=4095`. | **`ESCALATE_TO_PROVER`** |
| **`U-3`** | `Foundation-0/math0` | Pure-`Init` Lean 4 formalization of **Hertz $SO(2,\mathbb{Q})$ Spectral-Mixing Threshold** $|\sin\theta| > (\lambda_1-\lambda_2)/(\lambda_1+\lambda_2)$ + tower accumulation + $C^r$ blow-up AND **Passive $N\times N$ Crossbar Kirchhoff Sneak-Path Theorem** $G_{\text{sneak}} = \frac{(N-1)^2}{2N-1} G_0$. | **`ESCALATE_TO_PROVER`** |
| **`U-4`** | `tsotchke/eshkol` | Re-enter `tsotchke/eshkol` `proofs/lean/` (`EshkolGrothendieck*`, `EshkolProbabilitySheafHoare`, `EshkolStochasticBLCConfluence`) for axiom/operator audit (`Law 1`). | **`RE_ENTER_PORTAL`** |
| **`U-5`** | All 3rd-party repos | `CosmicScholar/harness-conjugacy`, `tsotchke/eshkol`, `riverai-org/River-1-Base`, `olverian`, `arXiv:2612.45457v1`: read-only analysis only (`0` external PRs/issues). | **`HOLD_NO_PR`** |
