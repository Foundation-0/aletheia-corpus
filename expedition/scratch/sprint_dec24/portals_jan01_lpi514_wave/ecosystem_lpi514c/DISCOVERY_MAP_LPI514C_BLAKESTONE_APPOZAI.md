# Discovery Map — LPI-514C: Law-1 Deep-Ecosystem Sweep (`blakestone-x` & `Appozai/Conjectures-Solved`)

**Track:** `LPI-514C` (Phase-1 Discovery Ring — Law-1 Deep-Ecosystem Sweep)  
**Date:** 2027-01-01  
**Governance Compliance:**
- **`LPI-479` Two-Phase Wall:** Strictly Phase-1 Discovery + adversarial auditing of upstream Lean/Python/paper artifacts. **ZERO** Lean boilerplate or PR drafts of our own.
- **`SOP-23` STRICT HOLD (`HOLD_NO_PR`):** Read-only reconnaissance only. Zero public PRs, zero issues, zero comments on any `blakestone-x/*` or `Appozai/*` repository.
- **Compute / Model Hygiene:** Pure CPU/context + Lean `4.37.1` live audit via `host_resource_guard.py --pool lean` in ephemeral `/tmp` (cleaned). Zero Grok, zero Astra, zero GPU, zero host-path leaks.
- **Companion Zero-Shared-Code Oracle:** `probe_lpi514c_blakestone_appozai.py` (`0` bare `assert`s; 3-mode byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`).

---

## 1. Law-1 T0 Ecosystem Inventory

### 1.1 `blakestone-x` GitHub Organization & `blakestone-x/math`

| Metric | Exact Verified Count | Notes |
|---|---:|---|
| Public repositories under `blakestone-x` | **32** | Cataloged in `blakestone_repos.tsv` (`blakestone-x/math` is primary research hub; PR #8 splits science projects to `blakestone-x/science`). |
| Branches on `blakestone-x/math` | **7,715** | Paginated full enumeration (`blakestone_math_branches.tsv`), correcting unpaginated page-1 `30`: `4,996` `fathom/*`, `240` `kelvin/*`, `90` `review-*`, `2,389` other. |
| Pull requests on `blakestone-x/math` | **21** | `6` open (`#2, #3, #4, #5, #6, #8`), `15` closed (`#1, #9..#22` — Kelvin review PRs `#9..#22` from Dec 28–29, 2026). |
| `Mathematical-Physics/` `.lean` files | **148** | Across **34** unique folders (`blakestone_mathphys_lean.txt`), retrieved via direct subtree SHA because root recursive tree (`>100k` entries) truncates at `2,788` `.lean` files. |
| High-priority `Mathematical-Physics/` targets excavated | **8** | `OpenAI-NavierStokes-ReturningProfiles`, `OpenAI-NavierStokes-RemoteRapidBreakdown`, `Baez-NavierStokes-NoSlipCube-SteadyForcingFromRest-Conditional-20270101` (30 `.lean` files), `HuKim-pAdicAffineEuler`, `Kelvin-OpenAI390`, `Kelvin-OpenAI391`, `OpenAI-VacuumCollapse-{FiniteCurvatureRecord,OpticalReturnClock}`, `Yang-Mills-conditional-gap`. |

### 1.2 `Appozai/Conjectures-Solved`

| Metric | Exact Verified Count | Notes |
|---|---:|---|
| Resolved conjectures | **51** | **33** proved, **18** refuted by counterexample (`51` `PROOF.md` + `51` `.lean` files). |
| Toolchain & imports | Lean `v4.37.0-rc1` + Mathlib | **51 / 51** files contain `import Mathlib` (`0` zero-Mathlib `Init`/`Std`-only files). |
| `sorry` / `admit` / `axiom` / `native_decide` | **0** | Regex scan matched 6 doc-comment occurrences only ("No `native_decide`, `sorry`, or additional axioms"; English verb "admit"). Zero actual tactic/axiom leaks. |
| `set_option maxHeartbeats 0` | **6 files** | `AdditiveSinkWallDuality`, `EllipticFocalFibonacci`, `Graffiti171`, `Graffiti255`, `Graffiti271`, `ParetoCheegerCounterexample` (+ `13` finite heartbeat overrides up to `4,000,000` across `FactorialHarmonic`, `PolygonAreaConjecture`, `PolygonPowerSum`, `PolynomialDeletion`, `RepunitParity`, `SmarandachePrimeBlocks`). |
| `set_option maxRecDepth` overrides | **11 occurrences** | Peak **`1,000,000`** in `ParetoCheegerCounterexample.lean`; `100,000` in `Graffiti171` & `Graffiti255`. |

---

## 2. Live Formal-Verification & Specification-Boundary Audits

### 2.1 Live `uncached_axiom_audit.lean` on `blakestone-x/math` Standalone Lean Files

Compiled from clean source on **Lean `4.37.1`** (`commit 6be762c4573d`) under `host_resource_guard.py --pool lean` into an ephemeral temp directory (subsequently deleted) and audited with `uncached_axiom_audit.lean --compare-lean-cache --fail-on-cache-bug` (closes Lean 4's `Lean.CollectAxioms` premature-cache bug and adds kernel-closure `inductInfo`/`ctorInfo`/`recInfo` edges):

| Upstream `blakestone-x/math` Module | Imports | Roots Audited | Exact / Hardened Nodes | Fixed-Point Passes | Axioms (Exact = Hardened = Cached) | `policy / cache_bug / kernel_extra` | Toolchain / Hygiene Findings |
|---|---|---:|---:|---:|---|---|---|
| `watanabe/Walks.lean` | `Std` | 7 | `1,578` / `1,631` | 16 | `[propext, Classical.choice, Quot.sound]` | `0 / 0 / 0` | **PASS**; 10 `if_pos`/`if_neg` deprecation warnings on Lean 4.37.1. |
| `watanabe/Five.lean` | `Std` | 4 | `1,801` / `1,884` | 16 | `Five.test=[]`; `positive,full=[propext,Classical.choice]`; `opposite=std` | `0 / 0 / 0` | **PASS**; uses `set_option maxRecDepth 8192`. |
| `watanabe/Quadratic.lean` | `Std` | 3 | `74` / `85` | 2 | `squareDiff,factor=[]`; `endpoint=[propext]` | `0 / 0 / 0` | **PASS**; zero warnings, pure ordered-ring algebra. |
| `watanabe/Delay.lean` | `Std` | 2 | `108` / `123` | 3 | `[propext]` | `0 / 0 / 0` | **PASS**; zero warnings; angular root counts remain on paper. |
| `A084481/TransferCertificate.lean` | `Lean.Elab.Tactic.Omega` | 1 | `1,423` / `1,474` | 16 | `[propext, Classical.choice, Quot.sound]` | `0 / 0 / 0` | **PASS**; proves transfer-matrix recursion identity; combinatorial bijection stays on paper. |
| `A105801/Proof.lean` (`A105801`, `A181717`) | `Std` | 6 | `1,722` / `1,773` | 15 | `[propext, Classical.choice, Quot.sound]` | `0 / 0 / 0` | **PASS**; 7 `if_pos`/`if_neg` deprecation warnings on Lean 4.37.1. |
| **Total (6 standalone modules)** | — | **23** | **6,706 / 6,970** | — | Standard / zero axioms only | **`0 / 0 / 0`** | Zero Lean 4 cache-underreport bugs or hidden axioms detected. |

*(Technical note: `uncached_axiom_audit.lean --compare-lean-cache` loads `import Lean` + `import Std` into the interpreter and exceeds `-M 2048`, requiring `-M 8192` to complete cleanly in ~3s per module.)*

### 2.2 CRITICAL Specification-Boundary Audit: `Baez-NavierStokes-NoSlipCube-SteadyForcingFromRest-Conditional-20270101`

- **Scope:** `30` `.lean` files (`Lean 4.19` + Mathlib), `16` PDFs, `KernelReplay.lean` replaying `73,713` constants for `12` target declarations (`kernel-replay.txt`: axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`).
- **Critical Finding — Uninstantiated 4-Hypothesis Abstract Interface:**
  In `Sampling.lean`, the headline theorem is:
  ```lean
  theorem failure_of_stable (R : ProfileClass) (h : R.Stable) (J : RestartLaws P)
      (L : WallLaws P.m q C) (M : ModeLimits P e) : PositiveFailure P e :=
    failure_from_return (uniform_of_stable h) J L M
  ```
  **ALL FOUR PDE/analytic pillars** — existence of a compact stable returning family (`R.Stable`), rescaled mild-solution restart laws (`RestartLaws P`), no-slip cube Stokes wall-transfer estimates (`WallLaws P.m q C`), and finite-mode Stokes eigenbasis convergence (`ModeLimits P e`) — are passed as **abstract structure hypotheses** and NEVER instantiated by any 3D Navier–Stokes PDE object in Lean! `VERIFICATION.md` transparently concedes: *"That check alone does not supply the existence of a stable class or establish the no-slip instance of those hypotheses."*
- **Heartbeat Audit:** Contains **15** `set_option maxHeartbeats` overrides across `12` files, peaking at **`1,500,000`** (`PathUnique.lean`, `WallLaws.lean`), `1,300,000` (`WallTransfer.lean` ×2), and `1,200,000` (`CubeFlow.lean`, `PhysicalInput.lean`, `Sampling.lean`, `WallLoss.lean`).
- **Honest Verdict (`N1`):** Clean, honest conditional formalization of the *abstract* Gaussian-measure openness and Banach-contraction transfer layer; **NOT** a machine-checked proof of 3D no-slip cube Navier–Stokes blow-up or disproof of Baez's conjecture.

### 2.3 Critical Audit of `Appozai/Conjectures-Solved` Flagship Certificates

| Target (`Appozai/Conjectures-Solved`) | Claimed Status & Key Parameters | Adversarial Audit Catch | Our Strict Improvement / Discovery |
|---|---|---|---|
| `WiesnerMedialMagma.lean` (`1,086L`, `MO 513835`) | Refuted: `PROOF.md` cites `n = 4,433` (`q = 4`), `wiesner_conjecture_false` instantiates `ZMod 5` (**`n = 16,401`**, `r ≤ 4,526 < 8,200`). | **(1) Spec/prose drift:** Lean instantiates `q = 5` (`16,401`), not `4,433`. **(2) Noncomputable:** uses `Classical.choose` (`pickRay`). **(3) Crude `q^4` bound** ignores rank-1 vs. rank-2 kernel splitting, missing `q = 3` entirely. | **`U-3` (`N2`):** Universal nilpotent-2 mediality + rank-balanced `Mat23(F_3)` (`0` `Classical.choose`!) cuts order to **`n = 847`** (`19.36×` smaller, zero greedy), **`n = 538`** (`30.48×` smaller, 1-line affine formula), and **`n = 458`** (`35.81×` smaller than Lean `16,401`, `9.68×` smaller than `4,433`)! |
| `ParetoCheegerCounterexample.lean` (`198L`) | Refuted: single graph `n = 16, 51` edges, `h = 9/5`, `∑x = 14 < 14.4 = 8·(9/5)` (ratio `35/36 = 0.9722`). | **(1) Heavy brute force:** `maxRecDepth 1000000`, `maxHeartbeats 0`, `2^{16}` `decide +kernel`. **(2) Vanishing artifact:** `35/36` violation comes solely from odd-`r` rounding (`+0.5`) and disappears as `r → ∞`. | **`U-4` (`N2`):** **(a)** Smaller sparse witness **`n = 14, 40` edges** (`h = 7/4`, `12 < 49/4`, `4×` fewer subsets); **(b)** compact **`n = 14, 55` edges** (`h = 25/7`, `24 < 25`, ratio `24/25 = 0.96`); **(c)** **infinite `n = 20s` family (`∀ s ≥ 1`)** with permanent ratio **`9/10 = 0.90`** proved analytically via 6-vertex concave-quadratic theorem (**0** brute-force cuts, **0** `maxHeartbeats 0`)! |
| `PrimeBasisCyclicity.lean` (`101L`, `MSE 5146318`) | Refuted: `G = S_3` with `n = 1, P = G \ {1}`. | **Degenerate `n = 1` spec loophole:** `P = G \ {1}` works for EVERY group when `n = 1` is permitted; genuine `n ≥ 2` problem is untouched. | **`U-5a` (`N2`):** Universal `n ≥ 2` group obstructions (`P ∩ P^{-1} = ∅`, no involutions, `(P^{-1}P) ∩ (P ∪ P^{-1}) = ∅`, **`3|P| ≤ |G|`** universally, constant-size collapse `|P| = 1`) + exhaustive zero-hit proof across **24** cyclic & noncyclic groups up to order `21` (plus earlier checks through order `27`). |
| `FactorialHarmonic.lean` (`6,626L`, `MSE 2641690`) | Refuted: `5113^2 | S_{9307}`, `S_n = ∑_{k=1}^n (k! H_k)^2`. | Valid counterexample, but uses a **`6,626`-line** unrolled 20-step `rfl` script (`maxHeartbeats 1000000`) and misses the structural `2p - 1` finiteness theorem. | **`U-5b` (`N2`):** Universal **`2p - 1` Tail-Stabilization Theorem** (`p | k! H_k` for all `k ≥ 2p` ⇒ `S_n ≡ S_{2p-1} (mod p^2)` for all `n ≥ 2p - 1`), turning `∀ n ∈ ℕ` into a finite `n < 2p` check and proving **`p = 5113` (`n = 9307`) is the UNIQUE hit across ALL `n ≥ 1` for EVERY prime `p < 5,200`**! |

### 2.4 Audit of Other `blakestone-x/math` Mathematical-Physics Papers

| Folder (`blakestone-x/math/Mathematical-Physics/`) | Verdict | Technical Summary |
|---|---|---|
| `OpenAI-NavierStokes-ReturningProfiles-ExactLogPeriodicTerminalSpectralLaw` | **`N1` → Unlocks `U-1` (`N2`)** | Proves `q E_T(q) = B_{0,1}(\log q) + O(q^{-\gamma})` (`B_{0,1}` continuous, positive, `D`-periodic), explicitly leaving oscillation bounds open. Unlocks our universal monotonicity-cone ceiling (`U-1`). |
| `OpenAI-NavierStokes-RemoteRapidBreakdown-ExactInitialObservationNonidentifiability` | **`N1` + Sharpening** | Valid conditional proof via parabolic scaling `A_\lambda(x) = \lambda a_*(\lambda x)` (`E(0) = O(\lambda^{-1}) → 0`). Sharpened by our exact scale-invariant **Energy × Enstrophy Uncertainty Floor** `E_\lambda \Omega_\lambda = E_1 \Omega_1 \ge \|a_*\|_{\dot H^{1/2}}^4`, proving arbitrarily small initial energy forces initial enstrophy `\Omega(0) \ge c / E(0) \to \infty` (`\sim T^{-1/2}`). |
| `HuKim-pAdicAffineEuler` (refining Hu–Kim `arXiv:2612.47980` Lemma 4.3) | **`N1` → Unlocks `U-2` (`N2`)** | Proves `|∑_{j=l}^{l+k-1} min(t, v_p(y-j)) - k W(t,p)| ≤ ⌈t⌉` (`check.py`, `manuscript.tex`). Strictly beaten by our exact two-sided sharp bound `t - W(t,p)` (`U-2`). |
| `Kelvin-OpenAI390` (`Null-Affine-Clock`) | **`N1`** | Valid kinematic Lorentzian theorem + explicit critical `O(y^{-1/2})` counterexample `A(y) = \kappa \sqrt{y}` with exact `T/(L/b) = (5 - 4\sqrt{Y})/Y^2 > 1` (`∀ Y ∈ (0,1)`). Not vacuum Einstein. |
| `Kelvin-OpenAI391` (`Orbit-Resolved-Energy-Concentration`) | **`N1`** | Valid conditional refinement of OpenAI family 391 via fiberwise `H^1` Dirichlet Poincaré on orbit fibers. |
| `OpenAI-VacuumCollapse-{FiniteCurvatureRecord,OpticalReturnClock}` | **`N0 / N1`** | Conditional Gibbs/LDP rate scaling `I(r) = (r/A) J(A/r)` and piecewise-linear period-estimator applications; standard machinery, no new universal law. |
| `Yang-Mills-conditional-gap` | **`N0`** | Explicitly labeled expository spectral-measure implication from exponential transfer decay; zero continuum Yang–Mills mass-gap claim. |

---

## 3. Stage A → Stage B Operator Stripping & Live `epistemic_rag.sqlite` Collisions

Queried live against `epistemic_rag.sqlite` (**`2,088` nodes**, **`30,650` edges**):

| Discovery | Stage A (Domain Surface) | Stage B (Stripped Pure Operator) | Live `epistemic_rag.sqlite` Collisions |
|---|---|---|---|
| **`U-1`** | Returning 3D Navier–Stokes terminal cumulative energy spectrum `q E_T(q) \sim B(\log q)` | Positive `D`-periodic cone `\{B > 0 : e^{-s} B(s) \text{ non-increasing}\}` (`d\nu(s+D) = e^{-D} d\nu(s)`) — extreme rays are translated geometric combs `e^s \mathbf{1}_{[0,D)}` | `lpi:LPI-463`, `lpi:LPI-467`, `lpi:LPI-469`, `lpi:LPI-470`, `lpi:LPI-491`, `lean:.../NavierStokes.lean` (47 thms) |
| **`U-2`** | `p`-adic affine Euler resolvent prefactor (Hu–Kim Lemma 4.3) | Zero-mean periodic step-valuation cocycle `f(j) = \min(t, v_p(j)) - W(t,p)` on `\mathbb{Z}/p^{K+1}\mathbb{Z}` whose partial-sum range equals its single-spike + Legendre-complement amplitude `t - W(t,p)` | `lpi:LPI-422`, `portal:P231` (`0thernes/ultrametrica`), `portal:P586` (ultrametric affine rigidity), `portal:P777` |
| **`U-3`** | Wiesner finite commutative medial magma (`r(S) \ge \lfloor (n-1)/2 \rfloor`) | 2-step nilpotent magma `(S*S)^2 = \{0\}` parameterized by symmetric edge-coloring `\mu : M \times M \to V` over intersecting family with master threshold `t/d < \frac{1}{2} - \frac{v}{2m}` + rank-1/rank-2 kernel stratification in `Mat_{2\times 3}(\mathbb{F}_q)` | `lpi:LPI-502` (affine/finite-geometry operators), `portal:P586` |
| **`U-4`** | Pareto-maximal cut-polytope vectors vs. `\lfloor n/2 \rfloor h(G)` | Concave-quadratic cut functional on multi-clique + universal-core blowups with exact `s`-regular matching lower bound `\mathrm{cut}_{A,B} \ge s|a - b|`, minimizing at 6 extreme vertices of the ordered simplex `P(k)` | `portal:P089` (cross-field cut/Cheeger spectral operator) |
| **`U-5`** | Prime-basis group partitions (`MSE 5146318`) & factorial-harmonic squarefreeness (`MSE 2641690`) | **(a)** Product-set non-overlap `(P^{-1}P) \cap (P \cup P^{-1}) = \emptyset` forcing `3|P| \le |G|` & stabilizer collapse; **(b)** `p`-adic factorial-harmonic vanishing `v_p(k! H_k) \ge 1` for `k \ge 2p` inducing exact mod-`p^2` periodicity cutoff at `2p - 1` | `portal:P659` (`p^{3r}` Wolstenholme/harmonic supercongruences), `lpi:LPI-451`, `lpi:LPI-503` |

---

## 4. SOP-27 Why-Peeling, T1–T4 False-Bedrock Sieve & Brutal `N0 / N1 / N2` Verdict

### 4.1 Killed / Filtered Items (`N0` / `N1`)
- **`N0` Kills (Do NOT promote to Phase-2):**
  - `Yang-Mills-conditional-gap` (T1: textbook spectral-measure tautology).
  - `OpenAI-VacuumCollapse-{FiniteCurvatureRecord,OpticalReturnClock}` (T2: wrapper on standard LDP/return-clock algebra).
  - `Appozai/PrimeBasisCyclicity.lean` as a refutation (T3: exploits degenerate `n = 1` wording loophole rather than resolving `n ≥ 2`).
- **`N1` Upstream Valid Results (Receipted, Not Re-Proved):**
  - `Baez-NavierStokes` conditional Lean bundle (valid abstract Gaussian/Banach transfer; PDE hypotheses uninstantiated).
  - `blakestone-x/math` 6 audited standalone Lean modules (`Walks`, `Five`, `Quadratic`, `Delay`, `TransferCertificate`, `A105801Proof` — all `0/0/0` uncached axiom audit).
  - `Kelvin-OpenAI390`, `Kelvin-OpenAI391`, `OpenAI-NavierStokes-RemoteRapidBreakdown` (with our `E\Omega` floor sharpening noted).

### 4.2 Five Verified `N2` Discoveries

#### `U-1` (`N2`) — Universal Log-Periodic Cumulative Energy-Spectrum Modulation Ceiling
- **Why-Peel:** Stone's terminal spectral law leaves modulation bounds of `B_{0,1}` open, yet `E_T(q) = \|P_{\ge q} u_T\|_2^2` is monotone non-increasing in `q = e^s`, which forces `e^{-s} B(s)` to be non-increasing (`-d(e^{-s} B(s)) = d\nu(s) \ge 0` with `d\nu(s+D) = e^{-D} d\nu(s)`). Every normalized `B` is therefore a convex mixture of cyclic translates of the geometric comb `B_{\mathrm{comb}}(s) = e^s` on `[0, D)`.
- **Exact Universal Theorems (every returning profile of period `D > 0`):**
  1. **Dynamic-range ceiling:** `1 \le B_{\max}/B_{\min} < e^D` (strict for continuous `B`; sharp in weak limit on comb).
  2. **Fourier-harmonic ceiling:** `|c_m| / c_0 \le (1 + (2\pi m / D)^2)^{-1/2}` for all `m \in \mathbb{Z}` (sharp on comb, forcing universal `O(1/|m|)` spectral-harmonic decay).
  3. **Exact Parseval–hyperbolic-cotangent variance ceiling:**
     $$\frac{\operatorname{Var}(B)}{(\overline{B})^2} \le \frac{D}{2}\coth\!\left(\frac{D}{2}\right) - 1 = \frac{D^2}{12} - \frac{D^4}{720} + \cdots$$
     At dyadic period `D = \log 2`: `\operatorname{Var}(B)/(\overline{B})^2 \le \frac{3}{2}\log 2 - 1 \approx 0.039720771`, capping RMS log-periodic modulation strictly below **`19.930%`** of mean!
  4. **Exact discrete `N`-point log-grid law (pure-`Init` `ℚ`/integer ready):** On `B_{j+1} \le r B_j` (`r > 1`, cyclic mod `N`), `B_{\max}/B_{\min} \le r^{N-1} < r^N` and
     $$\frac{\operatorname{Var}(B)}{(\overline{B})^2} \le \frac{N(r^N + 1)(r - 1)}{(r^N - 1)(r + 1)} - 1,$$
     with exact equality on the discrete comb `B_j = r^j`.

#### `U-2` (`N2`) — Exact Two-Sided Sharp `p`-Adic Truncated-Valuation Discrepancy Law
- **Why-Peel:** Both Hu–Kim (`arXiv:2612.47980` Lemma 4.3) and Stone (`HuKim-pAdicAffineEuler`) bound the truncated-valuation discrepancy by `⌈t⌉`, discarding the positive mean `W(t,p) = \sum_{m=1}^{K} p^{-m} + \theta p^{-(K+1)} = \frac{1 - p^{-K}}{p - 1} + \theta p^{-(K+1)}` (`K = \lfloor t \rfloor`, `\theta = t - K \in [0,1)`).
- **Exact Sharp Theorem (`∀ p \ge 2, t \ge 0, y, l \in \mathbb{Z}, k \ge 1`):**
  $$\left|\sum_{j=l}^{l+k-1} \min(t, v_p(y - j)) - k W(t, p)\right| \le t - W(t, p),$$
  with **EXACT ATTAINMENT OF BOTH SIGNS**:
  - `+(t - W(t,p))` attained at `k = 1, l = y`.
  - `-(t - W(t,p))` attained at `l = y + 1, k = p^{K+1} - 1` (and already at `k = p^K - 1` for integer `t = K`, recovering Legendre's exact factorial-valuation formula `v_p((p^K - 1)!) = \frac{p^K - 1}{p - 1} - K`).
- **Quantitative Gain:** Beats Stone/Hu–Kim's `⌈t⌉` universally (`2×` at `(p=2, t=1)`, **`6×`** at `(p=2, t=1/3)`, `\infty\times` as `t \to 0^+`), tightening the `p`-adic affine Euler resolvent prefactor directly from `p^{\lceil t \rceil}` to `p^{t - W(t,p)}`.

#### `U-3` (`N2`) — Constructive Rank-Balanced `Mat_{2\times 3}(\mathbb{F}_3)` Counterexamples Shattering Appozai's Wiesner Record
- **Why-Peel:** Appozai's `CounterMagma` is 2-step nilpotent (`(S*S)^2 = \{0\}`), so commutativity + mediality hold automatically for *any* symmetric `\mu : M \times M \to V` over *any* subset `M \subseteq Mat_{2\times 3}(\mathbb{F}_q)`. The master threshold for intersecting supports `|L(A)| = d`, `\max_{A \ne B} |L(A) \cap L(B)| = t` is `t/d < \frac{1}{2} - \frac{v}{2m}`. Minimal matrix dimensions satisfy `(r-1)(k-1) > 0` and `k > r` ⇒ `Mat_{2\times 3}`, and minimal field is `q = 3` (`4/13 = 0.3077 < 1/2 - 117/(2m)` for `m > 304.2`; `q = 2` fails). In `Mat_{2\times 3}(\mathbb{F}_q)`, the `q^4` matrices agreeing with `A` on ray `r` stratify exactly as `1 + (q+1)(q^2-1) + (q^2-1)(q^2-q) = q^4` (`1 + 32 + 48 = 81` at `q = 3`), giving `q + 1 = 4`-fold load-balancing freedom on rank-1 pairs that Appozai's `Classical.choose` + crude `q^4` bound completely missed.
- **Three Exact Constructive Counterexamples (ZERO `Classical.choose`!):**
  1. **Full `Mat_{2\times 3}(\mathbb{F}_3)` (`n = 847`, `v = 117`, `m = 729`):** 1-line deterministic rule `common[(a + b) % len(common)]` gives `max_deg = 72`, exact `r(S) = 356`, universal row-frequency bound **`357 < 423 = \lfloor (847-1)/2 \rfloor`** (**`19.36×` smaller** than Appozai's Lean `16,401`; **`5.23×` smaller** than prose `4,433`).
  2. **Zero-greedy 1-line affine subset `\{(257 i) \bmod 729 : 0 \le i < 420\}` (`n = 538`):** same deterministic rule gives `max_deg = 44`, `r(S) = 266`, row-frequency bound **`267 < 268 = \lfloor (538-1)/2 \rfloor`** (**`30.48×` smaller** than Lean `16,401`; **`8.24×` smaller** than prose `4,433`; ZERO greedy search!).
  3. **Deterministic greedy rank-1 balanced subset `k = 340` (`n = 458`):** `max_deg = 33`, exact `r(S) = 226`, full direct `458 \times 458` Cayley-table row-frequency bound **`227 < 228 = \lfloor (458-1)/2 \rfloor`** (**`35.81×` smaller** than Lean `16,401`; **`9.68×` smaller** than prose `4,433`; within `11%` of the `Mat_{2\times 3}(\mathbb{F}_3)` information-theoretic floor `m \approx 305`!).

#### `U-4` (`N2`) — Pareto–Cheeger Record Shattering & Analytic Infinite `9/10` Constant-Ratio Family
- **Why-Peel:** Appozai's `n = 16, 51`-edge witness (`14 < 14.4`, ratio `35/36 = 0.9722`) relies on odd-`r` rounding that disappears asymptotically and requires `maxHeartbeats 0` + `maxRecDepth 1000000` to brute-force `2^{16}` cuts.
- **Three Exact Results:**
  1. **Smaller sparse finite record (`G_1`, `n = 14`, `40` edges):** `(K_5, K_4, K_4)` + `5` cross-edges (`e(A,B)=2, e(A,C)=2, e(B,C)=1`) + universal `w = 13`. Exhaustive `2^{14}` check (`4×` smaller than `2^{16}`) confirms exact `h = 7/4`, Pareto-maximal `x(w) = 12` (tight on `T_A, T_B, T_C` covering all `14` vertices), and `12 < 49/4 = 12.25` (ratio `48/49`).
  2. **Compact `24/25` finite witness (`G_2`, `n = 14`, `55` edges):** `W = K_2` universal + three `K_4`'s + `1`-regular matchings. Exact `h = 25/7`, Pareto-maximal `x(w) = 12` on `W` (`4` tight cover sets), `24 < 25` (ratio **`24/25 = 0.96`**).
  3. **Infinite Exact Constant-Ratio `9/10` Family (`G_s`, `n = 20s`, `109s^2 - 10s` edges, `∀ s \ge 1`):** `W = K_{2s}` universal + three `K_{6s}` cliques + any `s`-regular bipartite matching between every pair of cliques. Using `\mathrm{cut}_{A,B} \ge s|a - b|`, both `Q_h = \mathrm{bnd} - 4s|S|` and `Q_f = \mathrm{bnd} - 18sk` have constant Hessian `-2I_3 \prec 0` in `(a,b,c)` for fixed `k \in [0, 2s]`, so their minima over `P(k) = \{0 \le c \le b \le a \le 6s, a+b+c \le 10s - k\}` occur at its **6 extreme vertices** (`V_1..V_6`), where all 12 quadratics in `k` are explicitly `\ge 0` on `[0, 2s]`! Hence for **every `s \ge 1`**:
     - Exact Cheeger constant **`h(G_s) = 4s`** (attained at `S = A`),
     - Exact Pareto-maximal `x(w) = 18s` on `W` (tight on `W, A \cup W, B \cup W, C \cup W`),
     - **Permanent constant violation ratio:**
       $$\frac{\sum_v x_v}{\lfloor n/2 \rfloor \cdot h(G_s)} = \frac{36 s^2}{40 s^2} = \mathbf{\frac{9}{10} = 0.90} \quad (\forall s \ge 1, \, n = 20s \to \infty),$$
       improving Appozai's `2.78%` margin by **`3.6×`** to a permanent `10.0%` gap with **ZERO brute-force cut enumeration**!

#### `U-5` (`N2`) — Prime-Basis `n \ge 2` Universal Group Obstructions & Factorial–Harmonic `2p - 1` Tail-Stabilization Theorem
- **`U-5a` (Genuine `n \ge 2` Prime-Basis Problem, `MSE 5146318`):** For any finite group `G` and `P \subseteq G` whose powers `P^0 = \{e\}, P^1, \dots, P^n` partition `G` with `n \ge 2`:
  1. `P` contains no involutions and `P \cap P^{-1} = \emptyset` (immediately eliminating all `C_2^k` and all dihedral groups `D_m`, `m \ge 3`, since every element outside the cyclic subgroup is an involution — wait: `P` must lie in the cyclic subgroup, whose powers stay inside it and cannot cover reflections!).
  2. `(P^{-1} P) \cap (P \cup P^{-1}) = \emptyset` (otherwise `a^{-1} b = c \implies b = ac \in P \cap P^2`, or `a^{-1} b = c^{-1} \implies cb = a \in P^2 \cap P`), forcing **`3|P| \le |G|`** universally (and `4|P| \le p + 1` in `C_p` via Cauchy–Davenport).
  3. **Constant-size collapse:** If `|P^k| = |P|` for all `k = 1..n`, then `H = P^{-1} P` is a subgroup of order `|P|` and `|H| \mid |G| = 1 + n|H| \implies |H| = 1 \implies |P| = 1`, forcing `G \cong C_{n+1}`.
  4. **Exhaustive zero-hit certificate:** `0` nontrivial (`|P| \ge 2, n \ge 2`) prime bases across all **24** groups verified in oracle (`C_4..C_{14}` + `C_2^2, S_3, C_2\times C_4, Q_8, D_4, C_3^2, A_4, C_2\times C_6, Dic_3, C_2\times C_8, C_4^2, F_{20}, C_7 \rtimes C_3`).
- **`U-5b` (Factorial–Harmonic `2p - 1` Tail-Stabilization, `MSE 2641690`):** For every prime `p` and every `k \ge 2p`, `k! H_k = \sum_{j=1}^k \frac{k!}{j}` has `v_p(k!/j) \ge v_p(k!) - v_p(j) \ge 1` for EVERY `1 \le j \le k` (since `v_p(k!) = \sum_{r \ge 1} \lfloor k / p^r \rfloor` strictly exceeds `v_p(j)` whenever `k \ge 2p` — indeed for `j \le k` with `v_p(j) = m`, `p^m \le k` so `v_p(k!) \ge m + 1` because either `m = 0` and `k \ge 2p \implies v_p(k!) \ge 2`, or `m \ge 1` and `k \ge \max(2p, p^m)` gives at least `2` multiples of `p` contributing `\ge 1` extra factor beyond `p^m`!). Hence `p \mid T_k` ⇒ `p^2 \mid T_k^2` for all `k \ge 2p`, forcing **`S_n \equiv S_{2p-1} \pmod{p^2}` for all `n \ge 2p - 1`**. This collapses the infinite `n \ge 1` search to `[1, 2p - 1]` and certifies that **`(p = 5113, n = 9307)` is the UNIQUE hit across ALL `n \ge 1` for EVERY prime `p < 5,200`** (`690` primes checked, `0` tail-stabilization primes `< 5,200`).

---

## 5. SOP-22 Forward Unlock Table (Phase-2 Pure-`Init` Lean `4.37.1` Candidates)

| Priority | Unlock ID | Target Pure-`Init` Lean `4.37.1` Theorem Package | Zero-Mathlib Feasibility | Est. LOC | Strategic Value |
|---:|---|---|---|---:|---|
| **1** | **`U-4`** | `ParetoCheegerInfinite910`: exact algebraic 6-vertex concave-quadratic proof of the infinite `n = 20s` (`9/10`) family `∀ s ≥ 1` + sparse `n = 14, 40`-edge witness (`0` `maxHeartbeats 0`, `0` `decide +kernel` for the infinite family!) | **100% Pure-`Init` (`Int`/`Nat` cleared denominators)** | ~220 | Crushes Appozai's `n = 16, maxHeartbeats 0` single witness with an infinite `9/10` analytic family in pure `Init`. |
| **2** | **`U-2`** | `PadicTruncatedDiscrepancySharp`: exact two-sided sharp `|U_t(y; l, k) - k W(t, p)| \le t - W(t, p)` + exact attainment at `k = 1` and `k = p^{K+1} - 1` (recovering Legendre's formula) | **100% Pure-`Init` (`Int`/`Nat` cleared by `p^{K+1}(p-1)`)** | ~180 | Strictly sharpens Hu–Kim `arXiv:2612.47980` Lemma 4.3 & `blakestone-x/math` `HuKim-pAdicAffineEuler` up to `6×–∞×`. |
| **3** | **`U-1`** | `ReturningSpectrumDiscreteComb`: exact discrete log-grid comb theorem (`B_{\max}/B_{\min} \le r^{N-1}`, exact closed-form relative-variance ceiling `N(r^N+1)(r-1)/((r^N-1)(r+1)) - 1`, extreme-ray convexity) | **100% Pure-`Init` (`Int`/`Nat` cleared fractions)** | ~240 | First sharp universal modulation bound on OpenAI/Stone returning Navier–Stokes profiles (`LPI-491`). |
| **4** | **`U-3`** | `WiesnerMedialF3Constructive`: 2-step nilpotent universal mediality + explicit computable `Mat_{2\times 3}(\mathbb{F}_3)` (`n = 847` & affine `n = 538`, ZERO `Classical.choose`!) | **100% Pure-`Init` (finite `Fin` arithmetic)** | ~280 | `19.4×–30.5×` smaller than Appozai's Lean `16,401` (`35.8×` at `n = 458`) with zero noncomputable axioms. |
| **5** | **`U-5`** | `PrimeBasisObstructions` (`3|P| \le |G|`, constant-size collapse, dihedral elimination) + `FactorialHarmonicTailStabilization` (`∀ p prime, ∀ k ≥ 2p, p | k! H_k` ⇒ `S_n ≡ S_{2p-1} (mod p^2)`) | **100% Pure-`Init` (`Nat`/`Fin`)** | ~200 | Resolves the real `n ≥ 2` obstruction structure missed by Appozai's `n = 1` loophole + explains `5113` uniqueness. |

---

## 6. R4 Zero-Shared-Code Oracle Verification Receipts

- **Script:** `probe_lpi514c_blakestone_appozai.py`
- **File SHA-256:** `ddc48f0adaea9503866fb0e1e278d70d84df6c45ecba9b52000e47b96c5a4489`
- **AST bare `assert` count:** `0` (all invariants enforced via explicit `check()` raising `RuntimeError`)
- **R4 3-Mode Verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`):**
  - All 3 modes exited `0` in `~2.1s`, producing byte-identical `10,971`-byte JSON output.
  - **3-Mode Identical Stdout SHA-256:** `461845a5880402c390cb3cf45afe3bf1592a5e8a311ab1a8c7b46e2ababcde9b`
  - **Canonical `payload_sha256`:** `3c18f550820838248e0504bc7e12b33b954b3f504cace9a2a8764d9a64c323e2`
- **Key Verified Witness Summary:**
  - `U-1`: `4` exact `Fraction` discrete comb families (`diff == 0`), continuous `D = \log 2` RMS ceiling `19.93007%`, exact `E_\lambda \Omega_\lambda` invariance, exact `Kelvin-OpenAI390` critical ratio `(5 - 4\sqrt{Y})/Y^2 > 1`.
  - `U-2`: `15` `(p, t)` pairs verified exhaustively in `Fraction` with exact `+` and `-` endpoint attainment (`6×` gain at `(2, 1/3)`, `2×` at `(2, 1)`).
  - `U-3`: `Mat_{2\times 3}(\mathbb{F}_3)` rank stratification `1 + 32 + 48 = 81`; verified `n = 847` (`357 < 423`), `n = 538` (`267 < 268`), `n = 458` (`227 < 228` including full independent `458 \times 458` Cayley-table check).
  - `U-4`: Exhaustive `2^{14}` `Fraction` verification of `G_1` (`n = 14, 40` edges, `h = 7/4`, `48/49`) and `G_2` (`n = 14, 55` edges, `h = 25/7`, `24/25`); exact symbolic 6-vertex quadratic verification + `s = 1..6` lattice checks of infinite `n = 20s` family (`h = 4s`, permanent `9/10 = 0.90`).
  - `U-5`: Exhaustive `0`-hit verification across `24` groups for `n \ge 2` prime bases; exact `p | k! H_k` (`k \ge 2p`) verified for `15` primes `p \le 47`; unique `(p = 5113, n = 9307)` hit certified across ALL `n \ge 1` for all `690` primes `p < 5,200`.
