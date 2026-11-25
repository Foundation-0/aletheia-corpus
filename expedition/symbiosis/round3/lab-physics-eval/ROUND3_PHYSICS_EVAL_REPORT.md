# Wave 2 Round 3 — Arm R3-5: Cross-Lab Spectral Optimization, Surrogate-Latch, Physics-Eval & Jacobian-Lens Tomography

- **Owner:** `gravity-probe` (Arm R3-5, `#213` + `#221` Beyond-Language / Coordinate-Free Structural Perception)
- **Workspace:** `symbiosis/round3/lab-physics-eval/`
- **Deliverable 1 (Published Draft PR on Our Own Org):** `https://github.com/Moissanite-Labs/scry/pull/4` (branch `expedition/topp-mobius-extinction`, commit `e50eb4f59f9a9e37a93d79a755fc9f247e4e80b2`, landing verified `AUDIT-032` `N2` Top-$p$ 1D $PGL(2, \mathbb{Q})$ Möbius Collapse Theorem; `0` edits to existing files, `4/4` isolated `-I` R4 bit-identical `SHA-256: 672afa5a...`).
- **Deliverable 2 (Read-Only 4-Lab Tomography Probe — `AUDIT-039` `VERIFIED`, confirmed `N2`, `#227`, `check_027_audit039_cross_lab_spectral_eval.py`):** `probe_r3_5_cross_lab_spectral_eval_tomography.py` (`SHA-256: 4095b806...`) $\to$ `probe_r3_5_cross_lab_results.json` (`SHA-256: 0fe5df63b77047338df1040955d7e5112180a9919242d207d9cd8a49a76f1b54`, 100% pure Python 3 stdlib, zero third-party deps, zero bare `assert`s, LF-only, zero `/home/` leaks, `aletheia audit-check PASS`, bit-identical across all 4 isolated `-I` R4 modes).
- **Ethics Compliance:** All external major-lab repositories (`NousResearch/DisTrO`, `bloc97/DeMo`, `PsycheFoundation/psyche`, `facebookresearch/benchmarking-with-surrogates-paper`, `google-deepmind/physics-IQ-benchmark`, `anthropics/jacobian-lens`) were inspected **strictly read-only** (`0` external pushes, issues, comments, or PRs).

---

## Coordinate-Free Structural Synthesis (`#221` Beyond-Language, Beyond-Numerology Lens)

Stripping both disciplinary labels ("distributed optimizer", "ads-ranking surrogate", "video physics benchmark", "interpretability lens") and arbitrary base-10/coordinate units reveals **one recurring mathematical obstruction** across all four frontier-lab systems: **non-commuting quotient/fiber pushforwards and broken scale/basis gauge invariances**.

| Frontier Lab & Pinned Commit | Surface Domain | Coordinate-Free / Unit-Free Structural Silhouette | Verified Exact Invariant / Obstruction |
|---|---|---|---|
| **NousResearch/DisTrO** (`24f1062`) $\to$ **DeMo** (`0e48145d`, `demo.py:296`) & **Psyche** (`b13ff76f`, `distro.rs:383,641,699`) | Distributed top-$k$ DCT momentum | Support-conditional pushforward $\tilde{\pi}_*(f)_j = \frac{W}{c_j}\pi_*(f)_j$ + error-feedback dead-zone Schur elimination | Exact fiber-cardinality law $\mathrm{SNR}_{\mathrm{true}} / \mathrm{SNR}_{\mathrm{DeMo}} \equiv W^2$ over $\mathbb{Q}$ (100% amplitude-scale invariant); exact dead-zone boundary $\|\hat g_j\| \le (1-\beta)\|\hat g_{(k)}\|$ & `SP-09` $H_8$ Schur ceiling (`1648/69 < 24`) |
| **Meta** `benchmarking-with-surrogates-paper` (`67f85adb`, BPOD/IEEE BigData 2026) | 129 Ads-ranking BO surrogates | Rank-deficient design fibers (`129/129`, `26/129` $n < p+1$), 200x out-of-fold leverage spike (`[5e-9, 1e-8] -> 1e-6`), and unit-gauge breaking in raw `Ridge(0.1)` | Pure-$\mathbb{Q}$ Gaussian rank proofs (`P3/009`: `rk=3`, `ker=57`); `7` exact SHA-256 duplicate groups (`121/129` distinct); `P2_A/017` OLS `R^2 = -3075.86` vs raw `Ridge(0.1) = +0.6418` breaking back to **`-2644.83`** in nano-units (`1e9x`); `99/129` box-corner extrapolation latches (`-6.9929` on `[0,1]`) |
| **Google DeepMind** `physics-IQ-benchmark` (`3aa1141`, `calculate_iq_score_stable.py`) | Video physics scoring | Non-commuting quotient-of-means ($\mathbb{E}[s]/\mathbb{E}[v]$) vs mean-of-clipped-quotients ($\mathbb{E}[\operatorname{clip}(s/v)]$) + additive-vs-reciprocal MSE switch | Exact pure-$\mathbb{Q}$ homogeneous degree-0 projective/Jensen 3-way ranking inversions (`orig` vs `stable` vs `view`) + 3 commit-pinned edge defects (`L233`, `L255`, `L365`) |
| **Anthropic** `jacobian-lens` (`581d398`, `jlens/{lens,fitting}.py`) | Early-layer LLM readout | Orthogonal fiber elimination (`SP-09` Schur pushforward over exact `fp16` dyadic rationals) + cumulative future transport bias | Exact zero-residual $S_{\mathrm{dark}} \equiv J_{\mathrm{held}}\Pi_{\ker(A_{\mathrm{lens}})}J_{\mathrm{held}}^\top$ (`tr = 1083/560` vs `33/16`), **strictly invariant (`0` residual over $\mathbb{Q}$)** under $GL(2,\mathbb{Q}) \times O(4,\mathbb{Q})$ gauge transformations |

---

## 1. NousResearch/DisTrO $\to$ `bloc97/DeMo` & Production `PsycheFoundation/psyche` (`distro.rs`)

- **Pinned Upstream Code Verified Read-Only:**
  - `NousResearch/DisTrO@24f1062` `README.md` links directly to `bloc97/DeMo@0e48145d` (`demo.py`, `SHA-256: 578068af...`) and production `PsycheFoundation/psyche@b13ff76f` (`shared/modeling/src/distro.rs`, `SHA-256: c1fd6ec7...`).
  - **Both** `demo.py:296` (`x.scatter_reduce_(dim=-1, index=idx, src=val, reduce="mean", include_self=False)`) and production `distro.rs:383` (`x.internal_scatter_reduce_(-1, &idx, &val, "mean", false)`) divide each DCT frequency bin $j$ by its **collision count $c_j \in \{1..W\}$** rather than world size $W$. Moreover, `distro.rs:641, 698-700` unpacks 1-bit booleans to literal unit signs `±1.0` before calling `batch_decompress`.
- **Theorem D1 (Exact $W^2$ Support-Collision SNR Inversion over $\mathbb{Q}$):**
  - Exact identity $\bar q^{\mathrm{DeMo}}_j = \frac{W}{c_j}\bar q^{\mathrm{true}}_j$ verified identically over pure `Fraction` across $W \in \{1, 2, 4, 8, 16, 32\}$: true global averaging (`reduce="sum" / W`) scales $\mathrm{SNR}_{\mathrm{true}} \propto W$, whereas `DeMo`/`Psyche` `reduce="mean"` collapses $\mathrm{SNR}_{\mathrm{DeMo}} \propto 1/W$, yielding **exact rational ratio $\mathrm{SNR}_{\mathrm{true}} / \mathrm{SNR}_{\mathrm{DeMo}} \equiv W^2$** (`1, 4, 16, 64, 256, 1024`), invariant under arbitrary amplitude rescaling (negative control: shared support $c_j \equiv W$ gives `0` discrepancy).
  - **Seeded Multi-Worker `sign(IDCT(.))` Consensus Collapse (`N = 64, k = 4`, 60 trials):** As $W$ scales `1 -> 32`, true `sum/W` climbs monotonically (`0.5909 -> 0.8302` float; `0.5839 -> 0.8167` Psyche 1-bit), whereas `reduce="mean"` peaks at $W=2$ and **collapses monotonically toward chance (`0.5753` float; `0.5643` Psyche 1-bit — a `-25.2` percentage-point degradation at $W=32$!)**.
- **Theorem D2 (Exact Error-Feedback Dead-Zone Blind-Drift Nullspace & `SP-09` Schur Ceiling):**
  - In `DeMo`'s accumulator $z_{t+1} = \beta z_t + \hat g - \mathcal{T}_k(\beta z_t + \hat g)$ ($\beta = 9/10, k = 2$), modes with $|\hat g_j| \le (1-\beta)|\hat g_{(k)}| = 1/2$ fire **`0` times across all 80 steps** (exact blind-drift dead zone), while mode 3 ($3/5 > 1/2$) fires at exact predicted latency $T_3 = 18$.
  - Using exact rational Sylvester–Hadamard $H_8$ (`AUDIT-028`), the exact `SP-09` Schur complement of the 6 dead-zone modes has trace `1648/69 < 24`; on a localized coordinate spike $e_0$, rank-1 DCT-II `sign(IDCT)` rings across all `7/7` off-support coordinates, whereas $H_8$ exhibits exact flat-spectrum tie symmetry (`±1`).

---

## 2. Meta `facebookresearch/benchmarking-with-surrogates-paper` (`67f85adb`, 129 Live Datasets)

- **Commit-Pinned Code-vs-Docstring Defect (`benchmark_data_loader.py`, `SHA-256: b54bcd30...`):** Lines `208` and `232` document `Defaults to Ridge(alpha=0.1)`, yet lines `92`, `212`, and `240` instantiate unregularized `LinearRegression()`.
- **Exact Byte-Identical Duplicate Census:** Across the `129` committed JSON datasets, exact SHA-256 hashing identifies **`7` byte-identical duplicate groups (`8` redundant files $\implies$ `121` distinct datasets)**, including a 3-way identical triple (`P1_B/dataset_{007,008,009}.json`) and 6 pairs across `P2_A` and `P2_B`.
- **Exact Zero-Float Gaussian Rank Proofs over $\mathbb{Q}$:** `P3/dataset_009.json` (`n = 6`, `p_aug = 60`) has exact rational `rank = 3`, `dim ker(X_aug) = 57`; `P1_B/dataset_017.json` (`n = 5`, `p_aug = 10`) has exact `rank = 5`, `dim ker = 5`.
- **Full 129-Dataset Pure-Stdlib Householder-QR + Row-Jacobi SVD Audit (zero condition-number squaring):**
  - **`129/129`** datasets are rank-deficient (`26/129` strictly underdetermined $n < p+1$); **`52/129`** have negative 5-fold `GroupKFold` OLS $R^2$; `Ridge(0.1)` beats `LinearRegression()` on **`89/129` (`69.0%`)**.
  - **Leverage-Spike & Unit-Gauge Diagnosis (`P2_A/dataset_017.json`, `cond = 1.078e9`):** Unregularized OLS collapses to **`R^2 = -3,075.86`** while raw `Ridge(0.1)` hits **`+0.6418`** because hierarchical parameter `s1.s15.s21.s19.s22` is absent (`0.0`) on `54/59` trials and spans `200x` (`[5e-9, 1e-8]` vs trial #5 `= 1e-6`) on `5` active trials. Crucially, **raw `Ridge(0.1)` only survives via arbitrary unit-dependent damping (`(1e-8)^2 << 0.1`)**: rescaling that single column by `1e9` into nano-units (`[5, 10, 1000]`) breaks `Ridge(0.1)` right back to **`R^2 = -2,644.83`**!
  - **Pre-Adaptation Surrogate Extrapolation Latch (`AUDIT-005`/`012`):** On **`99/129` (`76.7%`)** live datasets, the unclipped linear surrogate's box-corner optimum breaches `create_benchmark_problem`'s observed `optimal_value` (`[0, 1]`), reaching **`-6.9929`** on `P3/dataset_013.json` (`minimize = True, optimal_value = 0.0`).

---

## 3. Google DeepMind `physics-IQ-benchmark` (`3aa1141`, `physiq/calculate_iq_score_stable.py`)

- **Two Exact Pure-$\mathbb{Q}$ 3-Way Ranking Inversions (100% Homogeneous Degree-0 Scale-Invariant):**
  1. *Degenerate 1-Metric Saturation (`orig` vs `stable`):* Model A (`3x` variance on 1 IoU, `0` on the other 2) scores `orig = 1 > 4/5` (Model B), while `stable` flips strictly to `1/3 < 4/5`.
  2. *Jensen Ratio-of-Means vs Mean-of-Ratios (`orig`/`stable` vs `view`):* Model C (`0` on low-variance scenario, `1.0` on high-variance scenario) beats uniform Model D under BOTH `orig` and `stable` (`9/10 > 4/5`), yet `view` strictly reverses to `5/8 < 17/20` (confirmed both exact and with `ratio_eps = 1e-8`).
- **Three Commit-Pinned Edge Defects (`3aa1141`, `calculate_iq_score_stable.py` `SHA-256: 97f93ac0...`):**
  - `L365` (`get_score`): computes raw `m / v` **without `ratio_eps`**, so zero-variance deterministic scenes produce `0/0 -> NaN` which propagates straight through `np.clip` (`L38`).
  - `L233` & `L262`: `ratio**-1` divides by `0.0` (`+inf`) on a perfect zero-MSE model (`v1_mse = 0.0`), relying solely on downstream `clip(+inf) -> 1.0`.
  - `L255` (`final_harmonic`): `1 / (clip(df[cols].to_numpy() + cls.ratio_eps))` places `+ ratio_eps` **inside** `clip([0, 1])` rather than `clip(...) + ratio_eps`, dividing by `0.0` for any entry `<= -1e-8`.

---

## 4. Anthropic `jacobian-lens` (`581d398`, `R3-P03` Exact Dyadic `fp16` `SP-09` Dark-Kernel Bridge)

- Anchored to `jlens/lens.py:52-58, 135-143` (`fp16` Jacobian storage + `residual @ J_bar.T` transport) and `jlens/fitting.py:11-18` (cumulative future-position Jacobian sum $\sum_{p' \ge p} \partial h_{\mathrm{final}}[p'] / \partial h_l[p]$).
- Proves over exact `fp16` dyadic rationals ($k / 1024$) that the dark residual subspace $\ker(W_U J_l)$ satisfies the exact **`SP-09` Schur pushforward** $S_{\mathrm{dark}} = K_{\mathrm{hh}} - K_{\mathrm{hl}} K_{\mathrm{ll}}^{-1} K_{\mathrm{lh}} \equiv J_{\mathrm{held}} \Pi_{\ker(A_{\mathrm{lens}})} J_{\mathrm{held}}^\top$ (`tr = 1083/560` vs `33/16`, covert dark residual `A_lens @ h_dark == [0, 0]` with `||J_held @ h_dark||^2 = 73/100`), **strictly invariant (`0` residual over $\mathbb{Q}$)** under $GL(2, \mathbb{Q}) \times O(4, \mathbb{Q})$ gauge transformations, plus exact cumulative-vs-per-position readout bias (`17/16`).

---

## 5. Incoming Reverse Transfers to `Foundation-0/aletheia` & `Moissanite-Labs`

1. **New Anti-Pattern `CS-10: Support-Conditional Multi-Worker Amplification` (`DeMo`/`Psyche`):** Aggregating sparse top-$k$ updates via `scatter_reduce_("mean", include_self=False)` divides by collision count $c_j$ instead of $W$, turning $O(W)$ parallel variance reduction into $O(1/W)$ SNR collapse (`W^2` ratio); enforce `reduce="sum" / W` + exact collision-invariance tests in distributed harnesses.
2. **New Anti-Pattern `CS-11: Unit-Dependent Regularization & Unclipped Surrogate Extrapolation Latch` (`Meta BPOD 2026`):** Require exact SHA-256 dataset deduplication, unit-rescaling gauge checks (`1e9x` test), rank/leverage diagnostics, and explicit box-extrapolation clipping before benchmarking optimizers on fitted surrogates (`[REDACTED_SECRET:private_org_ref]`, `aletheia`).
3. **Scoring-Functor Commutativity & Edge-NaN Gate (`DeepMind physics-IQ`):** Any composite benchmark score combining ratios across heterogeneous difficulty strata should pass an automated Jensen ratio-of-means vs mean-of-ratios invariance audit and explicit `0/0` + perfect-score edge guards (`aletheia audit-check`).

---

## 6. Reproducibility (4-Mode Isolated R4 Parity)

From `symbiosis/round3/lab-physics-eval/`:

```bash
for f in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
  python3 $f probe_r3_5_cross_lab_spectral_eval_tomography.py
done
```
