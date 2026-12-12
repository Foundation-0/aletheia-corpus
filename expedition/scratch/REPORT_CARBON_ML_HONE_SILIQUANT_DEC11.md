# Technical Report: `Moissanite-Labs` Frontier (`Hone-0` $\times$ `SiliQuant` $\times$ `SiliKernels`) — Exact $S^3$ Sphere Covering, Iso-Byte `Hone-0 v2` Gap Closure, and Zero-LUT Equal-Byte Gosset $E_8$ Decode

- **Date:** 2026-12-11
- **Execution Discipline:** Zero paid spend (`$0.00`), CPU-only (`CUDA_VISIBLE_DEVICES=""`), peak RSS `< 500 MiB`, Lean `4.36.0` serialized under `flock -w 900 /tmp/astra_lean_pool.lock` (`LEAN_NUM_THREADS=1`), isolated checkouts under `[REDACTED_SECRET:unix_home_path]/Projects/carbon-ml-work/` (`0` edits to `astra-*` / `wc-*` / `chabi/*`), zero new repositories.
- **Live `apros`-Vetted Pull Requests:**
  1. **`Moissanite-Labs/hone#7`:** <https://github.com/Moissanite-Labs/hone/pull/7> (`feat/s3-covering-and-hone0-v2` @ `4f0c49a068d000a8bd9ff3e726b901b6a1993540`)
  2. **`Moissanite-Labs/siliquant#147`:** <https://github.com/Moissanite-Labs/siliquant/pull/147> (`feat/equal-byte-sq-e8k-c11-oracle` @ `ebc87494a7db5b80c73dd2e1af0f8bf80d91d042`)

---

## 1. Track A.2 — Exact $S^3$ Sphere-Covering Theorem ($F_4 = \hat{D}_4 \cup \hat{D}_4^*$ vs Enriched Spherical Designs, Claim Levels `N1`/`N2`, Exact)

### 1.1 Machine-Checked Pure-`Init` Lean `4.36.0` Proofs (`116/116` Literal `[]` Axioms, `Foundation-0/ground0`-Ready)

We added `lean/HoneCore/SphereCoveringS3.lean` (`13` public theorems, `0` `sorry`, `0` Mathlib, `116/116` total `HoneCore` theorems verified with literally `[]` axioms — `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound` — and independently replayed via `lake env leanchecker --fresh HoneCore` with `RC = 0`):

1. **Refutation of Global `0.81` Reading on `48`-Direction $F_4 = \hat{D}_4 \cup \hat{D}_4^*$ (`f4_witness_2110_exact_three_quarters`, `f4_pell_deep_hole_239_99_99_41`):**
   - Explicit rational witness $x = (2, 1, 1, 0)/\sqrt{6} \in S^3$ (`normSq = 6`) attains exact $\max_{v \in \hat{D}_4 \cup \hat{D}_4^*} (x^\top v)^2 = \mathbf{3/4 = 0.75 < 81/100}$ (as opposed to the `424`-point sampled figure `0.81`).
   - Rational Pell convergent $x = (239, 99, 99, 41)/\sqrt{78404}$ attains exact $\max_{v \in \hat{D}_4 \cup \hat{D}_4^*} (x^\top v)^2 = \mathbf{28561/39202 \approx 0.7285597674 < 0.7286}$.
2. **Universal Global Minimax Value & Voronoi Deep Holes of $F_4$ on $S^3$ (`f4_chamber_exact_minimax_universal`, `f4_deep_hole_orbit1_zsqrt2`, `f4_deep_hole_orbit2_zsqrt2`):**
   By signed-permutation Weyl symmetry $W(B_4) \subset W(F_4)$, every $x \in S^3$ maps to $y_1 \ge y_2 \ge y_3 \ge y_4 \ge 0$, where $4 \max_v (y^\top v)^2 = \mu_{48}(y) := \max(2(y_1+y_2)^2, 4 y_1^2, (y_1+y_2+y_3+y_4)^2)$. Using a certified 4-variable $\mathbb{N}$-Horner polynomial reflector, we proved universally over $\mathbb{N}$ that $12\,\mu_{48}(y)\,\|y\|_2^2 \le 4\,\mu_{48}(y)^2 + \|y\|_2^4$ and $2\,\|y\|_2^2 \le \mu_{48}(y)$, establishing:
   $$\min_{x \in S^3} \max_{v \in \hat{D}_4 \cup \hat{D}_4^*} (x^\top v)^2 = \frac{3 + 2\sqrt{2}}{8} \approx \mathbf{0.7285533906},$$
   attained across all `288` dual facets (`192` Orbit-1 deep holes $\frac{1}{4}(\pm(2+\sqrt{2}), \pm\sqrt{2}, \pm\sqrt{2}, \pm(2-\sqrt{2}))$ and `96` Orbit-2 deep holes $\frac{1}{4}(\pm 2\sqrt{2}, \pm 2, \pm 2, 0)$).
3. **Information-Theoretic Cap-Volume & Coxeter-Few-Rogers 3-Sphere Simplex Lower Bounds + Minimum-Bit Enrichments (`cell600_tetrahedral_deep_hole_zsqrt5`, `cell600_covering_exceeds_85_and_81_pct`, `d4_shell3_lifts_f4_deep_holes_above_85_pct`):**
   - Single-cap fraction on $S^3$: $p_{\mathrm{cap}}(\gamma) = \frac{1}{\pi}(\arccos\sqrt{\gamma} - \sqrt{\gamma(1-\gamma)})$.
   - For global $\cos^2\theta \ge 0.81$: Cap-volume requires $|\mathcal{C}| \ge \mathbf{53.50} > 48$ (`1.4353 bpw` — every `48`-vector code leaves $\ge 10.28\%$ of $S^3$ below `0.81`); Coxeter-Few-Rogers 3-sphere regular-tetrahedron density (`1.44951`) requires $|\mathcal{C}| \ge \mathbf{77.54}$ ($|\mathcal{C}_{\mathrm{sym}}| \ge 78$, `1.5692 bpw`).
   - For global $\cos^2\theta \ge 0.85$: Cap-volume requires $|\mathcal{C}| \ge \mathbf{77.33}$ (`1.5682 bpw`); Coxeter-Few-Rogers simplex density (`1.44546`) requires $|\mathcal{C}| \ge \mathbf{111.77}$ ($|\mathcal{C}_{\mathrm{sym}}| \ge \mathbf{112}$, `56` antipodal pairs, **`1.7011 bpw`**).
   - **Optimal Minimum-Bit Spherical Design — Regular `600`-Cell ($2I \subset S^3$, `120` vertices = `60` antipodal pairs, `1.7267 bpw`):**
     $$\min_{x \in S^3} \max_{v \in \mathcal{C}_{120}} (x^\top v)^2 = \frac{7 + 3\sqrt{5}}{16} \approx \mathbf{0.8567627458} > 0.85 > 0.81,$$
     saturating **`120.00 / 120 = 100.00%`** of the universal Coxeter-Few-Rogers 3-sphere simplex bound (`0.00` vector slack!). Adding `8` dual `120`-cell holes (`128` dirs = `7b`) + `1b` two-level $\chi_4$ radial gain (`{1.3561, 2.4300}`) gives a **`1`-byte/4D (`2.0000 bpw`, `1 KiB` L1D LUT)** quantiser cutting `1024`-D unit-sphere row MSE by **`-44.84%`** vs `Hone-0` ternary (`0.105808` vs `0.191807`) and **`-10.18%`** vs `2`-bit scalar Lloyd-Max (`0.117793`).
   - **Pure Lattice Alternative — Nested $D_4$ Shells $1 \cup 2 \cup 3$ (`144` dirs = `72` pairs, `1.7925 bpw`):** exact global minimax $\frac{1}{2(11+\sqrt{2}-4\sqrt{3}-2\sqrt{6})} \approx \mathbf{0.8517439977} > 0.85$.

---

## 2. Track A.3 — Exact $E_8$ Shaping & Scale-2 Footprint Audit + `Hone-0 v2` Gap Diagnosis (`N1`, Exact + 3-Seed Sampled)

### 2.1 Exact $E_8$ Constants & Discovery of `67,571 B` (`65.99 KiB`) Scale-2 `5`-Trit Row-Tail Padding Waste

- **Granular vs Rate-Increment Decomposition:** $G(E_8) = \frac{929}{12960}$ vs $G(\mathbb{Z}^8) = \frac{1}{12} = \frac{1080}{12960} \implies$ exact equal-rate MSE ratio **`929/1080`** (**`-13.981481%`**); multiplying by the $\log_2 3 \to 2.00\text{ bpw}$ rate factor $2^{-2(2-\log_2 3)} = \mathbf{9/16}$ gives **`929/1920`** (**`-51.614583%`**). On `256 x 1024` unit-sphere rows, the exact `65,536`-point $E_8$ spherical ball (`2.0000` code `bpw`) achieves **`MSE = 0.093631` vs `0.191807` (`-51.18%` vs ternary, `-20.51%` vs scalar `Q2`)**.
- **Exact Scale-2 Byte Inventory (`hone0_scale2_exact_byte_footprints`):** Across all `49` quantised tensors of Scale-2 `Hone-0` (`61,734,912` 6-block core [`50.54%`] + `60,162,048` `H1` memory [`49.25%`] + `262,144` `H8` Woodbury [`0.21%`] = `122,159,104` ternary weights across **`119,744` rows**):
  - True FP32 row scales = `119,744 x 4 B = 478,976 B`.
  - Per-row `5`-trit packing $\sum r \lceil c/5 \rceil = 24,499,392\text{ B}$ vs ideal $\lceil W/5 \rceil = 24,431,821\text{ B}$ contains **`67,571 B` of `5`-trit row-tail padding waste** (`c in {896, 1024, 2496}` not divisible by `5`).
  - Because every Scale-2 column width `{64, 896, 1024, 2496}` divides `4` and `8`, true unpadded `2.00 bpw` $D_4 / E_8$ is **`31,018,752 B` (`29.582 MiB`)** core and **`35,485,584 B` (`33.842 MiB`)** w/ `4`-bit embeddings + `239,760 B` aux (whereas carrying over the `546,547 B` `5`-trit envelope gave `31,086,323 B` / `29.646 MiB` and `35,553,155 B` / `33.906 MiB`).

### 2.2 Four Root Causes of Scale-2 `+25.15%..+28.32%` LM PPL Gap & 3-Seed CPU Iso-Byte `Hone-0 v2` Verification

1. **M1 (Output-Sphere Logit-Temperature Lockout):** `out_norm = SphereRMSNorm(learnable_scale=False)` locks pre-head $\|h\|_2 = \sqrt{d}$ with zero learnable parameters while `lm_head` is tied to `tok_emb` (`init std = 0.02`, `weight_decay = 0.1`), starving Zipfian logit scale.
2. **M2 (`H5` Improper Scoring Rule on Multi-Token LM Only):** $w_{it} = \max(0.1, 1 + \alpha(p_{\mathrm{err},it} - \bar{p}_i))$ ($\alpha = 1.0$) equals `1.0` identically on single-target Suite-B (`seq_valid = 1`, where `Hone-0` won `52.02% > 47.53%`), but on `256`-token LM sequences has tilted Bayes minimiser $q^*(y|x) \propto w(y) P(y|x) \neq P(y|x)$ (`+0.01531` nats / `+1.54%` irreducible oracle PPL inflation even at infinite capacity).
3. **M3 (`42.27%` Deadzone-Ternary Zeroing, Identity STE Jacobian Mismatch, & Post-RoPE `k_bias` Drift):** Fixed by `2.00 bpw` `600-cell+8` shape-gain quantisation, tangent-scale STE, and centred post-RoPE key shifts.
4. **M4 (Core-vs-Memory Bit Starvation -> Iso-Byte L3 Reallocation):** `49.25%` of weights sit in static memory receiving `1.8%` router weight (`route_mem_w = 0.018`). Setting `S = 180` (`M = 32,400` ternary slots) upgrades all `61,997,056` active core+Woodbury weights to `2.00 bpw` inside **`21,966,976 B` (`20.949 MiB < 23.821 MiB < 24 MiB L3`)**.
- **3-Seed CPU Verification (`seeds = {42, 137, 2026}`, `160` steps, `70,340` train / `12,921` val tokens of leak-free in-repo prose, `V = 512`):** Dense BF16 control `12.6887 ± 0.2103` vs `Hone-0` `16.8603 ± 0.0321` (`+32.88%` gap, `37,888 B`) $\to$ `+M1` `13.5120` (`80.26%` closed) $\to$ `+M1+M2` `13.3770` (`83.50%` closed) $\to$ **Iso-Byte `Hone-0 v2` (`33,792 B`, `-4,096 B` / `-10.81%` fewer bytes than `Hone-0`) = `13.0862 ± 0.0794` (`90.47%` gap closed, winning `3/3` seeds!)**.

---

## 3. Track B — `SiliQuant` Equal-Byte Runtime Frontier (`144 B == Q4_K`, `84 B == Q2_K`, `0` ULP, `-32%..-41%` Faster Decode)

### 3.1 Diagnosis of `siliquant` PRs `#143`–`#146` & The `1.0 MiB` L1D Cache Wall

- **PR `#143` / `#145`:** `hA16BG128:b560s16` (`Wiki KL = 0.017873` vs `Q4_K_M-imat@16` `0.031031`, `-42.40%` KL) models `4.5018 bpw`, but its published GGUF (`49.09 GiB`) stores all `434` matrices as dequantised `F16` (`3.31x` inflation) because `128`-D `u192` ball unranking lacks a bit-packed `ggml` `vec_dot` kernel; `#145` cleans `#143`'s host-path leaks and fork mislabelling and should merge into `#143` first.
- **PR `#144` vs `#146` Split-Brain Collision:** `#144` adds `column_scales_from_imp` (`imatrix_ridge` defaulting to `0.0`!) without `#146`'s `(W D) H_8` commutator fix, while `#146` fixes `[H_8, D] != 0` without Wishart ridge. Both must merge together with default `imatrix_ridge = 0.015` (our ridge curve confirms `a = 0.0` `0.004274` $\to$ optimal `a* = 0.015` `0.003552` $\to$ over-damped `a = 0.50` `0.003718` OOD rise despite lower F-MSE `0.005669`, while wrong `[H_8, D_a]` order spikes `7.11x` to `0.025255`).
- **Breakthrough Zero-LUT Register-Direct Algebraic $E_8$ Coset Formats (`SQ4_E8Y` `144 B`, `SQ2_E8Y` `84 B`):**
  Exploiting $2 E_8 = \{2 n + c\mathbf{1}_8 - N\mathbf{1}_8 : \sum_{k=0}^7 n_k \equiv 0 \pmod 2, c \in \{0,1\}\}$ decomposes $\sum_k z_k x_{q,k} = 2\sum_k n_k x_{q,k} + (c_e - N) S_{8,e}$, running the exact `_mm256_maddubs_epi16` loop of `Q4_K`/`Q2_K` with **zero LUT cache misses**, `0` ULP Python/C11-scalar/C11-SIMD parity across all `9` checks, clean ASan/UBSan, `+34.65 dB` `0-bpw` linear-RoPE `k_bias` rescue, and **simultaneous equal-byte OOD error + CPU decode latency wins**:
  - **`SQ4_E8Y` (`144 B == block_q4_K`):** **`-35.01%` OOD error** (`0.003887` vs `0.005980`), **`-37.46%` faster** on `4096x4096` (`655.45` vs `1,048.10 us`), **`-41.52%` faster** on `Qwen4-35B-A3B` `24x(2048x768)` MoE (`1,359.67` vs `2,324.83 us`); `1 MiB`-LUT `SQ4_E8K` reaches `-40.61%` OOD error (`3,296.24 us`, for batched GPU/L2 decode).
  - **`SQ2_E8Y` (`84 B == block_q2_K`):** **`-43.05%` OOD error** (`0.060474` vs `0.106183`), **`-32.84%` faster** on `4096x4096` (`568.82` vs `846.99 us`), **`-33.06%` faster** on active MoE (`1,278.89` vs `1,910.38 us`); `512 KiB`-LUT `SQ2_E8K` reaches `-49.38%` OOD error (`2,045.56 us`).

---

## 4. `SOP-27` (`LPI-31`) Recursive `"Why?"` Peeling (`Layer 1 -> Bedrock Wall`, `countBuildable = 0`, `0` Metaphysics)

1. **Cluster 1 — $S^3$ Minimax Gap ($(3+2\sqrt{2})/8$ vs $(7+3\sqrt{5})/16$):**
   - *L1 (Why did `48`-dir $F_4$ drop from `0.81` to `0.728553`?):* Dual $F_4$ cells are octahedral/asymmetrical cones meeting at rational-radical deep holes in $\mathbb{Q}(\sqrt{2})$.
   - *L2 (Why does the `120`-vertex `600`-cell jump to `0.856763` with `0.00` vector slack?):* Binary icosahedral subgroup $2I \subset SU(2) \cong S^3$ triangulates $S^3$ into `600` regular spherical tetrahedra (`11`-design), eliminating non-simplicial Voronoi corners.
   - *L3 -> Bedrock Wall (`countBuildable = 0`):* **Schläfli / Coxeter-Few-Rogers 3-Sphere Regular-Simplex Covering Wall.** Four equal spherical caps centered at the vertices of a regular spherical tetrahedron overlap with irreducible density $\tau_3(\theta_0) = 1.44480$; no point configuration on $S^3$ can pack regular tetrahedra without dihedral angle sum $2\pi$ obstruction, sealing `120.00` (`1.7267 bpw`) as the exact geometric bedrock for $\cos^2\theta \ge (7+3\sqrt{5})/16$.
2. **Cluster 2 — Zero-LUT Algebraic $E_8$ Decode (`SQ4_E8Y` / `SQ2_E8Y` vs `1 MiB` LUT `SQ4_E8K`):**
   - *L1 (Why did `SQ4_E8K` stall `+214%` on CPU GEMV while `SQ4_E8Y` ran `-37.5%` faster than `Q4_K`?):* `64` random gathers/super-block across `2 x 512 KiB = 1 MiB` tables exceed `32-48 KiB` L1D SRAM.
   - *L2 (Why can $E_8$ be decoded with `0 B` of codebook LUT?):* $E_8$ is a depth-1 binary glue code `[8, 7, 2]` + `[8, 1, 8]` over $2\mathbb{Z}^8$, so $2 E_8 = 2\mathbb{Z}_{\mathrm{even}}^8 + \{0, \mathbf{1}_8\}$ factors bilinearly into standard unsigned nibble dot products plus a rank-1 block-sum shift $(c_e - N) S_{8,e}$ (`O(C)` activation pre-sum, `0` inner-loop SIMD overhead).
   - *L3 -> Bedrock Wall (`countBuildable = 0`):* **SRAM L1D Capacity $\times$ Shannon Boundary-vs-Packing Split.** Any non-product spherical boundary in dimension $d=8$ at rate $R$ requires $2^{dR}$ address states (`65,536` at `R=2`), hitting the physical `32-48 KiB` L1D SRAM area/latency wall; algebraic coset factorisation captures the full $E_8$ local packing density (`2x` $\mathbb{Z}^8$) inside `0 B` registers while trading only the `~5.6%` 8-sphere-vs-8-cube boundary tail.
3. **Cluster 3 — `Hone-0` LM vs Suite-B Split (`M1` Sphere Lockout + `M2` Improper Scoring + `M4` L3 Bit Allocation):**
   - *L1 (Why did `Hone-0` beat BF16 on Suite-B reasoning yet lose by `+25-28%` PPL on LM?):* Suite-B evaluates `argmax` on `seq_valid = 1` (`w == 1.0`), which is invariant to global logit temperature and disables `H5` reweighting, whereas multi-token LM evaluates proper log-likelihood across heavy-tailed `V = 8,192` conditionals.
   - *L2 -> Bedrock Wall (`countBuildable = 0`):* **Strict Properness of Logarithmic Scoring (Savage / Bregman KL Theorem) $\times$ Shannon Rate Allocation.** Cross-entropy $-\sum_y P(y) \log q(y)$ is uniquely minimised at $q = P$; any outcome-dependent multiplier $w(q(y)) \not\equiv \text{const}$ shifts the stationary point by irreducible $D_{\mathrm{KL}}(P \,\|\, P w / Z) > 0$, while fixed unit-sphere hidden norm $\|h\|_2 = \sqrt{d}$ bounds maximum logit margin by $\sqrt{d}\,\|e_y\|_2$, imposing a hard entropy floor whenever $\|e_y\|_2$ is weight-decay-contracted.

---

## 5. Artifact Manifest & SHA-256 Verification

- `Moissanite-Labs/hone` (`feat/s3-covering-and-hone0-v2` @ `4f0c49a068d000a8bd9ff3e726b901b6a1993540`):
  - `lean/HoneCore/SphereCoveringS3.lean` (`116/116` literal `[]` axioms, `leanchecker --fresh HoneCore` `RC = 0`)
  - `studies/s3_covering_and_hone0_v2/s3_covering_and_e8_oracle.py` (`3x` stdout SHA-256: `dc7cf51f8540054a76de78444e4e45b0fe65274aecee46d8a7a671df49d269e0`)
  - `studies/s3_covering_and_hone0_v2/hone0_v2_cpu_ablation.py` (`3x` selfcheck SHA-256: `0d93fd412de7b08da5fb58e2b2f925fa2deaefefcdfe24f669ca797e90b7214b`; 3-seed cert: `9e99fec94cd905930bc7acb9b4f6a28b5e4cf9a4253f1096b8d72ebff3c6c8fd`)
- `Moissanite-Labs/siliquant` (`feat/equal-byte-sq-e8k-c11-oracle` @ `ebc87494a7db5b80c73dd2e1af0f8bf80d91d042`):
  - `studies/equal-byte-sq-e8k-runtime/{sq_e8k_c11.h, sq_e8k_c11.c, verify_and_bench_sq_e8k.py, results_sq_e8k_c11.json}` (`3x` cert SHA-256: `4bda03952bc5a58149cd2e4a5a74bd9efcf73d692f9fd229c3354eeba7e69618`, ASan/UBSan clean, `9/9` `0`-ULP checks)
