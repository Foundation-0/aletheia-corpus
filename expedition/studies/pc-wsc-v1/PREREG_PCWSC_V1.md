# Scientific Preregistration: `EXP-PC-WSC-V1` — Proof-Carrying Weight-Space Compilation (`PC-WSC v1`)

- **Study ID:** `EXP-PC-WSC-V1`
- **Status:** `PREREG_LOCKED` (written and SHA-256 hashed BEFORE any Tier-2 empirical results exist; `SOP-12`)
- **Timestamp (UTC):** `2026-12-06T04:30:00Z`
- **Toolchain & Execution Regime:**
  - `leanprover/lean4:v4.36.0` (100% Pure-`Init`, `"packages": []`, `0` Mathlib, `0` `sorry`/`admit`/`axiom`, literal `[]` on `#print axioms`, verified by `leanchecker --fresh` `RC=0`).
  - Exact-$\mathbb{Q}$ oracle: Python `3` stdlib (`int`, `fractions.Fraction`, `math.{gcd,isqrt,lcm,comb,factorial}` only — zero `float`).
  - Determinism & Hygiene: `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), `0 B` stderr, `0` bare `assert`s, strict JSON (`allow_nan=False`, `object_pairs_hook`, sorted canonical keys, no `-0.0`).
  - Host Guard (`K-06`) & `H4`: Strict `H4` (`0` Claude on quant/RL/inference/weight-space); Tier-2a local CPU offline (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `host_resource_guard.py --min-mem-gib 4 --timeout-seconds 300`, `<2.5 GiB` RSS); `0` weights/ELF/pycache/`.lake` retained in expedition repo.
- **Target Repo (`SOP-11b` / `SOP-15`):** `Moissanite-Labs/pc-wsc` (private team repo, `Apache-2.0`, tagged `[PRE-AUDIT / TEAM-OPEN]`).
- **Turn-0 Interposition Artifact (`SOP-19`):** `studies/pc-wsc-v1/interposition_turn0.json`.

---

## 1. Observation & Empirical Motivating Anomaly

Four independently verified anomalies from prior Aletheia sprints establish why algebraic weight editing, representation whitening, and ultra-low-bit quantization cannot be naively stacked without formal compositional bounds:

1. **Disjoint RLVR Failure Modes & Post-Step-256 KL Instability (`HALO W2.5`):**
   - Verified in `scratch/HALO_W25_SURGERY_AND_SUBMISSION_PLAN.md` and `scratch/HALO_W25_CKPT256_EVAL_RECEIPT.md`: on `google/gemma-4-31B-it`, Wave-1 (`9b754c47`, `dapo`, `ckpt-256`) fails `3/37` (`8.11%`, `27.03%` truncation at 512 tokens) while Wave-2 `ckpt-256` (`flagship1-wave2`, `dr_grpo`) fails `4/37` (`10.81%`, `1/37 = 2.70%` truncation at 1024 tokens).
   - Across Wave-1 (`3/37`) and Wave-2 (`4/37`), `W1 ∪ W2 = 6` unique failures with only `1` shared failure (`train_s118_T2_02`): **`5/6 = 83.33%` disjoint** (`Jaccard = 1/6 = 16.67%`).
   - Continuing Wave-2 training from step `256` to `384` improved log-prob margin by only `+0.2%` (`+1.9785 -> +1.9828` nats) while inflating `eval_negative/kl_mean` by `+61.9%` (`0.0774 -> 0.1253`) and **`eval_negative/kl_max` by `+123.3%`** (`0.2145 -> 0.4790`), triggering `1024`-token repetition loops. Combining disjoint capabilities therefore requires **subspace-preserving algebraic composition**, not prolonged gradient steps.

2. **Unanchored Delta Merging Leakage vs. Orthogonal Nullspace Projection (`W2` / `B2`):**
   - Verified in `studies/astra_weight_space_dec05/HALO_WS_SURGERY_MEMO.md`: across `40,320` paired layer probes (`42` modules × `5` regimes × `12` seeds × `16` probes), `UnanchoredSum-SVD` loses **`60.27%`** of benign utility (**`39.73%`** retention, `4.0965` Frobenius drift), matching the `Latent Merger` `SVD Compress` failure mode.
   - By contrast, constrained `OrthNull-SVD` ($P_{\mathrm{null}}(M_g \odot \Delta W)$ with mask applied *before* projection) achieves **`100.00%`** benign retention (`40,320/40,320`, `< 5e-15` float drift, exact **`0`** in `Fraction` oracle) and cuts `128×128` sparse gate leakage from `14.4075` (mask-after-null) to exact `0` (`80.00796%` cue suppression at `<0.05%` `8/16,384` gate sites in `studies/astra-braid-wave3/b2_orthnull_gate_white/B2_SUMMARY.md`).

3. **Spectral Representation Collapse & Whitening Recovery (`W8` / `B2` / `P509`):**
   - Verified in `studies/astra-ws-wave4/w8_pr_collapse_wwhite/W8_PY_RECEIPT.md`, `cartography/frontier_portals.md` (`P509`), and `B2_SUMMARY.md`: collapsed concept/representation cones exhibit participation ratio **`PR = 3.02–3.05`** (`Margin@10 < 0`, e.g., `-0.45543` in `B2`).
   - Applying ZCA/covariance whitening $W_{\mathrm{white}}$ restores **`PR -> 64`** (full `64-D` isotropy) and **`Margin@10 -> +0.11866`**, eliminating spurious `>= 0.30` co-activations (`34.17% -> 0%`). Crucially, naive raw edits applied in the whitened frame leak (`1.71473` to `4.23809` squared drift across 5 seeds), requiring transported nullspace projection $P_{\mathrm{null}}^{(W)}(W_{\mathrm{white}} (M_g \odot \Delta W)) = (I - \mathrm{Proj}(W_{\mathrm{white}} U)) W_{\mathrm{white}} (M_g \odot \Delta W)$ for exact `0` drift.

4. **Zero-Extra-Bit Feistel-Hadamard Quantization & Analytic Crossover (`uzu-feistel-had163-braid` & `B1`):**
   - Verified in `studies/uzu-feistel-had163-braid/STAGE1_REPORT.md` and `verification/reports/AUDIT_UZU_FEISTEL_BRAID_R2_DEC05.md` (**`BLINDED_PASS`, `P0:0 | P1:0`**): zero-extra-bit `D1_no_diag` (`Had.16.3 + ActGram-EF + MiraiS Feistel | 0x43004300u`, `47/47` Lean theorems) reaches `19.59 dB` out-of-sample SQNR at 2-bit (**`+7.15 dB`** over `Had+RTN` `12.44 dB`, `+9.04 dB` over raw `MiraiS` `10.55 dB`) at **`1.012x`** C11 clean `-O2` GEMV overhead (`1.0002x` Stage-1 median), with explicit `N_cal >= 8K` Wishart-overfit and `p_nnz*` sparsity-smearing boundaries (`SOP-22b` / `W4`).
   - Verified in `studies/astra-braid-wave3/b1_chantless_feistel/B1_SUMMARY.md`: analytic crossover $\rho^* = (\alpha_{\mathrm{lo}} - \alpha_{\mathrm{hi}}) / (1 - \alpha_{\mathrm{lo}})$ cleanly bounds pruning vs quantization; on all **`91/91`** specialist switch tokens where pruning erases active experts (`0 dB`), `D` / `D_totmatched` recovers **`+5.435 dB` / `+5.485 dB`** on the worst decile at equal/fewer total bits (`36,864b <= 36,896b`).

**Central Unresolved Scientific Question:** When algebraic subspace-preserving compilation ($W_{\mathrm{base}} + P_{\mathrm{null}}(M_g \odot \Delta W) \cdot W_{\mathrm{white}}$) is composed with ultra-low-bit (`2–3 bit`) zero-extra-bit quantization, **two destructive-interference channels (`DI-1` and `DI-2`) can arise**:
- **`DI-1` (Whitening vs. Quantizer Noise):** Spectral whitening $W_{\mathrm{white}}$ stretches low-variance coordinates by $\kappa_{\mathrm{white}}$, amplifying unweighted RTN/Feistel quantization error unless isotropized by `Had.16.3` and compensated by `ActGram-EF`.
- **`DI-2` (Post-Quantization Nullspace Leakage):** Even when the FP32 compiled update $P_{\mathrm{null}}(M_g \odot \Delta W)$ has exact `0` drift on $X_{\mathrm{benign}}$, downstream quantization injects weight residual $\epsilon_Q$, producing nonzero benign drift $\|\epsilon_Q X_{\mathrm{benign}}\|_F > 0$ unless `ActGram-EF` weights quantization error feedback by $G_{\mathrm{benign}} = X_{\mathrm{cal}} X_{\mathrm{cal}}^\top$ (and conditional on `N_cal >= 8K` + Gram anisotropy).

---

## 2. Turn-0 Interposition (`SOP-19`) & Classical Operator Lineage (`SOP-16`)

### 2.1 Domain-Stripped Turn-0 Interposition (`portal_ingest_interpose.py`)
Stripped Stage-A primitives: `orthogonal-nullspace projection, sparse causal coordinate mask, spectral covariance whitening, block Walsh-Hadamard isotropization, Gram-weighted error feedback, bijective Feistel bit-packing, analytic prune-vs-quantize distortion crossover, compositional rational error certificate`.
- Saved verbatim to `studies/pc-wsc-v1/interposition_turn0.json` (`pillars_hit = 3/7`, `rag_available = True`, `rag_hits = 8`):
  - **`optimization_quantization`** (`4` primitives: `convex_covering_packing`, `ellipsoid_affine_whitening`, `discrete_sign_pruning_mask`, `zeroth_order_evolution_perturbation`) -> `Moissanite-Labs/{siliquant,weft}`, `Track S20b/S30/S77/S97/S175d`.
  - **`architecture_silicon`** (`1` primitive: `fast_transform_fourier_hadamard`) -> `Moissanite-Labs/{holosphere,silikernels,holoemit,silisense}`, `Track S117/S156b/S164`.
  - **`pure_math_formal`** (`1` primitive: `formal_lean_certificate`) -> `Foundation-0/{math0,quotient-lp-bounds,point-charges,incentre-lattices}`.
  - Note on cross-pillar boundaries (`Law 5` / `CS-03`): zero forced biological or thermodynamic bridges (`bio_connectome`, `physical_engineering` unhit; symmetric cosine/spectral whitening does NOT map to signed `S102` Krein inertia).

### 2.2 `Foundation-0/bayt-al-hikma` Exact-Operator Heritage (`SOP-16`, `OWN_TERMS_FIRST`)
Inspected read-only from `$HOME/Projects/bayt-al-hikma/heritage-exact-operators/REPORT.md` and `polymath-lineage/BAYT_AL_HIKMA_POLYMATH_REPORT.md` (`N0` classical prior art, strict algebraic analogy only — zero vocabulary smuggling into neural claims):
1. **Al-Tusi Planar Curl Annihilation vs. $S^2$ Non-Commuting Obstruction (`al-Tadhkira`, 1261 CE):** Counter-rotating off-diagonal cancellation $\frac{1}{2}(M(a,b)+M(a,-b)) = \mathrm{diag}(a,a)$ annihilates transverse drift while $S^2$ non-commuting rotation produces irreducible deviation (`288/3125`), directly echoing how commuting `P_null` preserves subspaces whereas non-commuting mask/quantization order induces leakage (`B2` / `DI-2`).
2. **Al-Kashi Chord-Doubling Cancellation Elimination (`Miftah al-Hisab`, 1427 CE):** Replacing subtractive $2 - \sqrt{4 - c_n^2}$ (`2k+2`-bit catastrophic cancellation hitting `W_max <= 64`) with rationalized $c_n^2 / (2 + \sqrt{4 - c_n^2})$ mirrors replacing precision-sensitive quantization tables with exact integer/BF16-safe `| 0x4300` bit-packing (`<= 128`) and exact-$\mathbb{Q}$ bounds.
3. **Al-Karaji / al-Samaw'al Sparse Laurent & Schur Conditioning (`al-Bahir`, c. 1130–1180 CE):** Exact rational Schur-complement reduction in $\mathbb{Q}[x, x^{-1}]$ parallels exact-$\mathbb{Q}$ Gram/nullspace verification without floating-point drift.
4. **Ibn Rushd Anti-Epicycle DOF Guard & al-Jazari Bounded Proportional Feedback (`0 < mu < 2`):** Exact `dof < held_out_constraints` overfit wall parallels our `N_cal >= 8K` Wishart guard on `ActGram-EF`; discrete-time contraction `0 < mu < 2` parallels stable Gram-weighted error feedback.
5. **Ibn al-Nafis Septal-Wall Rerouting (`Sharh Tashrih al-Qanun`, 1242 CE):** Zero-leakage bypass across sealed septum (`w_sep = 0 -> 100%` transit in `2x2` Laplacian minor) parallels strict orthogonal nullspace isolation (`P_null`).

---

## 3. Falsifiable Hypotheses (`H1`–`H4`) & Explicit Null Hypotheses (`H0_1`–`H0_4`)

Let the full compiled weight operator on a linear layer $W_{\mathrm{base}} \in \mathbb{R}^{M \times K}$ with benign calibration activations $X_{\mathrm{cal}} \in \mathbb{R}^{K \times N_{\mathrm{cal}}}$ ($G_{\mathrm{benign}} = X_{\mathrm{cal}} X_{\mathrm{cal}}^\top$), protected benign span $U$, sparse causal edit mask $M_g$, target delta $\Delta W$, and optional spectral whitening $W_{\mathrm{white}}$ be:
$$W_{\mathrm{compiled}} = Q_{\mathrm{Feistel}+\mathrm{Had16.3}}^{\rho^*}\!\left(W_{\mathrm{base}} + P_{\mathrm{null}}(M_g \odot \Delta W)\, W_{\mathrm{white}}\right)$$
where $Q_{\mathrm{Feistel}+\mathrm{Had16.3}}^{\rho^*}$ applies `Had.16.3` block rotation, $G_{\mathrm{benign}}$-weighted `ActGram-EF`, LUT-free `MiraiS` Feistel packing (`| 0x43004300u` BF16 unpack), and analytic $\rho^*$ prune-vs-quantize selection when sparsity crosses $\rho^*$.

1. **`H1` (Joint Bit-Budget Dominance) vs. `H0_1`:**
   - **`H1`:** At strictly matched total `effective_bpw` (counting every weight bit, scale, init state, mask index, and metadata bit), the full `PC-WSC v1` braid (`A8`) strictly outperforms naive sequential edit + PTQ (`A4`) on joint `(benign_drift, target_gain, quant_SNR/PPL)` across `>= 10` (`12`) out-of-sample synthetic seeds (`p < 0.01`) AND real `HuggingFaceTB/SmolLM2-360M` held-out splits (`2-bit` and `3-bit`).
   - **`H0_1` (Null):** `A8` fails to jointly dominate `A4` at equal `effective_bpw` (`p >= 0.01` across seeds, or fails on any joint metric on `SmolLM2-360M`).

2. **`H2` (Destructive-Interference Cancellation `DI-1`: Whitening vs. PTQ) vs. `H0_2`:**
   - **`H2`:** Standalone spectral whitening $W_{\mathrm{white}}$ *amplifies* quantization error under unweighted RTN/Feistel (degrading low-bit SNR / held-out PPL relative to unwhitened quantization), whereas `Had.16.3 + ActGram-EF` cancels this `DI-1` interference by **`>= +2.0 dB`** output SQNR on Tier-1 synthetic AND **`>= 5%` relative PPL recovery** on Tier-2a `SmolLM2-360M` vs `White + RTN/Feistel` (`A4`).
   - **`H0_2` (Null):** Either `W_white` causes zero degradation under unweighted quantization, OR `Had.16.3 + ActGram-EF` fails to achieve `>= +2.0 dB` (Tier 1) / `>= 5%` PPL recovery (Tier 2a). (Triggering `KG-3` drops `W_white` from the quantized branch per `SOP-22b`.)

3. **`H3` (Post-Quantization Nullspace Leakage Suppression `DI-2`) vs. `H0_3`:**
   - **`H3`:** Unweighted `2–3 bit` quantization after an exact nullspace edit (`A4` / `A7`) injects benign-subspace leakage ($\|\epsilon_Q X_{\mathrm{benign}}\|_F > 0$). Weighting `ActGram-EF` by $G_{\mathrm{benign}}$ cuts post-quantization benign output drift by **`>= 2.0x`** on Tier-1 synthetic AND **`>= 1.5x`** on real `SmolLM2-360M` held-out layers vs unweighted Feistel/RTN (`A4` and `A7`) at equal `effective_bpw`.
   - **`H0_3` (Null):** $G_{\mathrm{benign}}$-weighted `ActGram-EF` yields `< 2.0x` (Tier 1) or `< 1.5x` (Tier 2a) benign drift reduction relative to `A4` / `A7` at equal `effective_bpw`.

4. **`H4` (Non-Vacuous Machine-Checked Certificate Tightness) vs. `H0_4`:**
   - **`H4`:** The standalone Pure-`Init` Lean `4.36.0` library (`PCWSCCompositionCert.lean`, `>= 120` public theorems, `leanchecker --fresh RC=0`, `0` sorry/admit, literal `[]` axioms on `#print axioms`) plus emitted real-model certificate (`artifacts/smollm2_360m_cert.lean`, `leanchecker --fresh RC=0`) proves an exact rational upper bound $B_{\mathrm{cert}}$ on post-compilation benign drift + distortion that holds on **`100%`** of compiled layers with median slack $B_{\mathrm{cert}} / E_{\mathrm{emp}} \le 3.0\times$.
   - **`H0_4` (Null):** Any compiled layer violates $B_{\mathrm{cert}}$ (`coverage < 100%`), median slack exceeds `3.0x` (vacuous bound), or Lean `leanchecker --fresh` / literal-`[]` axiom purity fails.

---

## 4. Controlled $2^3 + \text{Nulls}$ Factorial Ablation Matrix (`9` Arms)

All quantized arms (`A4..A8`) MUST audit **every bit** (`weight_bits + scale_bits + init_state_bits + mask_bits + cert_sidechannel_bits`) so `effective_bpw <= nominal_bpw` at identical total bit budgets:

| Arm | Algebraic Edit | Whitening `W_white` | Rotation | Quantizer & Feedback | Role in Design |
|---|---|---|---|---|---|
| **`A0`** | None | No | None | FP32 / BF16 | Base unedited reference anchor |
| **`A1`** | `UnanchoredSum-SVD` + dense $\Delta W$ | No | None | FP32 | Naive merging baseline (`60.27%` leak regime) |
| **`A2`** | $P_{\mathrm{null}}(M_g \odot \Delta W)$ | No | None | FP32 | Isolates exact sparse-mask + nullspace algebra |
| **`A3`** | $P_{\mathrm{null}}(M_g \odot \Delta W)$ | Yes | None | FP32 | Isolates spectral whitening effect prior to PTQ |
| **`A4`** | $P_{\mathrm{null}}(M_g \odot \Delta W)$ | Yes | None | Unweighted RTN / Feistel | **Naive sequential baseline** (tests `DI-1` & `DI-2`) |
| **`A5`** | $P_{\mathrm{null}}(M_g \odot \Delta W)$ | Yes | Random Orthogonal | `ActGram-EF` + Feistel | **Matched-Null 1** (isolates `Had.16.3` structure at equal `bpw`) |
| **`A6`** | $P_{\mathrm{null}}(M_{\mathrm{rand}} \odot \Delta W)$ | Yes | `Had.16.3` | `ActGram-EF` + Feistel | **Matched-Null 2** (isolates causal mask $M_g$ at equal sparsity & `bpw`) |
| **`A7`** | $P_{\mathrm{null}}(M_g \odot \Delta W)$ | Yes | `Had.16.3` | Unweighted `ActGram-EF` + Feistel | Isolates $G_{\mathrm{benign}}$ weighting (`H3` / `DI-2`) |
| **`A8`** | $P_{\mathrm{null}}(M_g \odot \Delta W)$ | Yes | `Had.16.3` | $G_{\mathrm{benign}}$-weighted `ActGram-EF` + Feistel + $\rho^*$ + Lean Cert | **Full `PC-WSC v1` Braid** |

---

## 5. Tiered Experimental Ladder (Zero Circularity & Exact Oracle Tags)

| Tier | Domain & Scope | Exact Oracle Tag | Leakage / Zero-Circularity Controls |
|---|---|---|---|
| **Tier 0** | Pure-`Init` Lean `4.36.0` (`PCWSCCompositionCert.lean`, `>= 120` theorems) + Python exact-$\mathbb{Q}$ (`Fraction`/`int` only) + `pcwsc_cert_emitter.py` | `exact` | `0` Mathlib, `0` floats, literal `[]` axioms, `leanchecker --fresh RC=0` on both library and emitted certs |
| **Tier 1** | `12`-seed controlled synthetic `2^3 + Nulls` factorial & `DI-1`/`DI-2` lab (`pcwsc_lab.py`) + C11 `-O2 -pedantic-errors` + ASan/UBSan kernel | `sampled` (`exact` for bit budget & cert check) | Strictly disjoint `X_cal` (for $U$, $W_{\mathrm{white}}$, $G_{\mathrm{benign}}$) vs out-of-sample `X_test`; exact permutation / Wilcoxon over `12` seeds; `>= 12` R5 planted-fault mutants |
| **Tier 2a** | Real offline transformer `HuggingFaceTB/SmolLM2-360M` (`local_files_only=True`, CPU `<2.5 GiB` RSS via `host_resource_guard.py`) | `anchor` | Strictly disjoint English `cal` vs held-out `eval` prompts + disjoint target steering prompts; `>= 8` layers across early/mid/late depth at `2-bit` and `3-bit`; emits live `artifacts/smollm2_360m_cert.lean` checked via `leanchecker --fresh RC=0` |
| **Tier 2b** | Scale-up on `Qwen/Qwen2.5-1.5B-Instruct` & `google/gemma-4-E2B-it` (`local_files_only=True`) + authorized GPU cloud (`Gemma-4-E4B`/`26B-A4B` MoE) | `anchor` | Strictly gated on Tier 0–2a completion + blinded audit `PASS` (`K-06` guarded) |
| **Tier 3** | Optional PI-gated live `Gemma-4-31B` `OrthNull-SVD` W1 + `ckpt-256` merge on HALO (`~$1.35`) | `anchor` | Requires explicit PI sign-off + blinded audit `PASS` |

---

## 6. Pre-Registered Kill Gates (`KG-1`–`KG-6`)

1. **`KG-1` (Zero Uncounted Metadata Bits):** Any uncounted metadata bit (`effective_bpw > nominal_bpw` or unequal bit budget across compared quantized arms) -> **HARD FAIL**.
2. **`KG-2` (`H3` / `DI-2` Benign Leakage Suppression):** `A8` fails to beat `A4` on benign drift by **`>= 1.5x`** on Tier-2a real weights OR **`>= 2.0x`** on Tier-1 synthetic -> **KILL `H3` (`FALSIFIED`)**.
3. **`KG-3` (`H2` / `DI-1` Whitening Noise Rescue):** `A8` degrades vs `A7` or `A3` on whitening-induced noise without `Had.16.3 + ActGram-EF` rescue (`< +2.0 dB` synthetic or `< 5%` real PPL recovery vs `White + RTN/Feistel`) -> log `DI-1` destructive interference (`FALSIFIED` for `H2`) & drop `W_white` from the quantized branch (`SOP-22b`).
4. **`KG-4` (Matched-Null Statistical Dominance):** `A8` fails to beat matched nulls `A5` (random rotation) and `A6` (random mask) with **`p < 0.01`** (exact permutation / Wilcoxon signed-rank across `12` seeds) -> **`FALSIFIED`**.
5. **`KG-5` (Certificate Integrity & Tightness `H4`):** Any `leanchecker --fresh` failure (`RC != 0`), non-`[]` axioms, `sorry`/`admit`, or **`1` single compiled layer violating $B_{\mathrm{cert}}$** -> **HARD FAIL**; median slack $B_{\mathrm{cert}} / E_{\mathrm{emp}} > 3.0\times$ -> **KILL `H4` (`VACUOUS_BOUND`)**.
6. **`KG-6` (Determinism, R5 Mutation & Hygiene):** Any `3x -I` non-determinism, non-zero stderr, R5 missed mutant (`< 100%` of `>= 12` controls), bare `assert`, or `audit-check` hygiene leak -> **HARD FAIL**.

---

## 7. Law-4 Novelty Accounting (`N0` Default Prior-Art Matrix)

**Default Novelty Rating:** **`N0`** until full-text prior-art audit confirms residual mechanisms beyond all 11 baseline families below:

| Prior Art / Baseline | Mechanism Already Known (`N0`) | Exact Boundary / Gap Tested by `PC-WSC v1` |
|---|---|---|
| **SmoothQuant** (Xiao et al., 2023) | Diagonal activation/weight scale migration $s_j$ | Scales single channels; does not preserve nullspace edits, rotate via `Had.16.3`, or emit Lean certs |
| **QuaRot** (Ashkboous et al., 2024) | Random/Sylvester Hadamard $H_n$ activation+weight rotation | Unconditioned on benign subspace $U$; lacks `ActGram-EF`, Feistel zero-extra-bit packing, and formal cert |
| **SpinQuant** (Liu et al., 2024) | Cayley-optimized orthogonal rotation matrices | Requires gradient optimization over Stiefel manifold; no nullspace projection or rational certificate |
| **GPTQ** (Frantar et al., 2023) | Cholesky inverse-Hessian $H^{-1}$ column error feedback | Minimizes layer MSE without $G_{\mathrm{benign}}$ nullspace protection, `Had.16.3`, or `N_cal >= 8K` Wishart guard |
| **Task Arithmetic** (Ilharco et al., 2023) | Direct scaled delta addition $W_0 + \lambda \Delta W$ | Baseline `A1`; leaks across benign span without projection |
| **TIES-Merging** (Yadav et al., 2023) | Top-$k$ trim + sign election + disjoint mean | Drops `77.74%` ALLOW retention in `W2`; lacks nullspace anchor and quantization braid |
| **DARE** (Yu et al., 2024) | Random drop $p$ + $1/(1-p)$ rescale | `26.55%` ALLOW retention in `W2`; no sparse causal gate or quantized drift bound |
| **Chantless** (`Apache-2.0`) | Imatrix expert pruning & row zeroing | Lacks `Had.16.3` + Feistel + `OrthNull-SVD` (`up_row_zero` drops `-8.29..-15.88 pp` BFCL) |
| **uzu** (`trymirai/uzu`) | LUT-free register Feistel + BF16 `| 0x43004300u` trellis | Weight storage/GEMV codec only (`47/47` Lean in `uzu-feistel-had163-braid`); no edit algebra or drift cert |
| **Latent Merger** (`MIT`) | Hypernet / `SVD Compress` adapter merging | `SVD Compress` = unanchored SVD (`39.73%` ALLOW in `W2`) |
| **Deleting-Weights** (`MIT`, `arXiv:2611.10866`) | `<0.05%` sparse causal binary gate masks | Must apply mask *before* `P_null` (`B2`) and protect against post-quant leakage (`H3`) |
