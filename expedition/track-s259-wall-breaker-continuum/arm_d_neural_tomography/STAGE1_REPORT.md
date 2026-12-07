# `EXP-Q127` Arm D Stage-1 Report — Black-Box Neural Hidden-Depth, Width & Asymmetry Tomography

- **Schema:** `exp_q127_arm_d_stage1_verdict.v1`
- **Track / Arm:** `Track S259` / `EXP-Q127` / `arm_d_neural_tomography`
- **Novelty Tag (`Law 4`):** `N0` (default pending independent prior-art verification)
- **Overall Stage-1 Verdict:** **`PASS`**
- **Gate Verification Scope:** `in_script_plus_external_cli` (in-script: `KG_D1, KG_D2, KG_D3, KG_D4, KG_D5, KG_D6_in_script_anchors_r4_ast_and_hygiene`; external CLI gates required: `r4_3x_isolated_parity, aletheia_audit_check_per_file, check_mode_full_rederivation_parity`)
- **Preregistration Anchor:** `PREREG_Q127.md` (`sha256:0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`)
- **Verifier Script Anchor:** `arm_d_verify.py` (`sha256:6e2b5837dda926e25acd79296228c124ed9c1faa4f100611e023706bf90879e5`)
- **Read-Only Micro-Model Anchors (Zero Weights Copied):**
  - `M5`: `$HOME/hf-releases/hf-publish/aletheia-harness-oracle/model_int8.json` (`sha256:611c2c73aaed6be2a6922f6f86a340e36d4c1a3460feb671222e932a403789d3`)
  - `M6`: `$HOME/hf-releases/hf-publish/aletheia-lean-triage/model_int8.json` (`sha256:695ffb20ad02271c6c84c2d182e87af282f9623cdfb0b8875cf49e63a34695e6`)

---

## 1. Kill-Gate Summary (`KG_D1..KG_D6`)

| Kill Gate | Scope | Status |
| :--- | :--- | :---: |
| `KG_D1` | Exact 1st/2nd-order $\phi_\varepsilon$ separation & sealed-oracle depth/width recovery ($L=1..4$) | **PASS** |
| `KG_D2` | Direct $W^{1,r}$ Kirchhoff layered tomography ($L=1..4$, $h=2,4,8,16$, $S_d$, gauge wall) | **PASS** |
| `KG_D3` | Black-box $D_{\mathrm{skew}}$ + nonlinear $r=2+\varepsilon$ reciprocity & live `M5`/`M6` probing | **PASS** |
| `KG_D4` | Honest `Law 2` identifiability boundary & adversarial shadow twins | **PASS** |
| `KG_D5` | Domain-valid R5 adversarial negative controls hitting real sealed tomograph | **PASS** |
| `KG_D6` | Dynamic in-script anchors (`bare_asserts=0`, `hygiene=True`) + external CLI (`3x -I`, `--check`, `audit-check`) | **PASS** |

---

## 2. Part D1 — Power-Activation Infinitesimal Probing & Exact 2-Bit Layer Classifier

Under $\phi_\varepsilon(z) = \mathrm{sign}(z)|z|^{1+\varepsilon}$, every hidden neuron crossing $h_{k,j}(s) = c_j s$ induces:
1. A scale-invariant 4-point cusp $\mathcal{C}_\delta[F_1](0) = (3\ln 3)\, w_{>k,j} c_j$ in $F_1 = \partial_\varepsilon f_\varepsilon|_0$ (stencil constant verified directly in `Decimal(60)` to `1.020e-57`, scale-invariance diff `2.000e-58`; full multi-layer $F_1$/$F_2$ recursions verified vs. FD to `4.068e-28` / `1.874e-27`).
2. An even logarithmic pole $\mathcal{E}_\delta[F_2](0) = -(2\ln 2)\, w_{>k,j} u_j^{(k)}(0)$ in $F_2 = \partial_\varepsilon^2 f_\varepsilon|_0$ **if and only if** $k \ge 2$ (`upstream = True`, stencil constant verified directly in `Decimal(60)` to `1.000e-59`), completely absent for all Layer-1 neurons (including every neuron of any wide $L=2$ network).
3. A perpendicular second-order cusp $\mathcal{C}_\delta^\perp[F_2](0) \ne 0$ **if and only if** $k < L - 1$ (`downstream = True`), partitioning neurons into Layer 1 `(0,1)`, middle hidden layers `(1,1)` ($L \ge 4$), last hidden layer `(1,0)`, and isolated single hidden layer `(0,0)` ($L = 2$).

### Sealed-Oracle Matched-$W_{\mathrm{eff}}$ Recovery Results

| Model Twin | True $(L, \text{widths})$ | Inferred $(L, \text{widths})$ | Classifier Branch | $\varepsilon=0$ $\Delta W_{\mathrm{eff}}$ | $\max \|\mathcal{E}_\delta[F_2]\|$ | $\max \mathcal{C}_\delta^\perp[F_2]/\|r\|$ | Queries |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: |
| `L1_linear` | `(1, [])` | `(1, [])` | `linear_no_singularities` | `0.00e+00` | `0.0000e+00` | `0.0000e+00` | `3011` |
| `L2_w8` | `(2, [8])` | `(2, [8])` | `clean_single_hidden_layer_L2` | `1.00e-15` | `7.9030e-06` | `3.3581e-03` | `9107` |
| `L3_4_4` | `(3, [4, 4])` | `(3, [4, 4])` | `deep_L3_two_hidden_layers` | `1.00e-15` | `1.8358e+00` | `8.1299e+00` | `9107` |
| `L3_5_4` | `(3, [5, 4])` | `(3, [5, 4])` | `deep_L3_two_hidden_layers` | `1.00e-15` | `2.3004e+00` | `4.6639e+00` | `9615` |
| `L4_4_4_4` | `(4, [4, 4, 4])` | `(4, [4, 4, 4])` | `deep_L4_three_plus_hidden_layers` | `1.00e-15` | `7.5427e+00` | `2.1376e+01` | `12663` |
| `L2_rank2_w5` | `(2, [5])` | `(2, [5])` | `L2_with_dn_marginal_or_collinear_anomaly` | `7.00e-15` | `1.5429e-05` | `5.0296e-02` | `6567` |
| `L3_rank2_3_2` | `(3, [3, 2])` | `(3, [3, 2])` | `deep_L3_two_hidden_layers` | `2.00e-15` | `3.6108e+01` | `3.5225e+00` | `7959` |

- **Exact-8-Identical-Hyperplane Twin (`L2_w8` vs. `L3_4_4`, $\widetilde{W}_1=[W_1; W_2 W_1]$, $\widetilde{W}_2=[\frac{1}{2}W_3 W_2, \frac{1}{2}W_3]$):** Exact rational $\Delta W_{\mathrm{eff}} = 0$, exact 8-normal diff = `0`, exact `Decimal(60)` angle diff = `0.000e+00`, and exact $F_1^{\mathrm{L2}} = \frac{1}{2} F_1^{\mathrm{L3}}$ (`err=2.00e-15`). Pure black-box probing matches `8/8` crossing angles (`max diff = 0.00e+00` rad, `c1` ratio range `[0.499998, 0.500005]`), yet cleanly separates at second order: $\mathcal{E}_\delta[F_2]$ separation = **`232288.92x`** (`1.8358e+00` vs. `7.9030e-06`); $\mathcal{C}_\delta^\perp[F_2]$ separation = **`2420.98x`** (`8.1299e+00` vs. `3.3581e-03`).
- **1D Straight-Line Probe (`t in [-6.0, 6.0]`):** `L1_linear` detects `0` crossings, while both `L2_w8` (`8`) and `L3_4_4` (`8`) detect all 8/8 shared crossings identically (`max 1D crossing diff = 0.00e+00`).
- **True Like-for-Like 2D-DAG Shared-Intersection Probe ($H_a \cap H_b$):** At shared Layer-2 crossing $\theta_b=0.944290$ (matched on `L2_w8` to `0.00e+00` rad; `c1` ratio `0.5` confirms both nets sit ON $H_b$), `L3_4_4` gives $\|\mathcal{E}_\delta[F_2]\| = 1.8358e+00$ vs. `L2_w8` `7.2300e-07` (**`2539809.9x`**). Along the black-box reconstructed shared intersection $H_a \cap H_b$: on $H_b$ at $\tau=0.5$ (`c1` ratio `0.500001`), `L3` $\|\mathcal{E}_\delta[F_2]\|=3.1146e+00$ vs. `L2` `3.7470e-06` (`831291.48x`), and at $\tau=0.05$, `1.2113e+00` vs. `7.2330e-06` (`167462.47x`); on $H_a$, `L3` $\mathcal{C}_\delta^\perp[F_2]/\|r\|$ surges from `1.8197` ($\tau=0.5$) to `5.5759` ($\tau=0.05$) approaching $H_a \cap H_b$ while `L2` remains at FD noise (`3.9165e-04` / `1.6624e-03`; `4646.14x` / `3354.25x`).
- **Classifier Branch Disclosure (`L2_rank2_w5`):** `L2_rank2_w5` routes through documented branch `L2_with_dn_marginal_or_collinear_anomaly` (`class_counts={'isolated_k1_last': 4, 'first_hidden_k1': 1, 'middle_hidden_interior': 0, 'last_hidden_deep': 0}`): one weak-residue neuron marginally exceeds `dn_thresh=0.05` (`max_c2_perp_rel=0.050296`) near the FD floor while `max_e_norm=1.5429e-05` confirms zero upstream Layer-2 log-poles (`n_10=n_11=0`), uniquely identifying `(L=2, widths=[5])`.
- **Finite-$\varepsilon$ Doublet-Splitting Law (Sharpness Discovery):** At layer $k \ge 2$, finite $\pm\varepsilon$ shifts zero crossings by $\Delta s = \pm \varepsilon u^{(k)}/c_k$, imposing the exact probe hierarchy $\varepsilon |u^{(k)}/c_k| \ll \delta \ll \Delta_{\min}$.

---

## 3. Part D2 — $W^{1,r}$ Layered Conductance-Network Tomography (Compounding Arm A)

All equilibria are solved directly via damped Newton–Raphson in `Decimal(prec=60)` (zero closed-form shortcuts; Kirchhoff residuals `< 1e-40`).

### D2a — Matched-$\Lambda_2$ Multi-Layer Depth Ladder ($L \in \{1,2,3,4\}$, $d=3$, $B_{\mathrm{eff}}=9/2$)

| Depth $L$ | $I_0(V_A; r=2)$ | $I_0(V_C; r=2)$ | $\partial_r I_0(V_A)|_2$ | $\partial_r I_3(V_A)|_2$ | $\partial_r I_0(V_C)|_2$ | Envelope Err |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `0.791666666667` | `0.375000000000` | `0.000000000000` | `0.000000000000` | `0.000000000000` | `n/a` |
| `2` | `0.791666666667` | `0.375000000000` | `-0.382046764965` | `0.053073195480` | `-0.210875679232` | `n/a` |
| `3` | `0.791666666667` | `0.375000000000` | `-0.457706594607` | `0.116546545662` | `-0.405823323765` | `6.757e-26` |
| `4` | `0.791666666667` | `0.375000000000` | `-0.479367444000` | `0.138207395055` | `-0.470805871942` | `3.575e-26` |

Exact variational envelope formula verified numerically at tested depths $L \in \{3,4\}$ (matching the general algebraic law for $L \ge 3$): $\left.\partial_r I_0(V_C)\right|_{r=2} = \frac{9}{32}\ln\frac{3}{8} - \frac{3}{32}\ln(4(L-2))$ (`max err = 6.757e-26`).

### D2b — Matched-$\Lambda_2$ Bottleneck Width Sweep ($h \in \{2,4,8,16\}$, Residual Skip & Gauge Wall)

| Topology (`same=5/64, cross=3/64`) | Hidden $h$ | $\partial_r I_0(V_A)|_2$ | $\partial_r I_0(V_B)|_2$ | $\partial_r I_0(V_C)|_2$ | $\partial_r R|_2$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `L1_direct` | `0` | `0.000000000000` | `0.108304246962` | `0.000000000000` | `0.630133800509` |
| `h2_hetero` | `2` | `-0.098131560165` | `0.000000000000` | `-0.052718919808` | `0.830468740573` |
| `h4_hetero` | `4` | `-0.098836309215` | `0.000000000000` | `-0.056052441272` | `0.836432897822` |
| `h8_hetero` | `8` | `-0.100438749715` | `-0.015105477769` | `-0.055313225289` | `0.762107631059` |
| `h16_hetero` | `16` | `-0.103619065045` | `-0.026567208968` | `-0.058920707609` | `0.722335599109` |
| `h4_uniform_clone` | `4` | `-0.098131560165` | `0.000000000000` | `-0.052718919808` | `0.830468740573` |
| `h2_residual_50pct` | `2` | `-0.049065780083` | `0.054152123481` | `-0.026359459904` | `0.730301270541` |

- **Arm A $S_d$ Recovery (`d in {2,3,4,8,16}`):** Max Kirchhoff vs. exact closed-form error across all 5 degrees `3.803e-26` (`d=2` exact null $S_2=0$).
- **Honest `Law 2` Parallel-Clone Gauge Wall (Machine-Checked by Arm A `#5594`):** `h4_uniform_clone` (splitting each `h2_hetero` node into 2 identical half-weight clones) differs from `h2_hetero` by `0.000e+00` — exact $\Lambda_r$ gauge invariance for all $r > 1$, whereas heterogeneous widths `h=2,4,8,16` separate monotonically on $\partial_r I_0(V_A)|_2$ and `h2_residual_50pct` interpolates linearly to `0.000e+00`.
- **Compounding Arm A (`#5594`) Cumulant Sharpness Wall ($\Lambda_2$ & $\partial_r\Lambda_r|_2 = -2\ln 2$ Identical, Broken at $\partial_r^2$):** Direct Kirchhoff verifies $\kappa_2/(\ln 2)^2 = (-1, 0, +1)$ on `series_asym_2_8_8_8_8` (`-1.000000000000`), `series_unif_4_4_4_4` (`0.000000000000`), and `parallel_half_ch2_ch8` (`1.000000000000`).
- **Compounding Arm A (`#5594`) $K_{1,3}^{(L)}$ Depth/Width Decoupling ($L \in \{1,2,3\}$):** Dipole probe recovers pure depth $\partial_r\ln I_0|_2 = -\ln L$ (`max err = 2.025e-48`), while scale-free $R(r)$ recovers $L$-invariant width slope $S_3$ (`max err = 4.157e-26`).

---

## 4. Part D3 — Reciprocity Defect $D_{\mathrm{skew}}$ & Live Read-Only `M5`/`M6` Micro-Models

### Synthetic Reciprocity & Nonlinear $r=2+\varepsilon$ Untying

- **Quadratic Power Blindness:** $\max |x^T(G_{\mathrm{sym}}+\beta J)x - x^T G_{\mathrm{sym}}x| = 0.00e+00$; two-probe $D_{\mathrm{skew}}$ recovers $\hat{\beta} = 0.75$ (`|err| = 0.00e+00`).
- **Attention-Like Skip Block ($x + W_O W_V x$):** $\max |D_{\mathrm{skew}}| = 1.0850$, skew fraction `0.2119`.
- **Nonlinear $r=2+\varepsilon$ Reciprocity Wall-Breaker (Compounding Arm B `#5595`):** Tied gradient block $x + W_1^T\phi_\varepsilon(W_1 x)$ stays reciprocal under tangent probe $D_{\mathrm{skew}}^{\tan}$ (`max |D_skew| = 4.44e-10` at $\varepsilon=10^{-2}$, `3.05e-10` at $\varepsilon=0.2$, whereas naive $x_1^T f(x_2)-x_2^T f(x_1)$ suffers nonlinearity false positive `0.0201`). Conversely, untied matched-symmetric blocks have $D_{\mathrm{skew}}(\varepsilon=0) = 2.22e-10$ yet break reciprocity at $\varepsilon \ne 0$ (`4x4` $W_1^{-1}$ slope `1.866542`; Arm B `2x2` witness $W_2 W_1=[[5,2],[2,1]]$ recovers signed $\partial_\varepsilon D_{\mathrm{skew}}^{\tan}|_0 = +3.295836914$ vs. exact $+3\ln 3$, `err = 4.85e-08`).

### Live Read-Only CPU Micro-Models (`M5` & `M6`)

| Model | Shape `(d_in, h, d_out)` | Dead / Collinear | $W_{\mathrm{eff}}$ Stable Rank | Cond | `D1` Black-Box Detected | `D3` Orth $\|\text{skew}\|/\|J\|$ | Non-Normality | `s1/s2` Mean $\mathrm{dist}(\lambda^n, \mathbb{Z})$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `M5` | `[1804, 48, 9]` | `0+0 / 0` | `1.928/9` | `67.154` | `45/47` (`5.0x` rank wall) | `0.6802` | `1.1136` | `0.3354` |
| `M6` | `[256, 896, 10]` | `0+0 / 0` | `2.635/10` | `83.6` | `44` on `[0,0.20]` (`4.4x` rank wall) | `0.6765` | `0.7723` | `0.2330` |

- **Principled Live-Model Thresholds:** `M5` gate uses `recovery_fraction >= 0.90 (grid step pi/2400 = 1.309e-3 rad > min_gap 8.937e-4 rad) AND detected > 4*d_out (rank-wall break)` (observed `0.9574` / `5.0x`); `M6` gate uses `detected > 3*d_out (=30) on 6.4% sub-arc [0,0.20] (demonstrating rank-wall break under h=896 birthday-paradox crowding)` (observed `44` / `4.4x`).
- **Pisot-vs-Bulk Spectral Comparison (for Arm C):** Golden Pisot reference $\phi$ has mean power distance `0.0201` (`n=12`: `0.0031`), whereas both live trained micro-models (`M5`: `0.3354`, `M6`: `0.2330`) lie strictly in the continuous non-Pisot bulk.
- **Birthday-Paradox Hyperplane Crowding Wall (`M6`):** `M6`'s `h=896` overcomplete neurons compress to `min_gap = 1.705e-06` rad on the semicircle, establishing the empirical resolution floor for 1D line scans at large width.
- **Non-Normality & Oblique Biorthogonal Diagnostic (Compounding Arm B `#5595`):** Both `M5` (`1.1136`) and `M6` (`0.7723`) exhibit strong Henrici non-normality $\|[J, J^T]\|_F / \|J\|_F^2$, flagging that reduced-order projection onto these blocks requires Arm B's oblique biorthogonal Mori–Zwanzig projectors (`AUDIT-085R`) rather than Hermitian Schur shadows.

---

## 5. Part D4 — Honest Identifiability Boundary (`Law 2`) & Adversarial Shadow Twins

| Shadow Twin / Mechanism | Identifiable Under $\partial_\varepsilon^k f_\varepsilon|_0$? | Quantitative Witness |
| :--- | :---: | :--- |
| Signed Permutation $P S$ (`order=384`) | **NO (Exact Symmetry)** | Max output diff across all $\varepsilon$: `0.00e+00` |
| Positive Diagonal Scaling $D$ | **YES (Broken in $F_1$ & $F_2$!)** | $F_1$ shifts by exact $(W_2 \operatorname{diag}(\ln D) W_1)x$ (`err=2.39e-10`); angles/residues invariant (`max shift=0.00e+00`); $F_2$ recovers every $\ln d_j$ to `1.44e-04` |
| Dead / Zero-Row / Zero-Col Neurons | **NO (Exact Obstruction)** | Nominal width `7` -> active `4`, black-box recovered `4` |
| Collinear Same-Scale ($\alpha=1$) | **NO (Exact Collapse)** | Max diff vs merged `4`-neuron net `0.00e+00`; width `4` |
| Collinear Diff-Scale ($\alpha=3$) | **PARTIAL (Anomaly in $F_2$)** | Width collapses to `4` in $F_1$ with $E_\delta[F_2]=9.37e-07$, yet triggers $\mathcal{C}_\delta^\perp[F_2]/\|r\|=1.508$ |
| Rank-1 Bottleneck (`L=3`, widths `(3,1)`) | **DEPTH YES / PERP NO** | $\mathcal{C}_\delta^\perp[F_2]$ collapses (`1.71e-03`), yet Layer-2 $\mathcal{E}_\delta[F_2]=11.596$ still recovers depth `3` |
| Finite-Diff $\varepsilon$ & Noise $\sigma$ Floor | **SNR-Gated** | $F_1$ cusp breaks at $\sigma/(\varepsilon\delta) \sim 1$; $F_2$ depth breaks earlier at $\sigma/\varepsilon^2 \sim 1$ (`eps=1e-04, sigma=1e-06`: `F1_SNR=0.728`, `F2_SNR=0.004` [`f2_pass=False`]; clean `sigma=0.0`: `F1_SNR=5087.259`, `F2_SNR=60218.898`) |

---

## 6. Part D5 — Domain-Valid R5 Adversarial Negative Controls

| Control ID | Real Target Probed | Measured Result | Verdict |
| :--- | :--- | :--- | :---: |
| `R5_matched_1layer_weff` | Sealed 1-layer `[W_eff]` in `tomograph_sealed_oracle` | `detected=0`, `depth=1` (`2474` queries) | **PASS** |
| `R5_eps_zero_null` | Sealed `L3_4_4` vs `L1_linear` at $\varepsilon=0$ | `max_diff=1.00e-15` | **PASS** |
| `R5_symmetric_reciprocity_null` | Symmetric linear + tied gradient field in `measure_blackbox_reciprocity` | `lin=0.00e+00`, `nl=4.44e-10` | **PASS** |
| `R5_shuffled_probe_null` | Incoherent scrambled probe wrapper on real `L3_4_4` | `detected=0`, `mean_ratio=2.1262` | **PASS** |
| `R5_d2_series_kirchhoff_null` | Direct Newton–Raphson Kirchhoff solver on $d=2$ series | `|S_2|=5.000e-48` | **PASS** |

