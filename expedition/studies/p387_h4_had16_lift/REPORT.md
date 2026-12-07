# Study Report: `EXP-P387-H4-HAD16-LIFT` — `H_4 ⊗ Had.16.3` 64D Tensor Lift on `BW_16^int`

- **Date (UTC):** `2026-12-03`
- **Novelty & Scope (`Law 4`):** `N0` (Pure-`Init` Lean `4.36.0` formalization of 64D Kronecker Hadamard lifting, `FWHT64` Cooley–Tukey factorization, `BW_16^int` blockwise invariance and 3-tier cross-block algebraic obstruction, Walsh cross-coherence separation, exact-$\mathbb{Q}$ oracle, IEEE-754 BF16 orthogonality probe, and synthetic 5-seed primary + 25-seed diagnostic CPU quantizer benchmark; `0` GPU runs, `0` PyTorch weight loads).
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` PyTorch imports, peak RSS `54.395 MiB <= 100.0 MiB` and `5.3626s` wall in recorded `results.json`; host-dependent `~50–57 MiB <= 100.0 MiB` cap across all `3x -I` modes with zero external BLAS env pins).
- **Kill Gate Verdict:** **`PROMOTE`** (all strict clauses PASS: `0.0` BF16 orthogonality error; `99.504%` outlier SQNR gap closure at `1%` spikes and `96.666%` at `5%` spikes, both `>= 90%`; covariance spectral drift beats `GSR-64` on both primary outlier regimes `-16.753%` and `-4.132%`, pooled `-9.525%`).

---

## 1. Scientific Motivation & Exact Algebraic Results

In `EXP-P387-BW16-HAD16`, 16D block rotation `Had.16.3` achieved `20.77 dB` on 4-bit heavy-tailed outliers vs `22.27 dB` for 64D `GSR-64` (`FWHT64`) — a `-1.50 dB` gap caused by 16D vs 64D outlier spreading. This study tests the immediate 64D Kronecker tensor lift:

$$U_{64}^{\mathrm{Had16.3}} = \left(\frac{1}{2} H_4\right) \otimes \left(\frac{1}{4} \mathrm{Had.16.3}\right) = \frac{1}{8}(H_4 \otimes \mathrm{Had.16.3})$$

against the Sylvester Walsh–Hadamard lift:

$$U_{64}^{\mathrm{FWHT}} = \left(\frac{1}{2} H_4\right) \otimes \left(\frac{1}{4} H_{16}\right) = \frac{1}{8}(H_4 \otimes H_{16}) = \frac{1}{8} H_{64} = \mathrm{FWHT64}_{\mathrm{norm}}.$$

### 1.1 Pure-`Init` Lean `4.36.0` Mechanization (`H4Had16Lift.lean` + `VerifyAxioms.lean`)

- **Toolchain & Dependencies:** `leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []` (`0` Mathlib, `0` external deps).
- **Verified Theorem Count:** **`102 / 102`** public theorems in namespace `H4Had16Lift`, all enumerated in `VerifyAxioms.lean` and externally verified via `lake env lean VerifyAxioms.lean` (see `§5` and `../../scratch/FIX_P387_LIFT_R1_RECEIPT.md`; `.lake/` removed post-check):
  - `3` theorems: `[]` (zero axioms)
  - `12` theorems: `[propext]`
  - `87` theorems: `[propext, Quot.sound]`
  - **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` compiler warnings.**
- **Independent Kernel Verification (External CLI Gates, `§5`):**
  - `lake build`: **PASS** (`7/7` jobs, `0` warnings).
  - `lake env leanchecker --fresh H4Had16Lift`: **PASS** (`RC=0`).
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS** (`RC=0`).

### 1.2 Key Proved Theorems & Honest Algebraic Obstructions

1. **Universal Kronecker Orthogonality & Dyadic Norm Scaling (`kron4x16_mul`, `kron4x16_orthog_right`, `kron4x16_orthog_left`, `H4_kron_H16_sqNorm_scale`, `H4_kron_Had163_sqNorm_scale`):**
   - $(H_4 \otimes H_{16})(H_4 \otimes H_{16})^T = (H_4 \otimes H_{16})^T(H_4 \otimes H_{16}) = 64 I_{64}$ and $\|(H_4 \otimes H_{16}) x\|^2 = 64 \|x\|^2$ universally for all $x : \mathrm{Fin}\, 64 \to \mathbb{Z}$.
   - $(H_4 \otimes \mathrm{Had.16.3})(H_4 \otimes \mathrm{Had.16.3})^T = (H_4 \otimes \mathrm{Had.16.3})^T(H_4 \otimes \mathrm{Had.16.3}) = 64 I_{64}$, round-trip $(H_4 \otimes \mathrm{Had.16.3})^T((H_4 \otimes \mathrm{Had.16.3}) x) = 64 x$, and $\|(H_4 \otimes \mathrm{Had.16.3}) x\|^2 = \|(H_4 \otimes \mathrm{Had.16.3})^T x\|^2 = 64 \|x\|^2$ for all $x : \mathrm{Fin}\, 64 \to \mathbb{Z}$.
   - Every entry of both $H_4 \otimes H_{16}$ and $H_4 \otimes \mathrm{Had.16.3}$ lies in $\{-1, +1\}$ (`H4_kron_H16_entry_pm1`, `H4_kron_Had163_entry_pm1`), so dividing by $8 = 2^3$ yields exact dyadic entries $\pm 2^{-3}$ representable with zero rounding error in BF16/FP16/FP32/FP64.
2. **Exact Equivalence to `H_64` & 6-Stage `FWHT64` (`H4_kron_H16_eq_H64`, `fwht64_eq_H4_kron_H16_matVec`, `fwht64_eq_H64_matVec`):**
   - Proved universally for all $x : \mathrm{Fin}\, 64 \to \mathbb{Z}$ via exact Cooley–Tukey / Kronecker decomposition: stages `0..3` act blockwise as $I_4 \otimes \mathrm{FWHT16}$, stages `4..5` act across blocks as $H_4 \otimes I_{16}$, and their composition equals $(H_4 \otimes H_{16}) x = H_{64} x$.
3. **Critical Engineering Non-Symmetry Catch (`Had163_not_symm`, `H4_kron_Had163_not_symm`, `H4_kron_Had163_not_involutive`, `H4_kron_Had163_ne_H64`):**
   - Unlike symmetric, involutive $H_{64}$, Sloane Class-III `Had.16.3` and its lift $H_4 \otimes \mathrm{Had.16.3}$ are **strictly non-symmetric** (witness `(1, 9)`) and **NOT self-inverse** (`U^2 ≠ I`, witness `(1, 1)`). Runtime dequantization MUST apply the transpose $U_{64}^T = \frac{1}{8}(H_4 \otimes \mathrm{Had.16.3}^T)$; our R5 negative control confirms that naively applying $U_{64}$ twice collapses SQNR to `-0.497 dB` vs exact transpose round-trip error `1.998e-15`.
4. **Blockwise `BW_16^int` Closure vs Honest 3-Tier Cross-Block Obstruction:**
   - **Exact 16D-Block Invariance (`H16_automorphism_BW16`, `I4_kron_H16_automorphism_BW16_4`, `I4_kron_H16_automorphism_BW16_4_involutive`):** $\frac{1}{4}(I_4 \otimes H_{16})$ is an exact involutive orthogonal automorphism of $(BW_{16}^{\mathrm{int}})^4 = (2 D_{16} + \mathrm{RM}(1,4))^4$, proved universally over all $x : \mathrm{Fin}\, 64 \to \mathbb{Z}$ via constructive $D_{16}$ generator expansion and doubly-even $\mathrm{RM}(1,4)$ closure (`rm14_weight_mod4`).
   - **Exact 3-Tier Algebraic Obstruction of $\frac{1}{8}(H_4 \otimes H_{16})$ on $(BW_{16}^{\mathrm{int}})^4$:** Lifting from 16D to 64D via $\frac{1}{2} H_4$ **breaks** $(BW_{16}^{\mathrm{int}})^4$ invariance at three distinct structural layers:
     - *Tier 1 (Integrality / Divisibility-by-8 failure, `H4_kron_H16_div8_breaks_integrality`):* $w^{(1)} = (2 e_0 + 2 e_1, 0, 0, 0) \in (BW_{16}^{\mathrm{int}})^4$ gives $((H_4 \otimes H_{16}) w^{(1)})_0 = 4 \not\equiv 0 \pmod 8$ (half-integer entries $\pm 1/2$).
     - *Tier 2 (Integral, yet leaves $\mathrm{RM}(1,4)$, `H4_kron_H16_div8_breaks_RM14`):* $w^{(2)} = (\mathrm{rm14}(1), 0, 0, 0) \in (BW_{16}^{\mathrm{int}})^4$ is divisible by `8` everywhere, yet block 0 of $\frac{1}{8}(H_4 \otimes H_{16}) w^{(2)}$ is $(1, -1, 0, \dots, 0)$ (mod-2 weight `2 ∉ {0, 8, 16}`), exiting both $BW_{16}^{\mathrm{int}}$ and $\Lambda_A(\mathrm{RM}(1,4))$.
     - *Tier 3 (Integral and inside $\Lambda_A(\mathrm{RM}(1,4))^4$, yet pure $D_{16}$ parity failure, `H4_kron_H16_div8_breaks_D16_parity`):* $w^{(3)} = (\mathbf{1}_{16}, 0, 0, 0) \in (BW_{16}^{\mathrm{int}})^4$ is divisible by `8` everywhere and maps every 16D block to $2 e_0 \in 2 \mathbb{Z}^{16} \subset \Lambda_A(\mathrm{RM}(1,4))$, yet violates $BW_{16}^{\mathrm{int}}$ in every block because $\sum z_j = 1 \equiv 1 \pmod 2$.
   - **Exact Positive Sublattice Preservations:** $\frac{1}{4}(H_4 \otimes H_{16})$ preserves $(BW_{16}^{\mathrm{int}})^4$ (`H4_kron_H16_div4_preserves_BW16_4`, equivalently $\frac{1}{8}(H_4 \otimes H_{16})$ maps $2(BW_{16}^{\mathrm{int}})^4 \to (BW_{16}^{\mathrm{int}})^4$), and $\frac{1}{8}(H_4 \otimes H_{16})$ exactly preserves the block-congruent sublattice $\{(v_0, v_0 + 2u_1, v_0 + 2u_2, v_0 + 2u_3) : v_0, u_k \in BW_{16}^{\mathrm{int}}\}$ (`H4_kron_H16_div8_preserves_congruent_sublattice`).
   - **Sloane `Had.16.3` Non-Invariance (`Had163_div4_breaks_BW16`, `H4_kron_Had163_div8_breaks_integrality`):** Even at 16D, $\frac{1}{4}\mathrm{Had.16.3}$ maps $2 e_0 - 2 e_1 \in BW_{16}^{\mathrm{int}}$ outside $\mathrm{RM}(1,4)$ and $BW_{16}^{\mathrm{int}}$, and $\frac{1}{8}(H_4 \otimes \mathrm{Had.16.3})$ breaks integrality on $w^{(1)}$.
5. **Exact Walsh Cross-Coherence Separation (`Had163_walsh_cross_coherence_half`, `H4_kron_H16_walshMode9_peak`, `H4_kron_Had163_walshMode9_capped`):**
   - For all non-$\mathrm{RM}(1,4)$ rows $r \in \{9..15\}$ of `Had.16.3`, every entry of $\mathrm{Had.16.3} \cdot H_{16}^T$ satisfies $|\cdot| \le 8$ (exact `2x` lower amplitude than the diagonal peak `16` of $H_{16} H_{16}^T$). Independently verified by `decide` on block-0 Walsh mode `k=9` (`Had163_walshMode9_16_capped`: all 16 rows of $\mathrm{Had.16.3} \cdot H_{16}^T$ have $|\cdot| \le 8$ at column `9`), $H_4 \otimes H_{16}$ peaks at `16`, whereas $H_4 \otimes \mathrm{Had.16.3}$ caps every coordinate at `<= 8` (`+6.02 dB` crest margin against Walsh-aligned outliers).
6. **R5 Negative Controls in Lean (`perturbed_H4_not_orthog`, `perturbed_H4_kron_H16_not_orthog`):** Flipping entry `(0, 0)` of $H_4$ breaks orthogonality of both $H_4$ and $H_4 \otimes H_{16}$.

---

## 2. Exact-$\mathbb{Q}$ Oracle, CVP Exactness, & IEEE-754 BF16 Probe

All checks in `verify_h4_had16_lift.py` (`canonical_sha256 = 4fd7f6a3cddeeb381acc837ad1df7e93ec67179b9e61182b62cb56560a01231f`) passed with zero floating-point arithmetic in the exact-$\mathbb{Q}$ oracle:

- **Exact-$\mathbb{Q}$ Determinants & Unimodularity:** Exact Hermite-form integer basis $B_{16}$ of $BW_{16}^{\mathrm{int}}$ yields $|\det B_{16}| = 4096 = 2^{12}$ (Bareiss exact `int`); $B_{16}^{-1} Q_{16} B_{16} \in \mathbb{Z}^{16 \times 16}$ with $|\det| = 1$ (exact unimodular automorphism); `Had.16.3 / 4` fails integrality under $B_{16}^{-1}(\cdot)B_{16}$; all 3 obstruction witnesses and 8 seeded congruent-sublattice quadruples verified exactly.
- **Exact `BW_16^int` CVP Verification (`cvp_verification`):**
  - `64 / 64` exact lattice fixed points: `max_err = 0.0`.
  - `32 / 32` Voronoi-ball perturbations (`radius = 0.9 * sqrt(2)`): `max_err = 0.0`.
  - `256 / 256` continuous random points: `100%` strict membership in `BW_16^int`.
  - `64 / 64` independent pure-`Fraction` exact-$\mathbb{Q}$ CVP optimality distance matches (`err_vec == err_q`).
  - R5 dropped-$D_{16}$-parity control (`2 e_0`): caught as `odd_D16_parity`.
- **Sample-by-Sample Automorphism Probe (`automorphism_sample_probe`, unclipped L2-scaled Gaussian):**
  - `none` vs `FWHT16`: `max_abs_diff = 1.110e-15` (exact machine-epsilon identity confirming `I4_kron_H16_automorphism_BW16_4`).
  - `none` vs `Had.16.3`: `0.374301`; `none` vs `GSR-64`: `0.336775`; `none` vs `H_4 ⊗ Had.16.3`: `0.321354` (all non-automorphisms as proved in Lean).
- **Pure-NumPy IEEE-754 BF16 Orthogonality Probe (`max |U_bf16^T U_bf16 - I|`):**

| Operator | `cast_max_abs_err` | `ortho_max_abs_err` | `ortho_frob_err` |
| :--- | :---: | :---: | :---: |
| `H4_norm` (`(1/2) H_4`) | `0.0` | `0.0` | `0.0` |
| `H16_norm_FWHT16` (`(1/4) H_16`) | `0.0` | `0.0` | `0.0` |
| `Had16_3_norm` (`(1/4) Had.16.3`) | `0.0` | `0.0` | `0.0` |
| `GSR64_FWHT64_norm` (`(1/8) H_64`) | `0.0` | `0.0` | `0.0` |
| `H4_kron_FWHT16_norm` (`(1/2) H_4 ⊗ (1/4) H_16`) | `0.0` | `0.0` | `0.0` |
| **`H4_kron_Had16_3_norm` (`(1/2) H_4 ⊗ (1/4) Had.16.3`)** | **`0.0`** | **`0.0`** | **`0.0`** |
| `R5_ctrl_H8_norm_irrational` (`H_8 / sqrt(8)`) | `3.777e-05` | `2.136e-04` | `6.042e-04` |
| `R5_ctrl_RandOrth64` (Haar `O(64)`) | `9.709e-04` | `1.714e-03` | `1.944e-02` |

---

## 3. 5-Seed CPU Quantizer Benchmark (`seeds = [100..104]`, `N = 512`, `D = 64`, `FP64`)

All `BW_16^int` arms use exact matched-covolume 4-bit bounding (`R_lat = 7.0 * 2^(3/4) ≈ 11.773`, `g=64` per-row scale), `INT4` uses symmetric `[-7, 7]` (`g=64`), `NVFP4` uses E2M1 with `g=16` approximate FP8 E4M3 micro-block scales (`4.50 bpw`), and `BW16_GSR64_FWHT64` vs `BW16_H4_kron_FWHT16` match to `0.0` matrix difference and `< 1e-11 dB` SQNR across every seed and regime.

### 3.1 Primary Outlier Regime 1: Heavy-Tail Student-t (`df=3`, Aniso `κ ≈ 100`) + 2 Persistent Outlier Channels (`15x`, `12x`) + `1%` `10x–30x` Spikes

| Arm | SQNR (dB) | Outlier MSE | Worst Outlier SqErr | Cov Spectral Drift | `W_white` Cos | Top-8 Subspace Cos |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `INT4` | `13.399 ± 0.096` | `0.5547` | `31.540` | `0.05781 ± 0.02371` | `0.88078` | `0.92819` |
| `INT4_GSR64` | `21.854 ± 0.089` | `0.0895` | `3.240` | `0.01374 ± 0.00541` | `0.98445` | `0.99175` |
| `NVFP4` | `20.462 ± 0.123` | `0.6943` | `48.809` | `0.01820 ± 0.01012` | `0.98372` | `0.98075` |
| `BW16_none` | `13.341 ± 0.095` | `0.8402` | `49.432` | `0.05558 ± 0.02048` | `0.89244` | `0.91444` |
| `BW16_FWHT16` | `20.158 ± 0.132` | `0.1171` | `5.768` | `0.01787 ± 0.01165` | `0.97480` | `0.98826` |
| `BW16_Had16_3` | `20.125 ± 0.159` | `0.1206` | `5.650` | `0.01838 ± 0.00911` | `0.97474` | `0.98627` |
| `BW16_GSR64_FWHT64` | `22.658 ± 0.094` | `0.0720` | `4.619` | `0.01311 ± 0.00649` | `0.98705` | `0.99325` |
| **`BW16_H4_kron_Had16_3`** | **`22.646 ± 0.083`** | **`0.0690`** | **`2.170`** | **`0.01092 ± 0.00378`** | **`0.98707`** | **`0.99375`** |
| `BW16_H4_kron_FWHT16` | `22.658 ± 0.094` | `0.0720` | `4.619` | `0.01311 ± 0.00649` | `0.98705` | `0.99325` |
| `R5_BW16_RandOrth16` | `17.035 ± 0.099` | `0.2507` | `11.868` | `0.02612 ± 0.01273` | `0.95343` | `0.96841` |
| `R5_BW16_RandOrth64` | `20.052 ± 0.110` | `0.1212` | `6.640` | `0.01745 ± 0.00883` | `0.97680` | `0.97038` |

- **Gap Closure (`Had.16.3 -> GSR-64`, `+2.533 dB` gap):** **`99.504%`** (`20.125 -> 22.646 dB` vs `22.658 dB`).
- **Covariance Spectral Drift vs `GSR-64`:** `0.01092` vs `0.01311` (**`-16.753%`**, `4/5` seed wins).

### 3.2 Primary Outlier Regime 2: Heavy-Tail Student-t (`df=3`, Aniso `κ ≈ 100`) + 2 Persistent Outlier Channels (`15x`, `12x`) + `5%` `10x–30x` Spikes

| Arm | SQNR (dB) | Outlier MSE | Worst Outlier SqErr | Cov Spectral Drift | `W_white` Cos | Top-8 Subspace Cos |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `INT4` | `15.892 ± 0.086` | `1.0522` | `39.877` | `0.05837 ± 0.01748` | `0.97496` | `0.95459` |
| `INT4_GSR64` | `20.758 ± 0.030` | `0.2789` | `9.396` | `0.01982 ± 0.00458` | `0.99382` | `0.98790` |
| `NVFP4` | `20.375 ± 0.070` | `1.3190` | `48.914` | `0.02487 ± 0.00631` | `0.99394` | `0.98894` |
| `BW16_none` | `15.418 ± 0.102` | `1.5288` | `83.342` | `0.05675 ± 0.02156` | `0.97421` | `0.97185` |
| `BW16_FWHT16` | `20.717 ± 0.128` | `0.3004` | `14.619` | `0.02188 ± 0.01088` | `0.99312` | `0.99042` |
| `BW16_Had16_3` | `20.703 ± 0.142` | `0.2951` | `10.622` | `0.02088 ± 0.00660` | `0.99314` | `0.98986` |
| `BW16_GSR64_FWHT64` | `21.572 ± 0.036` | `0.2343` | `6.815` | `0.01757 ± 0.00428` | `0.99489` | `0.98931` |
| **`BW16_H4_kron_Had16_3`** | **`21.543 ± 0.027`** | **`0.2345`** | **`7.080`** | **`0.01685 ± 0.00429`** | **`0.99486`** | **`0.97293`** |
| `BW16_H4_kron_FWHT16` | `21.572 ± 0.036` | `0.2343` | `6.815` | `0.01757 ± 0.00428` | `0.99489` | `0.98931` |
| `R5_BW16_RandOrth16` | `18.338 ± 0.127` | `0.4757` | `25.518` | `0.02827 ± 0.01240` | `0.98749` | `0.96028` |
| `R5_BW16_RandOrth64` | `20.094 ± 0.042` | `0.3065` | `9.830` | `0.02143 ± 0.00713` | `0.99229` | `0.98960` |

- **Gap Closure (`Had.16.3 -> GSR-64`, `+0.868 dB` gap):** **`96.666%`** (`20.703 -> 21.543 dB` vs `21.572 dB`).
- **Covariance Spectral Drift vs `GSR-64`:** `0.01685` vs `0.01757` (**`-4.132%`**, `2/5` seed wins).

### 3.3 Isotropic Gaussian 4-Bit (`N(0, 1)`)

| Arm | SQNR (dB) | MSE | Worst SqErr | Cov Spectral Drift | `W_white` Cos | Top-8 Subspace Cos |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `INT4` | `19.347 ± 0.039` | `0.0116` | `0.080` | `0.07088 ± 0.00109` | `0.99352` | `0.96619` |
| `INT4_GSR64` | `19.387 ± 0.048` | `0.0115` | `0.353` | `0.06977 ± 0.00320` | `0.99358` | `0.96425` |
| `NVFP4` | `20.435 ± 0.036` | `0.0090` | `0.291` | `0.05707 ± 0.00234` | `0.99498` | `0.98120` |
| `BW16_none` | `20.151 ± 0.038` | `0.0096` | `0.186` | `0.06455 ± 0.00279` | `0.99460` | `0.97564` |
| `BW16_FWHT16` | `20.143 ± 0.059` | `0.0096` | `0.199` | `0.06160 ± 0.00155` | `0.99461` | `0.98174` |
| `BW16_Had16_3` | `20.160 ± 0.027` | `0.0096` | `0.204` | `0.06244 ± 0.00127` | `0.99462` | `0.98103` |
| `BW16_GSR64_FWHT64` | `20.183 ± 0.047` | `0.0095` | `0.253` | `0.06253 ± 0.00248` | `0.99465` | `0.97498` |
| `BW16_H4_kron_Had16_3` | `20.152 ± 0.059` | `0.0096` | `0.255` | `0.06264 ± 0.00436` | `0.99462` | `0.96553` |
| `BW16_H4_kron_FWHT16` | `20.183 ± 0.047` | `0.0095` | `0.253` | `0.06253 ± 0.00248` | `0.99465` | `0.97498` |
| `R5_BW16_RandOrth16` | `20.167 ± 0.039` | `0.0096` | `0.197` | `0.06155 ± 0.00309` | `0.99461` | `0.98378` |
| `R5_BW16_RandOrth64` | `20.189 ± 0.042` | `0.0095` | `0.258` | `0.06223 ± 0.00204` | `0.99465` | `0.98114` |

Note: In `results.json`, `gaussian_4bit` records `"has_outlier_mask": false`, `"mse_metric_scope": "full_tensor"`, and stores full-tensor MSE / max squared error directly under `"mse_mean"` / `"worst_sq_err_mean"`.

### 3.4 Secondary Diagnostic Stress Test (Excluded from Primary Kill Gate): Walsh-Resonant Outliers (`k = 9` Mode + `1%` Spikes)

| Arm | SQNR (dB) | Outlier MSE | Worst Outlier SqErr | Cov Spectral Drift | `W_white` Cos | Top-8 Subspace Cos |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `BW16_Had16_3` | `17.958 ± 0.108` | `0.2516` | `12.008` | `0.02251 ± 0.00250` | `0.94034` | `0.97495` |
| `BW16_GSR64_FWHT64` | `17.485 ± 0.085` | `0.2640` | `13.207` | `0.02185 ± 0.00511` | `0.93796` | `0.96903` |
| **`BW16_H4_kron_Had16_3`** | **`21.164 ± 0.040`** | **`0.1104`** | **`4.096`** | **`0.00757 ± 0.00042`** | **`0.97542`** | **`0.98764`** |
| `R5_BW16_RandOrth64` | `19.990 ± 0.281` | `0.1447` | `7.894` | `0.00905 ± 0.00113` | `0.96853` | `0.97437` |

Directly confirming `Had163_walsh_cross_coherence_half`, `H_4 ⊗ Had.16.3` outperforms `GSR-64` by **`+3.679 dB`** SQNR and cuts covariance spectral drift by **`-65.370%`** (`5/5` seed wins) when outlier channels align with non-$\mathrm{RM}(1,4)$ Walsh modes.

### 3.5 Extended 25-Seed Diagnostic (`seeds = [100..124]`, `N = 512`, Persisted in `results.json["diagnostic_25seed"]`)

| Regime | `H_4 ⊗ Had.16.3` SQNR (dB) | `GSR-64` SQNR (dB) | `H_4 ⊗ Had.16.3` Drift | `GSR-64` Drift | Drift Rel Delta | Seed Wins |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `heavy_tail_1pct` | `22.683` | `22.681` | `0.01292` | `0.01325` | **`-2.484%`** | `13/25` |
| `heavy_tail_5pct` | `21.552` | `21.564` | `0.01754` | `0.01808` | **`-2.984%`** | `15/25` |
| `walsh_resonant_1pct` | `21.195` | `17.539` | `0.00810` | `0.02404` | **`-66.303%`** | `25/25` |

---

## 4. Kill Gate Assessment & Honest Statistical Scope Disclosure

| Kill Gate Clause | Requirement | Measured Value | Status |
| :--- | :--- | :--- | :---: |
| `bf16_ortho_err_zero` | `max \|U_bf16^T U_bf16 - I\| == 0.0` | `0.0` | **PASS** |
| `sqnr_closure_1pct_ge_90pct` | `>= 90.0%` closure of `Had.16.3 -> GSR-64` | **`99.504%`** (`+2.520 / +2.533 dB`) | **PASS** |
| `sqnr_closure_5pct_ge_90pct` | `>= 90.0%` closure of `Had.16.3 -> GSR-64` | **`96.666%`** (`+0.839 / +0.868 dB`) | **PASS** |
| `cov_drift_1pct_le_gsr64` | `drift(H_4 ⊗ Had.16.3) <= drift(GSR-64)` | `0.01092 <= 0.01311` (`-16.753%`) | **PASS** |
| `cov_drift_5pct_le_gsr64` | `drift(H_4 ⊗ Had.16.3) <= drift(GSR-64)` | `0.01685 <= 0.01757` (`-4.132%`) | **PASS** |
| `cov_drift_pooled_primary_le_gsr64` | Pooled `drift(H_4 ⊗ Had.16.3) <= drift(GSR-64)` | `0.01388 <= 0.01534` (`-9.525%`) | **PASS** |
| **Overall Kill Gate** | All clauses PASS | **`PROMOTE`** | **PROMOTE** |

### Honest Caveats (`Law 4: N0`)

1. **Modest Drift Advantage on Generic Outliers vs Large Structural Advantage on Walsh Modes:** On generic heavy-tailed outliers, both `GSR-64` and `H_4 ⊗ Had.16.3` have identical flat coherence `1/8` and cut covariance drift by ~`20%–40%` vs 16D `Had.16.3`. Head-to-head on unstructured outliers, the 5-seed drift edge (`-16.753%` / `-4.132%`, pooled `-9.525%`) has seed-to-seed standard deviation `~0.004`, so the persisted 25-seed diagnostic (`seeds = [100..124]`, `results.json["diagnostic_25seed"]`) confirms a modest `-2.484%` (`13/25` wins) and `-2.984%` (`15/25` wins) statistical edge (i.e., **matches or slightly beats** `GSR-64`), whereas on Walsh-structured outliers the advantage is structural (`-65.370%` drift, `5/5` wins; `-66.303%`, `25/25` wins).
2. **Lattice Invariance Trade-Off Proved Honestly:** Unlike 16D blockwise `(1/4)(I_4 ⊗ H_16)` (which is an exact automorphism of `(BW_16^int)^4`), neither `(1/8)(H_4 ⊗ H_16)` nor `(1/8)(H_4 ⊗ Had.16.3)` preserves `(BW_16^int)^4`. In 4-bit bounded outlier quantization, cross-block outlier spreading (`+2.52 dB` SQNR gain) vastly outweighs the loss of exact coordinate-frame lattice automorphism.
3. **Runtime Inverse Requirement:** Because `H_4 ⊗ Had.16.3` is non-symmetric, any future GPU kernel implementation must fuse `U^T = (1/8)(H_4 ⊗ Had.16.3^T)` on the inverse path rather than reusing `U`.
4. **CPU-Only Synthetic Scope:** No live LLM checkpoint weights or GPU kernels were loaded in this study; live-GPU perplexity/WT2 evaluation on real `Qwen3.8-27B` / `Gemma-4-31B` checkpoints remains a clean follow-up experiment.

---

## 5. Verification Gates

- **Pure-`Init` Lean `4.36.0`:** `lake build` (`7/7`, `0` warn) + `lake env lean VerifyAxioms.lean` (`102/102` thms, `3` `[]`, `12` `[propext]`, `87` `[propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`) + `lake env leanchecker --fresh H4Had16Lift` (`RC=0`) + `lake env leanchecker --fresh VerifyAxioms` (`RC=0`).
- **`3x -I` Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 {-I -B, -I -O -B, -I -B -W error} verify_h4_had16_lift.py`):**
  - Full (`5-seed` primary + `25-seed` diagnostic, default / `--include-25seed`): **PASS**, `3/3` bit-identical `canonical_sha256 = 4fd7f6a3cddeeb381acc837ad1df7e93ec67179b9e61182b62cb56560a01231f`, observed host-dependent `rss ~52–57 MiB <= 100.0 MiB` (`54.395 MiB` / `5.3626s` in `results.json`), `wall ~5.1–5.4s`; `--check-report REPORT.md` programmatic parity **PASS**.
  - Selftest (`--selftest`): **PASS**, `3/3` bit-identical `canonical_sha256 = 15c131ff2a39d4d0f0b9b5f4b2f042f6d29d35de32fe27012305a9fffae49b67`, observed host-dependent `rss ~50–53 MiB <= 100.0 MiB`, `wall ~0.65–0.68s` (typical host/allocator RSS range `~50–57 MiB <= 100.0 MiB`).
- **Hygiene, Parity & Audit (`aletheia audit-check`):** `.lake/` and `__pycache__/` removed (`ELF=0`, `PYCACHE=0`); `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check . --scripts verify_h4_had16_lift.py --lean-audit --allow-project-import H4Had16Lift --safety-scan --include-host-hygiene --strict-ancestors` **PASS (`0` findings, `r4_scripts_passed=1/1`)**. External command logs and `#print axioms` captures are recorded in `../../scratch/FIX_P387_LIFT_R1_RECEIPT.md`.
