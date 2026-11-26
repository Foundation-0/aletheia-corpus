# Wave-16 Tracks S133 & S134 Report: Closing FNS v4.0 §7.3 Adaptive Search (`EXP-Q32a`) & Procedural `SU(2)` Cayley Transport (`EXP-Q32b`)

- **Preregistration:** `PREREG-W16` (`notes/portals_wave16_2026_11_26/PREREG_W16_FNS_CONVERGENCE.md`)
- **Tracks:** `Track S133` (`EXP-Q32a`) & `Track S134` (`EXP-Q32b`)
- **License Isolation (`W16-OBS-4`):** 100% clean-room original Python implementations written from first principles. Zero source code copied from external `BSL-1.1` repositories.
- **Execution & Energy Policy:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`). Zero uncontrolled laptop energy or power claims (`energy_power_status: "CPU_ONLY_NO_LAPTOP_ENERGY_CLAIMS"` / `"CPU_ONLY_PURE_Q_NO_ENERGY_CLAIMS"`).

---

## Executive Verdict Summary (Law-4 / Law-5 Honest Grading)

| Gate | Hypothesis / Target | Verdict | Headline Quantitative Evidence |
|---|---|---|---|
| **`EXP-Q32a G1`** (`Track S133`) | Multi-scale rank vs. local continuity ($\ell = 0 \dots 16$), `W16-OBS-1` IEEE-754 cliff, & `CS-08` scale-matched smooth controls | **`CONFIRMED_WITH_CS08_CAVEAT`** | Reproduces $\ell=0..8$ separation vs fixed-scale baselines (`mb rank=11.95, rho=0.656` vs `prng rho=0.005`, `fourier_fixed rank=2.26`, `lattice_fixed rank=2.58`). **Certifies `W16-OBS-1`:** fixed smooth fields underflow to exact `rank=0.00` at $\ell=14$; at $\ell=15..16$, `f64_unique_pair_frac` drops `1.000 -> 0.996 -> 0.148` (`38/256` distinct points, `85.2%` grid collision), `delta_exact_zero_frac=1.00`, and `prng_sha256` jumps spuriously to `rho=1.00`. **CS-08 Caveat:** explicit zoom-matched smooth bases (`fourier_matched_scale` `rank=12.63, rho=0.893`; `chebyshev_matched_scale` `rank=10.37, rho=0.980`) match or beat `mandelbrot_boundary` once supplied $r_\ell = 10^{-\ell}$. |
| **`EXP-Q32a G2`** (`Track S133`) | FNS v4.0 §7.3 inner-fold adaptive boundary search ($\Theta^* \in \partial\mathcal{M}$, `24 B`, leak-free 10-fold CV on 3 real UCI datasets) beats BOTH static FNS & equal-budget `8 B` Seeded-PRNG ELM/RFF on $\ge 2/3$ at $p_{\text{Holm}} < 0.05$ | **`FALSIFIED`** (`0/3` wins) | Beats `Linear-INT8` on `3/3` (`+3.41/+4.56/+12.40 pp`, all $p_{\text{Holm}}<0.01$), but inner-fold adaptive $\Theta^*$ yields **zero significant gain** over static `24 B` FNS (`+0.31/+0.06/-0.10 pp`, all $p_{\text{Holm}}=1.000$) and **`0/3` wins** against equal-budget `8 B` Seeded-PRNG ELM/RFF (trails matched-budget `8 B` RFF on Ionosphere `89.98%` vs `93.44%`). |
| **`EXP-Q32b G1`** (`Track S134`) | Pure-$\mathbb{Q}$ Procedural `SU(2)` Cayley Transport Verifier (`0` AST floats, `100%` mutate, `100%` AST `BoolOp`, exact pole safety & `Weft` `16 B` `0`-drift rollback) | **`CONFIRMED`** (`100% PASS`) | **`0` AST floats**, **`69/69 (100.0%)` `aletheia mutate`** (default & `--guards require_ok`), **`10/10 (100.0%)` AST `BoolOp`**, 3-mode `-I` bit-identical (`c0b57bb0...`). Certifies `8/8` left+right `SU(2)` unitarity & `det=1`, `8/8` $\mathbb{C}^2$/`SO(3)` isometry, `28/28` non-Abelian commutators + `Re([a,b])`, acute `2I`-basin integer inequality `12500 < 12769`, pole-safety floor `81/625 > 0`, and `0`-drift `Weft` `16 B` rollback. |
| **`EXP-Q32b G2`** (`Track S134`) | 5-seed equal-eval-budget (`1600`) pure zero-readout procedural `SU(2)` seed evolution (`32 B` seed, `0 B` matrices, `0 B` readout, `Weft` `16 B` rollback) on non-Abelian $S_3$ & $A_5$ word equivalence ($\ge +10.0$ pp, $p_{\text{Holm}} < 0.01$) | **`PARTIAL`** (**`CONFIRMED` on $A_5$**, `PARTIAL` on $S_3$) | **`A5` (`2I \subset SU(2)`): `CONFIRMED`** — `∂M` achieves **`92.38% ± 5.16%`** (`[91.9, 93.8, 83.8, 96.2, 96.2]%`), beating `prng_sha256` (`54.88%`) by **`+37.50 pp`** ($p_{\text{Holm}}=0.000858 < 0.01$), beating `fourier_fixed` (`40.00%`, collapsed Abelian `comm=0.095`) by **`+52.38 pp`** ($p_{\text{Holm}}=0.000044 < 0.01$), AND beating `CS-08` `fourier_matched_scale` (`69.50%`) by **`+22.88 pp`** ($p=0.001579$). **`S3` (`2D_3`): `PARTIAL`** — `∂M` (`69.62% ± 14.37%`) beats `fourier_fixed` (`38.12%`, `+31.50 pp`, $p_{\text{Holm}}=0.0080 < 0.01$), trends `+16.38 pp` over `prng_sha256` (`53.25%`, $p_{\text{Holm}}=0.0333 > 0.01$), and ties `fourier_matched_scale` (`66.25%`, $p=0.352$). **`59,358` total verified `Weft` `16 B` rollbacks (`29,409` on $A_5$ + `29,949` on $S_3$) with `0.0` drift.** |

### Core Mechanistic Discovery (Unifying S133 & S134)
Together, `EXP-Q32a G2` (`FALSIFIED`) and `EXP-Q32b G2` (`CONFIRMED` on $A_5$) pinpoint the exact **Law-5 domain boundary** of procedural $\partial\mathcal{M}$ parameterization:
1. **Behind a trained analytical readout (`EXP-Q32a G2`):** Tabular accuracy is dominated by the aggregate random-feature kernel spectrum. Adaptive $\partial\mathcal{M}$ boundary search (`24 B`) adds zero statistically significant accuracy over static FNS or `8 B` Seeded-PRNG ELM/RFF (which uses 1/3 the seed bytes).
2. **In pure zero-readout group-transport seed evolution (`EXP-Q32b G2`):** When **all** stored transition matrices (`0 B`) and readout weights (`0 B`) are eliminated and a `32 B` seed $\Theta = (c_x, c_y, \ell, \phi)$ must directly evolve non-commuting $SU(2)$ operators across multiscale zoom $\ell \in [2.5, 5.5]$, `SHA-256` fails (`rho = 0` destroys local gradient descent), fixed-frequency smooth fields collapse to near-Abelian rank (`comm = 0.066–0.095`), and $\partial\mathcal{M}$'s non-stationary multifractal landscape self-discovers accurate non-Abelian order-2/order-3 $SU(2)$ generators (`|T0^2 · I| ≈ 0.993`, `|T1^3 · I| ≈ 0.995`) on $A_5$ (`92.38%`), beating even scale-matched stationary Fourier fields by **`+22.88 pp`** ($p = 0.0016$)!

---

## 1. `EXP-Q32a G1` (`Track S133`): Multi-Scale Rank vs. Local Continuity ($\ell = 0 \dots 16$) & `W16-OBS-1` Cliff

- **Protocol:** Anchor at Misiurewicz parameter $c_0 = (-0.10109636384562,\; 0.95628651080914)$, `256`-point phyllotaxis disc of radius $r_\ell = 10^{-\ell}$, `max_iter = 70 + 40 * ell`, `12` deterministic jitter centers and perturbation directions ($\delta = 0.05 r_\ell$), Roy–Vetterli (2007) spectral entropy effective rank of the centered $16 \times 16$ reshape (`rank16`), and local Pearson correlation (`rho`).
- **Receipt:** `s133_fns_adaptive_results.json` (`result_sha256: 497856cfa28aecf1a142b64c2c10929e96a9935acd329fee3756707eb741759c`).

| $\ell$ | `f64` Unique Pair Frac | `f64` $\delta \equiv 0$ Frac | `mandelbrot` (`rank16`, $\rho$) | `prng_sha256` (`rank16`, $\rho$) | `fourier_fixed` (`rank16`, $\rho$) | `lattice_fixed` (`rank16`, $\rho$) | `fourier_matched` (`CS-08`) | `chebyshev_matched` (`CS-08`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | `1.0000` | `0.00` | `(11.61, 0.82)` | `(12.78, -0.02)` | `(13.06, 0.90)` | `(12.74, 0.21)` | `(12.66, 0.86)` | `(10.37, 0.98)` |
| `2` | `1.0000` | `0.00` | `(11.80, 0.62)` | `(12.66, -0.01)` | `(3.55, 1.00)` | `(6.42, 1.00)` | `(13.02, 0.91)` | `(10.37, 0.98)` |
| `4` | `1.0000` | `0.00` | `(11.91, 0.65)` | `(12.65, 0.02)` | `(2.25, 1.00)` | `(2.49, 1.00)` | `(12.44, 0.87)` | `(10.37, 0.98)` |
| `6` | `1.0000` | `0.00` | `(12.17, 0.66)` | `(12.67, -0.03)` | `(2.23, 1.00)` | `(2.26, 1.00)` | `(12.71, 0.88)` | `(10.37, 0.98)` |
| `8` | `1.0000` | `0.00` | `(12.08, 0.65)` | `(12.92, 0.02)` | `(2.23, 1.00)` | `(2.26, 1.00)` | `(13.09, 0.85)` | `(10.37, 0.98)` |
| `12` | `1.0000` | `0.00` | `(12.16, 0.51)` | `(12.58, 0.01)` | `(2.23, 1.00)` | `(2.26, 1.00)` | `(12.77, 0.92)` | `(10.37, 0.98)` |
| `14` | `1.0000` | `0.00` | `(12.44, 0.58)` | `(12.78, 0.00)` | **`(0.00, 1.00)`** | **`(0.00, 1.00)`** | `(12.75, 0.83)` | `(10.35, 0.98)` |
| `15` | **`0.9961`** | **`0.25`** | `(12.55, 0.77)` | `(12.80, 0.25)` | **`(0.00, 1.00)`** | **`(0.00, 1.00)`** | `(13.22, 0.97)` | `(10.63, 0.99)` |
| `16` | **`0.1484`** | **`1.00`** | `(12.38, 1.00)` | **`(12.71, 1.00)`** | **`(0.00, 1.00)`** | **`(0.00, 1.00)`** | `(12.33, 1.00)` | `(11.07, 1.00)` |

- **Mean over $\ell = 0 \dots 8$:** `mandelbrot_boundary` (`rank16 = 11.954`, `rho = 0.656`), `prng_sha256` (`rank16 = 12.752`, `rho = 0.005`), `fourier_smooth_fixed` ($\ell=3..8$: `rank16 = 2.264`), `lattice_value_fixed` ($\ell=3..8$: `rank16 = 2.575`), `fourier_matched_scale` (`rank16 = 12.633`, `rho = 0.893`), `chebyshev_matched_scale` (`rank16 = 10.369`, `rho = 0.980`).
- **`W16-OBS-1` IEEE-754 Precision Cliff Certified:** At $c_0 = (-0.1011, 0.9563)$, $\mathrm{ulp}(0.9563) = 1.11 \times 10^{-16}$ and $\mathrm{ulp}(-0.1011) = 1.39 \times 10^{-17}$. Consequently, at $\ell = 14$ fixed smooth fields collapse to exact constant vectors (`rank16 = 0.00`); at $\ell = 15$ (`r = 1e-15`), `25%` of $0.05 r$ perturbations round to exact `0.0` in `float64` (raising `prng_sha256` $\rho$ spuriously from `0.00` to `0.25`); and at $\ell = 16$ (`r = 1e-16`), `218/256` (`85.2%`) of disc coordinates collide onto duplicate `float64` bit patterns (`38/256 = 14.84%` unique) and `100%` of local perturbations vanish (`delta_exact_zero_frac = 1.00`), forcing all 6 generators—including `prng_sha256`—to spuriously read $\rho = 1.00$. Arbitrary-scale procedural zooming beyond $\ell \ge 15$ strictly requires higher-precision or rational perturbation coordinates.

---

## 2. `EXP-Q32a G2` (`Track S133`): Leak-Free 10-Fold Stratified CV on 3 Real UCI Benchmarks (`FALSIFIED`)

- **Datasets (Full Datasets, Zero Subsampling, SHA-256 Pinned in `data_cache/`):**
  - `ionosphere.data` (`351 × 34`, `C = 2`): `46d52186b84e20be52918adb93e8fb9926b34795ff7504c24350ae0616a04bbd`
  - `optdigits.tes` (`1,797 × 64`, `C = 10`): `6ebb3d2fee246a4e99363262ddf8a00a3c41bee6014c373ed9d9216ba7f651b8`
  - `pendigits.tra` (`7,494`) + `pendigits.tes` (`3,498`) (`10,992 × 16`, `C = 10`): `e2b9eb9f0d0467e2b64a4816a3420edf2b8043447576f4b84337aba44a9f97d3` / `8bd03229c5c5291fefe43e45465dd948d2645bf23328b9d993e0b777666b2015`
- **Protocol:** `10`-fold stratified CV (`H = 256`, ridge `reg = 0.5`, per-class symmetric INT8 readout). Inner-fold adaptive methods (`FNS_Adaptive_InnerCV_24B_INT8`, `Seeded_PRNG_ELM_Adaptive_8B_INT8`, `Seeded_PRNG_RFF_Adaptive_8B_INT8`) share an **exact matched `24`-evaluation budget (`CS-08`)** strictly inside a stratified 80/20 split of each outer training fold (`0` test leakage), then refit on the full training fold and evaluate once on the untouched outer test fold.

### 2.1 Mean 10-Fold Accuracy (`% ± SD`)

| Method | Seed Bytes | UCI Ionosphere (`N=351`) | UCI Optical Digits (`N=1,797`) | UCI PenDigits (`N=10,992`) |
|---|---:|---:|---:|---:|
| `Linear_INT8` | `0 B` | `86.56% ± 4.47%` | `93.44% ± 2.49%` | `86.53% ± 0.86%` |
| `FNS_Static_24B_INT8` | `24 B` | `89.67% ± 4.71%` | `97.94% ± 1.13%` | `99.03% ± 0.24%` |
| **`FNS_Adaptive_InnerCV_24B_INT8`** | **`24 B`** | **`89.98% ± 5.54%`** | **`98.00% ± 1.10%`** | **`98.93% ± 0.33%`** |
| `Seeded_PRNG_ELM_Static_8B_INT8` | `8 B` | `90.88% ± 5.30%` | `97.71% ± 1.38%` | **`99.06% ± 0.23%`** |
| `Seeded_PRNG_ELM_Adaptive_8B_INT8` | `8 B` | `90.01% ± 3.36%` | **`98.22% ± 0.74%`** | `98.93% ± 0.28%` |
| `Seeded_PRNG_RFF_Static_8B_INT8` | `8 B` | `90.60% ± 2.68%` | `97.16% ± 1.33%` | `97.48% ± 0.39%` |
| `Seeded_PRNG_RFF_Adaptive_8B_INT8` | `8 B` | **`93.44% ± 3.53%`** | `97.60% ± 0.93%` | `98.79% ± 0.40%` |

### 2.2 Paired Contrasts & Holm–Bonferroni `p_Holm` (`m = 3` Datasets, One-Sided Greater)

| Contrast (`FNS_Adaptive_24B` minus Baseline) | Ionosphere ($\Delta$ pp / $p_{\text{Holm}}$) | Optical Digits ($\Delta$ pp / $p_{\text{Holm}}$) | PenDigits ($\Delta$ pp / $p_{\text{Holm}}$) | Wins ($p_{\text{Holm}} < 0.05$) |
|---|---:|---:|---:|---:|
| vs `Linear_INT8` | `+3.41 pp` (`0.008695`) | `+4.56 pp` (`0.000030`) | `+12.40 pp` (`< 0.000001`) | **`3/3`** |
| vs `FNS_Static_24B_INT8` | `+0.31 pp` (`1.000000`) | `+0.06 pp` (`1.000000`) | `-0.10 pp` (`1.000000`) | **`0/3`** |
| vs `Seeded_PRNG_ELM_Static_8B_INT8` | `-0.90 pp` (`1.000000`) | `+0.28 pp` (`0.759330`) | `-0.13 pp` (`1.000000`) | **`0/3`** |
| vs `Seeded_PRNG_ELM_Adaptive_8B_INT8` | `-0.03 pp` (`1.000000`) | `-0.22 pp` (`1.000000`) | `-0.00 pp` (`1.000000`) | **`0/3`** |
| vs `Seeded_PRNG_RFF_Static_8B_INT8` | `-0.62 pp` (`0.663368`) | `+0.84 pp` (`0.025898`) | `+1.45 pp` (`< 0.000001`) | `2/3` |
| vs `Seeded_PRNG_RFF_Adaptive_8B_INT8` | `-3.46 pp` (`0.984659`) | `+0.40 pp` (`0.159357`) | `+0.14 pp` (`0.159357`) | **`0/3`** |

**Conclusion (`EXP-Q32a G2` = `FALSIFIED`):** FNS v4.0 §7.3's adaptive boundary search fails to beat static FNS (`0/3`) or matched-budget `8 B` Seeded-PRNG ELM/RFF (`0/3`) on any of the three real UCI datasets under leak-free 10-fold CV.

---

## 3. `EXP-Q32b G1` (`Track S134`): Pure-$\mathbb{Q}$ Procedural `SU(2)` Cayley Transport Verifier (`CONFIRMED`)

- **Files:** `verify_s134_procedural_su2_transport.py`, `test_s134_procedural_su2_transport_r5.py`, `s134_procedural_su2_g1_certificate.json` (`result_sha256: c0b57bb093af024ce96270e9338d514a1f5896e2fa63d2250377e0aae93bbde5`).
- **Exact Algebraic Proofs Certified over $\mathbb{Q}$ (`0` AST Floats):**
  1. **Acute `2I` Basin Integer Inequality:** Bounding each procedural generator component $|\omega_i| \le \frac{2}{5}$ yields $\|\vec{\omega}\|^2 \le \frac{12}{25} < 5 - 2\sqrt{5} = \tan^2(\pi/5)$, certified via exact integer inequality $20 \times 625 = 12{,}500 < 12{,}769 = 113^2$. Measured across all 8 procedural operators: `max_procedural_r2 = 1531569/6553600` ($\approx 0.2337 \le 0.48$), `min_scalar_q0 = 5022031/8085169 > 0`.
  2. **Pole Safety:** Exact worst-case boundary at $\|\vec{\omega}\| = \frac{4}{5}$ gives pairwise composition denominator squared $(1 - \frac{16}{25})^2 = \frac{81}{625} > 0$; across all `28` procedural pairs, `min_pair_denom_sq = 6318179932801/10737418240000` ($\approx 0.5884 \ge 81/625 = 0.1296$).
  3. **Exact `SU(2)` Unitarity, $\det = 1$, and Isometries:** `8/8` exact $U^\dagger U = I_2$, `8/8` exact $U U^\dagger = I_2$, `8/8` exact $\det(U) = 1$, `8/8` exact $\mathbb{C}^2$ spinor norm preservation $\|U\psi\|^2 = \|\psi\|^2$, `8/8` exact $SO(3)$ adjoint norm preservation and $\det(R) = 1$.
  4. **Non-Abelian Commutators:** `28/28` unordered pairs satisfy $T_i T_j \ne T_j T_i$ (`sample_comm_diff_norm2 = 198730816845512704000/533874986460492156609437 > 0`) AND `28/28` satisfy the exact Lie-group commutator trace identity $\mathrm{Re}([q_i, q_j]) = 1 - 2\|\vec{v}_i \times \vec{v}_j\|^2$.
  5. **Exact `Weft` `16 B` Rollback:** `checkpoint_bytes = 16` (`Q1.30`, `4 × int32`), `algebraic_rollback_drift = 0`, `pi16_dyadic_roundtrip_drift = 0`, `pi16_proc_quant_err2_within_bound = true`, `trial_changed_state = true`.
- **Verification Gates:**
  - `aletheia mutate --max-mutants 0` (default): **`69/69 (100.0%)`**, `0` survived, `0` truncated.
  - `aletheia mutate --guards require_ok --max-mutants 0`: **`69/69 (100.0%)`**, `0` survived, `0` truncated.
  - AST `BoolOp` Mutation: **`10/10 (100.0%)`**, `0` survived.
  - 3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`): Bit-identical JSON stdout (`ae37ab90...`), `0 B` stdout on R5 test suite.

---

## 4. `EXP-Q32b G2` (`Track S134`): 5-Seed Equal-Eval-Budget Pure Zero-Readout `SU(2)` Seed Evolution + `Weft` `16 B` Rollback

- **Protocol (`CS-08` Fair):** Zero stored transition matrices (`0 B`), zero readout weights (`0 B`), only a single `32 B` seed $\Theta = (c_x, c_y, \ell, \phi)$ evolved across `5` independent seeds using an identical `1,600`-evaluation budget (`4` restarts × `400` local steps, $\ell \in [2.5, 5.5]$) for all 4 generators. Each group generator $T_0(\Theta), T_1(\Theta) \in SU(2)$ composes 3 acute-basin Cayley steps ($|\omega_i| \le 2/5$, strictly pole-safe). Word equivalence on disjoint `80` train / `160` unseen test pairs (with `50%` of negative pairs Abelian-blind equal-letter-count swaps) is decided purely by intrinsic projective overlap $|\langle U(w_A), U(w_B)\rangle| \ge 0.90$. Every rejected proposal executes a verified `Weft` `16 B` rollback.
- **Receipt:** `s134_su2_seed_evolution_results.json` (`result_sha256: af3491972b526378c79daaf7385613fab8bc433ba0a48441baa21c1d1f26e5ca`).

### 4.1 Held-Out Word-Equivalence Accuracy (`% ± SD`, 5 Seeds) & Verified `Weft` Rollback Telemetry

| Task (Abelian Sanity Ceiling) | Generator (`32 B` seed, `0 B` matrices, `0 B` readout) | Train Acc | **Held-Out Test Acc (`5` Seeds)** | Commutator Norm `||[T0,T1]||` | `Weft` `16 B` Rollbacks / Max Drift |
|---|---|---:|---:|---:|---:|
| **`A5`** (`41.88%`) | **`mandelbrot_boundary_su2` (`∂M`)** | `96.00%` | **`92.38% ± 5.16%`** (`[91.9, 93.8, 83.8, 96.2, 96.2]%`) | `1.0810` | `7,775` / **`0.0`** |
| `A5` | `prng_sha256_su2` | `57.00%` | `54.88% ± 9.56%` (`[50.0, 50.0, 50.0, 52.5, 71.9]%`) | `1.1871` | `7,877` / **`0.0`** |
| `A5` | `fourier_fixed_smooth_su2` | `20.00%` | `40.00% ± 0.00%` (`[40.0, 40.0, 40.0, 40.0, 40.0]%`) | `0.0952` | `5,949` / **`0.0`** |
| `A5` | `fourier_matched_scale_su2` (`CS-08` control) | `75.00%` | `69.50% ± 10.49%` (`[72.5, 79.4, 55.0, 62.5, 78.1]%`) | `1.4118` | `7,808` / **`0.0`** |
| **`S3`** (`41.25%`) | **`mandelbrot_boundary_su2` (`∂M`)** | `68.25%` | **`69.62% ± 14.37%`** (`[65.0, 71.9, 62.5, 55.6, 93.1]%`) | `1.6596` | `7,800` / **`0.0`** |
| `S3` | `prng_sha256_su2` | `52.50%` | `53.25% ± 2.27%` (`[55.0, 49.4, 53.1, 54.4, 54.4]%`) | `1.2531` | `7,877` / **`0.0`** |
| `S3` | `fourier_fixed_smooth_su2` | `12.50%` | `38.12% ± 0.00%` (`[38.1, 38.1, 38.1, 38.1, 38.1]%`) | `0.0660` | `6,439` / **`0.0`** |
| `S3` | `fourier_matched_scale_su2` (`CS-08` control) | `63.00%` | `66.25% ± 14.39%` (`[59.4, 91.9, 60.0, 58.1, 61.9]%`) | `1.2667` | `7,833` / **`0.0`** |

### 4.2 Paired Statistical Tests & Holm–Bonferroni `p_Holm` (`m = 4` Primary Contrasts)

| Task & Contrast | Mean Diff ($\Delta$ pp) | Paired $t$ | Raw $p$ (1-sided) | **$p_{\text{Holm}}$ (`m=4`, 1-sided)** | Meets `>= +10 pp` & $p_{\text{Holm}} < 0.01$? |
|---|---:|---:|---:|---:|:---:|
| **`A5`: `∂M` vs `fourier_fixed`** | **`+52.38 pp`** | `22.690` | `0.000011` | **`0.000044`** | **YES (`CONFIRMED`)** |
| **`A5`: `∂M` vs `prng_sha256`** | **`+37.50 pp`** | `9.959` | `0.000286` | **`0.000858`** | **YES (`CONFIRMED`)** |
| `A5`: `∂M` vs `fourier_matched_scale` (`CS-08`) | **`+22.88 pp`** | `6.346` | `0.001579` | *(secondary `CS-08`)* | **YES (`p = 0.0016`)** |
| **`S3`: `∂M` vs `fourier_fixed`** | **`+31.50 pp`** | `4.903` | `0.004013` | **`0.008026`** | **YES** |
| `S3`: `∂M` vs `prng_sha256` | `+16.38 pp` | `2.502` | `0.033306` | `0.033306` | NO ($p_{\text{Holm}} = 0.033 > 0.01$) |
| `S3`: `∂M` vs `fourier_matched_scale` (`CS-08`) | `+3.38 pp` | `0.409` | `0.351842` | *(secondary `CS-08`)* | NO (tie on $S_3$) |

- **Total Verified `Weft` `16 B` Rollbacks:** `59,358` (`29,409` on $A_5$ + `29,949` on $S_3$) across all 40 runs (`8` task×generator pairs × `5` seeds), with **`0.0` maximum rollback drift** and `max_f32_quant_err <= 4.2e-8` on 16-byte quaternion checkpoints.
- **Why `A5` Confirmed While `S3` Was Partial:** On $A_5$, order-2 ($180^\circ$) and order-3 ($120^\circ$) non-commuting generators form a codimension-2 target manifold that `∂M` hits across all 5/5 seeds (`83.8%–96.2%`). On $S_3$, the additional dihedral relation $srs = r^{-1}$ imposes an exact codimension-3 axis-orthogonality constraint ($\hat{u}_0 \perp \hat{u}_1$); one `∂M` seed hits `93.1%` (and one `fourier_matched_scale` seed hits `91.9%`), while the remaining 4 seeds settle at `55.6%–71.9%`, yielding a `+16.38 pp` trend over `prng_sha256` that does not clear strict $p_{\text{Holm}} < 0.01$ at $n = 5$ seeds.

---

## 5. Reproducibility & Verification Commands

```bash
# Pure-Q S134 G1 Verifier & R5 Test Suite (3-mode isolated -I parity)
/usr/bin/python3 -I -B verify_s134_procedural_su2_transport.py --check
/usr/bin/python3 -I -B test_s134_procedural_su2_transport_r5.py

# Pure-Stdlib Receipt Verification (3-mode isolated -I parity)
/usr/bin/python3 -I -B run_s133_fns_adaptive_and_su2.py --verify-receipts

# Full CPU-Only Empirical Reproduction (requires numpy + scipy)
CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
  python3 -B run_s133_fns_adaptive_and_su2.py --run
```
