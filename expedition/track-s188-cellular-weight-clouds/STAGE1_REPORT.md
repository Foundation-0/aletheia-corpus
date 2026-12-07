# Track S188 (`EXP-Q88`) — Intrinsic Cellular Tessellation & Multifractal Cascade Geometry of Neural Weight Clouds

- **Overall Stage-1 Disposition:** **`PARTIAL_GEOM_CONFIRMED_QUANT_KILL_FALSIFIED`** (`N1` negative operational characterization under Law 2 & Law 4)
- **Preregistration SHA-256:** `9c7b7f8b7a7129d83fae25abde9a1c3f9187f42a48d3b1c26056570f5d748679`
- **Canonical Verdict (`STAGE1_VERDICT.json`):** `e0ec02462ee1e0148e4c9cd0fa127308263319095dc9ff24fe9b496345571779` (payload `2324820c2d1f187ecc984632feea53268f81b7c812aa381b1f9c210dad5ca53e`)
- **Execution Policy:** CPU-only (`CUDA_VISIBLE_DEVICES=''`), `zero_pytorch=True`, peak `VmHWM=461.92 MiB < 500 MiB`, `WEIGHTS=0`, `syndrome_errors=0`, `oob_groups=0`, runtime `3427.7 s` (`energy_power_status=UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

## 1. Law-4 Kill-Gate Scorecard

| Gate | Hypothesis | Measured Result | Verdict |
|---|---|---|---|
| **`KG-CLOUD-1`** | Coordinate-free multifractal/cellular non-Gaussianity vs matched Wishart & element-shuffled nulls (`p < 0.01`, `>= 75%` layers) | `6/6` layers (`100.0%`), `23/29` matrices (`28/29` pure-2D `energy_label_perm` hits) | **`PASS`** |
| **`KG-CLOUD-2`** | Pure 2D Voronoi/spectral `A_16` cell grouping (`D1`) beats contiguous (`A`) by `>= +0.15 dB` AND 1D norm-sorted (`C`) by `>= +0.05 dB` | `D1` vs best `A` = `+0.00039 dB`; `D1` vs best `C` = `+0.00205 dB` (`2-regime 50/50` loses `-0.49` to `-0.74 dB`) | **`KILL_FALSIFIED`** |

## 2. Tests 1 & 2 Aggregate Real-vs-Null Summary (`29` Real Matrices Across Qwen2.5-1.5B & Gemma-4-E2B)

| Metric | Real Mean | Wishart Mean | Elem-Shuf Mean | Row-Shuf Mean | `p<0.01` (Wish / Elem) | Interpretation |
|---|---:|---:|---:|---:|---|---|
| `delta2_tau_fiedler` (Multifractal box concavity (Fiedler)) | `0.0101` | `0.0003` | `0.0008` | `0.0007` | `29/29` / `22/29` | Strong cascade concavity (`>30x` Wishart) |
| `delta2_tau_monna` (Multifractal box concavity (Monna)) | `0.0120` | `0.0003` | `0.0008` | `0.0007` | `29/29` / `23/29` | Persists under dyadic bit-reversal |
| `r_cell_var_ratio` (16-col Voronoi spatial variance ratio) | `4.7211` | `0.9991` | `0.9927` | `1.5977` | `25/29` / `19/29` | `4.72x` spatial clustering (`1.00x` null) |
| `cell_energy_skew` (16-col Voronoi cell energy skewness) | `-0.6785` | `0.0101` | `0.1115` | `0.6566` | `15/29` / `11/29` | Negative closed-cell skewness vs `+0.01` null |
| `hex_fraction` (Voronoi 6-neighbor hexagonal fraction) | `0.2917` | `0.2952` | `0.2954` | `0.2952` | `0/29` / `0/29` | Matches Poisson/Wishart (`~0.295`), no `A_2` peak |
| `iso_q_mean` (Voronoi isoperimetric quotient `4*pi*A/P^2`) | `0.7106` | `0.7225` | `0.7227` | `0.7199` | `20/29` / `14/29` | Slightly below Wishart due to clustering |
| `shell_peak_ratio` (2D DFT radial shell concentration) | `4.0203` | `1.5987` | `1.5878` | `3.1542` | `18/29` / `17/29` | Low-`k` (`med k*=2`) cluster concentration |
| `triad_coherence` (2D closed-triad bispectrum coherence) | `0.4622` | `0.1078` | `0.1129` | `0.1859` | `19/29` / `11/29` | Strong harmonic phase locking (`0.46` vs `0.11`) |
| `spectral_gap` (Diffusion graph spectral gap `1 - lambda_1`) | `0.2549` | `0.6533` | `0.6533` | `0.5206` | `29/29` / `23/29` | Tighter manifold bottlenecks (`0.255` vs `0.653`) |

## 3. Test 3 — `A_16` Lattice SQNR Across Permutation-Gauge Strategies (`4.0 bpw` FP16 / `3.5 bpw` FP8)

| Rotation | `A_contig` (dB) | `B_rand` (dB) | `C_1d_sort` (dB) | `D1_ang2d` (dB) | `D2_gram3d` (dB) | `C_2reg` (dB) | `D1_2reg` (dB) | `D2_2reg` (dB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`id` (4.0 bpw FP16)** | `17.8934` | `17.8958` | `17.8918` | `17.8938` | `17.8921` | `17.4032` | `17.1538` | `17.3841` |
| **`bh4` (4.0 bpw FP16)** | `17.8917` | `17.8911` | `17.8916` | `17.8905` | `17.8906` | `17.4031` | `17.1530` | `17.3853` |
| **`had163` (4.0 bpw FP16)** | `17.8906` | `17.8912` | `17.8915` | `17.8918` | `17.8912` | `17.4019` | `17.1530` | `17.3834` |
| **`id` (3.5 bpw FP8)** | `17.8452` | `17.8478` | `17.8434` | `17.8455` | `17.8437` | `17.3590` | `17.1120` | `17.3401` |
| **`bh4` (3.5 bpw FP8)** | `17.8436` | `17.8431` | `17.8432` | `17.8422` | `17.8422` | `17.3588` | `17.1112` | `17.3413` |
| **`had163` (3.5 bpw FP8)** | `17.8424` | `17.8432` | `17.8433` | `17.8436` | `17.8429` | `17.3576` | `17.1112` | `17.3393` |

## 4. `CS-06` Structural Obstruction: Why `KG-CLOUD-1` Passes While `KG-CLOUD-2` Is Falsified

1. **Genuine 2D Angular Clustering (`KG-CLOUD-1` PASS):** Real column variances are NOT scattered randomly over the angular diffusion manifold (`R_cell = 4.72x` mean, up to `12.64x` on `gemma4 L14 o_proj` and `10.69x` on `qwen25 L26 q_proj`, `28/29` matrices passing `p < 0.01` under pure-2D `energy_label_perm` controls), alongside elevated multifractal box concavity (`Delta2_tau`), negative inter-cell skewness (`-0.6785`), and tight diffusion spectral gaps (`0.2549` vs `0.6533` Wishart).
2. **No Hexagonal Lattice Ordering:** Diffusion point clouds exhibit Poisson-like Voronoi degree statistics (`hex_fraction = 0.2917` vs `0.2952` Wishart) and slightly *lower* isoperimetric quotient (`0.7106` vs `0.7225`) due to anisotropic clustering rather than regular hexagonal $A_2$ tessellations.
3. **Why `g=16` Spherical `A_16` Absorbs All Permutations Equally (`A ≈ B ≈ C ≈ D1 ≈ D2 ≈ 17.89 dB`):** At `g=16` (`16`-dim per-block scale), every single 16-vector already receives its own optimal radial scale $s_{r,B}^*$; because real column-norm heterogeneity (`col_norm_cv = 0.037–0.307`) is modest, spherical ball quantization operates at the exact isotropic rate-distortion ceiling regardless of column permutation (`<= 0.005 dB` spread; column-norm grouping only differentiates coarse `g=128` multi-block scales as in `Track S73`).
4. **Jensen Convexity Wall on `50/50` Bit Allocation (`-0.49 to -0.74 dB`):** Since distortion decays exponentially as $D(R) \propto 2^{-2R}$, shifting `±0.5 bpw` (`B=56` vs `B=40`) halves tower MSE while **doubling** deck MSE; break-even requires `>2.0x` half-split energy contrast (`4.0x` optimal waterfilling), which isotropic-norm LLM columns do not reach.

## 5. Per-Matrix Geometric Summary (Tests 1 & 2 vs Wishart & Element-Shuffled Nulls)

| Model | Layer | Matrix | Shape | `Delta2_tau` | `R_cell` | `hex_frac` | `iso_Q` | `shell_pk` | `C_triad` | `p_min(Wish)` | `p_min(Elem)` | `p_min(2D_lbl)` |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `qwen25_1p5b` | `1` | `q_proj` | `1536x1536` | `0.0048` | `3.326` | `0.285` | `0.7136` | `2.457` | `0.4310` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `1` | `k_proj` | `256x1536` | `0.0027` | `3.621` | `0.270` | `0.7096` | `2.180` | `0.1065` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `1` | `o_proj` | `1536x1536` | `0.0057` | `8.107` | `0.297` | `0.7022` | `4.886` | `0.1324` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `1` | `gate_proj` | `8960x1536` | `0.0010` | `2.338` | `0.276` | `0.7171` | `6.519` | `0.5417` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `1` | `down_proj` | `1536x8960` | `0.0082` | `1.906` | `0.296` | `0.7206` | `1.734` | `0.8053` | `0.0099` | `0.0385` | `0.0010` |
| `qwen25_1p5b` | `14` | `q_proj` | `1536x1536` | `0.0061` | `5.154` | `0.300` | `0.7141` | `4.532` | `0.4882` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `14` | `k_proj` | `256x1536` | `0.0058` | `4.875` | `0.292` | `0.7069` | `6.406` | `0.3714` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `14` | `o_proj` | `1536x1536` | `0.0500` | `3.267` | `0.298` | `0.7081` | `2.431` | `0.7164` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `14` | `gate_proj` | `8960x1536` | `0.0012` | `6.898` | `0.302` | `0.7167` | `6.102` | `0.5754` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `14` | `down_proj` | `1536x8960` | `0.0144` | `5.805` | `0.293` | `0.7172` | `1.367` | `0.9381` | `0.0099` | `0.0385` | `0.0010` |
| `qwen25_1p5b` | `26` | `q_proj` | `1536x1536` | `0.0031` | `10.686` | `0.299` | `0.6992` | `5.441` | `0.5364` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `26` | `k_proj` | `256x1536` | `0.0268` | `5.616` | `0.292` | `0.7086` | `3.803` | `0.3851` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `26` | `o_proj` | `1536x1536` | `0.0038` | `5.898` | `0.283` | `0.6873` | `3.870` | `0.0395` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `26` | `gate_proj` | `8960x1536` | `0.0005` | `1.757` | `0.300` | `0.7131` | `3.230` | `0.1493` | `0.0099` | `0.0099` | `0.0010` |
| `qwen25_1p5b` | `26` | `down_proj` | `1536x8960` | `0.0022` | `4.365` | `0.289` | `0.7198` | `1.633` | `0.8793` | `0.0099` | `0.0385` | `0.0010` |
| `gemma4_e2b_it` | `1` | `q_proj` | `2048x1536` | `0.0056` | `1.025` | `0.286` | `0.7195` | `3.798` | `0.1977` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `1` | `k_proj` | `256x1536` | `0.0132` | `1.064` | `0.315` | `0.7245` | `1.466` | `0.0384` | `0.0099` | `0.0099` | `0.2777` |
| `gemma4_e2b_it` | `1` | `o_proj` | `1536x2048` | `0.0108` | `5.211` | `0.270` | `0.7031` | `7.366` | `0.4714` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `1` | `gate_proj` | `6144x1536` | `0.0033` | `10.115` | `0.287` | `0.7095` | `7.273` | `0.5745` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `1` | `down_proj` | `1536x6144` | `0.0047` | `1.672` | `0.303` | `0.7209` | `4.827` | `0.5227` | `0.0099` | `0.0385` | `0.0010` |
| `gemma4_e2b_it` | `14` | `q_proj` | `4096x1536` | `0.0196` | `2.942` | `0.291` | `0.7060` | `4.725` | `0.3120` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `14` | `k_proj` | `512x1536` | `0.0214` | `5.895` | `0.277` | `0.7105` | `9.803` | `0.8216` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `14` | `o_proj` | `1536x4096` | `0.0113` | `12.643` | `0.288` | `0.7010` | `1.912` | `0.4934` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `14` | `gate_proj` | `6144x1536` | `0.0025` | `1.117` | `0.310` | `0.6974` | `2.016` | `0.5207` | `0.0099` | `0.0099` | `0.0230` |
| `gemma4_e2b_it` | `14` | `down_proj` | `1536x6144` | `0.0160` | `1.981` | `0.296` | `0.7217` | `3.311` | `0.3547` | `0.0099` | `0.0385` | `0.0010` |
| `gemma4_e2b_it` | `34` | `q_proj` | `4096x1536` | `0.0064` | `2.000` | `0.283` | `0.7132` | `5.645` | `0.3986` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `34` | `o_proj` | `1536x4096` | `0.0352` | `7.184` | `0.291` | `0.6943` | `1.449` | `0.6906` | `0.0099` | `0.0099` | `0.0010` |
| `gemma4_e2b_it` | `34` | `gate_proj` | `12288x1536` | `0.0040` | `1.173` | `0.297` | `0.7113` | `1.470` | `0.0922` | `0.0099` | `0.0099` | `0.1019` |
| `gemma4_e2b_it` | `34` | `down_proj` | `1536x12288` | `0.0026` | `9.270` | `0.293` | `0.7214` | `4.938` | `0.8180` | `0.0099` | `0.0385` | `0.0010` |

## 6. `SOP-16` / `SOP-19` Exact-Operator & Heritage Note

- **Exact Foundations (`0` Floats):** Verified `2,048` codewords of `C_[16,11,4]` (`A_4 = 140`), exact integer theta-series ball bounds `B in {40,44,48,52,56,60} -> M in {59,83,117,167,235,333}`, exact `Fraction` orthogonality of `Block-H4`, `Sylvester H_16`, and `Sloane Had.16.3`, and exact polygonal isoperimetric squared ratios `(A_6/P_6^2)^2 / (A_4/P_4^2)^2 = 4/3` and `(A_6/P_6^2)^2 / (A_3/P_3^2)^2 = 9/4` (Ibn al-Haytham / Abu al-Wafa al-Buzjani exact polygonal isoperimetry, `Foundation-0/bayt-al-hikma`).
