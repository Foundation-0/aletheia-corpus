# SOP-27 Why-Peel — W18-BRIDGE1 Strikes 1 & 2, LIVE on Qwen2.5-1.5B (W18-S1S2)

Probe: `scripts/probe_w18_s1s2_radial_kronecker.py` (0 bare asserts, CPU-only, offline,
host_resource_guard, `-I -B`, deterministic seeds). Results: `w18_s1s2_radial_kronecker_results.json`.
Protocol reused 100% from W18-A5C: same checkpoints, TEST(12)/CAL(4) prose splits, affine
2-bit quantizer, L27 `W_down` per-block clipping. Block size is 128 columns x 70 blocks
(harness-exact; the prompt said g=64 — the W18-A5C harness is authoritative). Grid
0.35..1.00 step 0.05. Calibration statistics (Sigma_a, xrms, Fisher row weights) use CAL
ONLY; all KL/arithmetic numbers are held-out TEST. Zero eval leakage.

## T1 — What was tested (preregistered kill gates)

- **H1 (Strike 1, direct B1 test):** matched-L2 radial vs tangential perturbations of the
  final pre-RMSNorm stream x; kill gate median KL_rad/KL_tang > 1/10 falsifies.
- **H2 (B7 mechanism peel):** decompose the ACTUAL 2-bit L27 W_down error dW(c)a into
  radial/tangential energy and exact linearized Fisher-RMSNorm risk (full Jacobian
  diag(gamma) J0, Sherman-Morrison action, float64), vs actual held-out KL across c.
- **H3 (Strike 2):** objectives RAW / ACT_DIAG / KRON_SIGMA (full block Sigma_a) /
  TANG_KRON (full Sigma_a x tangential-Fisher output-row weights) / SHUFFLED_SIGMA x3
  nulls (per-block column permutations, same eigenvalues). Promotion gate: best new
  objective <= 0.97 x best existing (W18-A5C labels + RAW + ACT_DIAG) on BOTH B and I
  AND strictly below all 3 nulls.

## T2 — Evidence (live measurements)

### Model B (Qwen2.5-1.5B)

- **H1:** median KL_rad/KL_tang = **9.22e-15** over 864 ratios (96 positions x 3 etas x 3 seeds); per-eta 0.01: 5.32e-13, 0.03: 1.5e-13, 0.1: -9.5e-15. Kill gate 0.1 -> **PASS**. Mean ||x||2 = 346.57; median linearized prediction (eps/rho^2)^2 = 3.01e-16.
  Numerics: float64 manual RMSNorm (module upcasts to fp32; agreement 1.36e-07 rel). Cached-recompute parity vs full forward: max|diff| = 0.
- **H2:** verdict **SUPPORTS_TANGENTIAL_FISHER_MECHANISM** (rule: radial fraction @ rtn < 0.25 and pearson(KL, risk_tang) >= 0.8). Radial energy fraction of the actual 2-bit error at c=1.00 (RTN): **0.0025**.
  | c | held-out KL | mean total L2^2 | radial L2^2 | tangential L2^2 | Fisher risk | risk tang | risk rad |
  |---|---|---|---|---|---|---|---|
  | 0.35 | 0.141160 | 1.42e+04 | 3.87e+03 | 1.03e+04 | 0.312 | 0.312 | 5.92e-18 |
  | 0.45 | 0.125194 | 9.72e+03 | 2.04e+03 | 7.67e+03 | 0.242 | 0.242 | 2.06e-18 |
  | 0.55 | 0.116903 | 6.56e+03 | 1.01e+03 | 5.55e+03 | 0.204 | 0.204 | 5.87e-19 |
  | 0.65 | 0.152349 | 5.47e+03 | 487 | 4.98e+03 | 0.276 | 0.276 | 1.93e-19 |
  | 0.80 | 0.240697 | 6.14e+03 | 148 | 5.99e+03 | 0.435 | 0.435 | 4.01e-19 |
  | 1.00 | 0.617648 | 1.01e+04 | 25.2 | 1.01e+04 | 1.15 | 1.15 | 3.16e-19 |
  Correlations with KL across c: mean_fisher_risk=0.998, mean_fisher_risk_radial=-0.332, mean_fisher_risk_tangential=0.998, mean_radial_l2_sq=-0.502, mean_tangential_l2_sq=0.509, mean_total_l2_sq=0.136.
  Reproduction checks: KL(c=1.00) = 0.617648 vs W18-A5C RTN_MAX 0.617648 (rel diff 0); RAW = 0.126903 vs W18-A5C FROB_MSE 0.126903 (rel diff 0).
- **H3:** verdict **PROMOTED**. Best new = TANG_KRON KL 0.116443 vs gate threshold 0.119630 (best existing 0.123329); nulls 0.122603, 0.148661, 0.122522.
  | objective | held-out KL | NLL | arith /142 | mean alpha |
  |---|---|---|---|---|
  | ACT_DIAG | 0.123329 | 3.487056 | 138 | 0.502 |
  | KRON_SIGMA | 0.128243 | 3.483779 | 138 | 0.509 |
  | RAW | 0.126903 | 3.460420 | 135 | 0.599 |
  | SHUFFLED_SIGMA_0 | 0.122603 | 3.458384 | 137 | 0.579 |
  | SHUFFLED_SIGMA_1 | 0.148661 | 3.470605 | 138 | 0.574 |
  | SHUFFLED_SIGMA_2 | 0.122522 | 3.449779 | 137 | 0.577 |
  | TANG_KRON | 0.116443 | 3.465124 | 140 | 0.508 |
  FP32 reference: NLL 3.399017, arith 140/142 (W18-A5C FP32 arith 140; match=True). CAL mean rho^2 = 86.7782, mean eps/rho^2 = 1.86e-08.

### Model I (Qwen2.5-1.5B-Instruct)

- **H1:** median KL_rad/KL_tang = **-1.85e-14** over 864 ratios (96 positions x 3 etas x 3 seeds); per-eta 0.01: -7.34e-13, 0.03: -6.9e-14, 0.1: -1.61e-15. Kill gate 0.1 -> **PASS**. Mean ||x||2 = 308.09; median linearized prediction (eps/rho^2)^2 = 3.83e-16.
  Numerics: float64 manual RMSNorm (module upcasts to fp32; agreement 1.28e-07 rel). Cached-recompute parity vs full forward: max|diff| = 0.
- **H2:** verdict **SUPPORTS_TANGENTIAL_FISHER_MECHANISM** (rule: radial fraction @ rtn < 0.25 and pearson(KL, risk_tang) >= 0.8). Radial energy fraction of the actual 2-bit error at c=1.00 (RTN): **0.0022**.
  | c | held-out KL | mean total L2^2 | radial L2^2 | tangential L2^2 | Fisher risk | risk tang | risk rad |
  |---|---|---|---|---|---|---|---|
  | 0.35 | 0.124131 | 1.09e+04 | 1.24e+03 | 9.63e+03 | 0.281 | 0.281 | 5.15e-18 |
  | 0.45 | 0.120663 | 7.6e+03 | 650 | 6.95e+03 | 0.238 | 0.238 | 1.76e-18 |
  | 0.55 | 0.114719 | 5.01e+03 | 328 | 4.68e+03 | 0.202 | 0.202 | 5.81e-19 |
  | 0.65 | 0.149823 | 4.17e+03 | 157 | 4.01e+03 | 0.272 | 0.272 | 3.54e-19 |
  | 0.80 | 0.257954 | 4.7e+03 | 69.1 | 4.63e+03 | 0.458 | 0.458 | 7.81e-19 |
  | 1.00 | 0.636181 | 7.78e+03 | 16.9 | 7.77e+03 | 1.16 | 1.16 | 3.07e-19 |
  Correlations with KL across c: mean_fisher_risk=0.998, mean_fisher_risk_radial=-0.378, mean_fisher_risk_tangential=0.998, mean_radial_l2_sq=-0.532, mean_tangential_l2_sq=0.220, mean_total_l2_sq=0.093.
  Reproduction checks: KL(c=1.00) = 0.636181 vs W18-A5C RTN_MAX 0.636181 (rel diff 0); RAW = 0.139366 vs W18-A5C FROB_MSE 0.139366 (rel diff 0).
- **H3:** verdict **PROMOTED**. Best new = TANG_KRON KL 0.118210 vs gate threshold 0.121596 (best existing 0.125357); nulls 0.136302, 0.148863, 0.132601.
  | objective | held-out KL | NLL | arith /142 | mean alpha |
  |---|---|---|---|---|
  | ACT_DIAG | 0.125367 | 3.526257 | 140 | 0.499 |
  | KRON_SIGMA | 0.130359 | 3.523023 | 140 | 0.508 |
  | RAW | 0.139366 | 3.511050 | 139 | 0.599 |
  | SHUFFLED_SIGMA_0 | 0.136302 | 3.509098 | 139 | 0.581 |
  | SHUFFLED_SIGMA_1 | 0.148863 | 3.514968 | 139 | 0.576 |
  | SHUFFLED_SIGMA_2 | 0.132601 | 3.499103 | 139 | 0.574 |
  | TANG_KRON | 0.118210 | 3.492763 | 141 | 0.503 |
  FP32 reference: NLL 3.443505, arith 141/142 (W18-A5C FP32 arith 141; match=True). CAL mean rho^2 = 57.4935, mean eps/rho^2 = 2.24e-08.

## T3 — Verdicts vs the W18-BRIDGE1 bedrock claims

- **B1 (exact operator unification) — CERTIFIED live.** H1 median ratios B: 9.22e-15, I: -1.85e-14 have magnitude ~1e-14 (at the float64 noise floor; I's median is slightly negative from rounding), 10+ orders of magnitude below the 1/10 kill gate and track the analytical (eps/rho^2)^2 scaling; radial perturbations of the pre-RMSNorm stream are annihilated exactly as the Woodbury-Tikhonov resolvent predicts.
- **B7 (weight-MSE does not explain the 4.87x/5.07x collapse) — mechanism PEELED.** The actual 2-bit error energy is overwhelmingly TANGENTIAL (radial fraction at RTN: B 0.0025, I 0.0022), and held-out KL across the c-sweep tracks the tangential Fisher-RMSNorm risk (see correlations), not raw weight MSE or raw total L2 output error.
- **B4 (diagonal-Sigma_a reverses Kronecker ranking) — tested live via H3.** KRON_SIGMA (full block covariance) vs ACT_DIAG (diagonal): B: KRON 0.128243 vs ACT_DIAG 0.123329; I: KRON 0.130359 vs ACT_DIAG 0.125367.
- **H3 promotion gate — PROMOTED_BOTH** (per model: B PROMOTED, I PROMOTED). TANG_KRON couples the full input Kronecker covariance with RMSNorm-tangential output-Fisher row weights diag(mean_cal J^T G J); the matched SHUFFLED_SIGMA nulls (same eigenvalues, permuted columns) isolate whether the specific column alignment matters.

## T4 — What remains open (honest boundaries)

- TANG_KRON uses the DIAGONAL of the output Fisher-RMSNorm metric as row weights; the
  full 1536x1536 output-metric coupling tr(dW Sigma dW^T M) is CPU-infeasible in this
  budget (OBSTRUCTED, not falsified).
- H1/H2 linearized risks are float64 exact-operator quantities; the shipped module
  upcasts RMSNorm to fp32, so sub-1e-12 KL ratios sit near the fp32 noise floor of the
  real model — the float64 path measures the mathematical operator B1 describes.
- CAL has only ~170 valid tokens, so full 128x128 block covariances are noisy; the
  shuffled nulls (same noise, destroyed alignment) are the control for that.
- 2-bit L27 W_down only; other layers/bits untouched (W18-A5C scope).

## Reproducibility

- Script SHA-256: `501db30ea9918fdeb10b3ec7df05460cdb49fc3ae5a83131f84a96c64e5c1fde`
- Results JSON SHA-256: `623a2a6fb86bb3787a3f8438d24d32b37483996ff5ef79ee9aadd5fd7a30b019`
- 3x R4 verify digest (`-I -B`, `-I -O -B`, `-I -B -W error`, identical): `fd0c7f089cd57d6ff9d96e895d10f9f7704377409228d5f34073460ac79e6550`
- Verify logs: `verify_r1.log`, `verify_r2.log`, `verify_r3.log`; runner: `post_w18_s1s2.sh`.
