# Strike ML-4 Brief ($0 CPU) — Offline Cayley-Gauge vs FWHT on Non-Power-of-Two Weights + Post-Rounding Lattice Hinge Rescue of KG-ML2A

**STRICT H4 / ZERO LOCAL GPU / ZERO CLOUD SPEND:** Zero Claude usage. Always run with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`. Do NOT touch local CUDA or `chabi/`. Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml4_cayley_lattice/`.

## Scientific Motivation (SOP-25 Peel of ML-1v2 & ML-2)
1. **Unexplained Win in ML-1v2 (`KG-ML1A-v2`):** Offline Cayley orthogonal similarity $W \mapsto Q W Q^\top$ (with $Q = (I - A)(I + A)^{-1}$, $A = -A^\top$) cut raw W4 cycle kick norms by **31–34%** at **$0 runtime cost** (`0.000%` clean overhead, zero FP side information). Meanwhile, 7/8 of our target cached architectures (`Dory2.0-4B`, `Gemma-4-E2B`, `Gemma-4-E4B`, `Inkling-2-Mini`) have **non-power-of-two hidden/FFN widths** (`2304`, `1536`, `2560`, `3072`, `6144`, `10240`) where standard FWHT requires padding or block factorization.
2. **Unifying Obstruction in ML-2A, ML-2D, `hybrid-cls-v2#4`, and `ftlc`:** In ML-2A, continuous Controlled Implosion cut protected subspace drift by **84.3%/84.7%** vs RTN with live projection residual `<= 8.12e-16`, yet only cut top-8 router flips by `5.76%/10.71%` (failing the `30%` gate) because **post-quantization rounding broke exact hinge cancellation**, leaving final hinge norms `0.0363/0.0156`.

## Preregistered Gates (Locked Before Coding — Strict Law 3/4, 5 Seeds `101..505`, Column-Scrambled Nulls)
Run on real cached BF16/FP32 weight slices from local HF cache (`~/.cache/huggingface/hub/`): `Dory2.0-4B` (`hidden=3072`), `Gemma-4-E2B` (`1536`/`6144`), and `Inkling-2-Mini` (`2304`, `L0 mlp.gate 128x2304` + F32 bias, sigmoid top-8). Record exact snapshot IDs, slice offsets, and SHA-256 hashes.

### Gate KG-ML4A — Offline Cayley-Gauge vs Identity & Padded/Block FWHT (Real Non-Power-of-Two Slices, W3 & W4)
Compare at identical per-group bit budget (`group=64`, FP16 scales, symmetric per-group RTN W3 and W4):
- Baselines: (1) Identity RTN, (2) Power-of-two padded FWHT (matching ML-2B exact bit accounting!), (3) Block-64 FWHT (zero padding, fast $O(d \log 64)$), (4) Random Haar orthonormal $Q$ (cost upper bound).
- Candidates (strictly $0$ runtime overhead when absorbed into adjacent weights or low-cost structured orthogonal):
  - **C1 (Skew-Cayley Native-Block):** $Q = (I - \alpha A)(I + \alpha A)^{-1}$ with $A = -A^\top$ built from either (a) deterministic skew-circulant/Givens-Cayley seed or (b) data-free weight-kurtosis-driven skew $A$ (1-step Riemannian gradient reducing $\sum_{i,j} (Q W Q^\top)_{ij}^4$ / block max-norm!).
  - **C2 (Bilateral Cayley $Q_L W Q_R^\top$):** Independent native-width Cayley gauges on rows and columns (zero padding on `1536`, `2304`, `3072`).
- Measure: (a) Reconstruction MSE, (b) Held-out Gaussian + heavy-tailed $t_4$ activation output L2 error, (c) W4/W3 worst-channel crest & outlier ratio, (d) Exact orthogonality error $\|Q^\top Q - I\|_F$, (e) Column-scrambled null check.
- **PASS criterion:** At least one Cayley-Gauge variant beats Identity RTN by `>= 20%` MSE/output-L2 reduction across all 3 models at both W3 and W4 AND beats or ties (within `<= 1.00x`) BOTH padded FWHT and Block-64 FWHT on `>= 2/3` native non-power-of-two widths in `>= 4/5` seeds, with `<= 1e-12` orthogonality error. Otherwise `PARTIAL` (if beats Identity/padded FWHT but loses to Block-64 FWHT) or `FALSIFIED`.

### Gate KG-ML4B — Post-Rounding Integer-Lattice Hinge Repair Rescue of KG-ML2A (Inkling-2-Mini `L0 mlp.gate` 128x2304)
Start from the exact ML-2A setup (`Inkling-2-Mini L0 mlp.gate 128x2304` + F32 bias, sigmoid top-8, top-16 singular directions, 256 calibration probes, 256 independent held-out probes, 5 seeds, W3 and W4, identical bit budget — ZERO extra bits!).
- After standard RTN or Controlled Implosion produces integer codes $q \in [-Q_{\max}, Q_{\max}]^{m \times n}$ and group scales $s$, apply **post-rounding integer-lattice hinge repair**:
  - **Method R1 (Greedy/Babai Coordinate ±1 Lattice Projection):** Iteratively pick integer coordinates $q_{ij} \to q_{ij} \pm 1$ (clamped to valid grid, keeping exact same scales $s$ -> ZERO extra bits!) that strictly decrease the post-rounding hinge residual $\|(\hat{W} - W) V_{\text{top}}\|_F^2$ (and optionally margin-weighted calibration flip loss on the 256 calibration probes, NEVER peeking at held-out probes!).
  - **Method R2 (Pairwise Integer Hinge Swap):** Paired `(i, j1) +1 / (i, j2) -1` integer steps preserving row mean / group scale while cancelling post-rounding hinge residual directly on the integer lattice.
- Controls: RTN, ML-2A continuous Controlled Implosion, Random-order ±1 budget-matched perturbation, and Column-scrambled top-16 null guard.
- **PASS criterion:** On independent held-out probes (never seen during calibration/repair), at BOTH W3 and W4: (1) post-rounding hinge norm drops by `>= 80%` relative to ML-2A (`0.0363/0.0156`), (2) held-out top-8 router flip rate drops by `>= 30%` vs RTN AND `>= 15%` vs random-order control in `>= 4/5` seeds, (3) held-out perpendicular Frobenius ratio `<= 1.05` and KL ratio `<= 1.05` vs RTN, and (4) scrambled-null guard flips stay clearly separated (no overfitting to noise).

## Deliverables & Verification
1. Write `run_strike_ml4.py` (zero bare `assert`s, deterministic seeds, strict CPU-only, RSS `< 4 GiB`, wall time `< 180 s` per mode).
2. Execute full R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) verifying byte-identical `results_ml4.json` and stdout, zero stderr/warnings, saving `r4.json`.
3. Write concise `FINDINGS.md` (`<= 30L`) with exact PASS/PARTIAL/FALSIFIED verdicts, exact numbers, SHA-256 hashes, `SOP-25` explanation of any failure/win, and whether to package a PR to `Moissanite-Labs/quant`.
