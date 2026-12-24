# LPI-239 Stage 3A-Finish + Stage 3B | Fix Circle-Codec Exact Geometric Bound (`asin(eps)`), Verify 100% Stage-3A PASS, and Execute Guarded 720s Head-to-Head Benchmark (`Tidepool` vs `AR` vs `MDLM`)

Your previous Stage-3A build of `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` succeeded cleanly with GCC 16.2.1 and passed:
- `simd-check`: **52/52 PASS** (bitwise-identical logits, gradients, and updates across `1, 4, 6, 8` threads),
- `scalar-check`: **55/57 PASS**,
- `data-audit`: **7/8 PASS**.

The ONLY failing check in both `scalar-check` and `data-audit` was the continuous circle-codec perturbation bound (`|vhat - v| = 0.20050762722761056` at `v = 0.15, eps = 0.2` vs Round 3's naive limit `eps = 0.2`).
**Mathematical diagnosis (preregistered transparently in `verification/AUDIT_LOG.md` prior to Stage 3B):**
For $E(v) = (v, \sqrt{1-v^2}) \in S^1$, perturbing inward along $-e_0$ at $v > \epsilon/2$ produces $r = \sqrt{1 - 2\epsilon v + \epsilon^2} < 1$, where radial normalization onto $S^1$ is NOT 1-Lipschitz. The exact geometric upper bound for ANY perturbation $\|\Delta z\| = \epsilon < 1$ is $|\hat v - v| = |\cos\theta' - \cos\theta| \le |\theta' - \theta| \le \arcsin(\epsilon)$ (`arcsin(0.2) = 0.20135792 > 0.20050763`).

## Step 1: Patch Circle-Codec Bound, Recompile & Pass 100% of Stage 3A
1. Inspect the circle-codec perturbation bound in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/checks.hpp` and `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/data.hpp`. Replace the naive `eps + 1e-12` tolerance ONLY with the exact geometric bound `std::asin(eps) + 1e-12` (keeping the exact observed worst value recorded in the JSON check entry!). Do NOT loosen any other check or any `G1-G6` gate!
2. Recompile `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` cleanly (`cd [REDACTED_SECRET:unix_home_path]/Projects/tidepool && make clean && make`).
3. Re-run ALL THREE Stage-3A verification modes and verify **`status == "PASS"` (`0` failures on ALL THREE!)**:
   ```bash
   [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode scalar-check --arm all --seed 23901 --threads 4 \
     --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/scalar_check.json
   [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode simd-check --arm all --seed 23901 --threads 4 \
     --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/simd_check.json
   [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode data-audit --arm all --seed 23901 --threads 4 \
     --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
     --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/data_audit.json
   ```
4. Write the concise Stage-3A build & verification report (`<= 55` lines, zero em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_STAGE3A_CPP_BUILD.md`
   including file tree, compiler flags, binary SHA-256, exact `scalar-check` (`57/57`), `simd-check` (`52/52`), and `data-audit` (`8/8`) receipts plus the exact `asin(eps)` counterexample proof!

## Step 2: Execute Stage 3B — Full Head-to-Head Pure C++20 + AVX-512 Benchmark (`--mode all`)
Immediately after Step 1 passes 100%, run the FULL locked Stage-3B experiment (`pilot` + `720s` rotating training across `tidepool`, `ar`, and `mdlm` + `pack` native W4 G32 + `evaluate` all panels & `G1-G6` kill gates + `replay` dual-modality byte/visual swap!) strictly wrapped under `K-06` Host Resource Guard (`host_resource_guard.py`) with checkpoints stored OUTSIDE `expedition/`:
```bash
mkdir -p [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901
python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --exec --min-mem-gib 12 --timeout-seconds 1320 -- \
  [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool \
  --mode all --arm all --seed 23901 --threads auto \
  --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
  --out [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901 \
  --receipt [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/STAGE3B_TIDEPOOL_RECEIPT_S23901.json
```
- **STRICT LAW-3 / LAW-4 HONESTY:** Report the EXACT raw numbers from `STAGE3B_TIDEPOOL_RECEIPT_S23901.json` whether Tidepool passes 6/6, 4/6, or 0/6! NEVER fudge, retune post-hoc, or hide a failed gate! If ANY gate fails or reveals an unexpected phenomenon, state the exact failing clause, LHS vs RHS, and candidate `SOP-25` / `SOP-27` root-cause hypothesis!
- Verify `WEIGHTS=0` (no checkpoints/binaries placed inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`).

## Step 3: Write Complete Stage-3B Benchmark Report & Compact Receipt
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_STAGE3B_BENCHMARK_RESULTS.md` (zero em dashes!) containing:
   - Exact SHA-256 of binary, `r3/MANIFEST.json`, and `STAGE3B_TIDEPOOL_RECEIPT_S23901.json`.
   - Pilot selection table (`Tidepool`, `AR`, `MDLM` selected LR multipliers & `beta2`).
   - Full head-to-head table across ALL THREE arms (`Tidepool`, Euclidean `AR`, Euclidean `MDLM`, exact `98,688` params each) at BOTH co-primary checkpoints (`wall` and `compute`):
     - `G1`: training throughput (`input sites/s`), updates completed, optimizer overhead ratio.
     - `G2`: held-out conditional BPB vs Laplace unigram baseline, hole-panel accuracies (`1, 4, 16, 32` holes), diagnostic interventions (`lambda=0`, `mu=0`, etc.).
     - `G3`: native activation `max/RMS` ratios at init and trained checkpoints vs `9x` bound AND effective-rank / participation ratio / Feng pairwise correlation.
     - `G4`: native symmetric RTN W4 G32 KL(FP32 || W4) and BPB increase across all 3 arms (+ ternary probe).
     - `G5`: adaptive relaminarization mean depth on easy vs hard windows, `%` easy exits at scan 2, `%` certified early windows, certified decode flip count (`0` required).
     - `G6`: dual-modality external-codec swap (`0` byte round-trip errors, continuous `8x8` visual MSE/PSNR, bitwise identical text logits after text -> visual -> text replay).
   - Honest overall verdict (`VERIFIED` / `PARTIAL/FRAGILE` / `FALSIFIED` per gate) and exact scientific diagnosis of every win and every surprise!
2. Write a compact `<= 12`-line receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W21_LPI239_STAGE3B_BENCHMARK.md`.
