# W19-CPP20-DSSC-STAGE2-NEURAL: Trainable Bare-Metal C++20 AVX-512 Neural Laminar-PLC-DSSC Models (Closing the Toy-to-Real Gap on Held-Out Data, LPI-230..235)

## Context
`W19-CPP20-DSSC-STAGE1` just passed `100/100` kill gates, `33/33` mutants, `0` parity diff, and `447x-757x` C++20 speedups over Python on analytical operators.
Now we close the **#1 remaining `FALSE_BEDROCK_SUSPECT` boundary** flagged in `SOP27_WHY_PEEL_W19_GRAND_BRAID.md`:
**Do the verified DSSC + Relaminarization + Hone/Verge + PLC operators actually improve a REAL trained neural network with learned weights on held-out out-of-sample test data (not hand-crafted analytical operators)?**

## Mission (Pure Bare-Metal C++20 Training + Held-Out Evaluation + Matched Nulls + Hard Kill Gates)
Build a self-contained, zero-dependency **C++20 (`g++ 16.2.1 -std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror`)** real neural training & inference engine under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage2_neural_cpp20/`

Follow Astra's golden rule from `ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md` verbatim: **train smooth neural proposals ONLY; run hard PLC latches, hysteresis, contradiction-reset interlocks, and exact projections strictly inside the synchronous inference scan cycle!**

### Experiment N1: Real Trained Bidirectional Neural Denoiser (Discrete Coupled-Constraint dLLM Task)
- **Task:** Held-out modular / coupled linear constraint sequences of length `L = 16` over `V = 8` symbols with coupled cyclic & parity constraints (`train = 2,048` instances, `test = 512` strictly disjoint held-out instances across `5` independent seeds `0..4`).
- **Real Neural Model (Trained From Scratch in C++20 with AdamW + Cosine LR):**
  - Bidirectional MLP/Mixer/Attention-style neural denoiser (`~60K-150K` real float32/float64 learned parameters, masked diffusion cross-entropy objective, trained cleanly to convergence on `train` split ONLY, zero test leakage!).
- **Inference Decode Ablation on the EXACT SAME Frozen Trained Weights (512 held-out test instances x 5 seeds, matched FLOPs/scan-tick budget `K = 16`):**
  1. **Baseline 1 (Naive Irreversible Masked Unmasking):** Standard confidence-ordered greedy unmasking.
  2. **Baseline 2 (Unhysteretic Remasking):** Allow remasking without hysteresis/dwell/priority ranking.
  3. **Baseline 3 (Shared-Head Self-Verifier):** Uses the model's own confidence head as verifier (tests `hone`/`verge` blind-verifier failure mode!).
  4. **Full Neural DSSC (Our Architecture):** Frozen neural proposal network + SNR-normalized SR-latch hysteresis (`Delta > 2*delta`, dwell `>= 2`) + independent constraint-residual / cross-channel verifier + priority-DAG contradiction-reset interlock + valve compute-skip on latched positions!
  5. **Matched Null Control (Scrambled Interlock / Random Reset):** Same reset budget applied to random positions instead of verifier-flagged conflicts (proves gains come from the exact interlock operator, not random stochastic restarts!).
- **Preregistered Stage-2 Kill Gates (Report Honestly; NEVER Lower Thresholds!):**
  - **KG-N1-1:** Full Neural DSSC reduces held-out constraint-violation rate by `>= 30%` relative to Naive Irreversible Unmasking (averaged over 5 seeds, reporting mean +/- std and exact p-value/sign count across seeds!).
  - **KG-N1-2:** Full Neural DSSC beats BOTH Unhysteretic Remasking (strictly fewer flips/chatter) AND Matched Random-Reset Null (`>= 20%` lower violations!).
  - **KG-N1-3:** Valve compute-skip skips `>= 25%` of token-step forward evaluations with exact parity vs unskipped DSSC!
  - **KG-N1-4:** End-to-end C++20 training + 5-seed held-out evaluation runs in `< 120s` wall clock on local CPU!

### Experiment N2: Real Trained Continuous Neural Velocity Field `v_theta(x, t)` (Flow-Matching Relaminarization Task)
- **Task:** Learn a continuous flow-matching velocity field mapping isotropic Gaussian turbulence (`t = 0`) to a structured multi-modal / ring-coupled manifold (`d = 16`, or coupled 2D vorticity/potential modes, `train = 4,096` pairs, `test = 1,024` strictly disjoint held-out test samples across `5` seeds `0..4`).
- **Real Neural Model (Trained From Scratch in C++20 with AdamW):**
  - Residual MLP / SwiGLU-or-SiLU velocity network `v_theta(x, t)` (`~50K-150K` real learned params) comparing TWO trained variants at **identical parameter count & training budget**:
    1. **Baseline Model (Vanilla Flow Matching):** Standard MSE flow-matching loss, linear interpolation, vanilla Euler / RK2 sampler (`NFE = 8, 16`).
    2. **Laminar-DSSC Model:** Smooth training with (a) `M3` min-jerk target path `10t^3 - 15t^4 + 6t^5` + (b) stochastic Hutchinson Jacobian curl/vorticity penalty `lambda_curl * ||(J - J^T) z||^2` (finite-difference directional JVP/VJP, zero hand-waving!), paired at inference with Honeycomb transverse velocity damper `I - beta(I - v_hat v_hat^T)` + `hone` damped projection + Reynolds-Orr step guard!
    3. **Matched Null / Negative Control:** Excessive curl/viscosity over-damping (`lambda_curl` or `beta` blown up) confirming graceful/sharp degradation as predicted by `R4`!
- **Preregistered Stage-2 Kill Gates (Report Honestly!):**
  - **KG-N2-1:** Measure held-out Wasserstein/MMSE endpoint error, trajectory straightness / curvature, empirical Jacobian curl norm `||(J - J^T) z||`, and low-NFE (`NFE = 8` vs `16`) degradation ratio across all 5 seeds.
  - **KG-N2-2:** Laminar-DSSC achieves `>= 15%` lower held-out endpoint error OR `>= 25%` lower trajectory curvature / curl at matched `NFE = 8` compared to Vanilla Flow Matching (if any metric fails or is mixed, report the exact honest numbers and diagnose WHY via SOP-25/SOP-27!).
  - **KG-N2-3:** Report exact C++20 training throughput (samples/sec, GFLOP/s estimate, working-set SRAM footprint per `LPI-235`, total wall time).

### Verification & Audit (`verify_stage2_neural.py`)
- Pure stdlib, **0 bare `assert`s**, verifies deterministic reproducibility (`2x` identical runs with fixed seeds), validates train/test disjointness (`0` overlap), computes exact multi-seed mean/std/min/max and all kill-gate verdicts, saves `stage2_audit_results.json`, and runs `3x` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on the audit script!

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage2_neural_cpp20/dssc_stage2_neural.cpp` + compiled binary `dssc_stage2_neural` (`-Wall -Wextra -Werror`, 0 diagnostics)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage2_neural_cpp20/verify_stage2_neural.py` (`0` bare asserts, `3x` R4 byte-identical audit)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE2_NEURAL.md` (honest real neural training + held-out test tables, ablations, matched nulls, negative controls, wall-clock timings, SRAM footprint, and SOP-27 diagnosis of any mixed/failed metric; ZERO em dashes!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_CPP20_DSSC_STAGE2_NEURAL.md` (strictly `<= 16` lines: compiler status, exact N1 & N2 held-out numbers across 5 seeds, kill-gate PASS/FAIL counts, wall-clock training/eval time, 3x R4 SHA-256, and file paths).

## Hard Constraints
- Zero em dashes (`\u2014`) in any file you write.
- Zero writes to `/tmp`.
- Zero bare `assert`s in Python.
- Strictly disjoint train/test splits; ZERO peeking or tuning on test seeds; report real honest numbers even if a hypothesis partially fails!
- Keep your final stdout reply concise (`<= 12` lines).
