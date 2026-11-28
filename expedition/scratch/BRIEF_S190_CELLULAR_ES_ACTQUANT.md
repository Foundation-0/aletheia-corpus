# Brief: Track S190 (`EXP-Q88b` — Operational Unlock of `Track S188`'s `R_cell=4.72x` / `C_triad=0.4622` Weight-Cloud Geometry)

**Role:** Empirical ML & Quantization Optimization Probe (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`, Invariants 1–9 incl. Kaizen #32/#34/#35/#36/#37 preflights!).
**Model:** `gemini-4-hydrogen-xhigh` ONLY (HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` rule).
**Host Guard:** SOLE GPU/PyTorch occupant (`host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 --exec`; `<= 35 min` strict timebox; MAX 1 clean live GPU pass after `--torch-selftest` + AST/mock dry-run!).
**Workspace:** Create clean sibling directory `$HOME/Projects/expedition/track-s190-cellular-es-actquant/` (keep `track-s188-cellular-weight-clouds/` and all other tracks immutable; `WEIGHTS=0`, `ELF=0`, `PYCACHE=0` in `expedition/`).

## 1. Scientific Premise (Direct Continuation of `Track S188` `#4759`)
`Track S188` proved two exact facts on real `Qwen2.5-1.5B` & `Gemma-4-E2B` weights:
1. **Confirmed (`KG-CLOUD-1 100% PASS`):** Real weight matrices in their permutation-invariant Gram/diffusion metric exhibit **`R_cell = 4.72×`** cellular energy clustering, **`C_triad = 0.4622` (`4.29×`)** triad phase-locking, **`shell_pk = 4.02` (`2.51×`)**, and **`33.7×`** multifractality (`29/29` matrices `p < 0.01`).
2. **Obstruction (`KG-CLOUD-2 KILL`):** Isotropic weight-space MSE $\|W - \hat{W}\|_F^2$ is flat (`+0.00039 dB`) under column reordering because `A_16` `g=16` scale absorbs bulk variance.

**Track S190 tests the TWO exact operational regimes where `R_cell = 4.72×` and `C_triad = 0.4622` DO NOT cancel:**

### Experiment A — Cellular-Clustered Zero-Backprop ES (`Moissanite-Labs/silitrain` Unlock!)
- **Hypothesis:** In low-population ($P = 16$) zero-backprop ES (`0 B` backprop, identical compute budget & exact seeds!) on quantized `Qwen2.5-1.5B` (`L10..L26` / high-dim `down_proj` & `q/o_proj` — where isotropic ES previously hit low SNR on `8960`-wide `down_proj`!), sampling antithetic ES perturbations aligned with the **intrinsic spectral/cellular Gram clusters** of $W$ (block-coherent perturbations within the `R_cell=4.72×` cellular partitions, normalized to exact matched $\ell_2$ perturbation energy $\|\Delta W\|_F$!) achieves strictly higher signal-to-noise ratio and lower **held-out token-weighted NLL** (`WT2` + `GSM8K` + `Countdown`, strictly disjoint `train_es` / `held_out_eval` splits, explicit `BOS` guard!) than:
  - **Control 1:** Isotropic Rademacher/Gaussian ES (current `silitrain` baseline, identical step & forward-pass count!)
  - **Control 2:** Random-partition block-correlated ES (ablates whether the *intrinsic Gram cellular clusters* beat arbitrary random blocks of identical size!)

### Experiment B — Activation-Weighted Correlated Rounding Cancellation (`Moissanite-Labs/siliquant` Unlock!)
- **Hypothesis:** Using real calibration activations $X_{\text{cal}}$ from `Qwen2.5-1.5B` & `Gemma-4-E2B` (strictly disjoint from held-out `X_eval`!), compare real output distortion $\|(W - \hat{W}) X_{\text{eval}}\|_F^2 / \|W X_{\text{eval}}\|_F^2$ (`Output SQNR dB`) and live held-out token-weighted NLL (`WT2`) across 4 equal-`bpw` (`4.0 bpw` `A_16`) schemes:
  - **Control A:** Standard contiguous `A_16` + `Block-H4` / `Sloane Had.16.3` (zero rounding cancellation)
  - **Control B:** Random-partition correlated rounding (matched control)
  - **Treatment C:** **Gram-Cellular Correlated Error-Feedback Rounding** (within each `R_cell=4.72×` spectral cell, quantizing columns sequentially with activation-Gram error feedback so correlated rounding residuals cancel along active $X_{\text{cal}}$ directions — `+0` extra bits, `+0` extra runtime FLOPs!)

## 2. Preregistered Kill Gates (`PREREG_W22_S190_CELLULAR_ES_ACTQUANT.json`)
- **`KG-S190-A` (Cellular ES Unlock):** On `>= 3` logged RNG seeds at identical forward-pass budget & perturbation norm, Gram-Cellular ES must beat BOTH Isotropic ES AND Random-Block ES on held-out token-weighted NLL (`Delta_NLL <= -0.005` nats across `>= 2/3` benchmarks, permutation `p < 0.05`, `0 B` backprop, zero eval leakage!).
- **`KG-S190-B` (Cellular Activation-Weighted Rounding Unlock):** On held-out `X_eval`, Gram-Cellular error-feedback `A_16` rounding must achieve **`>= +0.25 dB` Output SQNR** over contiguous `A_16` (`Had.16.3`/`Block-H4`) **AND** beat Random-Block error-feedback by **`>= +0.10 dB`** at identical `bpw` and `+0` runtime FLOPs!
- **Law-4 Honesty:** If either or both fail, report exact measured deltas & exact structural obstruction honestly (`N1` negative characterization!) — zero HARKing, zero eval-set tuning!

## 3. Audit-Proof Execution & Handoff
- Enforce Kaizen #32/#34/#35/#36/#37 preflight: `3x -I` `test_s190_cpu.py`, full-scope AST + `AST_DUP_DEF`, mock verdict/report dry-run, `--torch-selftest` with isolated helper-frame teardown (`memory_allocated()==0`), equal-length byte-disjoint `cal` vs `eval` split checks, uniform token-weighted NLLs, unconditional `--check` PREREG gate math + report bijection!
- Flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` atomically BEFORE helper-scoped teardown (`nvidia-smi < 50 MiB` post-exit), `WEIGHTS=0`/`ELF=0`/`PYCACHE=0`, per-file `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`.
- Call `post_message` (`<= 10`-line `@coordinator [done]` receipt with exact `KG-S190-A`/`KG-S190-B` deltas, $p$-values, SHAs) AND `swarm_wait` in the same final turn!
