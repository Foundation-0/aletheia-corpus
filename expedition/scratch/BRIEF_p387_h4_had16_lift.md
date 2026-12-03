# Brief: `p387-h4-had16-lift` — `SOP-22` Forward-Unlock Test: `H_4 (x) Had.16.3` 64D Tensor Lift on `BW_16^int` (`EXP-P387-H4-HAD16-LIFT`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools. CPU-only (`CUDA_VISIBLE_DEVICES=""`, `<=100 MiB` RAM, zero PyTorch loads).

## Mission
Test the immediate **`SOP-22` forward-unlock** surfaced by `EXP-P387-BW16-HAD16` (`$HOME/Projects/expedition/scratch/P387_BW16_HAD16_RECEIPT.md`, READ-ONLY — do NOT touch `studies/p387_bw16_had16/` which is under blinded audit!) inside a fresh directory **`$HOME/Projects/expedition/studies/p387_h4_had16_lift/`**:
- In `EXP-P387-BW16-HAD16`, 16D `Had.16.3` hit `20.77 dB` on 4-bit heavy-tailed outliers vs `22.27 dB` for 64D `GSR-64` (`FWHT64`) — a `-1.50 dB` gap solely from 16D vs 64D block spreading!
- **Hypothesis (`Law 4: N0`):** Lifting `Had.16.3` (or unnormalized `H_16`) via the Kronecker product **`U_64 = (1/2) H_4 (x) Had.16.3`** (and exact integer unnormalized `H_4 (x) H_16 = H_64`!) preserves `0.0` BF16 orthogonality error, keeps exact `BW_16^int = 2 D_16 + RM(1,4)` 16D-block lattice invariance (on `H_4 (x) Q_16`), AND closes `>= 90%` of the `-1.50 dB` outlier SQNR gap vs `GSR-64` (`FWHT64`) while preserving `Had.16.3`'s superior covariance spectral drift stability!

## Deliverables (In `$HOME/Projects/expedition/studies/p387_h4_had16_lift/`)
1. **Pure-`Init` Lean 4.36.0 Formalization (`H4Had16Lift.lean` — `0` Mathlib, `0` `Classical.choice`/`sorryAx`):**
   - Prove Kronecker orthogonality of `H_4 (x) H_16` (`(H_4 (x) H_16)(H_4 (x) H_16)^T = 64 I_64`), dyadic norm scaling `|| (H_4 (x) H_16) x ||^2 = 64 ||x||^2`, exact equivalence to `H_64` (`FWHT64`), AND blockwise `BW_16^int = 2 D_16 + RM(1,4)` closure under `(1/4) I_4 (x) H_16` (and check whether `(1/8) H_4 (x) H_16` preserves `BW_16^int^4` or mixes parity across blocks — prove the exact algebraic obstruction or preservation honestly!).
   - Verify via `lake build` + `#print axioms` + `leanchecker --fresh`!
2. **Exact-`Q` & 5-Seed CPU Benchmark (`verify_h4_had16_lift.py`):**
   - Compare across 5 seeds on Gaussian, heavy-tailed Student-t / channel-outlier (`1%`/`5%` 10x–30x spikes, modeling real LLM activations/weights), and random-orthogonal `R5` controls at 4-bit:
     - `INT4`, `NVFP4`, `BW_16^int` (`none`), `BW_16^int + FWHT16`, `BW_16^int + Had.16.3`, `BW_16^int + GSR-64 (FWHT64)`, **`BW_16^int + (1/2) H_4 (x) Had.16.3`**, and **`BW_16^int + (1/2) H_4 (x) FWHT16`**!
   - Measure: SQNR (dB), worst-case outlier MSE, covariance spectral drift (`||Cov_q - Cov||_2 / ||Cov||_2`), `W_white` subspace cosine preservation, BF16 orthogonality error (`max |U^T U - I|`), and exact kill gate (`PROMOTE` if `H_4 (x) Had.16.3` closes `>= 90%` of the `Had.16.3 -> GSR-64` outlier SQNR gap AND beats or matches `GSR-64` on covariance spectral drift; otherwise `FALSIFIED` honestly!).
   - Pass `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) + `audit-check --lean-audit --safety-scan --include-host-hygiene` (`0` findings).
3. **Report & Receipt:**
   - Write `REPORT.md` + `results.json` in `$HOME/Projects/expedition/studies/p387_h4_had16_lift/` and receipt to `$HOME/Projects/expedition/scratch/P387_H4_HAD16_LIFT_RECEIPT.md`.
   - Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, Lean thm count + SQNR/drift gap closure + kill gate verdict + receipt SHA-256) AND `swarm_wait(since=5892)` in the same turn.
