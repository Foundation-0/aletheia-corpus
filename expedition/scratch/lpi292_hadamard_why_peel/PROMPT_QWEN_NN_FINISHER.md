# NN & Quantization Hadamard Why-Peel Finisher (Reusing verify_qwen_nn_peel.py)

A prior Qwen4-Max run already built `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/verify_qwen_nn_peel.py` (21.3 KB) before hitting wall-clock. Do NOT redo its math from scratch!

## Exact Steps (Budget 180s)
1. Inspect `verify_qwen_nn_peel.py` and run it under all 3 strict R4 modes (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`, using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if numpy/scipy is imported, otherwise `/usr/bin/python3`). Confirm `rc=0`, empty stderr, bit-identical stdout + SHA-256, and zero bare `assert`s (fix minor issues if any).
2. Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/DEF_ROOT_WAVE17_WHY_PEEL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md` (focusing on `SiliQuant` `H_a = H + a I`, `NeDO` `SO(3)` Gram, `S220` rotation invariance, `P537` `tr(L_ws dW G_b dW^T)`, `SGQ4`, Faddeev-LeVerrier `e_p(S)`).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/QWEN_NN_HADAMARD_PEEL.md` (clean direct technical prose, ZERO em/en dashes `—`/`–`, ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO internal tracking IDs):
   - Exact results verified by `verify_qwen_nn_peel.py` (with exact numbers & R4 stdout SHA-256).
   - **3 Genuine Exact-Operator Identities** between `LiftedConeDefect` / Two-Sided Hadamard Polarity (`k_dd`) / Cubic Gram Envelope (`tau = +/-1`) / Transpose Rigidity and neural networks (SwiGLU / `ReLU^2` / bilinear diagonal pullback `u o v = Delta^*(u x v)`, prolate outlier spike `tau -> +1` vs Hadamard rotation / `H_a = H + a I` damping, sector conditioning before quadratic lift, Kronecker/LoRA rank barrier from `SWAP_M - P x Q^T`).
   - **3 Honest Disanalogies (Law 5 Anti-Smuggling):** exact places where the math diverges (e.g., `softmax`/`exp` non-polynomiality, signed weights vs nonnegative `DNN`/`CP` cones, non-convex SGD dynamics vs exact cone duality, vertex-basis non-invariance of entrywise Hadamard products).
   - **3 Concrete, Falsifiable Unlocks + Kill Gates** for our ML / quantization (`SiliQuant`) / custom bare-metal C++ diffusion stack:
     - Unlock A: Per-layer trace-one cubic skewness `tau(S)` + `k_dd` predicting when Hadamard rotation helps vs hurts quantization.
     - Unlock B: Conditioned diagonal-tensor lift (sector gate -> Hadamard bilinear mix -> polarity control) for bare-metal C++ diffusion/MLP blocks.
     - Unlock C: Transpose-rigidity (`SWAP_M - P x Q^T`) rank-barrier test on Kronecker/LoRA adapters for cross-head routing.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/RECEIPT_QWEN_NN_PEEL.md` (STRICTLY <= 22 lines) with:
   - Exact R4 status & stdout SHA-256 of `verify_qwen_nn_peel.py`
   - 3 genuine identities (1 line each)
   - 3 honest disanalogies (1 line each)
   - 3 concrete unlocks + kill gates (1 line each)
   - SHA-256 of `verify_qwen_nn_peel.py` and `QWEN_NN_HADAMARD_PEEL.md`
5. Ensure zero `__pycache__` before exiting.
