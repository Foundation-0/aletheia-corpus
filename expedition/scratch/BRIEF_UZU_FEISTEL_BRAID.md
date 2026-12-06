# Brief: `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` — LUT-Free Feistel Trellis × `Had.16.3` × `EKA-1` Weight-Space Braid (`uzu-feistel-braid`)

## Mission (SOP-12 Auto-Dispatch + Devin `fusion` Pre-Reset Sprint)
Execute Stage-1 exact-operator verification & cross-domain braid of **`trymirai/uzu` (`MIT`, `#1355` `MiraiS` LUT-free Feistel Trellis MoE + `|0x43004300u` BF16 bit-pack)** with **Aletheia's `SiliQuant` (`Had.16.3` / `ActGram-EF`) & `EKA-1` (`LatentMoE + MLA`)**.
Use **Devin `fusion`** (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`, GPT-6.2 Astra weight-space specialist + SWE-2.1 sidekick, weekly quota resets ~2026-12-06 02:03 CST!) and/or unlimited **`swe-2-1-high`** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (STRICT `H4` 0-Claude, `$0` GPU/API spend, `<300 MiB` local RAM — NO PyTorch, NO local GPU, NO model weight downloads!).

## Exact Technical Scope (Read `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_SYS.md` §1 for `uzu` citations)
Work cleanly inside a dedicated directory: `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` (do NOT touch `wc-opti`, `meta_wave2_synth`, `astra-ws-sprint`, or `astra-lean-sprint` workspaces).

1. **Bit-Exact Algebra & Pure-`Init` Lean `4.36.0` Certificate (`BF16BitPack.lean`):**
   - Inspect the exact `MiraiS` LUT-free Feistel hash (`0xCFCCB83F` / shift-XOR-mul bijectivity over `UInt32` or `BitVec 32`) and the `| 0x43004300u` BF16 dual-lane bit-packing trick (`uint32 -> two bfloat16` via exponent bias `128+6=134 = 0x4300` -> `f - 128.0` or exact sign/mantissa extraction).
   - Prove in **Pure-`Init` Lean `4.36.0`** (ZERO `Mathlib`, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`, verified with `leanchecker --fresh`):
     - (a) Bijectivity / invertibility (or exact collision/uniformity bound) of the Feistel round permutation on `BitVec`.
     - (b) Exact IEEE-754 BF16 value theorem for the `| 0x43004300u` dual-lane integer-to-BF16 decode trick (characterizing the exact integer domain where `bf16_to_rat(x | 0x4300) - 128 = x` with ZERO rounding error, plus the exact boundary where rounding/overflow breaks!).
     - (c) Exact orthogonality/norm-preservation of `Had.16.3` (scaled integer Walsh-Hadamard `H_16 * H_16^T = 16 I`) composed with the integer Trellis codebook lattice!
2. **Zero-Shared-Code Exact Oracle + Matched-Null Empirical Stage-1 Benchmark (`stage1_feistel_had163_verify.py`):**
   - Pure Python stdlib (`int`, `fractions.Fraction`, `struct`, `math`, `random`) + optional lightweight C11 `-O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` micro-kernel (`<=300 MiB` RAM, 0 PyTorch, 0 GPU).
   - Compare **4 arms** on synthetic heavy-tailed & correlated low-rank + outlier weight matrices (matched to `EKA-1` LatentMoE / `Qwen` gate-up-down & outlier channel regimes, multi-seed out-of-sample, plus matched Gaussian null):
     - Arm A: Uniform RTN baseline (matched bpw, e.g. 2-bit / 3-bit / 4-bit)
     - Arm B: Pure `MiraiS` LUT-free Feistel Trellis (unrotated)
     - Arm C: Pure `Had.16.3` + scalar RTN (no Trellis)
     - Arm D (**BRAID**): `Had.16.3` (and `ActGram-EF` diagonal preconditioning) + LUT-free Feistel Trellis (`2-bit` / `3-bit` / `4-bit`)
   - Measure: exact SQNR (dB), max-abs / outlier tail error, effective codebook entropy / LUT-free throughput (C11 `ns/weight`), AND **destructive-interference check (`SOP-22b`)**: explicitly test whether `Had.16.3` destroys sparse/structured MoE router/expert sparsity or improves Trellis Viterbi/greedy quantization MSE across outlier vs Gaussian regimes!
   - Include domain-valid R5 adversarial controls (wrong Hadamard sign, unaligned lane shift, corrupted Feistel constant) that MUST fail closed.
3. **Preregistered Kill Gates (`STAGE1_VERDICT.json`):**
   - `KG-1`: Pure-`Init` Lean `4.36.0` `BF16BitPack.lean` compiles with `0` warnings, `#print axioms` `== []` (or `propext`/`Quot.sound` only, ZERO `sorryAx`/`Lean.ofReduceBool`), and `leanchecker --fresh RC=0`.
   - `KG-2`: `3x python3 -I -B` (plus `-I -O -B` and `-I -B -W error`, 0 bare `assert`s) determinism + C11 ASan/UBSan `RC=0` with `stderr == ""`.
   - `KG-3`: Honest empirical outcome — either `BRAID_WIN` (Arm D beats both Arm B and Arm C by `>= +0.5 dB` SQNR on heavy-tailed/outlier MoE matrices at matched bpw with `<= 1.15x` LUT-free decode overhead) OR `DESTRUCTIVE_INTERFERENCE / OBSTRUCTION` (logged honestly with exact minimal crossover threshold!).
   - `KG-4`: `audit-check` clean (`0` host path leaks, `0` `.pyc`/`ELF` left behind, `0` secrets).

## How to Invoke Devin `fusion` (`ext_worker_run.py`)
Use Devin via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (or direct `devin -p --model fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium ...` inside the study directory, strictly H4 0-Claude!) for deep algebraic design of the Feistel-Trellis × Hadamard-16.3 composition and Lean proof drafting, then verify ALL proofs and scripts independently locally!

## Deliverables & Exit (SOP-17, SOP-20)
- Study dir: `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` (`BF16BitPack.lean`, `stage1_feistel_had163_verify.py`, optional C11 micro-kernel source without committed ELF, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`).
- Receipt: `$HOME/Projects/expedition/scratch/UZU_FEISTEL_BRAID_RECEIPT.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict, exact SQNR/overhead numbers, Lean theorem count + `leanchecker --fresh RC`, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
