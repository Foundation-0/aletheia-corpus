SINGLE agent; 0 workflow tools.

# SOP-25 x SOP-27 Recursive Why-Peel & False-Bedrock Sieve: Decode-Fiber Invariance & Lineage Veto

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` and inspect the two verified scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/inbound_upgrades/` plus the pinned source files `scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/{lut4.py,runtime.py}`.

## Mandatory Protocol (SOP-25 Expectation-Mismatch Inversion + SOP-27 Recursive Why-Peel + T1-T4 Sieve)

Peel ALL THREE surprises/defects discovered in `INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` layer by layer down to certified mathematical/systems bedrock using the 4-Test False-Bedrock Sieve:
- **T1 (Prototype/Bug vs Structure Split)**
- **T2 (Basis/Metric/Representation Swap)**
- **T3 (Dual/Quotient/Inversion Flip)**
- **T4 (Explicit True-Bedrock Certificate — OR tag `FALSE_BEDROCK_SUSPECT` if uncertified)**

### Surprise 1: Fused PTX LUT-Omission Defect (`207/64`, 16/16 relabeled outputs wrong)
1. Inspect `runtime.py` and the pinned PTX kernel in `gpu_strike20_gauss_seidel_deconv/deliverable/` (cite exact `file:line`).
2. Peel via T1-T4:
   - Is hardcoding the default Gaussian LUT in PTX pure prototype dispatch debt (`T1`), or a genuine GPU hardware/register constraint?
   - Under `T2`/`T3` (Stage A->B bare operator): a 4-bit LUT layer is a fiber bundle over codewords `q ∈ {0..15}^n` with symmetry group `S_16` acting as `(q, L) -> (pi(q), L o pi^{-1})`. Why does omitting `L` from the PTX argument list break `S_16` fiber invariance AND silently corrupt ANY per-projection / custom LUT model (like `LUT_per_proj` on Gemma-4)?
   - Specify the EXACT minimal fail-closed runtime guard (rejecting non-default LUTs on the Gaussian fastpath OR routing through a `shfl.sync.idx` / shared-mem 16-entry LUT argument) AND verify via exact `Fraction`/Python check on CPU!

### Surprise 2: Gaussian Quantizer Midpoint Tie Asymmetry (`10647/2048`, `63/64` codes fail `Q(-W) = -Q(W)`)
1. Inspect `lut4.py` quantization tie rule (`file:line`).
2. Peel via T1-T4:
   - Prove the exact T4 mathematical obstruction: for ANY symmetric even-cardinality codebook `L = -L` with `0 ∉ L` (`|L| = 16`, symmetric Gaussian quantiles `±c_0, ..., ±c_7`) and ANY single-element deterministic quantizer `Q: R -> L`, exact oddness `Q(-x) = -Q(x)` at `x = 0` requires `Q(0) = -Q(0) => Q(0) = 0 ∈ L`, contradiction!
   - Quantify the EXACT DC-bias consequence on sparse / near-zero rows (e.g. 1 outlier `±8` + 63 zeros): lower-bin tie-breaking puts ALL 63 zeros at `-c_0` (`code 7`), creating a coherent DC bias of `-63 * c_0 * s` (`||bias||_2` and exact inner product with the all-ones vector `1`!), vs:
     - **Cure A (Parity-Alternating Tie-Break):** at exact midpoint `x = 0` (or exact midpoint between `L[j]` and `L[j+1]`), break ties by coordinate parity `(i & 1)` (choosing `code 8 = +c_0` on odd indices and `code 7 = -c_0` on even indices), canceling DC bias from `63 * c_0` down to `<= 1 * c_0` while keeping `|L| = 16`! Wait: check whether parity-alternating tie-breaking restores `Q(-W) = -Q(W)` (no, at `0` index `i` still picks the same sign!) vs **Cure B (Signed-Zero / Exact-0 Codebook, 15 symmetric + 0)** vs **Cure C (Symmetric Nearest-Away/Toward-Zero — still fails at `x=0`, only fixes nonzero midpoints!)**! Test ALL THREE cures against an exact `fractions.Fraction` oracle in a small pure-Python check (`CUDA_VISIBLE_DEVICES=""`, `-I -B`) and report exact numbers!
   - Also check: under Walsh-Hadamard rotation `H`, what happens to a sparse vector with 63 zeros + 1 outlier BEFORE quantization? Does the Hadamard pre-rotation spread the outlier across all 64 coordinates (`±8/8 = ±1`), eliminating exact-zero coordinates in rotated blocks — and when DOES exact zero still occur (e.g. unrotated blocks, zero-padded rows, or Hadamard cancellations)? Verify with exact `Fraction` math!

### Surprise 3: Study-Lineage vs Corpus-Root Split (`3/3` corpus roots, `1/3` study lineages)
1. Peel via T1-T4:
   - Separate the two distinct statistical objects: (a) **corpus-root diversity** (`WikiText-2`, `GSM8K`, `ARC-Challenge` -> 3 distinct roots, whereas `wiki` & `long` are 2 windows of 1 root), vs (b) **prospective study-lineage independence** (separate preregistration, pipeline, and fresh data lock).
   - Identify the exact T4 statistical bedrock (non-exchangeability / shared selection-stopping filtration) and specify the exact minimal 2-lineage prospective protocol needed for `LFM3` v2 to clear `effective_study_lineages >= 3` cleanly.

## Mandatory Deliverable
Write a crisp, quantitative SOP-27 certificate (`<= 120` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/SOP27_WHY_PEEL_DECODE_FIBER_LINEAGE.md`
including:
- Layer-by-layer Why-Peel ladder for all 3 surprises
- Explicit `T1 / T2 / T3 / T4` verdict table (every bedrock either certified with exact proof/numbers or tagged `FALSE_BEDROCK_SUSPECT`)
- Exact `Fraction`-verified quantitative table comparing lower-bin tie vs parity-alternating tie vs exact-0 codebook vs Hadamard pre-rotation on sparse/zero-padded blocks
- Concrete, minimal action plan for our next `Moissanite-Labs/kernels` hardening PR (LUT-aware PTX dispatch guard + decode-fiber invariance test suite).
