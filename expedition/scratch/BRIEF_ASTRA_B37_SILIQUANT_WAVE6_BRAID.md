VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One clean, CI-green PR on Moissanite-Labs/siliquant (branch feat/wave6-braid-modulo-gt-thorp-kv) shipping a full destructive-interference-audited Wave-6 Braid C11 + Python sub-3-bit Joint Weight x KV quantization engine on live SmolLM2-135M (CPU-only, <900 MiB RSS, WEIGHTS=0) combining (A) PC-WSC-W + quantized-weight recalibrated k_bias, (B) GT-Thorp-192 + six-cube double-bridge / D4_24 spherical lattice codebooks, and (C) robust outlier-channel peeling (adapted from modulo/median-of-chords outlier isolation), with full 2x2x2 ablation matrix, matched nulls, strict C11 ASan/UBSan kernels, and honest destructive-interference pruning of any clashing component.
WHY_FRONTIER_ULTRA: Braiding three independently verified breakthroughs (recalibrated joint Weight x KV quantization, GT-Thorp-192 / double-bridge spherical lattice codebooks, and robust sparse-outlier peeling prior to lattice projection) on a live 30-layer LLM under strict bit-budget accounting and destructive-interference ablations requires frontier quantization geometry, exact rate-distortion accounting, and cache-efficient C11 systems engineering.
ANTI_ROTE_CONFIRMATION: Zero toy synthetic-only benchmarks and zero rote formalization; evaluated end-to-end on real live SmolLM2-135M (30 layers, real WikiText-2 tokens, matched nulls, exact sealed bpw/bpe accounting including every scale/mask/overhead bit), keeping only components that strictly improve the Pareto frontier and honestly killing any component showing destructive interference.

# Astra Ultra Build 37 (Flagship ML Convergence Braid): Joint Weight × KV × Robust Outlier Peeling × GT-Thorp-192 / Double-Bridge Lattice Engine in `Moissanite-Labs/siliquant`

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-wave6-braid`
**Git Branch:** `feat/wave6-braid-modulo-gt-thorp-kv` (clean worktree off `origin/main`)
**Receipt Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B37_SILIQUANT_WAVE6_BRAID_DEC12.md`

## Scientific Context & Objective
Three recent breakthroughs independently moved our sub-3-bit inference frontier:
1. **Joint Weight × KV Recalibration (`siliquant#154`):** Combining `PC-WSC` regularized Hessian weight quantization ($H_a = H + aI$) + `GT-Thorp-192` rotation + **quantized-weight recalibrated `k_bias`** cut live 30-layer `SmolLM2-135M` PPL by `-21.43%` (`21.42 -> 16.83`) and KL by `-52.80%` (`0.4614 -> 0.2178`).
2. **Spherical Lattice Codebooks (`incentre-lattices#121`):** `gt_thorp192_D4_24` and `gt_thorp192_cube16` beat centered Hadamard at matching bit budgets (`3 bpe` & `2.25 bpe`), and the six-cube double-bridge construction ($m=6$, $t = 217/1250$) broke past $1 - 1/\sqrt{5}$.
3. **Robust Sparse-Outlier Peeling (`optifab#34` / `transverse-interp#11`):** Isolating sparse heavy-tailed gross corruptions/outliers via robust median-of-chords / quantile-trimmed peeling BEFORE smooth/lattice projection cut error by orders of magnitude while rejecting scrambled controls.

**The Braiding Question (Strict Destructive-Interference Protocol):**
When we braid **A** (`PC-WSC` weight quant + recalibrated `k_bias`), **B** (`GT-Thorp-192` + `D4_24` / `Cube16` / six-cube double-bridge KV lattice), and **C** (**Exact-budget robust sparse-outlier peeling** — storing top-$k$ extreme KV/channel outlier residuals in compact exact-budget side slots before lattice projection so the lattice quantizer sees a bounded sub-Gaussian bulk!) on **real live 30-layer `SmolLM2-135M`** (using the locally cached model in `~/.cache/huggingface/hub` with `HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES=""`!):
- Does `A × B × C` strictly beat `A × B` (and every individual baseline: RTN, Centered KIVI, Centered Hadamard, un-peeled `GT-Thorp-192`) at **EXACT matched total effective bit budget** (counting EVERY scale, zero-point, outlier index, outlier value, and frozen bias byte!)?
- Or does component **C** (outlier-index bit overhead) or any sub-braid suffer **destructive interference** with `GT-Thorp-192` rotation (which ALREADY smears outliers across coordinates)?! Test BOTH pre-rotation outlier peeling AND post-rotation / channel-outlier peeling cleanly, and **HONESTLY KILL/REPORT** whichever clashes while shipping the winning strictly-Pareto-dominant C11 + Python engine!

## Engineering Deliverables
1. Inspect existing `siliquant` structure, CI workflows (`.github/workflows/`), and existing `PC-WSC` / `GT-Thorp` / KV benchmarks so everything integrates cleanly into a dedicated isolated study/module (e.g. `studies/wave6_joint_braid/` + C11 kernel) with ZERO merge conflicts and ZERO regressions to existing tests!
2. **Exact-$\mathbb{Q}$ Verification Oracle (`fractions.Fraction`):** Verify exact bit-budget conservation (total bits / element strictly accounting for every metadata bit), exact `GT-Thorp-192` orthogonality/determinant invariants, exact `D4_24` / double-bridge nearest-lattice decode exactness, and exact linear-RoPE `k_bias` invariance.
3. **Production C11 Kernel (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean):** Fast fused C11 implementation of the winning braided KV pack/unpack + dot-product / attention-score kernel (measuring exact throughput in `Mvec/s` and `ns/token`, `0` ULP / `< 1e-6` match vs reference, peak RSS `< 900 MiB`!).
4. **Full Live `SmolLM2-135M` 30-Layer Ablation Matrix + Matched Nulls:**
   - Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`! (Check cached `SmolLM2-135M` path cleanly; zero downloads!)
   - Evaluate full `2×2×2` / component ablation (`FP32`, `W-only`, `KV-only`, `A`, `B`, `A×B`, `A×B×C_pre`, `A×B×C_post`, plus matched **random-index outlier peeling null** and **shuffled-k_bias null**!) reporting exact sealed `bpw` / `bpe`, WikiText-2 PPL, KL divergence (nats), Top-1 agreement %, and C11 decode latency!

## Hard Engineering, Resource & Hygiene Constraints
- **Time & Resource Budget:** Target completion in **15–22 minutes**. CPU-only (`CUDA_VISIBLE_DEVICES=""`), `HF_HUB_OFFLINE=1`, **strictly `< 900 MiB` peak RSS**, `WEIGHTS=0` (NEVER commit model weights!).
- **Verification Discipline (R1–R5):** Test Python under `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s in verification logic); strict C11 + ASan/UBSan; run existing repo unit tests so CI is 100% green.
- **PR & Writing Discipline:**
  - Commit cleanly on `feat/wave6-braid-modulo-gt-thorp-kv`, push to `origin`, and open **1 clean PR** on `Moissanite-Labs/siliquant`.
  - Write PR description & docs in clean, direct technical prose (British spelling where natural, dense causal reasoning, zero hype intros, **ZERO internal IDs** like `B28`/`B30`/`B32`/`B37`/`LPI-*`/`SOP-*`/`Track S*`/`AUDIT-*`, **ZERO `[REDACTED_SECRET:unix_home_path]` host paths**, **ZERO secrets**).
- **Required Compact Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B37_SILIQUANT_WAVE6_BRAID_DEC12.md` (`<= 35` lines): exact PR URL, commit SHA, full exact-budget ablation table on live `SmolLM2-135M` (`PPL`, `KL`, `Top-1%`, exact `bpw`/`bpe`, matched nulls, destructive-interference verdict on `C_pre` vs `C_post`), C11 throughput/RSS, CI status, and bare-form takeaway.
