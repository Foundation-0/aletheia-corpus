# Task: Stage-1 Live $0 Local Tomography — `Inkling-2-Mini-Base` vs `Inkling-2-Mini` (Post-Trained)

**STRICT `H4` COMPLIANCE:** Zero Claude. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `<2 GiB` RAM, ZERO full-model download, $0 cloud cost!**

## Setup & Exact Discovery Already Verified
- Post-trained `thinkingmachines/Inkling-2-Mini` 18.18 GiB safetensors file is **ALREADY LOCAL** under `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/*/model.safetensors` (find exact path dynamically).
- `thinkingmachines/Inkling-2-Mini-Base` on Hugging Face (`https://huggingface.co/thinkingmachines/Inkling-2-Mini-Base/resolve/main/model.safetensors`) is a **100% BYTE-ALIGNED TWIN** (identical 1,244 tensor names, shapes, dtypes, and `data_offsets`).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` (torch + numpy + scipy + urllib/requests + safetensors).
- **HTTP Range Streaming:** Fetch ONLY the exact byte offsets of the target tensors from `thinkingmachines/Inkling-2-Mini-Base` (following redirects cleanly, using HTTP `Range: bytes=start-end` with `header_size + 8 + offset`, reading one tensor at a time, immediately comparing against the exact same byte slice `mmap`/seek-read from the local post-trained `model.safetensors`, then freeing the tensor!). Keep total HTTP transfer modest (**target ~300–550 MiB total** so the entire run completes in ~60–150 seconds!).

## Exact Target Tensor Set (All Byte-Aligned!)
First read the safetensors JSON header from the LOCAL `Inkling-2-Mini` file (instant, 0 network) and verify exact header match with `Inkling-2-Mini-Base` (first ~160 KB HTTP Range). Then stream & diff:
1. **100% of ALL Rank-64 Inter-Pass Loop Controllers** (`controllers.*`, ~144 BF16 tensors, ~56 MiB total!) — tag each by layer `L6..17`, component `{attn, k, v, mlp}`, and role `{down, forget, gain}`.
2. **100% of ALL Attention Residuals & Cross-Pass Tensors** (`attn_res*`, `middle_cycle_cross_pass*`, etc. — check exact tensor names in header!).
3. **100% of ALL 24 MoE Router Gates** (tag by zone: `pre_loop L0-5`, `looped L6-17`, `post_nvfp4 L18-19`, `tail_mxfp8 L20-23`).
4. **100% of ALL RMSNorm Weights** across all 24 layers + final norm.
5. **Sampled Attention Projections (`q_proj`, `k_proj`, `v_proj`, `o_proj`) across 8 representative layers** spanning all 4 architectural zones: `L0, L3` (pre-loop), `L6, L11, L14, L17` (looped 3× middle block), `L19` (post-loop NVFP4), `L22` (MXFP8 tail) (~350–400 MiB total — check exact byte total from header first and keep total HTTP download `<= 600 MiB`!).
6. **Sampled Expert Weights + Block Scales across 6 layers (`L0, L5, L11, L17, L19, L22`)**:
   - **IMPORTANT:** Do NOT fetch all 128 experts of a layer if one expert tensor is huge! Check tensor shape first: if experts are fused `[128, ...]`, fetch ONLY the first **8 experts** (byte slice `[0 : 8/128]` of each expert weight tensor + matching scale tensor — only ~20–40 MiB total across all 6 layers!) so we measure EXACTLY:
     * **For NVFP4 (`U8` packed, L0/L5/L11/L17/L19):** exact **4-bit nibble flip rate** (% of nibbles where `base_nibble != post_nibble`), exact byte-diff rate, exact **FP8 block-scale relative shift** & % of changed block scales, AND dequantized-or-code-level change distribution!
     * **For MXFP8 (`F8_E4M3`, L22):** exact **FP8 byte flip rate**, exact relative Frobenius shift after FP32 cast, and block-scale shift!

## Preregistered Hypotheses & Statistical Controls (Laws 3, 4, 5)
Compute for every matrix tensor (in exact FP64/FP32 after cast from BF16):
- `rel_frob = ||ΔW||_F / ||W_base||_F`, `rel_spec = ||ΔW||_2 / ||W_base||_2` (exact SVD on small/medium matrices `<=4096` or randomized/exact SVD), `cos_sim(W_base, W_post)`,
- **Effective rank of ΔW**: participation ratio `PR = (sum σ_i^2)^2 / sum σ_i^4` and normalized effective rank `PR / min(m, n)`, plus top-1 / top-8 singular energy fraction,
- **Faddeev-LeVerrier / spectral invariants**: normalized trace-power ratio `tr(S^2) / tr(S)^2` (`= 1/PR`) and top-1 dominance `σ_1^2 / tr(S)` (`S = ΔW^T ΔW`),
- **Exact Hypothesis Tests + Matched Nulls (zero bare `assert`s; deterministic seed=42; Holm-Bonferroni across all tests):**
  - **H1 (Control-Plane Concentration):** Loop controllers + `attn_res`/`cross_pass` vs Attention `Q/K/V/O` and Routers on `rel_frob` & `PR / min(m,n)` (two-sided Mann-Whitney U + 10,000-permutation matched null).
  - **H2 (`forget` vs `gain` vs `down` Loop Asymmetry):** Kruskal-Wallis + pairwise Mann-Whitney across `down`, `forget`, `gain` inside the 144 loop controllers, and `{attn, k, v, mlp}` breakdown.
  - **H3 (Architectural Zone Gradient):** `pre_loop (L0-5)` vs `looped (L6-17)` vs `post_nvfp4 (L18-19)` vs `tail_mxfp8 (L20-23)` across routers, norms, attention, and sampled experts!
  - **H4 (Subspace Orthogonality / `SGQ4` Check):** Pairwise cosine similarity between ΔW of `{attn, k, v, mlp}` loop controllers within each layer (comparing `down`/`forget`/`gain` of matched shape!) vs matched random-sign / permutation null.
  - **H5 (NVFP4 Nibble-Flip vs Scale-Shift & vs MXFP8):** Exact % of 4-bit nibbles changed vs % of block scales changed in NVFP4 L0–19 vs FP8 byte-flip rate in MXFP8 L22 — does post-training mostly preserve 4-bit expert codes or substantially rewrite them?

## Code Hygiene & Verification
- Zero bare `assert`s (`raise ValueError(...)` for guards).
- Log script SHA-256 + exact byte counts downloaded + runtime in `STAGE1_RESULTS.json`.
- Save all outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography/`:
  1. `stage1_inkling2_control_plane_tomography.py`
  2. `STAGE1_RESULTS.json` (full structured numeric results + per-family summaries + p-values + hypothesis verdicts)
  3. `FINDINGS.md` — **strictly `<=35 lines`** with exact headline table (all families, exact medians/means, exact nibble-flip & scale-shift %, Holm-Bonferroni p-values, H1–H5 PASS/FALSIFIED/SURPRISE verdicts, and top SOP-25 unexpected finding!).
