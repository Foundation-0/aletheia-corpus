# CPU-Only Prep: Nanbeige4.3-3B Architecture/License Audit + SiliKernels LOP3-mu4 / Deterministic relu2 Reference Spec

Constraints (HARD):
- STRICTLY CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU calls, ZERO `nvcc` GPU runs, ZERO Lean builds, ZERO multi-GB model weight downloads, ZERO paid cloud calls.
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/wave2_prep/`.
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES=""`) when inspecting installed `transformers`/`torch` versions.

Task A — `Nanbeige/Nanbeige4.3-3B` Metadata, License & Architecture Audit (Metadata Only — Do NOT Download Safetensors Weights):
1. Query public Hugging Face metadata for `Nanbeige/Nanbeige4.3-3B` (and check sibling `Nanbeige` repos for any `Dflash2` / DualLoop / drafter companion repos or exact upstream code): fetch `config.json`, `tokenizer_config.json`, `README.md`, `LICENSE` (or repo license field), and file list with exact byte sizes (do NOT download `.safetensors`/`.bin` weight shards).
2. Verify exact architecture details: parameter count, hidden size, layers, attention type (GQA/MHA/MLA/NoPE/RoPE), DualLoop / recurrent structure if any, native `Dflash2` / speculative drafter support, exact BF16 & W4A16 VRAM footprint on an 8 GiB RTX 3080 Laptop GPU, and whether the installed `transformers` in `$HOME/.venvs/aletheia-gpu` supports `model_type` natively or needs `trust_remote_code` / upgrade.
3. Verify exact license terms (check for redistribution/quantization/commercial rights and whether publishing a quantized derivative under `ahrazzle/...` is cleanly permitted).
4. Write `$HOME/Projects/expedition/scratch/sprint_dec24/wave2_prep/NANBEIGE43_PREP_PLAN.md` (`<=40L`) with exact GO/NO-GO verdict for Wave-2 local RTX 3080 `$0` baseline, exact disk/VRAM numbers, and exact cloud cost breakdown (only if needed beyond local RTX 3080).

Task B — Exact-Q Reference Oracle + CUDA Kernel Draft for Round 4 Build #3 (`LOP3 mu_4` 4-Bin Quadrature + Deterministic `relu2` Zero-Margin Tie Fix):
1. Read `$HOME/Projects/expedition/scratch/sprint_dec24/peer_pingpong/FINDINGS.md` (and locate the `Moissanite-Labs/kernels` PR #43 / `relu2` warp `atomicAdd` code in local scratch/checkouts) to get exact specifications for:
   - (i) `SiliKernels -> SiliSense` shadow `LOP3 mu_4` 4-bin integer quadrature kernel (exact integer parity against arbitrary-precision Python `int` oracle, zero float rounding drift, `<1%` logging overhead budget), and
   - (ii) deterministic fixed-order reduction / associative `int32` fix eliminating the zero-margin BF16 tie flip from warp `atomicAdd` in Dory's sparse `relu2` kernel (plus a standalone tie-margin diagnostic function `min_t |logit_1 - logit_2|` to inspect Dory `L4+SAM`'s `41/192` mismatches).
2. Implement clean CPU reference package inside `$HOME/Projects/expedition/scratch/sprint_dec24/wave2_prep/lop3_mu4_prep/`:
   - `ref_lop3_mu4.py` (exact `int` reference + synthetic adversarial test vectors + zero-margin BF16 tie torture tests + ZERO bare `assert`s)
   - `lop3_mu4_kernel.cu` (clean, compile-ready CUDA kernel draft for RTX 3080 SM 8.6; do NOT execute on GPU yet, CPU syntax/dry-check only if `nvcc --dryrun` or compile-only without touching GPU)
   - `verify_cpu_ref.py` verified in all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. Write concise receipt (`<=30L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/WAVE2_PREP_RECEIPT.md` summarizing Task A (`Nanbeige4.3-3B` GO/NO-GO, license, exact size/arch/VRAM) and Task B (`3x -I` exact check counts, CUDA kernel draft paths, ready-to-run RTX 3080 commands).
