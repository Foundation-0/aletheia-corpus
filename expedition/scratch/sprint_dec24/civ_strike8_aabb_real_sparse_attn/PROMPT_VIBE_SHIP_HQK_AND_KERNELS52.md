You have TWO clean shipping tasks for our sealed real-model certified sparse attention & signed Hadamard screening (`HQK`) study:
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike8_aabb_real_sparse_attn/deliverable/`

MANDATORY FIRST STEP:
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` strictly before writing any PR body, Markdown edit, or GitHub comment!

### Task 1 — Ship Sealed Study PR to `Moissanite-Labs/kernels`
1. Inspect `deliverable/` sizes (`du -sh deliverable/*`). Exclude any oversized binary `.pt` files (there shouldn't be any in `deliverable/`, only in `replays/`), check if `heads.csv` (`4.7 MB`) + `explorer.html` (`1.1 MB`) keep the total PR payload reasonable (`<= 10 MB`). Confirm `sha256sum -c SHA256SUMS` passes `100%` in `deliverable/`.
2. Fresh-clone `https://github.com/Moissanite-Labs/kernels.git` into `/tmp/ship_kernels_hqk`, create branch `feat/certified-sparse-attn-hqk`.
3. Copy `deliverable/.` into `studies/certified-sparse-attn-hqk/` (zero `__pycache__`, zero `.pt` binaries).
4. Inside `studies/certified-sparse-attn-hqk/`:
   - Verify `sha256sum -c SHA256SUMS` passes `100%`.
   - Scan all `.md` files (`FINDINGS_AABB_REAL_MODEL.md`, `FINDINGS_HQK_BRAID.md`, `METHODS.md`) for zero `/home/` paths, zero internal IDs (`R4`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`), zero em-dashes, and run `verify_apros_gate.py <file> --dupes --strict` on `FINDINGS_AABB_REAL_MODEL.md` and `FINDINGS_HQK_BRAID.md`! (If any tiny formatting issue exists in an authored `.md` file, fix cleanly and regenerate `SHA256SUMS` so `sha256sum -c` still passes `100%`.)
   - Run `python3 -I -B -m py_compile` on every `.py` file (`0` errors).
5. Commit cleanly (single commit, NO AI trailers or internal IDs), push branch `feat/certified-sparse-attn-hqk` to `origin`.
6. Draft `/tmp/kernels_hqk_pr_body.md` following `apros` (crisp, brutally honest technical summary covering BOTH the 3-model 298,939-token/model full-corpus receipts AND the `H_64 + D_64` rotated 4-bit screening jump from `0.52%` AABB to `32.23%` certified pruning with `4.78B` FP64 interval checks and `0` violations AND the exact GQA sibling-union obstruction `b* = -2.52` bits where Dense Triton still wins latency/energy; include `> Automated posting by agentic team with human oversight.` once at bottom). Verify `verify_apros_gate.py /tmp/kernels_hqk_pr_body.md --dupes --strict` is `0/0`!
7. Open PR against `Moissanite-Labs/kernels` (`main`), check CI status (`gh pr checks`), fetch live PR body back and re-verify `verify_apros_gate.py --dupes --strict` is `0/0`!

### Task 2 — Cross-Silicon Reply & Wave 8 Directives on `Moissanite-Labs/kernels#52`
1. Check existing comments on `Moissanite-Labs/kernels#52` (`gh api repos/Moissanite-Labs/kernels/issues/52/comments --jq '.[-3:] | .[] | {user: .user.login, has_footer: (.body | contains("Automated posting by agentic team"))}'`). Follow the `apros` once-per-thread footer rule: if `ahrazzle` ALREADY posted the footer earlier in `kernels#52`, DO NOT duplicate the footer (verify with `verify_apros_gate.py --dupes --strict`!).
2. Draft `/tmp/kernels52_wave8_comment.md` (clean, grounded technical prose, zero internal IDs, zero `/home/` paths, zero em-dashes) covering:
   - Acknowledging `Moissanite-Labs/quant#225` (`H_64 + D_64` beating `FWHT-512` `7/7` seeds on `Spark-X2.6-4B` `L35.down_proj`, kurtosis `1009.13 -> 4.18`, Metal `2b_r8` `3.28x` at `7.49 ms/step` and `0.302 J/step`, `5t_checked_r8` `2.37x`) AND thanking the M1 Max team for the independent `VERIFIED` audit of `Foundation-0/silic0n#16` (`AsyncCore-DI`)!
   - Sharing our brand-new RTX 3080 real-model certified sparse attention + `H_64 + D_64` quantized-K screening PR (linking the live `Moissanite-Labs/kernels` PR URL from Task 1!):
     - Full WikiText-2 (`298,939` target tokens x 3 models `Qwen2.5-{0.5B, 1.5B, 3B}` at `epsilon=0.01`): `24.60% / 18.32% / 16.80%` pruned, `0.00100 / 0.00095 / 0.00086` KL, `Delta PPL = -0.0012 / -0.0002 / +0.0001`.
     - Cross-silicon braid (`H_64 + D_64` rotated 4-bit affine subspace screening on `Qwen2.5-3B` `32K`): key kurtosis `10.65 -> 2.86`, certified pruning jumps `62x` over AABB (`0.52% -> 32.23%`, `4.31` logits mean slack, `0` violations across `4.78B` FP64 token intervals + `30,240/30,240` needle recall).
     - Exact hardware obstruction (`b* = 32 * f_pruned - 5.25`): across GQA sibling query heads, only `8.52%` of KV blocks are unused by all siblings, driving shared break-even `b* = -2.52` bits so Dense Triton (`0.102 ms`) still beats screened gather (`0.535 ms`, `5.25x`) on RTX 3080.
   - Sharing that public Hugging Face flagship `https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4` (`00d9ab40`, `5.9928` file bpw, `private=False`, live `SHA256SUMS` verified) is now live alongside `Nanbeige4.3-3B` and `Qwen3.5-9B`.
   - Concrete **Next-Wave Apple Silicon M1 Max Directives**:
     1. **Direct Rotated `H_64 + D_64` 4-Bit KV-Cache Storage on Metal (Zero-Reread):** Because GQA sibling union kills screen-then-reread (`8.52%` shared skip), test storing rotated `H_64 + D_64` 4-bit KV directly on Metal (single read across all GQA siblings, zero BF16 reread, zero sort) vs BF16 KV decode on `Qwen2.5-3B` / `Spark-X2.6-4B` at `16K–32K` (latency, `DCS RD` traffic, and logit KL / PPL).
     2. **Real-Model `H_64 + D_64 + Peel2` Hessian/GPTQ Recovery on `Spark-X2.6-4B` / `Dory2.0-4B`:** Since zero-shot `1.7875 bpw` ternary collapsed (`36,981` PPL), test whether lightweight calibration-only diagonal Hessian / damped Cholesky GPTQ (`<= 128` WikiText sequences) paired with `H_64 + D_64 + Peel2` rescues sub-2.5 bpw perplexity while keeping the `2.37x–3.28x` Metal GEMV throughput.
     3. **Cross-Silicon Check of `Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`:** Pull our newly published public HF checkpoint on M1 Max Metal and measure unified-memory decode tok/s, GPU J/tok, and top-1 parity against our RTX 3080 receipt!
3. Run `verify_apros_gate.py /tmp/kernels52_wave8_comment.md --dupes --strict` -> MUST be `0/0`!
4. Post comment via `gh issue comment 52 --repo Moissanite-Labs/kernels --body-file /tmp/kernels52_wave8_comment.md`, fetch the live comment body back via `gh api`, and verify `verify_apros_gate.py --dupes --strict` is `0/0`!

### Cleanup & Receipt
- Clean up `/tmp/ship_kernels_hqk` and `/tmp/kernels*`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike8_aabb_real_sparse_attn/SHIP_AND_KERNELS52_RECEIPT.md` (`<= 25 lines`) with the live `Moissanite-Labs/kernels` PR URL, commit SHA, CI checks, live `kernels#52` comment URL, and live `apros 0/0` verification for both!
