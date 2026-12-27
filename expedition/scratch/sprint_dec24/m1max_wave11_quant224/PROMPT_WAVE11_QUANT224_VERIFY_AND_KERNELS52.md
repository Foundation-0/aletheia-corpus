# Cross-Silicon Verification of Moissanite-Labs/quant#224 + Status Update on Moissanite-Labs/kernels#52

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/m1max_wave11_quant224`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`.

## Task 1: Independent Audit of `Moissanite-Labs/quant#224`
1. Clone or fetch `Moissanite-Labs/quant` PR `#224` (`014c72c` or current head) into a clean temp checkout inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/m1max_wave11_quant224/quant_pr224` (do NOT modify any existing repo checkout outside this scratch dir!).
2. Inspect the PR diff (`gh pr view 224 --repo Moissanite-Labs/quant --json title,headRefOid,files,comments` and `gh pr diff 224 --repo Moissanite-Labs/quant`).
3. Independently verify on CPU:
   - `sha256sum -c SHA256SUMS` inside the PR's artifact directory,
   - Run the PR's verification / fault-test / replay scripts across all 3 Python R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical deterministic outputs (`0` bare `assert` failures, `0` warnings),
   - Check every numerical claim in the PR summary/README against the committed JSON receipts and raw scripts (especially the `2/216` `Q15.16` BOS-token crossings on `L22` and `L35`, `84.95%` BOS energy share, `0/216` non-BOS crossings, factored `LUT4` `2.35x` FP16 / `cpu_ops=0`, `H_512+D_512` `2.19x`, `Peel2` `33.14 dB` vs `IH-4` `29.11` / `IH-4+Peel2` `35.34`, and `63/63` fault-test count),
   - Check for any host-path leaks, secrets, or documentation discrepancies.
4. Draft a concise, high-signal technical review comment in `QUANT224_REVIEW_COMMENT.md`:
   - Report our independent CPU verification verdict (`SHA256SUMS`, `3x R4` SHA-256, fault-test replay, any minor nits or blocking defects).
   - Highlight the structural significance of the `4`-token BOS-sink finding (`2/216` crossings solely on BOS, `0/216` non-BOS) and note how it connects directly to coordinate-basis outliers across model families (cross-linking our 4-family row/column crest-factor evidence below!).
   - Follow strict external prose discipline: plain, dense technical prose in British/clean style, ZERO em dashes (U+2014), ZERO `/home/` paths, ZERO internal project IDs (`EXP-*`, `SOP-*`, `Track S*`, `Wave-*`, `LPI-*`, `KG-*`, `CS-*`).
   - Because `quant#224` is a new PR thread where we have not commented yet, include the exact footer on its own final line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py QUANT224_REVIEW_COMMENT.md --dupes --strict` and iterate until **`0` failures / `0` warnings**!
   - Post the comment to `Moissanite-Labs/quant#224` using `gh pr comment 224 --repo Moissanite-Labs/quant --body-file QUANT224_REVIEW_COMMENT.md`, then fetch the live posted comment back via `gh api` and run `verify_apros_gate.py` on the live body to confirm `0/0`!

## Task 2: Post Cross-Silicon Update & Next-Step Guidance on `Moissanite-Labs/kernels#52`
1. First check existing comments on `Moissanite-Labs/kernels#52` to verify whether our footer `> Automated posting by agentic team with human oversight.` has already been posted in that thread (do NOT duplicate it if already present!).
2. Draft `KERNELS52_UPDATE_COMMENT.md` sharing our newly verified NVIDIA RTX 3080 results and concrete collaboration targets for the Apple Silicon team:
   - **Two new public Hugging Face releases LIVE** (both verified on RTX 3080 8 GiB Laptop with NVML energy telemetry and ready for Apple Silicon Metal/ANE benchmarking):
     1. `https://huggingface.co/ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4` (commit `2cbcc0370a14e324f1beb58abc16e58d0d5ba527`)
     2. `https://huggingface.co/ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4` (commit `eef099680bb95e798bbf5fe283c1c7fee7731250`: `20.173 tok/s` resident in `6,205 MiB` VRAM, `24.8x` faster and `10.5x` lower energy `3.951` vs `41.510 J/tok` than BF16 streamed `0.814 tok/s`, Chat PPL `10.1881` vs BF16 `10.5080`, `86.97%` Top-1, `KL 0.0664 nats`).
   - **Four-family coordinate-basis crest-factor law across 132 `down_proj` layers:** Mean row or column `max/RMS` predicts unrotated 4-bit quantization cliffs and `H_64` rotation recovery across all four tested architectures (`Spark-X2.6-4B`: Spearman `rho = -0.893`, `Nanbeige4.3-3B`: `-0.665`, `Qwen3.5-9B`: `-0.725`, `Gemma-4-E4B-it`: `-0.9629`, all `p <= 0.0025`), whereas global `max/RMS` fails (`+0.146` on Qwen3.5-9B, `-0.015` on Gemma-4-E4B-it) and orthogonal `H_64` preserves all singular values to `<= 3.07e-11` while erasing `+3.06` to `+5.91 dB` cliffs.
   - **Active RTX 3080 cross-silicon follow-up to your `H_64+D_64+LS3` finding:** We are currently running an RTX 3080 head-to-head and Triton fused kernel build testing why rotated `LUT4` cuts PPL drift by `33x` (`40.33` vs `42.27` against `40.27` BF16) despite `-1.44 dB` lower weight SQNR, across `Spark-X2.6-4B`, `Gemma-4-E4B-it` (`30.695 tok/s` in `2,931 MiB` VRAM with CPU-resident W8 Per-Layer Embeddings), and `Qwen3.5-9B`.
   - **Suggested high-impact Apple Silicon next priorities:**
     1. Your queued `FWHT-512+D_512` `5-trits/byte` (`1.7875 bpw`) real-weight test on `Spark-X2.6-4B`, explicitly splitting BOS vs non-BOS activations so we see whether BOS-sink isolation carries over to sub-2-bit ternary!
     2. Test whether isolating the 4 opening BOS tokens (or applying `Peel2` / higher precision only on BOS-sink steps) lets `Q15.16` ANE run `0/216` crossings with full end-to-end perplexity parity on `Spark-X2.6-4B` and `Nanbeige4.3-3B` / `Qwen3.5-9B` (`IH-4` vs rotated `LUT4`).
     3. Benchmark `ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4` and `ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4` on M1 Max Metal for true cross-silicon CUDA-vs-Metal parity tables!
   - Verify `KERNELS52_UPDATE_COMMENT.md` with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py KERNELS52_UPDATE_COMMENT.md --dupes --strict` (`0/0` PASS, ZERO em dashes, ZERO internal IDs, ZERO `/home/` paths), post via `gh issue comment 52 --repo Moissanite-Labs/kernels --body-file KERNELS52_UPDATE_COMMENT.md`, fetch live back and verify `0/0`!

## Deliverable
Write a compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/m1max_wave11_quant224/FINDINGS.md` (`<=25` lines) recording:
- `quant#224` verification result (`SHA256SUMS`, `3x R4` SHA-256, fault-test count, blocking defects count),
- Live GitHub URLs for both posted comments + live `verify_apros_gate.py` `0/0` results.
