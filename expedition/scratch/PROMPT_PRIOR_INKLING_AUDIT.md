# Task: Excavate ALL Our Prior Work on `Inkling` / `SilInkling` / `Silqing` + Local Streaming-Diff Feasibility

Fast targeted audit (`<=90s`). **STRICT `H4`: zero Claude.**

1. **Locate ALL prior Inkling / SilInkling / Silqing / FormA / P337 / EXP-Q121 work:**
   - Search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (`cartography/`, `publish/siliquant/`, `verification/`, `scratch/`) and `[REDACTED_SECRET:unix_home_path]/Projects/` (directory listing + `rg -i "silinkling|silqing|inkling-2-mini|formA|P337|EXP-Q121"` bounded cleanly).
   - Check `gh repo list Moissanite-Labs --limit 40 --json name,url,description,pushedAt` and `gh repo list ahrazzle --limit 40 --json name,url,description,pushedAt` for any Inkling / SilInkling / Silqing / SiliQuant repo or open PRs (`gh pr list -R Moissanite-Labs/siliquant --state all --limit 30` if it exists).
   - Extract our exact prior findings on post-trained `Inkling-2-Mini` ("final form"): what did we already discover about its looped middle layers (6–17), rank-64 inter-pass loop gate, attention residuals, native NVFP4 experts vs MXFP8 last 4 layers, router sparsity, outlier channels, FormA quantization recipe, perplexity/KL, and any anomalies/walls?
2. **Check Exact Local Cache & Zero-Cost Streaming-Diff Feasibility:**
   - Inspect `~/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini*` and `models--ahrazzle--SilInkling*` / `Silqing*` (using `ls -lh` / `du -shL` — DO NOT load weights into RAM!): check whether the actual 18.18 GiB safetensors blob of `Inkling-2-Mini` is ALREADY cached locally on disk!
   - Check free disk space (`df -h [REDACTED_SECRET:unix_home_path]`).
   - Query the HF safetensors header metadata (tiny HTTP Range request `bytes=0-200000` ONLY — zero weight download!) of BOTH `thinkingmachines/Inkling-2-Mini-Base` and `thinkingmachines/Inkling-2-Mini` to verify:
     * Exact tensor count & whether all tensor names/shapes/dtypes match 1-to-1 between Base and Post-Trained (`Inkling-2-Mini`),
     * Exact byte sizes of the **non-expert core** (attention Q/K/V/O, rank-64 loop gates, attention residuals, router gates, RMSNorms, embeddings, MXFP8 last 4 layers) vs the **NVFP4 expert weights + block scales**,
     * Whether **HTTP Range-request streaming** (or downloading just the 18.18 GiB base shard if disk permits) allows **100% local $0 streaming layer-by-layer base-vs-post-trained diffing** on our 31 GiB RAM / 8 GiB VRAM machine!
3. **Update `LPI-142` context:** Append a short note to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (or update `LPI-142` in `PI_IDEAS_LEDGER.md`) noting PI's explicit link to our prior `SilInkling`/`Silqing`/`SiliQuant` dissection of post-trained `Inkling-2-Mini` for base-vs-final training-dynamics & interpretability comparison.

## Output (Required!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_inkling2_mini_base/PRIOR_WORK_AND_STREAMING_AUDIT.md` — **strictly `<=40 lines`** crisp summary:
   - All prior repos/PRs/files/tracks on `Inkling`/`SilInkling`/`Silqing` + exact prior discoveries on the final post-trained form,
   - Local disk space + whether `Inkling-2-Mini` safetensors weights are already cached,
   - Exact header diff between `Inkling-2-Mini-Base` and `Inkling-2-Mini` (tensor count, exact matching names/shapes/dtypes, total MB of non-expert core vs experts),
   - Clear **$0 Local Streaming Feasibility Verdict** (e.g., can we diff ALL non-expert tensors via HTTP range requests in <200 MB / 60 seconds right now, and/or stream all 1,244 tensors layer-by-layer locally?).
