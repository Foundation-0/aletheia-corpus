# Strike 20 (RTX 3080 GPU — Astra 6.3): Horizon-Matched Referee Audit of `weft#526` — Separating Within-Window Symbolic Compression (`Delta_symbolic`), Layer-2 Merging (`Delta_L2`), and Beyond-Window Memory (`Delta_horizon`)

## Exact Scientific Question (Answering the Single Sharpest Referee Critique of `weft#526`)
In `Moissanite-Labs/weft#526`, 100% lexer-free `T_2 o MTF_Tier(8, 256) o T_1` beat `Static 2,048` by `-0.4238 BPB` on WikiText-2 English and `-0.5501 BPB` on CPython at `1.51M` params (`171k` beat `4.49M` static = `26.19x` params).

A sharp referee will immediately ask:
1. **Horizon Confound:** Does the `-0.42 BPB` gain come primarily from the per-document MTF table remembering words from BEYOND the Transformer's context window `L` (e.g., `L = 256` tokens vs a `1,500`-token article), OR does a **strictly window-bounded causal MTF (`Windowed_MTF(L)`)** that ONLY remembers open-class words appearing inside the EXACT SAME causal attention window `L` (evicting/forgetting anything older than the last `L` raw tokens — ZERO beyond-window information!) STILL beat `Static 2,048` and **`Static 8,192`**?!
2. **Vocab-Size Ceiling (`Static 8,192`):** Does expanding static BPE all the way to **`8,192` vocabulary** (16x base!) close the gap on WikiText-2 or CPython?
3. **10-Seed Resolution of Check 2 (`MTF_L2` vs `Shuffled` on English):** In `weft#526`, 5 seeds gave `0.0561 BPB` gain over `Shuffled` at `p = 0.0201` (just above `0.01`). With **10 paired seeds** (and `L = 256`), does `Windowed_MTF_L2` / `DocScope_MTF_L2` clear `p < 0.01` vs `Shuffled` and vs `NoL2`?

## Exact Additive 3-Way Decomposition (Zero Leakage, Bit-Exact Lossless BPB!)
Reuse the exact clean WikiText-2 (720 articles, blank-row title fix from `weft#526`!) and CPython (174 files) splits and exact lossless byte-accounting harness from `Moissanite-Labs/weft#526` (`tools/lexfree-mtf-layer2-scaling/` — clone/inspect `feat/lexfree-mtf-layer2-scaling` or PR `#526` directly!).

Implement **strictly horizon-matched `Windowed_MTF(L)`**:
- When encoding token at encoded position `t` (or raw-unit position `u`), an open-class unit `w` is eligible for `<HOT_0..7>` or `<WARM>` ONLY if its most recent prior occurrence lies within the **exact last `L_eff` tokens/bytes visible to the baseline Transformer's causal context window**! Specifically, enforce the HARD conservative bound: **chunk EVERY test document into non-overlapping independent blocks of EXACTLY `W_raw` raw bytes (or `L = 256` / `512` baseline tokens — resetting the MTF cache to EMPTY at the start of EVERY chunk!!)**!
- **STOP AND ADMIRE HOW AIRTIGHT CHUNK-RESET IS!!**
  If you reset the MTF cache to EMPTY at the start of every single `L`-token evaluation window (matching the exact evaluation window of the baseline Transformer — zero state carried across chunk boundaries!), then **IT IS MATHEMATICALLY IMPOSSIBLE** for `ChunkReset_MTF` to see even ONE single bit of history outside the baseline Transformer's attention window!!
  - Even better: compare ALL 6 arms on the **EXACT SAME chunked evaluation blocks** (and compare `ChunkReset_MTF_L2` vs `DocScope_MTF_L2` on the EXACT SAME test documents!) at **`1.51M` params**, **10 paired seeds on WikiText-2 English** and **5 paired seeds on CPython**, with `context_len = 256` (AND a `3`-seed `context_len = 512` check on WikiText-2!):

### Exact 7-Arm Matrix (`1.51M` params, matched compute & parameters, target `<= 7` min total GPU!):
1. `Static_2048`: Flat BPE vocab 2,048 (baseline from `weft#526`).
2. `Static_8192`: Flat BPE vocab **8,192** (4x larger again — ultimate static BPE control! Check both matched-total-params AND matched-non-embedding-params or note embedding share honestly!).
3. `ChunkReset_MTF_NoL2`: Strictly window-reset (`0` beyond-window memory!) lexer-free `MTF_Tier(8, 256)` WITHOUT L2 merges.
4. `ChunkReset_MTF_L2`: Strictly window-reset (`0` beyond-window memory!) lexer-free `T_2 o MTF_Tier(8, 256) o T_1` WITH L2 merges.
5. `ChunkReset_MTF_Shuffled`: Matched null on strictly window-reset stream with scrambled L2 merges.
6. `DocScope_MTF_NoL2`: Full-document lexer-free `MTF_Tier(8, 256)` WITHOUT L2 merges.
7. `DocScope_MTF_L2`: Full-document lexer-free `T_2 o MTF_Tier(8, 256) o T_1` WITH L2 merges (`weft#526`).

This gives the **EXACT 3-TERM DECOMPOSITION** on BOTH WikiText-2 English AND Zero-Lexer CPython:
- `Delta_symbolic` = `BPB(Static_2048) - BPB(ChunkReset_MTF_NoL2)` (pure within-window symbolic compression — ZERO extra memory horizon!)
- `Delta_L2_merge` = `BPB(ChunkReset_MTF_NoL2) - BPB(ChunkReset_MTF_L2)` (and `DocScope_NoL2 - DocScope_L2`) (pure Layer-2 structural merging!)
- `Delta_horizon` = `BPB(ChunkReset_MTF_L2) - BPB(DocScope_MTF_L2)` (pure beyond-window O(1) symbolic memory!)
- PLUS `Static_2048 - Static_8192` (exact static-vocab saturation check!)

## Strict Preregistered Kill Gates (Report Honest PASS or FAIL — ZERO Goalpost Moving!)
- **Check 1 (Bit-Exact Bijectivity & Zero-Leakage Chunk-Reset):** `100%` bit-exact `decode(encode(doc)) == doc` on ALL 720 WikiText-2 articles & 174 CPython files for BOTH `ChunkReset` and `DocScope`, plus explicit unit test proving changing ANY byte before chunk `k` changes ZERO encoded tokens in chunk `k` (`100%` causality & zero cross-chunk leakage!).
- **Check 2 (Within-Window Symbolic Compression Survives Zero-Extra-Horizon):** Strictly window-reset `ChunkReset_MTF_L2` beats BOTH `Static_2048` AND `Static_8192` by `>= 0.15 BPB` (`p < 0.001`) on WikiText-2 (10 seeds) AND by `>= 0.20 BPB` (`p < 0.01`) on CPython (5 seeds)!
- **Check 3 (10-Seed Statistical Confirmation of Pure L2 Merging on English):** On WikiText-2 (10 paired seeds), BOTH `ChunkReset_MTF_L2` and `DocScope_MTF_L2` beat their `NoL2` and `Shuffled` controls at `p < 0.01`!
- **Check 4 (Exact `Delta_horizon` Measurement):** Quantify `Delta_horizon = BPB(ChunkReset_MTF_L2) - BPB(DocScope_MTF_L2)` at `L = 256` and `L = 512` (WikiText-2) with paired `p`-values, showing what exact fraction of `weft#526`'s win is within-window symbolic compression vs beyond-window O(1) memory!

## Mandatory Host Guard, Hygiene & Shipping Rules
- Wrap GPU run in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...` with `HF_HUB_OFFLINE=1`.
- Log real NVML power/energy, flush `STAGE1_VERDICT.json` BEFORE teardown, verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` at exit.
- Run R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with `0` bare `assert`s and `>= 10` planted faults caught (including a planted cross-chunk horizon leak fault!).
- Ship clean PR to **`Moissanite-Labs/weft`** under **`tools/horizon-matched-mtf-audit/`** (all 13 GitHub CI checks green!), `WEIGHTS=0`, `SHA256SUMS` verified, temporary clone deleted after push!
- Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` strictly on README, PR body, and tracker comment: plain-English first-principles explanation first, ZERO em dashes, ZERO internal IDs (`Strike *`, `LPI-*`, `SOP-*`, `Wave *`, `K1`-`K4`), zero `/home/<user>` paths, zero model/CLI attribution.
- Post concise update comment to **`Moissanite-Labs/quant#140`** linking the new PR and presenting the exact 3-term decomposition table (`Delta_symbolic`, `Delta_L2`, `Delta_horizon`, `Static_8192`).
- Write compact summary (`<= 30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike20_horizon_audit_gpu/SUMMARY_STRIKE20_GPU.md`.
