# Strike 18 (RTX 3080 GPU — Astra 6.3): Curing Both Layer-2 Walls via Zero-Eviction Tiered-MTF + Inline Layer-2 BPE

## Background & Exact Hypothesis
Across `Moissanite-Labs/weft#518`, `#523`, and `#524` (360+ RTX 3080 fits), we mapped two exact walls blocking lossless Layer-2 discrete tokenization (`T o S o T`) on real CPython code:
1. **Wall 1 (Cache-thrashing fiber cost, `weft#524`):** Small fixed LRU (`F=16, K=16`) achieved `0.4400` macro compression and `-0.0602 BPB` macro merging gain on CPython, and crushed all baselines on scoped grammar (`0.3104` vs `0.3958` L1), but thrashed on real CPython (`23.01%` hit rate -> `1.5423 BPB` miss recovery -> `3.0579` vs L1 `2.4393`).
2. **Wall 2 (Broken `I(macro ; fiber)` mutual information):** Decoupling macro and fiber into separate models prevents the fiber predictor from seeing the surrounding macro syntax (`self.<HOT_0> = ...`). Meanwhile, `l2_entropy_spike` kept full token identity in the residual stream and beat L1 on CPython (`2.3678` vs `2.4393 BPB`).

**New Architecture Under Test (`Bijective Inline Tiered-MTF + L2 BPE`):**
Replace bounded-eviction `Alpha_LRU(16)` + separate fiber model with a **100% lossless, causal, bijective Zero-Eviction Tiered Move-To-Front (`MTF_Tier(K_hot=8, K_warm=256)`)** codec fed into a **SINGLE unified causal Transformer** (preserving 100% of `I(macro ; fiber)`!):
- Maintain a causal per-document Move-To-Front (`MTF`) list of seen identifier tokens (initialized empty at document start, zero eviction up to `K_warm=256` or unbounded with exact rank encoding):
  - **Hot hit (`rank r in 0..7`):** Emit single symbolic token `<HOT_r>` (visible to Layer-2 BPE so idioms like `for <HOT_0> in <HOT_1>:` or `self.<HOT_0> = <HOT_0>` merge into single Layer-2 macro-tokens!) and move identifier to front.
  - **Warm hit (`rank r in 8..255`):** Emit inline compact escape `<WARM>` + `<RANK_r>` (or 2-nibbles `<W_hi>`, `<W_lo>` in 16-symbol alphabet so vocab stays tiny!) — costing `<= 8` bits instead of re-spelling a 40-bit identifier — and move to front.
  - **Cold / First-ever occurrence (`not in MTF`):** Emit `<NEW>` + literal L1 identifier tokens + `<END_ID>` ONCE per document, and insert at front!
- Apply Layer-2 BPE (`T_2`) ONLY over the hot/structural tokens (never merging across `<NEW>...<END_ID>` literal interiors, preserving exact causal invertibility!).
- **EXACT BIJECTIVITY INVARIANT (HARD GATE):** `decode(encode(doc)) == doc` bit-for-bit on 100% of held-out CPython files AND 100% of held-out scoped-grammar documents! Every reported BPB is exact **lossless total bits / raw UTF-8 bytes** (`ln(2)` normalized) on identical raw held-out test documents!

## Clean 6-Arm Ablation Matrix (Matched Params, Matched GPU Compute Budget, 5 Seeds)
Reuse the clean CPython & Scoped-Grammar evaluation harness conventions from `Moissanite-Labs/weft` (`tools/alpha-lru-layer2/` on `main` or PR `#524` reference — inspect `git log` / local `weft` checkout first to ensure exact apples-to-apples corpus splits and `L1_flat` / `l2_entropy_spike` comparability!).

Run ALL 6 arms across **2 corpora (`CPython held-out`, `Scoped Co-Referential Grammar`) x 2 model scales (`~171k` and `~1.51M` params) x 5 seeds = 60 or 120 fast guarded RTX 3080 runs** (target `<= 8` minutes total GPU time!):
1. `L1_flat`: Standard Layer-1 BPE causal Transformer (exact baseline).
2. `L2_entropy_spike`: In-place residual-preserving Layer-2 entropy-spike chunking (previous CPython champion).
3. `MTF_Tier_Decoupled`: `T o MTF_Tier(8, 256) o T` with SEPARATE macro + fiber models (isolates curing Wall 1 cache thrashing alone).
4. `MTF_Tier_Inline_NoL2`: Single unified causal Transformer over inline `MTF_Tier(8, 256)` stream WITHOUT Layer-2 BPE merging (isolates Wall 2 inline MTF alone).
5. `MTF_Tier_Inline_L2`: Single unified causal Transformer over inline `T o MTF_Tier(8, 256) o T` (**BOTH** zero-eviction MTF **AND** Layer-2 BPE **AND** full `I(macro ; fiber)`!).
6. `MTF_Tier_Inline_ShuffledNull`: Matched null with fixed random bijection / misaligned L2 merges (kills vocab-size / formatting confounds).

## Strict Preregistered Kill Gates (Log Honest PASS or FAIL — Never Move Goalposts!)
- **K1 (Exact Bijectivity & Codec Compression):** `100%` bit-exact `decode(encode(doc)) == doc` on ALL train & test docs across both corpora; CPython MTF hit rate (`HOT + WARM`) `>= 70%` (curing `#524`'s `23.01%` thrashing!) and macro compression `<= 0.65`.
- **K2 (CPython Lossless BPB vs Flat L1):** `MTF_Tier_Inline_L2` beats `L1_flat` on real CPython held-out lossless BPB by `>= 0.03 BPB` at `p < 0.01` across 5 seeds at `1.51M` scale AND beats `MTF_Tier_Inline_ShuffledNull` by `>= 0.03 BPB`.
- **K3 (CPython Beat vs Previous Champion `L2_entropy_spike`):** `MTF_Tier_Inline_L2` beats `L2_entropy_spike` on real CPython lossless BPB across 5 seeds at `1.51M` scale (or honest FAIL if in-place residual chunking still dominates inline MTF!).
- **K4 (Isolate L2 Merging Gain Over Inline MTF Alone):** `MTF_Tier_Inline_L2` strictly beats `MTF_Tier_Inline_NoL2` on BOTH CPython and Scoped Grammar (proving Layer-2 BPE merging adds real value on top of inline MTF, not just MTF coding!).
- **K5 (Decoupled vs Inline `I(macro ; fiber)` Separation):** `MTF_Tier_Inline_L2` strictly beats `MTF_Tier_Decoupled` on CPython (directly measuring the mutual-information loss `I(macro ; fiber)` in bits/byte!).

## Mandatory Host Guard, Hygiene & Shipping Rules
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` wrapped in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- ...`.
- Log real NVML power/energy (`nvml_avg_power_w`, `energy_wh_run`), flush `STAGE1_VERDICT.json` BEFORE teardown, verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` at exit.
- Run R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on codec & exact-bijectivity unit tests (0 bare `assert`s, >= 5 planted codec/lossless-accounting faults caught!).
- Ship clean PR to **`Moissanite-Labs/weft`** under **`tools/tiered-mtf-inline-layer2/`** (using `tools/` so all 4/4 `weft` GitHub CI checks pass!), `WEIGHTS=0`, `SHA256SUMS` verified, fresh temporary worktree/clone cleanly deleted after push!
- Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` strictly on README, PR body, and tracker comment: plain-English first-principles explanation first, ZERO em dashes, ZERO internal IDs (`Strike *`, `LPI-*`, `SOP-*`, `Wave *`, `K1`-`K5` can be plain labels like "Check 1..5" or descriptive names, zero `/home/<user>` paths, zero model/CLI attribution).
- Post concise update comment to **`Moissanite-Labs/quant#140`** linking the new `weft` PR and summarizing the 4-act Layer-2 tokenization results honestly.
- Write compact summary (`<= 30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike18_tiered_mtf_gpu/SUMMARY_STRIKE18_GPU.md`.
