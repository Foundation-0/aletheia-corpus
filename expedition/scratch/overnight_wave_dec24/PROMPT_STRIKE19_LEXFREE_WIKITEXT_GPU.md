# Strike 19 (RTX 3080 GPU — Astra 6.3): Universal Lexer-Free Layer-2 Tokenization (`T_2 o MTF_Tier o T_1`) on Natural English Prose (WikiText-2) & Zero-Lexer CPython + Large-Vocab & Iso-BPB Scaling Controls

## Scientific Question (Following `Moissanite-Labs/weft#525`)
In `weft#525`, bijective inline `Tiered-MTF(8, 256) + Layer-2 BPE` saved `-0.4618 BPB` (`2.4393 -> 1.9775 BPB`, `p = 1.70e-7`) on CPython at `1.51M` parameters, and a `171k`-parameter model (`2.2197`) beat an `8.8x` larger `1.51M` flat BPE baseline (`2.4393`).

Two critical adversarial challenges remain before claiming a **modality-agnostic** Layer-2 discrete tokenization principle:
1. **Challenge A (Domain-specific lexer confound):** `weft#525` used a Python identifier boundary rule. Does a **100% lexer-free, syntax-blind, frequency-only** `T_2 o MTF_Tier(8, 256) o T_1` codec (ZERO regex keywords, ZERO AST, ZERO language rules!) work on **NATURAL ENGLISH PROSE (WikiText-2)** as well as **Zero-Lexer CPython**?
2. **Challenge B (Static BPE vocabulary size confound):** Does giving flat `L1` a **`4x` larger static BPE vocabulary** (`L1_LargeVocab`, matching whole-word / whole-identifier static merges) close the gap, or does dynamic per-document MTF + Layer-2 BPE STILL win because static global BPE cannot compress document-local Zipf entities into 3-bit `<HOT_0..7>` slots?
3. **Challenge C (Iso-BPB scaling law):** Across `171k -> 512k -> 1.51M -> 4.5M` parameters, what is the exact iso-BPB parameter/compute multiplier on BOTH WikiText-2 English prose and Zero-Lexer CPython?

## 100% Lexer-Free, Syntax-Blind Bijective Codec (`LexFree_MTF_Tier(F, K_hot=8, K_warm=256)`)
Use the EXACT SAME codec code with ZERO modality-specific branching on BOTH WikiText-2 articles and CPython files:
- **Step 1 (Universal Pre-Segmentation):** Split any raw UTF-8 document solely on minimal universal byte-class runs (e.g. contiguous UTF-8 alphanumeric runs vs single punctuation/whitespace runs — NO language keywords, NO Python rules, identical for English prose and Python code!) — OR directly over `T_1` BPE words — keeping exact lossless byte round-trip (`"".join(units) == doc`!).
- **Step 2 (Pure Frequency Closed-Class Split):** On the TRAINING split ONLY, select the top-`F` most frequent atomic units (e.g. `F = 256`, which AUTOMATICALLY selects `the`, `of`, `,`, `.`, ` `, `\n` on English prose and `def`, `:`, `(`, `)`, `    ` on Python without a single hardcoded symbol!). Every unit in `top-F` passes directly as a closed-class structural symbol; EVERY unit outside `top-F` (open-class document entities/words/names) routes through the causal per-document Move-To-Front cache (`K_hot = 8`, `K_warm = 256`, zero eviction up to 256, `<NEW> + base L1 subword tokens + <END>` on first occurrence in the document!).
- **Step 3 (Layer-2 BPE `T_2`):** Train BPE merges on the TRAINING split ONLY over closed-class + `<HOT_0..7>` tokens (never crossing `<NEW>...<END>` interiors or document boundaries).
- **HARD BIJECTIVITY INVARIANT:** Verify `decode(encode(doc)) == doc` bit-for-bit on 100% of ALL WikiText-2 articles AND 100% of ALL CPython files! Every BPB number is **exact ideal lossless bits per raw UTF-8 byte** (including `<NEW>`, `<END>`, `<WARM>` indices, length/EOF accounting) on identical raw held-out test documents!

## Local Cached Data (ZERO Internet Download Required! Use `HF_HUB_OFFLINE=1`!)
- **Natural English Prose (`WikiText-2`):** Locally cached at `$HOME/.cache/huggingface/hub/datasets--Salesforce--wikitext` (and/or `$HOME/.cache/huggingface/s49b_eval/wikitext2_{val,test}.txt` — inspect the arrow/parquet files in `datasets--Salesforce--wikitext` to load official `train` / `validation` / `test` splits cleanly, segmenting by Wikipedia article headers ` = ... = ` so MTF resets per article with ZERO leakage!).
- **Zero-Lexer CPython:** Reuse the exact deterministic CPython stdlib train/val/test split from `weft#525` (`Moissanite-Labs/weft` branch `feat/tiered-mtf-inline-layer2` or `tools/tiered-mtf-inline-layer2/` if checked out; verify exact doc counts & SHA-256).

## Clean 6-Arm Ablation Matrix + Iso-BPB Scaling Sweep (Guarded RTX 3080, Target `<= 9` Min GPU)
**Part 1 (Main 6-Arm Comparison, 5 Paired Seeds on BOTH WikiText-2 English AND Zero-Lexer CPython at `1.51M` params — plus `171k` on WikiText-2):**
1. `L1_Flat_Base`: Standard Layer-1 BPE (base vocab `V_base`, e.g., `512` or `1024`).
2. `L1_Flat_LargeVocab`: Standard Layer-1 BPE with **`4x` larger static vocabulary** (`4 * V_base`, matched total parameters — directly tests Challenge B!).
3. `L2_Entropy_Spike`: In-place residual-preserving Layer-2 entropy-spike chunking.
4. `LexFree_MTF_NoL2`: 100% lexer-free `MTF_Tier(8, 256)` inline WITHOUT Layer-2 BPE merges.
5. `LexFree_MTF_L2`: 100% lexer-free `T_2 o MTF_Tier(8, 256) o T_1` inline WITH Layer-2 BPE merges.
6. `LexFree_MTF_ShuffledNull`: Matched null with scrambled L2 merges (kills vocab-size / formatting confounds).

**Part 2 (Iso-BPB Scaling Curve, 3 Paired Seeds across `171k`, `512k`, `1.51M`, `4.5M` params on BOTH WikiText-2 AND Zero-Lexer CPython for `L1_Flat_LargeVocab` vs `LexFree_MTF_L2`):**
Measure exact BPB vs parameter count and compute exact iso-BPB parameter multiplier (interpolated cleanly on log-params; report honestly if `4.5M` L1 catches up or if the gap persists!).

## Strict Preregistered Kill Gates (Log Honest PASS or FAIL — Never Move Goalposts!)
- **Check 1 (Exact Bijectivity & Codec Compression on BOTH Modalities):** `100%` bit-exact `decode(encode(doc)) == doc` across ALL WikiText-2 articles AND ALL CPython files; report exact WikiText-2 & CPython `HOT+WARM` hit rates and compression ratios.
- **Check 2 (Natural English Prose — WikiText-2 vs BOTH Static BPE Baselines at `1.51M`, 5 seeds):** `LexFree_MTF_L2` beats BOTH `L1_Flat_Base` AND `L1_Flat_LargeVocab` on WikiText-2 held-out lossless BPB by `>= 0.02 BPB` (`p < 0.01`) AND beats `LexFree_MTF_ShuffledNull` (`p < 0.01`). (If English prose has too few per-article repeats and FAILS, report the exact hit-rate/reuse phase boundary honestly!)
- **Check 3 (Zero-Lexer CPython vs `L1_Flat_LargeVocab` at `1.51M`, 5 seeds):** 100% lexer-free `LexFree_MTF_L2` beats `L1_Flat_LargeVocab` by `>= 0.15 BPB` (`p < 0.01`) and beats `L2_Entropy_Spike` (`p < 0.01`).
- **Check 4 (Pure L2 Merging Isolation on BOTH Modalities):** `LexFree_MTF_L2` strictly beats `LexFree_MTF_NoL2` (`p < 0.05`) on BOTH WikiText-2 AND Zero-Lexer CPython.
- **Check 5 (Iso-BPB Scaling Persistence at `4.5M`):** `LexFree_MTF_L2` maintains a statistically significant BPB advantage over `L1_Flat_LargeVocab` at `4.5M` params (`3/3` seeds) on at least one modality, with exact iso-BPB multiplier reported for BOTH modalities.

## Mandatory Host Guard, Hygiene & Shipping Rules
- Wrap GPU execution in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1000 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...` with `HF_HUB_OFFLINE=1`.
- Log real NVML power/energy, flush `STAGE1_VERDICT.json` BEFORE teardown, verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` at exit.
- Run R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on codec & exact-bijectivity tests (`0` bare `assert`s, `>= 10` planted faults caught!).
- Ship clean PR to **`Moissanite-Labs/weft`** under **`tools/lexfree-mtf-layer2-scaling/`** (all GitHub CI checks passing!), `WEIGHTS=0`, `SHA256SUMS` verified, temporary clone cleanly deleted after push!
- Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` strictly on README, PR body, and tracker comment: plain-English first-principles explanation first, ZERO em dashes, ZERO internal IDs (`Strike *`, `LPI-*`, `SOP-*`, `Wave *`, `K1`-`K5`), zero `/home/<user>` paths, zero model/CLI attribution.
- Post concise update comment to **`Moissanite-Labs/quant#140`** linking the new `weft` PR and summarizing the natural-English + zero-lexer-CPython + large-vocab + `4.5M` scaling results honestly.
- Write compact summary (`<= 30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike19_lexfree_wikitext_gpu/SUMMARY_STRIKE19_GPU.md`.
