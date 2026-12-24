# W8-C: Exploratory Writeup V7 (Single-Pass, Mistral 5 Nano — Adding W8-A Minimal-Input Cross-Model Fingerprinting + Live Glimmer Run 4 PASS)

Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V7.md` for Raz.
**Rules:** Single-pass exploratory & explanatory narrative for Raz's own understanding (NO review/verification passes, NO internal ticket/SOP/LPI/track jargon in prose — vivid, lucid, mathematically faithful writing!).

## Source Files to Read in Full First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V6.md` (baseline through W7-B — preserve its strong explanations and extend cleanly into V7!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md` (W8-A minimal unambiguous-input cross-model fingerprinting across 5 checkpoints, 3 lineages, 64 stimuli x 2 frames, 10 model pairs!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_GLIMMER_SOP13_AUDIT.md` (live Muse Glimmer 1.5 Run 4 100% PASS + pre-publish audit summary)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W8B_LXE.md` (`lxe/inference-optimization` two-way cross-pollination findings)

## Required New Updates in V7
1. **Update Ch. 1 (Live Muse Glimmer 1.5 Flagship — 100% PASS!):**
   - Update Run 4 from "running" to **100% PASS & privately staged** (`312/312` clean sweep, `4.4927 bpw`, `reload_exact = true`, `16,384`-tok KL `0.05377 nats`, **paired 12-case OCR `11/12` quantised vs `11/12` BF16 = `12/12` paired identical, `11/11` retained, zero regressions**, `124.54 Hz` NVML, `13m 28s` / `~$1.12`, `~$2.57` total across all 4 H200 runs, pre-publish audit complete and ready for public release).
2. **New Major Chapter — Minimal Unambiguous-Input Fingerprinting Across 5 Models & 3 Pretraining Lineages (`W8-A`):**
   - Explain Raz's experiment clearly: 64 super-simple unambiguous inputs (16 pure integers, 10 true vs 6 false elementary formulae, 20 monosemous nouns across elements/shapes/calendar/geography, plus 12 matched polysemous words) tested in both bare and framed (`Input: <X>`) modes across 5 models / 3 distinct pretraining lineages (10 model pairs, 7 cross-family pairs), with full string/tokenizer/permutation layer peeling.
   - Highlight EVERY concrete discovery from `SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md`:
     - The startling **7/7 sign split** between global CKA (`ΔCKA = +0.003310`, positive in `7/7` cross-family pairs!) vs. local neighborhood overlap (`ΔmKNN = -0.004406`, negative in `7/7`!) vs. outlier-stripped tail (`tail-16 ΔCKA = -0.001448`, negative!) and bare mode (`-0.000166`) — why naive raw CKA would have created a false bedrock of "universal MLP Platonic alignment" while the peel reveals the true split: coarse/global structure aligns while local fine-grained neighborhoods diverge across pretraining runs!
     - Exact numbers on integer number-line geometry, monosemous semantic clusters, true-vs-false formulae, monosemous vs polysemous convergence, tokenizer/string-similarity partial controls, and how per-category negative Attn-MLP opposition behaves across the 5 models!
3. **Update Forward Horizon:**
   - Note the exact `OPEN_BOUNDARY` identified by `W8-A` (causal role of signed opposition & optimizer in driving the global-vs-local split!) and the two-way inference-optimization exchange with `lxe/inference-optimization`.

Also write a tiny receipt (<=15 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W8C_V7.md` with word count, SHA-256, and sections covered.
