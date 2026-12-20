# W8-A: Minimal Unambiguous-Input Cross-Model Activation Fingerprinting & Negative Attn-MLP Opposition Peel (LPI-210)

**Environment & Rules (STRICT):**
- CPU-only, offline: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`
- Python venv: `$HOME/.venvs/aletheia-gpu/bin/python3`
- Guard ALL Python runs via: `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- ...` (DO NOT pass `--require-gpu-idle`).
- Enforce 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical JSON output, ZERO bare `assert`s (verify via AST), deterministic seeds, exact numeric provenance.
- **TIME DISCIPLINE:** Keep total script runtime <= ~50–60s per R4 pass so all 3 passes complete with margin! Write `RECEIPT_W8A.md` (<=30 lines) immediately after JSON + report.

## Step 0 — Context & Model Inventory (Read First, Offline)
1. Inspect local notes on the fingerprinting / Platonic representation portals in `scratch/lpi206_ml_campaign/` (e.g., `REPORT_W2C*`, `REPORT_W4A*`, `REPORT_W6B*`, `REPORT_W7A*`, `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V5.md`) and `cartography/frontier_portals.md` (for `the-platonic-manifold`, `pretrain-index`, `inky`, `muat`, `2405.07987`).
2. Scan `~/.cache/huggingface/hub/` and `~/hf-releases/` for ALL compact locally cached pretrained transformers (`<= 1.6B` parameters, runnable cleanly on CPU offline in seconds). Target at least **4–6 distinct checkpoints across >= 3 pretraining lineages / optimizers**, e.g.:
   - `Qwen2.5-0.5B` (base)
   - `Qwen2.5-1.5B` (same family, 3x scale — if cached and fast!)
   - `Qwen2.5-1.5B-Instruct` (same family + post-training — if cached!)
   - `SmolLM2-360M` (different corpus, tokenizer, pretraining run)
   - `Hone-0-v2-600Cell-Muon-125M` (Muon optimizer + looped blocks + 600-cell)
   - PLUS check if any other distinct compact family (`Gemma`, `Llama`, `Pythia`, `GPT-2`, `Qwen3-0.6B`, `Olmo`, `Inkling`, etc.) is locally cached and fast (<8s)! Pick the richest fast set (aim for 4–5 models, total run <=55s).
   - Pin exact local path / snapshot hash and tokenizer identity in `w8a_results.json`.

## Step 1 — Unambiguous Minimal-Input Stimulus Battery (Strict Confound Controls)
Construct a clean, reproducible, zero-ambiguity stimulus set of `N = 64` minimal inputs across 5 controlled groups (record exact tokenization & token count per model for every item!):
1. **Pure Integers (16 items):**
   `"0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "13", "17", "42", "100", "256"`
2. **True Elementary Formulae (10 items):**
   `"1+1=2", "2+2=4", "2+3=5", "3+4=7", "5+5=10", "3*4=12", "2*3=6", "8/2=4", "7-3=4", "0+1=1"`
3. **False Elementary Formulae (6 matched controls):**
   `"1+1=3", "2+2=5", "2+3=6", "3*4=13", "8/2=5", "7-3=5"`
4. **Monosemous Unambiguous Concrete Nouns (20 items, 4 crisp semantic clusters of 5):**
   - Elements: `"hydrogen", "helium", "oxygen", "nitrogen", "calcium"`
   - Shapes: `"triangle", "square", "pentagon", "hexagon", "octagon"`
   - Calendar: `"february", "october", "november", "thursday", "wednesday"`
   - Geography: `"glacier", "volcano", "peninsula", "archipelago", "tundra"`
5. **Polysemous / Dual-Meaning Contrast Set (12 items, matched length/frequency):**
   `"bank", "bark", "bat", "crane", "light", "match", "spring", "watch", "plant", "seal", "ring", "pitcher"`

**TWO Presentation Modes (SOP-27 T2 Frame Swap!):**
- **Mode 1 (`bare`):** Raw minimal string `<X>`, extracting activations at the **final token** of `<X>` (also track whether `<X>` is 1 token vs multi-token!).
- **Mode 2 (`framed`):** Minimal uniform disambiguating anchor frame `"Input: <X>"` (so the target token is NEVER at position 0, cleanly eliminating BOS/first-position sink artifacts while staying ultra-minimal!).

## Step 2 — Coordinate-Free Cross-Model Activation Overlap Fingerprinting
For every model `M`, sample **8 matched normalized depths** (`d/L in {0.0, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875, 1.0}` — exact integer layer indices logged) PLUS full middle-layer averages. At each sampled layer, capture FP32 (geometry in FP64) at the final token of each stimulus `i = 1..64`:
- `x_i`: incoming residual
- `a_i`: fresh attention write
- `x_plus_a_i = x_i + a_i`: post-attention residual (BEFORE MLP!)
- `m_i`: MLP write `f(x_i + a_i)`
- `b_i = f(x_i)`: counterfactual MLP write WITHOUT fresh attention write `a_i`!
- `h_i = x_i + a_i + m_i`: post-block residual (AFTER MLP!)
- **Outlier-Stripped Tail Representations (`_tail`):** Remove top-4 and top-16 uncentered SVD directions of `h` across stimuli (separating the 99.8% outlier pillar from the 0.1%-energy semantic tail!).

Compute **coordinate-free cross-model overlap metrics** for EVERY model pair `(M1, M2)`:
1. **Linear CKA** (centered) and **Off-diagonal Cosine-Gram Spearman Mantel `rho`** + **Mutual k-NN (`mKNN@5`)** across all 64 stimuli AND separately within each category (`integers`, `true_formulae`, `monosemous`, `polysemous`)!
2. **Outlier Pillar vs Semantic Tail Split:** Compare cross-model overlap on **raw `h`** vs **centered `h`** vs **top-16-removed `h_tail`**! Does stripping the 99.8% outlier pillar dramatically reveal or sharpen cross-model overlap?
3. **Invariant Geometry Probes (Within Each Model + Cross-Model Correlation):**
   - **Integer Number-Line Monotonicity:** Spearman correlation between pairwise activation distance `||h_i - h_j||` (and cosine similarity) vs `|log(1+n_i) - log(1+n_j)|` and `|n_i - n_j|` across the 16 integers!
   - **Monosemous Cluster Purity (Silhouette / Within-vs-Between Cosine Gap):** Elements vs Shapes vs Calendar vs Geography separation across models!
   - **True vs False Formula Separation:** Linear probe / centroid cosine gap separating true (`1+1=2`) vs false (`1+1=3`) formulae at each depth!
   - **Monosemous vs Polysemous Convergence:** Do unambiguous monosemous nouns & integers achieve **higher cross-model CKA / Mantel `rho` / mKNN** than polysemous words (`bank`, `bat`, `crane`)?!

## Step 3 — Direct Bridge to Negative Attention-MLP Opposition (Raz's Core Hypothesis!)
For every model and every stimulus `i`:
1. **Pre-MLP vs Post-MLP Cross-Model Overlap Trajectory (`x` -> `x+a` -> `h = x+a+m`):**
   - Across middle layers of EVERY cross-family pair (especially `Qwen <-> SmolLM2`, `Qwen <-> Hone-Muon`, `SmolLM2 <-> Hone-Muon`, `Qwen-base <-> Qwen-Instruct`):
   - Compute exact `ΔCKA_attn = CKA(x+a) - CKA(x)` and **`ΔCKA_mlp = CKA(x+a+m) - CKA(x+a)`** (plus same for Mantel `rho` and `mKNN@5`, BOTH raw and `top-16` stripped!).
   - Also compute **`CKA(a_M1, a_M2)`** (cross-model overlap of attention writes alone) vs **`CKA(m_M1, m_M2)`** (cross-model overlap of MLP writes alone) vs **`CKA(m-b_M1, m-b_M2)`** (cross-model overlap of the MLP's *differential response* to attention!).
   - **Falsifiable question:** Does the MLP's negative-feedback opposition **INCREASE** cross-model alignment (erasing pretraining-specific attention artifacts toward a shared "Platonic" manifold), OR **DECREASE** cross-model alignment (injecting model-specific / vocabulary-specific corrections)?
2. **Per-Category Negative Attn-MLP Opposition Profile:**
   - Compute `cos(a_i, m_i)` and exact frozen-RMSNorm2 differential gain `g_frz(a_i) = a_i · (f_frz(x_i+a_i) - f_frz(x_i)) / ||a_i||^2` separately for `integers`, `true_formulae`, `false_formulae`, `monosemous`, and `polysemous`!
   - Do **unambiguous** inputs trigger stronger or weaker negative Attn-MLP opposition than **polysemous** inputs or **false formulae**? Does cross-model consistency of a stimulus's neighborhood correlate with its Attn-MLP opposition strength across models?!

## Step 4 — Mandatory SOP-25 x SOP-27 Layer-Peeling (`T1`–`T4` Sieve)
Explicitly test and report EVERY layer of the 4-test false-bedrock sieve:
- **`T1` (Surface / Tokenizer / String Confound Split):** Compute partial Mantel correlation between Model A and Model B Gram matrices **controlling for character-n-gram/edit similarity, string length, and token-count difference**! Plus compare `bare` vs `framed` (`Input: <X>`)!
- **`T2` (Metric / Basis / Outlier Swap):** Raw vs centered vs top-16-stripped tail; CKA vs Mantel `rho` vs `mKNN@5`; trained vs fresh/permuted-stimulus null (`p`-values via 200 deterministic permutations!).
- **`T3` (Dual / Contrast Flip):** Unambiguous vs polysemous; true vs false formulae; same-family (`Qwen0.5 <-> Qwen1.5`, `base <-> instruct`) vs cross-family (`Qwen <-> SmolLM2`) vs cross-optimizer (`AdamW <-> Hone-Muon`); pre-MLP (`x+a`) vs post-MLP (`x+a+m`).
- **`T4` (True-Bedrock Certificate or Open Boundary):** Explicitly classify each finding as `CERTIFIED_BEDROCK` or `FALSE_BEDROCK_SUSPECT` / `OPEN_BOUNDARY` with exact witnesses!

## Deliverables
1. Script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w8a_minimal_input_fingerprints.py`
2. JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w8a_results.json` (3x R4 byte-identical PASS, 0 bare asserts!)
3. Report & Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md`
4. Receipt (<=30 lines, write FIRST right after compute+report): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W8A.md`
