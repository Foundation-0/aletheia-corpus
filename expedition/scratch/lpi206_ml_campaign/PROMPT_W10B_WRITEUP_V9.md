# W10-B · Single-Pass Exploratory Writeup V9 (`vibe/mistral-5-0-nano`)

You are writing **Version 9 (`EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V9.md`)** of Raz's rolling exploratory & explanatory writeup of our ML, quantization, and mechanistic interpretability breakthroughs.

## Strict Style & Scope Rules
- **Single-pass writeup for Raz's own curiosity/understanding** — NO verification loops, NO review passes, NO internal jargon dumps (`SOP-*`, `LPI-*`, `W*-*` may be briefly named as wave markers if helpful, but explain everything clearly in plain conceptual & mathematical language).
- Read:
  1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V8.md` (your direct predecessor — preserve ALL its strong narrative, clarity, and verified numbers across Ch1–Ch9, updating Ch10–Ch11 and adding a dedicated **new Chapter 10 on the W10-A Embedding-Table Bombshell & Four Honest Falsifications**!).
  2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W10A_SPECTRAL_LAPLACIAN.md` (read in full — extract exact verified numbers, verdicts, and subtle discoveries!).
  3. `scratch/lpi206_ml_campaign/RECEIPT_W10A.md` (read in full).
- **Crucial Narrative Arc to Highlight in the New Chapter 10 (The Embedding-Table Bombshell & Why Falsification Sharpens the Puzzle):**
  - Walk Raz through the dramatic twist in `W10-A`: after `W9-A` proved the confound-free `0..9` universal curve across `Qwen2.5`, `SmolLM2`, and `Hone-Muon` (`ρ = 0.906–0.937`, `R² = 0.859–0.959`), we asked the ruthless layer-peeling question: *"Wait — did the transformer layers actually BUILD this curve at inference, or was it already sitting in the static embedding table before Layer 0?"*
  - **Discovery:** The digit curve is ALREADY shared at static lookup `W_embed` BEFORE a single attention head fires (`7/7` cross-family pairs `R² = 0.8131–0.9887`, all `p = 1/501`)! The middle stack holds `0.8411–0.9589` (`14/14`, `p = 1/501`), and by the actual LM head exit the stack actually **widens/deforms** cross-family alignment down to `0.5481–0.9476`.
  - **Four Honest Falsifications (Puzzle Pieces We Stopped Forcing):**
    1. *Transformer layers are required at inference for `0..9` alignment* → **FALSIFIED** (static `W_embed` suffices on `Input: d` / `Item: d`).
    2. *Pure ordinal `0..9 ↔ a..j` share the same geometry (`R² >= 0.80`)* → **FALSIFIED** (max within-model `0.6165`, cross-family `0.6369`, `0/50 >= 0.80` even though `p = 1/501` — real correlation still leaves a huge geometric residual because letters carry vowel/consonant/lexical structure unlike digits!).
    3. *Open vs. cyclic panels cleanly split into Path-Laplacian horseshoe (`P3`) vs. Cycle (`C2/C3`)* → **FALSIFIED** as a strict law (`P3` wins `8/10` digits & `9/10` lowercase, cycles win `6/10` weekdays & `3/10` months, only `1/40` paired contrast passes nominal `0.05` and `0/40` endpoint gap tests pass; plus a hilarious certified tokenizer-artifact lesson: bare Hone Monday & Sunday both end in `"ay"`, creating wrap ratio `0` by construction!).
    4. *MLP or its negative-feedback component `q = min(0, g) a` sharpens the static curve* → **FALSIFIED** (`Off - native` is tiny and sign-inconsistent; in fact the MLP systematically *weakens* `P3`/`C2` across `10/10` lowercase and `10/10` month cells, echoing `W8-A`/`W9-A`'s `7/7` local-neighborhood drop!).
  - **What This Unlocks Next (Preview of W11-A — The Zero-Lookup Compositional Birth Test):**
    - Explain the crystal-clear next step: lock the final readout token to a **SINGLE CONSTANT TOKEN** (`"="` on arithmetic `a + b =`, `c - d =`, or `"is"` on `"After 3 is"`), making `W_embed` variance at the readout position **identically zero** (`R² = 0` by construction!). Now the transformer is FORCED to compute the latent number `k` purely via attention + MLP — letting us watch the exact layer where a universal cross-family curve is *born from scratch*, whether it rotates directly into the static `W_embed`/`W_unembed` subspace, and whether the SwiGLU negative-feedback damper `q` finally turns causally decisive when the network is actively computing rather than passively echoing!
- Keep the **Honest Ledger** at the end completely up to date (explicitly distinguishing Certified Bedrock vs. Falsified Hypotheses vs. Open Boundaries).
- Write:
  1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V9.md`
  2. `scratch/lpi206_ml_campaign/RECEIPT_W10B_V9.md` (<=12 lines: filename, `wc -w`, SHA-256, chapters covered, predecessor V8).
