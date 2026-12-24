# W11-B · Single-Pass Exploratory Writeup V10 (`vibe/mistral-5-0-nano`)

You are writing **Version 10 (`EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V10.md`)** of Raz's rolling single-pass exploratory & explanatory writeup of our ML, quantization, and mechanistic interpretability breakthroughs.

## Strict Style & Scope Rules
- **Single-pass exploratory writeup for Raz's curiosity/understanding** — NO verification loops, NO review passes. Explain every mathematical operator and trap clearly in plain, vivid, intellectually honest prose.
- Read:
  1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V9.md` (preserve Ch1–Ch10 verbatim/cleanly!).
  2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W11A_COMPOSITIONAL_BIRTH.md` (read in full — extract exact numbers, tables, counterexamples, and T4 verdicts!).
  3. `scratch/lpi206_ml_campaign/RECEIPT_W11A.md`.
- **Add a Dedicated NEW Chapter 11: "The Zero-Lookup Trap, the Nested-Prefix Echo Mirage, and the Nonlinear Sum That Survived"** (pushing Synthesis/Preview to Chapter 12 + updated Honest Ledger!):
  - **The Setup:** After `W10-A` proved `W_embed` already held `0..9` (`R² = 0.813–0.989`), we locked the readout token to a **single constant token (`"="`)** on disjoint arithmetic (`a + b =` with `a, b >= 1` and `(k+1) - 1 =`, zero target-digit overlap!), forcing static lookup variance = **exactly `0`** (rank `0`) — AND checked `tie_word_embeddings=true` (`L∞ = 0` across all 5 checkpoints!).
  - **Trap #1 Caught — The "Nested-Prefix Echo" Mirage (Certified Finite Counterexample!):**
    - At `y_0` (first attention write, before a single MLP!), `ADD` sum centroids ALREADY matched across all `7/7` cross-family pairs at `PC3 R² = 0.724–0.979` (`p <= 2/501`)!
    - **Why 99% of papers would get fooled:** If you throw away the ENTIRE transformer and simply concatenate the two static operand rows `[W_embed[a], W_embed[b]]` and average by `a + b = k`, that pure **Echo baseline** hits **`R² = 0.971–0.996` (`7/7`, ALL `p = 1/501`)**! Because `a + b = k` with `a, b >= 1` forces `{a, b}` into nested prefixes `{1, ..., k-1}`, grouping operand mixtures by sum AUTOMATICALLY fabricates a cross-family curve even in a model with `0/36` accuracy!
  - **Discovery #1 — The Real Signal That Survived: Nonlinear Unique-Sum Variance & The Formatted-Boundary Phase Transition (`"=" → "= "`):**
    - On the raw `"="` boundary, Q/B/I/S predict a space `36/36` times (because natural text formats `"2 + 3 = 5"`). On the `3× R4` **Post-Hoc Whitespace Control (`"= "`)**, look at what emerges when we project out **EVERY possible additive/one-hot function of operand `a` and operand `b`** and measure ONLY the **unique nonlinear sum increment (`Unique sum`)**:
      - `H` (`Hone-Muon-125M`): `0/36` (`0%`) ADD, `0/7` SUB → `Unique sum = 0.0032` (`0.3%`), `ADD↔SUB cos = 0.0623`
      - `S` (`SmolLM2-360M`): `3/36` (`8.3%`) ADD, `0/7` SUB → `Unique sum = 0.0172` (`1.7%`), `ADD↔SUB cos = 0.1439`
      - `Q` (`Qwen2.5-0.5B`): `19/36` (`52.8%`) ADD, `1/7` SUB → `Unique sum = 0.1162` (`11.6%`), `ADD↔SUB cos = 0.1808`
      - `B` (`Qwen2.5-1.5B`): `34/36` (`94.4%`) ADD, `7/7` (`100%`) SUB → `Unique sum = 0.2997` (`30.0%`), `ADD↔SUB cos = 0.3814`
      - `I` (`Qwen2.5-1.5B-Instruct`): `35/36` (`97.2%`) ADD, `7/7` (`100%`) SUB → `Unique sum = 0.3177` (`31.8%`), `ADD↔SUB cos = 0.4291`
    - **`Unique sum` orders ALL FIVE MODELS IN EXACT LOCKSTEP WITH ARITHMETIC ACCURACY!** Moving one token forward from `"="` to `"= "` doubles `Unique sum` (`0.153 → 0.300` in `B`, `0.137 → 0.318` in `I`) and nearly triples cross-operator `ADD ↔ SUB` centered cosine (`0.148 → 0.381` in `B`, `0.137 → 0.429` in `I`) — yet static `W_unembed` cosine stays modest (`<= 0.26`), refuting any naive "direct rotation into static digit table" story!
  - **Discovery #2 — Active-Compute Causal Opposition (`cancel_off` `h - q`):**
    - Middle-window ADD negative gain is LESS negative than passive lookup in `5/5` models, YET **all-layer cumulative deletion of `q = min(0, g) a`** reduces ADD digit log-probability by **`-0.339` nats in `B` and `-0.362` nats in `I`** (`-0.260` in `Q`) — **`3×` to `6×` larger** than exact equal-length orthogonal edits (`-0.116` and `-0.061` nats!), while `S` improves slightly (`+0.005`) and `H` is near-zero (`-0.004`). Both "universal sharpening" and "universal irrelevance" are refuted!
  - **Preview of Next Peel (`W12-A`):** Track the **layer-by-layer birth of nonlinear `Unique sum` (`0.003 → 0.318`)** at the live `"= "` boundary, test **held-out cross-operator decoding & causal residual patching** (`ADD → SUB`), and run **live formatted-boundary `cancel_off` surgery** to see if deleting `q` actually breaks greedy arithmetic (`35/36`) and collapses the nonlinear sum channel!
- Update **Chapter 12 (The Full Picture & Open Frontiers)** and the **Honest Ledger (Killed / Proved / Still Open)**.
- Write:
  1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V10.md`
  2. `scratch/lpi206_ml_campaign/RECEIPT_W11B_V10.md` (<=12 lines: file, `wc -w`, SHA-256, chapters covered, predecessor V9).
