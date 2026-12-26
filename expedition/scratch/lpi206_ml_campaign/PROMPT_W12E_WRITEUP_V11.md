# W12-E · Single-Pass Exploratory Writeup V11 (`vibe/mistral-5-0-nano`)

You are writing **Version 11 (`EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V11.md`)** of Raz's rolling single-pass exploratory & explanatory writeup of our ML, quantization, and mechanistic interpretability breakthroughs.

## Strict Style & Scope Rules
- **Single-pass exploratory writeup for Raz's curiosity/understanding** — NO verification loops, NO review passes. Keep the prose vivid, lucid, intellectually fearless, and scrupulously honest about what is proved vs. still open.
- Read:
  1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V10.md` (preserve Ch1–Ch11 cleanly, updating Glimmer release status in Ch1/Release section to **LIVE PUBLIC ON HUGGING FACE**: `https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral`!).
  2. `scratch/lpi206_ml_campaign/RECEIPT_W12B_GLIMMER_PUBLIC.md` (live HF release details: `bc6a33f67791`, `36/36` `SHA256SUMS`, upstream `meta-models/Muse-Glimmer-1.5-30B` bit-identical tokenizer `c9dbee66967b...`, anonymous HTTP 200, `siliglimmer#1` comment!) AND `scratch/lpi206_ml_campaign/RECEIPT_W12C_LXE_PR_LIVE.md` (`https://github.com/lxe/inference-optimization/pull/25` LIVE & MERGEABLE!).
  3. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W12A_NONLINEAR_SUM_AND_MEDIATION.md` (read key sections/tables & T4 certificate ledger in full!).
  4. `scratch/lpi206_ml_campaign/RECEIPT_W12A.md`.
- **Add a Dedicated NEW Chapter 12: "Layer 23 Ignites: 40/42 Cross-Operator Causal Steering, Prefix Negative-Feedback Collapse, and the Abstract-vs-Token Razor"** (moving the Full Picture Synthesis + W13-A Preview to Chapter 13 + updated Honest Ledger!):
  - **Discovery #1 — One Single MLP Layer (`h23`, layer 23/28) Births Nonlinear Arithmetic:**
    - Tracking `Unique sum` layer-by-layer at the live formatted answer boundary (`"= "`), the single biggest jump in BOTH `Qwen2.5-1.5B` (`B`) and `Qwen2.5-1.5B-Instruct` (`I`) happens inside **ONE MLP call (`y23 → h23`)**: jumping **`+0.20107` (`B`) and `+0.21156` (`I`)**, while BOTH Logit Lenses snap simultaneously to **`36/36` ADD and `7/7` SUB**! Peak `Unique sum` reaches `0.35526`/`0.36998` at `y27`, settling at `0.29967`/`0.31767` at Exit.
  - **Discovery #2 — Strictly Held-Out & Zero-Shot Cross-Operator Decoding (`P2`):**
    - Holding out BOTH operand orders `(a, b)` and `(b, a)` completely out-of-sample (20 unordered pairs, ceiling `33/36`), the additive-stripped nonlinear residual still classifies **`30/36`** in BOTH `B` and `I` (`21/36` in `Q`, `5/36` in `S`, `3/36` in `H`), refuting the "reversed-order leakage" null!
    - A decoder fit ONLY on `ADD` nonlinear residuals transfers **zero-shot to raw `SUB` (`6/7` in BOTH `B` and `I` right at `h23`, depth-adjusted `p = 1/501`)**! (And transparently note why raw `SUB` one-hot residuals saturate by rank on 7 rows, requiring multi-realization subtraction next.)
  - **Discovery #3 — Causal Cross-Operator Mediation Patching: `38/42` & `40/42` Live Flips vs `0/42` Controls (`P3`):**
    - Injecting ONLY the **addition-derived additive-stripped nonlinear sum residual `v_nl(k_tgt) - v_nl(k_src)`** into a live **SUBTRACTION** prompt (`c - 1 = `):
      - At `h15`: **`0/42`** (`B`) and **`0/42`** (`I`).
      - At **`h23`** (the exact birth MLP!): jumps from `0` to **`26/42` (`B`) and `23/42` (`I`)**!
      - At **`y27`**: **`38/42` (`90.5%`, `B`) and `40/42` (`95.2%`, `I`)** live greedy flips — while **BOTH `matched_orth` AND `wrong_target` controls score literally `0/42`**! Mean target-over-source log-prob margin: **`+3.427` nats (`B`) and `+3.912` nats (`I`)**!
  - **Discovery #4 — Live-Boundary `q`-Surgery Reveals WHERE Negative Attention–MLP Feedback Actually Matters (`P4`):**
    - Deleting `q = min(0, g) a` ONLY at the final `" "` (`33/35` vs `34/35` native) or ONLY at `"="` (`32/33`) barely dents live accuracy!
    - **Deleting `q` on the PREFIX operand positions (`prefix-only`) crashes `ADD` accuracy from `34 → 21` (`B`) and `35 → 26` (`I`)!**
    - **Deleting `q` across ALL positions crashes live greedy accuracy to `19/36` (`B`, `-15` errors) and `17/36` (`I`, `-18` errors — HALVING ACCURACY!!)** — far worse than norm-matched orthogonal edits (`24/36` `-10` and `29/36` `-6`, i.e., **3× more broken sums in `I`** than orthogonal control!!).
    - **The Big Architectural Insight:** Negative attention–MLP opposition isn't an answer-readout trick at `"="` — it is a **prefix-stage feature-hygiene controller** operating WHILE operands are read and routed so late `MLP h23` gets clean inputs!
  - **The Ruthless `T4` Open Boundary — Abstract Magnitude vs. Late Answer-Token Steering (`W13-A` Preview!):**
    - Explain why we STILL refuse to overclaim "abstract number line" yet: `h23` (`23/28`) and `y27` (`27/28`) sit near the top of the network where `ADD` and `SUB` share the **same output token `"5"`**!
    - Preview **`W13-A` (The Changed-Answer-Code Razor)**: patch `ADD`-digit (`"2 + 3 = "` → `"5"`) nonlinear residuals into **English-word prompts** (`"six minus one in words is "` → `"five"`, completely disjoint output tokens `"5"` vs `"five"`!) + multi-realization subtraction `c - d = ` (`21` pairs) + `h23` subspace necessity ablation + multi-seed (`K=8`) prefix-position `q`-dissection (`a` vs `+` vs `b`)!
- Update **Chapter 13 (Full Synthesis + W13-A Preview)** and the **Honest Ledger (Killed / Proved / Still Open)**.
- Write:
  1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V11.md`
  2. `scratch/lpi206_ml_campaign/RECEIPT_W12E_V11.md` (<=12 lines: file, `wc -w`, SHA-256, chapters covered, predecessor V10).
