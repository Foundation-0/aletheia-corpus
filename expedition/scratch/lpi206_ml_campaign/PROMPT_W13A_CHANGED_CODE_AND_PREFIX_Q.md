# W13-A · LPI-210 Peel 6 · The Changed-Answer-Code Razor (`"5"` vs `"five"`), Multi-Realization `SUB`, `h23` Necessity & Prefix-`q` Multi-Seed Dissection (`codex/gpt-6.3-astra`)

## Mission (SOP-25 × SOP-27 Peel 6 — Resolving the `W12-A` `OPEN_BOUNDARY`!)
`W12-A` (`w12a_results.json`) achieved **CERTIFIED_BEDROCK** for:
- Single-layer `MLP h23` (`23/28`) birth of nonlinear `Unique sum` (`+0.20107` in `B`, `+0.21156` in `I`, both logit lenses snapping to `36/36` ADD & `7/7` SUB),
- Late cross-operator causal steering (`ADD` additive-stripped nonlinear residual injected into `SUB` flips `26/42` & `23/42` at `h23`, **`38/42` & `40/42` at `y27`** vs **`0/42` on BOTH controls**, `+3.427` / `+3.912` nats),
- Live greedy arithmetic crash under all-position `cancel_off` (`h - q`: `34→19` in `B`, `35→17` in `I`, vs `24` & `29` matched-norm orthogonal control; driven heavily by **prefix-only** removal `34→21`, `35→26`!).

`W12-A` honestly flagged **`OPEN_BOUNDARY`** on THREE razor-sharp questions:
1. **Abstract Magnitude vs. Late Answer-Token Steering:** At `h23` / `y27`, `ADD` (`2 + 3 = `) and `SUB` (`6 - 1 = `) share the **EXACT SAME output token `"5"`**! Does `v_nl(k)` represent a **code-invariant abstract magnitude `k`** OR simply a **late output-token direction for the literal digit token `"5"`**?!
2. **Necessity & Multi-Realization Subtraction:** `W12-A` only had 7 `SUB` prompts (`c - 1 = `), where `k` was confounded with minuend `c` and one-hot residuals saturated by rank, and `W12-A` tested *sufficiency* (patching) without *necessity* (ablating ONLY the `h23` low-rank nonlinear sum subspace and rescuing it)!
3. **Why Prefix `q = min(0, g) a` Crashes Arithmetic (`34→21`, `35→17`), with Multi-Seed Controls:** `W12-A` used 1 random orthogonal seed per comparison and didn't localize WHICH exact prefix token (`a`, `"+"`, `b`) and WHICH exact layer band (`early` vs `mid` vs `h23` vs `late`) requires negative attention–MLP opposition `q`!

Now execute **Peel 6** on the exact pinned checkpoints (`B` = `Qwen2.5-1.5B`, `I` = `Qwen2.5-1.5B-Instruct`, `Q` = `Qwen2.5-0.5B` — and optionally `S`/`H` on Q1 tokenization/baseline audit; focus deep causal sweeps on the arithmetic-capable models `B`, `I`, and `Q` so runtime stays clean and rock-solid under `3× R4`!) with ZERO bare asserts and guarded offline CPU FP32!

## Guardrails & Pinning
- Pin exact model hashes against `w12a_results.json` (`B`, `I`, `Q` minimum; include `S`/`H` where clean and fast).
- Strictly offline CPU FP32: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, wrapped via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" ...` (NO `--require-gpu-idle`).
- **ZERO bare `assert` statements** (`ast.Assert == 0`), **3× R4 byte-identical verification** (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Four Razor-Sharp Experiments

### E1 · Multi-Realization Disjoint Subtraction (`SUB_MULTI`, `28` Pairs across `k ∈ {2..8}` or `21` Pairs!)
Eliminate the `c - 1` minuend confound completely:
- Construct **`SUB_MULTI`**: ALL ordered pairs `(c, d)` with `c ∈ {3..9}, d ∈ {1..c-2}` (Wait: exclude `c - d = k` where `k == d` or `k == c`? Even better: test BOTH full `SUB_ALL` (`28` pairs `(c, d)` with `c ∈ {3..9}, d ∈ {1..c-1}, c-d ∈ {1..8}`) AND strict **zero-target-overlap `SUB_DISJOINT_MULTI`** where `d != c - d` (`c != 2d`) so target answer `k = c - d` NEVER appears anywhere in the prompt! That gives `24` disjoint pairs across `k = 1..8`, with multiple distinct `(c, d)` realizations per answer `k ∈ {2..7}` — e.g. `k=2`: `3-1, 5-3, 6-4, 7-5, 8-6, 9-7`; `k=3`: `4-1, 5-2, 7-4, 8-5, 9-6`; etc.!).
- Compute exact **non-saturated `Unique sum/diff` (`ΔR²` beyond one-hot `(c, d)`)** for `SUB_DISJOINT_MULTI` across EVERY layer `0..L-1` (post-Attn `y_l` and post-MLP `h_l`)!
  - **Sharp Question:** Does `SUB_DISJOINT_MULTI` ALSO ignite at the **EXACT SAME `MLP h23` (`23/28`)** in `B` and `I`?!
  - **Bidirectional Zero-Shot Nonlinear Residual Transfer (`ADD_NL ↔ SUB_MULTI_NL`):** Now BOTH `ADD` and `SUB_MULTI` have non-saturated additive-stripped nonlinear residuals! Test zero-shot decoding BOTH ways (`ADD_NL → SUB_MULTI_NL` AND `SUB_MULTI_NL → ADD_NL`) with `500` label permutations!

### E2 · The Changed-Answer-Code Razor (`"5"` vs `"five"` — Decisive Test of Abstract Magnitude vs. Output-Token Steering!)
Construct a clean **English-Word Answer Panel (`WORD_ADD` & `WORD_SUB`)** where the prompt asks for the answer **as an English word** (`two`, `three`, `four`, `five`, `six`, `seven`, `eight`, `nine` — audit exact single-token IDs for `" two".." nine"` / `"two".."nine"` across `B`, `I`, `Q` AND verify native greedy accuracy before intervening! Test 2–3 clean minimal prompt templates in a quick audit and pick the cleanest constant-final-token template with high native English-word accuracy in `B` and `I`, e.g., `"Write the answer as an English word. 2 + 3 = "` or `"In English words: 6 - 1 = "` or `"two plus three equals "` — log ALL audited templates honestly, zero cherry-picking, verifying exact constant final token ID and that the model natively emits the English word token `"five"` rather than digit `"5"`!).
- **Crucial Cross-Code Causal Patch (`ADD_DIGIT` → `WORD_SUB` / `WORD_ADD`):**
  - Extract the **digit-code `ADD` additive-stripped nonlinear residual** `Δ_digit_nl(k_tgt, k_src) = v_digit_nl(k_tgt) - v_digit_nl(k_src)` from `"a + b = "` (whose native output is the literal **digit token `"k"`**, e.g. ID `20` for `"5"`).
  - Inject `Δ_digit_nl(k_tgt, k_src)` into a **word-code prompt** (whose native output is the **English word token `"k_src_word"`**, completely different token ID!) at EVERY candidate layer across the full stack (early `h10`, mid `h15`, `h19`, `h21`, `y23`, **`h23`**, `h25`, **`y27`**!), vs `matched_orth` and `wrong_target` controls!
  - **Record THREE separate live outcome metrics at every layer:**
    1. **Code-Preserving Word Flip (`argmax == word(k_tgt)`):** Did patching digit-derived `v_nl` flip `"five" → "seven"` **IN ENGLISH WORDS**?!
    2. **Code-Breaking Digit Hijack (`argmax == digit(k_tgt)`):** Or did it hijack the output code and spit out the raw digit `"7"` instead of `"seven"`?!
    3. **Word-Simplex Log-Prob Margin (`Δ ln P(word(k_tgt)) - Δ ln P(word(k_src))`) vs Digit-Simplex Shift (`Δ ln P(digit(k_tgt)) - Δ ln P(digit(k_src))`)!**
  - **ALSO test the reverse (`WORD_NL → DIGIT_SUB`)** and **compare direct cosine between `v_digit_nl(k)` and `W_unembed[digit(k)]` vs `W_unembed[word(k)]` at every layer `h15..Exit`!**
  - **Why This Experiment Is Decisive:**
    - If `h23` flips `word(k_tgt)` cleanly (without digit hijack) AND `v_digit_nl` has low `W_unembed[digit]` alignment at `h23` while flipping words → **TRUE CODE-INVARIANT ABSTRACT MAGNITUDE MEDIATOR (`CERTIFIED_BEDROCK`)!**
    - If `h23` / `y27` hijacks into raw digit `"7"` or ONLY shifts `P(digit)` while barely shifting `P(word)` → **LATE DIGIT-TOKEN WRITE (`FALSE_BEDROCK_SUSPECT` for abstract magnitude)!**
    - If an **EARLIER layer (`h19`–`h22`)** flips words cleanly while **`y27`** hijacks into digits → **TWO-STAGE ARCHITECTURE (Abstract Magnitude Birth → Output-Code Projection)!**

### E3 · `h23` Low-Rank Nonlinear Subspace Necessity & Rescue
In `B` and `I`:
- Compute the exact low-rank orthonormal basis `U_nl` (rank `<= 7`, spanned by the `ADD` nonlinear sum centroids `v_nl(2..9)`!) at `h23` (and compare against `y23` and `y27`!).
- **Necessity Ablation:** Project out ONLY `U_nl` (`h23 ← h23 - U_nl U_nl^T h23`) on `ADD`, `SUB_DISJOINT_MULTI`, and `WORD` prompts, vs. **`K = 8` random equal-rank (`rank = dim(U_nl)`) subspaces orthogonal to `U_nl`**!
  - Does removing ONLY that `<= 7`-dimensional subspace out of `d = 1536` (`0.45%` of dimensions!) crash live `ADD` (`34/35`), `SUB_MULTI`, AND `WORD` accuracy, while random 7D projections leave accuracy ~intact?!
- **Cross-Operator Rescue:** After ablating `U_nl` at `h23` on `SUB_DISJOINT_MULTI`, add back ONLY the `ADD`-derived donor `v_nl(k_true)` (zero target info from `SUB`!) — what % of ablated `SUB_DISJOINT_MULTI` answers are rescued?!

### E4 · Prefix-`q` Multi-Seed Causal Dissection (`K = 8` Orthogonal Controls!)
Why did `prefix-only` deletion of SwiGLU negative feedback `q = min(0, g) a` crash `B`/`I` arithmetic (`34→21`, `35→26`, all-pos `19/17`)?
- In `B` and `I` (and `Q`), decompose `prefix-only` into:
  1. **Token-Role Dissection (All Layers):** Delete `q` ONLY at (a) operand `a`, (b) operator `"+"`, (c) operand `b`, (d) `"="` token, (e) final `" "` token, (f) `operands_ab` (`a` + `b`), (g) `all_positions`!
  2. **Layer-Band Dissection (All Positions):** Delete `q` ONLY in Early (`0..8`), Middle (`9..18`), Birth Band (`19..24`, incl. `h23`), and Late (`25..27`)!
  3. **Multi-Seed Matched-Norm Orthogonal Control (`K = 8` independent deterministic seeds!):** For EVERY scope/band, compare `cancel_off` against the **distribution (mean, min, max, exact rank)** of `K = 8` independent equal-norm orthogonal controls `matched_orth` (`u_orth ⊥ a`), measuring live greedy `ADD` & `SUB_MULTI` accuracy, true-digit `Δ ln P_vocab`, AND downstream **`h23` `Unique sum` collapse**!
  - **Killer Question:** Does deleting `q` on the early/middle operand positions (`a`, `b`) specifically starve **`MLP h23`** of clean operand features (collapsing `Unique sum` right at `h23`!), explaining WHY negative attention–MLP opposition is causally necessary for arithmetic?!

## Deliverables
1. `scratch/lpi206_ml_campaign/scripts/probe_w13a_changed_code_and_prefix_q.py` (`0` bare asserts, `3× R4` byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`).
2. `scratch/lpi206_ml_campaign/w13a_results.json` (byte-identical ×3 by `cmp` + `sha256sum`).
3. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W13A_CHANGED_CODE_AND_PREFIX_Q.md` — full ruthless SOP-27 Peel 6 report with `T1`–`T4` certificate ledger and exact reproduction recipe.
4. `scratch/lpi206_ml_campaign/RECEIPT_W13A.md` (`<=25` lines: 3× R4 wall times, byte-identical check, AST asserts = 0, JSON & script SHA-256, E1–E4 headline metrics & exact `T4` verdicts).
