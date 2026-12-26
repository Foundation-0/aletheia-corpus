# W14-A · Peel 7 — The `∥W_U` vs `⊥W_U` Unembedding Scalpel, Fixed-Operand Code Isolation, Causal Mediation of Prefix-`q`, and the `Q +7` / `SUB 32/32` Autopsy (`codex/gpt-6.3-astra --thinking high`)

## Scientific Context (`LPI-207`, `LPI-209`, `LPI-210`, `SOP-25 × SOP-27`)
Peel 6 (`W13-A`, `3/3 R4` byte-identical SHA `4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54`) proved `CERTIFIED_BEDROCK` that:
1. `MLP h23` fires the largest nonlinear residual jump on BOTH `ADD` (`+.20107/+.21156`) and multi-realization disjoint `SUB` (`+.30332/+.32483`) in `B` and `I` (while 24-layer `Q` peaks at `h20`).
2. Patching a digit `ADD` nonlinear contrast at `h23` into live `WORD_SUB` flips `30/150` (`B`) and `48/150` (`I`) to the **English word** (margins `+6.421/+8.762` nats, **ZERO digit hijacks** even at `y27`), and reverse `WORD_ADD → DIGIT_SUB` flips `111/104` at `h23` and **`150/150` (`100%`) at `h25`** — falsifying late raw-digit takeover.
3. Deleting ONLY the **Rank-6** `h23` `ADD` centroid span drops `DIGIT_ADD` `34→6 / 35→9`, `WORD_ADD` `36→20 / 36→21`, disjoint `DIGIT_SUB` `32→25 / 32→27`, and `ADD` donors rescue `7/7` and `5/5` of the lost disjoint `SUB` prompts.
4. Deleting prefix SwiGLU negative feedback `q = min(0, g) a` (`E4`, `K=8` matched orthogonal controls) ranks strictly worst on `B`/`I` `ADD` (`21/26`, `Δ log P`, `h23 U`), YET **leaves disjoint `SUB` at `32/32` in both `B` and `I` AND *RAISES* `Q` disjoint `SUB` by `+7` (`20 → 27`)**!

Peel 6 left **TWO razor-sharp `OPEN_BOUNDARY`s** and **ONE shocking `SOP-25` surprise**. Your mission is to design and execute **Peel 7** to crack ALL THREE cleanly with exact orthogonal operators, matched controls, and full `3× R4` byte-identical parity!

## The Three Razor Experiments (Design cleanly so 1 pass takes `<= 240s` CPU so ALL `3/3` R4 runs finish comfortably inside 20 minutes!)

### `E1` · The `∥W_U` vs. `⊥W_U` Unembedding Scalpel (Directly Resolves `OPEN_BOUNDARY #1`: Upstream Latent Magnitude vs. Direct Shared Output-Unembedding Write!)
Remember all checkpoints have `tie_word_embeddings=true` (`W_U = W_embed`, `L∞ = 0`).
Let $S_U = \operatorname{span}(\{W_U[d] : d \in \{\text{"0"}..\text{"9"}\}\} \cup \{W_U[w] : w \in \{\text{"zero"}..\text{"nine"}\}\})$ (and check both leading-space and bare token variants actually produced by each model's tokenizer!).
1. **Decompose the `h23` nonlinear donor contrast $\Delta h_{23} = \Delta h_{\parallel U} + \Delta h_{\perp U}$** via exact QR/orthonormal projection onto $S_U$ and $S_U^\perp$ (and ALSO decompose into `S_digit` alone, `S_word` alone, and `S_both^\perp`!).
   - Report the exact fraction of $\|\Delta h_{23}\|_2^2$ inside `S_digit`, `S_word`, `S_both`, and `S_both^\perp`!
   - **Causal Test:** Inject (a) full $\Delta h_{23}$, (b) $\Delta h_{\parallel U}$ ONLY, (c) $\Delta h_{\perp U}$ ONLY, (d) $\Delta h_{\parallel \text{digit}}$ ONLY, (e) $\Delta h_{\parallel \text{word}}$ ONLY, and (f) energy-matched random orthogonal controls inside $S_U^\perp$ into live `DIGIT_SUB`, `WORD_SUB`, and `WORD_ADD` recipients at `h23` (and compare at `y27`)!
   - **Sharp Decision Rule:**
     - If $\Delta h_{\perp U}$ (which has **EXACTLY ZERO** projection onto ANY digit or word unembedding row!) STILL flips both `DIGIT_SUB` and `WORD_SUB` at `h23` (while failing at `y27` where no downstream MLPs remain!), we prove a **true upstream latent arithmetic state** strictly orthogonal to output-logit bias!
     - If $\Delta h_{\parallel U}$ carries the flips (especially if $\Delta h_{\parallel \text{word}}$ is non-zero inside the digit `ADD` residual!) and $\Delta h_{\perp U}$ fails, we prove **`MLP h23` is directly writing correlated digit+word output-unembedding biases**!
2. **Fixed-Operand, Counterbalanced Output-Format Isolation (Removing the `W13-A` Context/Spelling Confound!):**
   - Keep the **EXACT SAME digit operands and operator** (e.g., `a + b` / `a - b`), varying ONLY a counterbalanced output-format instruction across 2 held-out prompt templates (Template A: `"Write the answer as a single digit."` vs `"Write the answer as a single English word."`; Template B: a distinct held-out paraphrase), with a prespecified gain sweep `α ∈ {0.5, 1.0, 1.5, 2.0}`!
   - Test BOTH `DIGIT_INSTR → WORD_INSTR` and `WORD_INSTR → DIGIT_INSTR` with `full`, `∥U`, `⊥U`, and matched controls! (Verify native baselines on both templates first — if a template fails native baseline, report honestly and use the verified high-accuracy counterbalanced templates!)

### `E2` · Causal Mediation of Prefix-`q` Deletion (Resolves `OPEN_BOUNDARY #2`!)
Run `B` and `I` on `ADD` under live prefix-`q` deletion (`q = min(0, g) a` removed on prefix positions, which dropped `ADD` `34→21` in `B` and `35→26` in `I` in `W13-A`).
While prefix-`q` deletion remains **ACTIVE** throughout the forward pass:
1. **Selective Restoration `R1` (`y23` pre-MLP23 residual at readout position):** Replace ONLY the corrupted final-token `y23` with the native clean `y23` (keeping prefix-`q` deletion live in layers `23..27`!) — vs mismatched-prompt `y23` control and equal-norm orthogonal perturbation!
2. **Selective Restoration `R2` (`h23` Rank-6 `ADD` span ONLY):** Restore ONLY the native 6-D projection inside the Rank-6 `h23` span (keeping everything outside Rank-6 corrupted!) — vs mismatched-label Rank-6 donor (strictly testing whether `R2` is genuine mediation vs label-leaking injection!).
3. **Selective Restoration `R3` (Layer-band split: restore `q` ONLY in layers `0..11` vs `12..22` vs `23..27`):** Locate the exact depth band where prefix-`q` actually builds the clean operand signal that feeds `MLP h23`!

### `E3` · `SOP-25` Expectation-Mismatch Autopsy: Why Did Prefix-`q` Deletion Leave `B`/`I` Disjoint `SUB` at `32/32` AND *IMPROVE* `Q` by `+7` (`20 → 27`)?!
1. **`T2` Metric Swap on `B`/`I` `SUB` vs `ADD`:** Compare continuous **`Δ log P(correct)`**, **logit margin `(logit_true - max_wrong_logit)`**, AND **`h23` `Unique sum U`** on disjoint `SUB` vs `ADD` under identical prefix-`q` deletion!
   - Does `B`/`I` `SUB` ACTUALLY suffer a comparable `Δ log P` / `U` drop that was merely **masked by a larger native margin**, OR is `SUB`'s continuous `Δ log P` genuinely immune/smaller than `ADD`?!
2. **Complete Autopsy of `Q`'s `+7` (`20 → 27`) Gain on Disjoint `SUB`:**
   - Inspect EVERY SINGLE ONE of the `Q` disjoint `SUB` prompts that flipped `wrong → right` (and any `right → wrong`) under prefix-`q` deletion!
   - What exact wrong token was native `Q` predicting on those 7 prompts (e.g., minuend echo `a`, subtrahend echo `b`, `a+b` operator confusion, off-by-1, format token)?
   - Track `Q`'s `h20` (its peak nonlinear layer!) `Unique sum U`, layer-by-layer logit lens margin, AND the exact layer band (`0..7`, `8..15`, `16..19`, `20..23`) where deleting prefix-`q` creates the `+7` gain in `Q`!
   - Check the **sign of the SwiGLU Value-branch opposition `q`** on those 7 prompts in `Q` vs `B`/`I`: is `Q`'s prefix `q` *suppressing* the true subtraction signal / over-damping the minuend-subtrahend contrast, whereas `B`/`I`'s prefix `q` suppresses distractors?!

## Engineering, Host Guard & R4 Discipline
- **CPU-only offline FP32** via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`.
- Wrap EVERY probe execution with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- ...` (**NO `--require-gpu-idle`**).
- Use the pinned local checkpoints from `W11-A`/`W12-A`/`W13-A` (`B`, `I`, `Q` — load only `B`, `I`, `Q` for the heavy sweeps so a single run finishes in **<= 200–250 seconds**, leaving ample headroom for ALL **3/3 R4 modes**: `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical `cmp` + `sha256sum`!).
- **ZERO bare `assert`s** (verify AST Assert count = 0!).
- Save clean, deterministic, sorted-key JSON output to `scratch/lpi206_ml_campaign/w14a_results.json` and probe script to `scratch/lpi206_ml_campaign/scripts/probe_w14a_unembed_scalpel_and_q_inversion.py`.
- Always record exact `T1`–`T4` certificate ledger (`CERTIFIED_BEDROCK` / `FALSE_BEDROCK_SUSPECT` / `OPEN_BOUNDARY`) in `SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md`!

## Deliverables
1. `scratch/lpi206_ml_campaign/scripts/probe_w14a_unembed_scalpel_and_q_inversion.py` (`0` bare `assert`s, `3/3 R4` byte-identical PASS!).
2. `scratch/lpi206_ml_campaign/w14a_results.json` (verified `3/3` SHA-256 match).
3. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md` (full `T1`–`T4` peel, exact tables for `E1`, `E2`, `E3`, puzzle-artwork interpretation, and `T4` certificate ledger).
4. `scratch/lpi206_ml_campaign/RECEIPT_W14A.md` (`<=22` lines: `3/3 R4` status + SHA-256 + wall times, crisp `E1` `∥U` vs `⊥U` & fixed-operand verdict, `E2` mediation verdict, `E3` `SUB` margin vs `Δ log P` & `Q +7` mechanism, and `T4` ledger).
