# W14-E · Rolling Exploratory Writeup V13 (`vibe/mistral-5-0-nano` — Single-Pass, Zero Review Loops)

## PI Directive (`LPI-208` / `LPI-209` / `LPI-211`)
Single-pass, thorough, intuitive, technically exact exploratory update extending **V12 → V13** for Raz's personal reading (ZERO verification/review loops!).

## Source Materials
1. **Base narrative to extend cleanly (preserve ALL 17 chapters of V12 intact, updating opening banner + adding Chapter 18 & updated Finale + V13 Honest Ledger Addendum):**
   - `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V12.md`
2. **NEW Peel 7 Breakthrough (`W14-A`, `3/3` R4 byte-identical PASS, SHA `12c9bd8e2eda…`):**
   - `scratch/lpi206_ml_campaign/RECEIPT_W14A.md`
   - `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md`
   - Capture EVERY jaw-dropping Peel 7 discovery with complete clarity & puzzle-artwork intuition:
     1. **Superadditive `∥W_U × ⊥W_U` Synergy at `h23` (`CERTIFIED_BEDROCK`):** On Digit `ADD →` spoken `SUB`, `∥W_U` holds `26.00%` (`B`) / `25.67%` (`I`) of the vector energy; Full `h23` wins `30/150` & `48/150`, while **`∥W_U` ALONE wins `0/150` & `0/150`** AND **`⊥W_U` ALONE wins `0/150` & `0/150`**, with a continuous superadditive logit interaction `L(full) − L(∥U) − L(⊥U) = +2.818 / +3.988` nats! (And reverse strict `⊥W_U` null still steers `4/150` & `1/150` at `h23`, `0/0` at `y27`/`h27`!) Both naive poles ("pure output-logit write" AND "pure orthogonal latent code") are simultaneously falsified — the circuit operates by **nonlinear synergy between the output-aligned and orthogonal subspaces across layers `24..27`**!
     2. **Fixed-Operand, Counterbalanced Output-Format Steering (`CERTIFIED_BEDROCK`):** Holding digit operands & operator spelling **100% identical** (`α = 1`, both formats natively correct): **`D → W` hits `154/208` (`B`) & `137/204` (`I`)**, **`W → D` hits `104/208` & `108/204`**, matched random noise **`0/208` & `0/204`** — decisively falsifying the `W13-A` spelling/context confound!
     3. **`100%` `y23` Repair & Layers `0–11` Dominance (`E2`, `CERTIFIED_BEDROCK`):** With prefix-`q` deletion running live across the entire model (losing `13/9` `ADD` prompts), restoring ONLY the single clean pre-MLP23 vector `y23` reproduces **`36/36` (`100%`) native predictions** (wrong `y23` = `0/36`); keeping `q` ONLY in **layers `0–11`** recovers `34/36` in BOTH `B` and `I`; Rank-6 `h23` alone rescues `5/13` & `4/9` (rotated labels `0`, steering `12/15` to rotated labels).
     4. **`B`/`I` `SUB` Hidden Confidence Loss & `Q` `+7` Value-Only `"1"`-Trap Autopsy (`E3`, `CERTIFIED_BEDROCK`):** `SUB` stays `32/32` despite **`31/32` prompts losing confidence** (`Δ log P = −0.169/−0.143` vs `ADD` `−0.446/−0.444` — both larger margins AND smaller losses matter!). In `Q`, ALL **`7/7` rescued prompts were wrong `"1"` predictions** (`0` losses, `h20 U` more than doubles **`0.05777 → 0.12918`**!), and **Value-only deletion reproduces the exact same `7/7` fixes while Gate-only fixes only `1/7`** (connecting directly back to `W7-B`'s `94.6%` SwiGLU Value-branch damper!).
3. **NEW Live Shipping & Audit Closures:**
   - Peel 6 (`W13-A`) now sealed **`3/3` R4 byte-identical PASS** (`4b348cdd1f4c…`, Mode 3 `540.790 s`).
   - **LIVE Org PR:** `https://github.com/Moissanite-Labs/transverse-interp/pull/35` (`W14-ORG`, `a5b6befb9828`, `12/12` R4 ×3 PASS, `0` bare asserts, `0` leaks) shipping Peels 1–6 bare operators (`swiglu_damper.py`, `fingerprint_tomography.py`, `compositional_birth.py`).
   - **FINALIZED `331/331` Zero-Pending `Moissanite-Labs/weft` Audit (`W13-C5`):** `RECEIPT_W13C_WEFT_LXE.md` (`67/67` open, `136/136` merged, `128/128` branches, `0` pending; Batch 5 `HOLD / CONDITIONAL ONLY` — `#275` synthetic MoE router pinning + `#242` merged synthetic adaptive CG).
   - Brief preview of **`W14-C`** launching live right now: testing `modded-nanogpt #434`'s exact `(c, c⁻²)` `ReLU²` cubic/sixth-root quantization gauge vs SwiGLU `(c, c⁻¹)`, PSD `ReLU²` vs SwiGLU dynamic Value sign-flip, and Prime Intellect's whitening-surrogate obstruction!

## Deliverables
1. Write `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V13.md`.
2. Write `scratch/lpi206_ml_campaign/RECEIPT_W14E_WRITEUP_V13.md` (`<=12` lines: word count, byte size, SHA-256, and 4-bullet summary of V13 additions over V12).
