# W9-A: Causal Surgery on the 7/7 Global-vs-Local Split + Confound-Free Pure Number-Line Peel (LPI-210 Peel-2)

**Environment & Rules (STRICT):**
- CPU-only, offline: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`
- Python venv: `$HOME/.venvs/aletheia-gpu/bin/python3`
- Guard ALL Python runs via: `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- ...` (DO NOT pass `--require-gpu-idle`).
- Enforce 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical JSON output, ZERO bare `assert`s (verify via AST), deterministic seeds, exact numeric provenance.
- **TIME DISCIPLINE:** Keep script runtime <= ~45–60s per R4 pass so all 3 runs complete with wide margin! Write `RECEIPT_W9A.md` (<=30 lines) immediately after JSON + report.

## Context (Read First)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md` and inspect `scripts/probe_w8a_minimal_input_fingerprints.py` (reuse exact 5 checkpoints across 3 lineages: `Qwen2.5-0.5B`, `Qwen2.5-1.5B`, `Qwen2.5-1.5B-Instruct`, `SmolLM2-360M`, `Hone-0-v2-600Cell-Muon-125M`, exact middle-layer slices & interval-length pair weighting!).

## Part 1 — Causal Surgery on the W8-A 7/7 Global-vs-Local MLP Split (`OPEN_BOUNDARY` Resolution!)
In W8-A, on framed 64 minimal inputs (`Input: <X>`), across **7/7 cross-family pairs**, the MLP step (`x+a -> x+a+m`) increased raw CKA (`+0.003310`) while decreasing local `mKNN@5` (`-0.004406`, 7/7 negative) and decreasing `tail-16 CKA` (`-0.001448`).

Now test **CAUSALLY** whether the signed negative-feedback opposition along `a` drives that split!
At every middle layer of all 5 models (on the exact W8-A 64 framed inputs, `Input: <X>`), compute 4 exact counterfactual post-MLP states:
1. `h_native = x + a + m`, where `m = f(x + a)` (reproduces W8-A `ΔCKA` & `ΔmKNN` within `1e-12`!)
2. `h_no_a = x + a + b`, where `b = f(x)` (removes the ENTIRE reactive MLP response `r = m - b` to `a`)
3. `h_cancel_off = x + a + m - min(0, (r·a)/||a||^2) * a` (surgically deletes ONLY the signed negative-feedback projection of `r = m - b` along `a`, keeping ALL orthogonal MLP computation intact!)
4. `h_matched_orth = x + a + m - ||proj_neg|| * u_orth` (deletes an exact matched-norm deterministic random vector `u_orth` orthogonal to `a` and `x`, controlling for pure perturbation magnitude!)

For all **7 cross-family pairs** (using W8-A's exact middle-interval weighting):
- Compute exact `ΔCKA` (from `x+a`), `ΔmKNN@5` (from `x+a`), `ΔMantel` (from `x+a`), and **`tail-16 ΔCKA`** for ALL FOUR post-MLP states (`h_native`, `h_no_a`, `h_cancel_off`, `h_matched_orth`)!
- Also measure `CKA` & `mKNN@5` of the **pure response vectors**: `r = m - b`, its negative-parallel part `r_neg = min(0, (r·a)/||a||^2) * a`, and its orthogonal part `r_orth = r - r_neg`!
- **Falsifiable Verdict:**
  - Compare `h_cancel_off` vs `h_native` vs `h_matched_orth` vs `h_no_a`! Does deleting ONLY the negative feedback along `a` collapse the `+0.00331` global CKA gain, rescue the `-0.00441` local mKNN drop, or leave them unchanged (proving instead that the static `b = f(x)` or orthogonal `r_orth` drives the global-vs-local split!)?

## Part 2 — Confound-Free Pure Number-Line Peel (Eliminating Digit-Length & Tokenization Confounds!)
W8-A's strongest reproducible geometry was framed integer ordering (`0.804–0.846` Euclidean vs log-number distance), honestly flagged as confounded by digit length (1 vs 2 vs 3 digits) and tokenization.

Now peel ALL surface confounds on **3 strictly constant-length pure integer batteries** across ALL 5 models and **3 minimal frames** (`"Input: <N>"`, `"Number: <N>"`, `"Value: <N>"`):
1. **Battery 1 — Pure 1-Digit Integers (`0, 1, 2, 3, 4, 5, 6, 7, 8, 9` — 10 items):**
   - Verify exact token count per model (`1` target token for every digit in every model — 0 digit-length confound, 0 character-overlap confound since all 10 ASCII characters are pairwise distinct!).
2. **Battery 2 — Fixed 2-Digit Non-Round Integers (`12, 17, 23, 29, 34, 41, 47, 53, 58, 64, 71, 78, 83, 89, 94, 97` — 16 items, constant 2 chars):**
   - Log exact token count per model; compute raw Spearman `ρ(dist, |n_i - n_j|)` AND `ρ(dist, |log n_i - log n_j|)` AND **partial Spearman `ρ` controlling for tens-digit equality, ones-digit equality, shared digit count, and exact token-count equality** (plus filter strictly to constant-token-count pairs!).
3. **Battery 3 — Fixed 3-Digit Uniformly Spaced Non-Round Integers (`113, 197, 283, 367, 457, 541, 631, 719, 809, 893, 977` — 11 items, constant 3 chars):**
   - Same exact surface-controlled partial Spearman `ρ`!

For each battery across all 5 models (middle-layer average + depth curve across 9 depths):
- **Pure Order Monotonicity:** Euclidean & cosine distance vs `|n_i - n_j|` and `|log(1+n_i) - log(1+n_j)|`, with **exact 500-permutation `p`-values**!
- **Intrinsic Curve Geometry:** PCA variance explained by PC1 / PC1+PC2 on the centered integer cloud (both raw `h` and `top-16` stripped `h_tail`!) + Spearman `ρ(PC1, n)` (does a SINGLE principal component linearly order `0..9` / `12..97`?!).
- **Cross-Model Procrustes Alignment & CKA/Mantel on Pure `0..9` and Fixed-2-Digit:**
  - Across all 7 cross-family pairs (`Qwen <-> Smol`, `Qwen <-> Hone`, `Smol <-> Hone`), compute CKA, Mantel `ρ`, and **orthogonal Procrustes `R²` on top-3 PCs** (with 500-permutation null `p`-values!) — proving whether 3 independent pretraining lineages converge to the **exact same low-dimensional number curve** with ZERO digit-length confound!
- **Pre-MLP (`x+a`) vs Post-MLP (`x+a+m`) vs `cancel_off` on the Pure Number Line:** Does the MLP step (and specifically its negative-feedback component) **sharpen or degrade** the confound-free number-line monotonicity `ρ` across models?!

## Part 3 — Full SOP-27 T1–T4 Bedrock Table
Explicitly classify EVERY finding in Part 1 and Part 2 as `CERTIFIED_BEDROCK` (with exact quantitative witness & permutation `p`), `FALSE_BEDROCK_SUSPECT`, or `OPEN_BOUNDARY`.

## Deliverables
1. Script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w9a_causal_opposition_and_numberline.py`
2. JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w9a_results.json` (3x R4 byte-identical PASS, 0 bare asserts!)
3. Report & Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W9A_CAUSAL_SPLIT_AND_NUMBERLINE.md`
4. Receipt (<=30 lines, write FIRST right after compute+report): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W9A.md`
