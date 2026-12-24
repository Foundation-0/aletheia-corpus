# W11-A · LPI-210 Peel 4 · Zero-Lookup Compositional Birth, Subspace Lock-In & Active-Compute Causal Opposition

## Mission (SOP-25 × SOP-27 Recursive Bedrock Peeling)
`W10-A` just shattered a major false bedrock: on `Input: 0..9` / `Item: 0..9`, the raw static lookup table `W_embed` ALREADY carries the universal cross-family digit curve (`R² = 0.8131–0.9887`, `7/7` `p = 1/501`) before Layer 0 attention fires, and on passive lookup the SwiGLU negative-feedback projection `q = min(0, g) a` does not consistently sharpen the curve.

Now apply **zero-mercy SOP-27 Peel 4** by **eliminating the static lookup shortcut mathematically (`R² = 0` at `W_embed` by construction!)**:

Lock the readout position to a **SINGLE CONSTANT FINAL TOKEN** across all items (e.g., `"="` or `" "` — audit exact tokenization across all 5 checkpoints so EVERY prompt within a panel ends on the EXACT SAME final token ID!). At Layer 0 lookup `W_embed`, the readout cloud is a **single point (rank 0, zero variance)** — it is mathematically IMPOSSIBLE for `W_embed` to supply the curve. Any universal `0..9` (or `1..9`) geometry that emerges at the readout token MUST be **actively constructed by the transformer stack at inference**.

## Pinned Checkpoints (Same 5 Checkpoints / 3 Lineages as W8-A, W9-A, W10-A)
Verify and pin the exact same 5 local offline checkpoints from `w10a_results.json` / `scripts/probe_w10a_spectral_laplacian_peel.py` (`Q` = `Qwen2.5-0.5B`, `B` = `Qwen2.5-1.5B`, `I` = `Qwen2.5-1.5B-Instruct`, `S` = `SmolLM2-360M`, `H` = `Hone-0-v2-600Cell-Muon-125M`).
- **Strictly offline CPU FP32:** `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`.
- Wrap every execution in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" ...` (DO NOT pass `--require-gpu-idle`).

## Five Core Experimental Questions & Controls

### Q0 · Static Table Audit (`W_embed` vs `W_unembed`)
For all 5 checkpoints, record:
- Exact `tie_word_embeddings` status and whether `lm_head.weight` shares storage / equals `W_embed` (L∞ diff).
- Cross-family Procrustes `R²` of `W_embed[0..9]` AND `W_unembed[0..9]` (if untied, compare `W_embed` vs `W_unembed` within-model as well!).
- Exact digit-token IDs for `"0".."9"` (and `" 0".." 9"` if distinct — document both and pick the exact next-token answer token IDs predicted after `"="`!).

### Q1 · Zero-Lookup Compositional Panels (Constant Final Token ID Audited!)
Construct clean, minimal, unambiguous compositional panels where EVERY item in a panel ends on the **EXACT SAME final token ID** (assert `len(set(last_token_ids)) == 1` via explicit `ValueError`, zero bare `assert`s!) across all 5 checkpoints:
1. **`ADD_EQ` (Addition sums `k ∈ {1..9}`, or `k ∈ {2..9}` with multiple distinct operand decompositions per value!):**
   - Include **ALL ordered single-digit pairs `(a, b)` with `a ∈ {0..9}, b ∈ {0..9}, a + b = k ∈ {1..9}`** (or clean subset with exact balanced count per `k`, plus an **explicit `zero-overlap` two-realization split**: e.g., for `k ∈ {2..8}`, Realization A = `f"1 + {k-1} ="` vs Realization B = `f"{k-1} + 1 ="` vs Realization C = `f"{k+1} - 1 ="` vs Realization D = `f"0 + {k} ="`!).
   - **Why multiple realizations are ESSENTIAL (`T2` confound control!):**
     - On `f"0 + {k} ="` alone, attention can merely copy token `k` from 2 positions back (`surface-token copy`)!
     - On **`ADD_DISJOINT`** — e.g., for `k ∈ {2..9}`, compare pairs `(a, b)` with `a >= 1, b >= 1` (`1 + 1 =`, `1 + 2 =`, `2 + 1 =`, ..., `4 + 5 =`, `5 + 4 =`, total `36` distinct pairs covering sums `k = 2..9`, NEVER containing digit `k` itself anywhere in the prompt!) AND **`SUB_DISJOINT`** (`c - 1 =` for `c = 3..9` → `k = 2..8`, NEVER containing `k` in the prompt!):
       - **ZERO lexical overlap between prompt tokens and target digit `k`!**
       - **Exact Surface-Operand vs. Latent-Value Decomposition:** Using all `36` pairs `(a, b)` with `a, b >= 1, a+b <= 9`, you can compute BOTH:
         (i) **Value-clustering / ANOVA `R²_value`** vs **Operand-`a` `R²_a`** vs **Operand-`b` `R²_b`** (and partial Mantel / linear variance partitioning of pairwise distances against `|sum_i - sum_j|`, `|a_i - a_j|`, `|b_i - b_j|`!), AND
         (ii) **Exact Behavioral Accuracy:** For every model & prompt, measure exact next-token probability `P(true digit k)` (over the 10-digit simplex `0..9` AND full vocabulary rank of `k`), plus **cross-realization alignment** between `ADD_DISJOINT` value-centroids `k ∈ {2..8}` and `SUB_DISJOINT` (`(k+1) - 1 =`) value-centroids `k ∈ {2..8}`!
2. **`SUCC_PRED` (Non-symbolic Relational Number-Word/Digit Successor & Predecessor, optional if constant final token holds cleanly across all 5 tokenizers):**
   - E.g. `"After 1 is"` .. `"After 8 is"` (`k = 2..9`) vs `"Before 3 is"` .. `"Before 9 is"` (`k = 2..8`) — again constant final token `" is"` (verify single constant final token ID across all 5 models!) AND ZERO occurrence of digit `k` in the prompt!
3. **Passive Reference Anchor (`W10-A` `Input: 0..9` & `W_embed[0..9]` / `W_unembed[0..9]`):**
   - Pin directly to the exact `0..9` clouds from `W10-A` so we can measure **BOTH** Procrustes `R²` AND **UNROTATED direct subspace alignment**!

### Q2 · Layer-by-Layer Birth Trajectory (Every Single Layer `0..L-1` + Exit!)
At EVERY layer `l = 0..L-1` (post-Attn `y_l` and post-MLP `h_l`) plus Exit (pre-LM-head norm output `z_exit`):
- **Watch the curve be born from `0`:**
  1. Behavioral readout: Layer-wise **Logit Lens** (applying final RMSNorm + `W_unembed` at each layer `l` to measure digit-simplex accuracy & expected-value correlation `ρ(E[k], k)`).
  2. **Within-model Value vs. Operand Decomposition (`36` pairs `ADD_DISJOINT`):** At each layer `l`, compute:
     - `R²_value` (fraction of centered cloud variance explained by true sum `k = a + b` centroids),
     - `R²_operands_additive` (variance explained by linear `a, b` additive basis),
     - Partial Spearman `ρ` of Euclidean distances against `|log(1+k_i)-log(1+k_j)|` and `|k_i - k_j|` controlling for `|a_i - a_j|` and `|b_i - b_j|`!
     - **Cross-operator transfer (`ADD_DISJOINT` centroids vs `SUB_DISJOINT` centroids for `k ∈ {2..8}`):** Direct cosine similarity & Procrustes `R²` between addition-computed `k` and subtraction-computed `k` at every layer `l`! (Does `1+4=` meet `6-1=` in the SAME latent point BEFORE the exit head?!)
  3. **Cross-Family Birth (`7` cross-family pairs across `Q, B, I, S, H`):**
     - Interpolated relative depth grid (e.g., `d ∈ {0.0, 0.1, ..., 1.0}` + exact `W_embed`, middle window, Exit): compute cross-family Procrustes `R²` (`500` permutations, exact `p`) on the `ADD_DISJOINT` value-centroids `k ∈ {2..9}` and `SUB_DISJOINT` `k ∈ {2..8}`!
     - Does a universal cross-family curve crystallize FROM ZERO (`0.00` at `W_embed`), at what relative depth does it peak, and does it match the `W10-A` passive curve?!

### Q3 · Direct Subspace Lock-In (Does Computed `k` Rotate INTO Static `W_embed[k]` / `W_unembed[k]`?)
This tests the deepest geometric question:
- For each model and layer `l` (`0..L-1` and Exit), compare the computed `ADD_DISJOINT` centroid cloud `C_add(l)` (`k = 2..9`) against the static `W_embed[2..9]` and `W_unembed[2..9]` clouds using:
  1. **Orthogonal Procrustes `R²`** (shape match up to rotation), AND
  2. **UNROTATED Direct Alignment** (exact centered Frobenius cosine `<C_add(l), W_unembed> / (||C_add(l)|| ||W_unembed||)` AND top-3 subspace principal-angle overlap `mean cos² θ_i` without rotation!).
- **Key Discriminator:** Does the network compute the number curve in an **orthogonal private workspace** (`high Procrustes R², ~0 direct cosine`) until the last 2 layers rotate it into `W_unembed`, OR does it construct the curve **directly inside the `W_embed`/`W_unembed` readout subspace** from the very first layer?!

### Q4 · Causal Role of SwiGLU Negative Opposition (`q = min(0, g) a`) During Active Computation!
Unlike `W10-A` (where single-call passive lookup gave `Off - native ≈ 0`), test **BOTH single-call AND full-forward causal propagation** on `ADD_DISJOINT` (`36` pairs) and `SUB_DISJOINT` (`7` items):
- At the middle-window layers (and separately across ALL layers `0..L-1` as a cumulative forward-hook intervention! Check both single-layer and window/all-layer `cancel_off` vs **exact norm-matched orthogonal control `matched_orth`**!):
  - At each intervened layer `l`, compute `y = x + a`, `m = f(y)`, `b = f(x)`, `g = <m - b, a> / ||a||²`, `q = min(0, g) a`, and replace `h` with `h_off = h - q` (propagating forward through remaining layers to Exit!), vs. `h_orth = h - ||q|| u_orth` (`u_orth ⊥ a`, deterministic seed!).
  - Measure exact changes in:
    1. **Next-token arithmetic accuracy** & **mean log-prob `log P(true digit k)`** & **digit-simplex KL(`native || intervened`)**!
    2. **Value vs. Operand ratio** (`R²_value` and `ADD↔SUB` cross-operator alignment at Exit and middle)!
    3. **Passive vs. Active gain comparison:** Compare mean negative feedback gain `g = <m - b, a> / ||a||²` on active computation (`ADD_DISJOINT` at `"="`) vs passive lookup (`Input: 5`) — does active computation trigger stronger, weaker, or qualitatively different negative feedback?!

## Engineering, Verification & Reporting Requirements
1. Write clean, zero-bare-assert script: `scratch/lpi206_ml_campaign/scripts/probe_w11a_compositional_birth.py` (use explicit `if ...: raise ValueError(...)`; confirm `0` AST `ast.Assert` nodes).
2. Run **3× R4 byte-identical verification** via `host_resource_guard.py --exec --min-mem-gib 12` under `-I -B`, `-I -O -B`, and `-I -B -W error`, confirming all 3 runs produce byte-identical `scratch/lpi206_ml_campaign/w11a_results.json` (by `cmp` + `sha256sum`).
3. Note on `Hone-0-v2-600Cell-Muon-125M` (`H`) or small `0.5B`/`360M` models: they may have LOW or MODERATE arithmetic accuracy on `a + b =`! **DO NOT hide or cherry-pick models!** Report EVERY model's exact behavioral accuracy (`0..100%`) alongside its internal geometry — in fact, comparing **models that solve `a + b =` accurately (`B`, `I`, `Q`?) vs. models that fail or partially solve it (`S`, `H`?)** is a GOLDMINE natural control separating *surface operand echo* from *true latent value computation*!
4. Write:
   - `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W11A_COMPOSITIONAL_BIRTH.md` — ruthless, honest, crystal-clear SOP-27 Peel 4 report with full `T1`–`T4` certificate ledger (`CERTIFIED_BEDROCK`, `FALSE_BEDROCK_SUSPECT`, `OPEN_BOUNDARY`) and exact reproduction recipe.
   - `scratch/lpi206_ml_campaign/RECEIPT_W11A.md` (<=25 lines: 3× R4 wall times, byte-identical check, AST bare asserts = 0, JSON & script SHA-256, headline numbers across Q0–Q4, exact verdicts).
