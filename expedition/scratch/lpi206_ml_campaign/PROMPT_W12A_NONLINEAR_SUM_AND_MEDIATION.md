# W12-A · LPI-210 Peel 5 · Nonlinear-Sum Birth, Held-Out Cross-Operator Residual Transfer & Live-Boundary Causal Mediation (`codex/gpt-6.3-astra`)

## Mission (SOP-25 × SOP-27 Peel 5 — Closing the `W11-A` Open Boundary!)
`W11-A` (`w11a_results.json` & `w11a_space_control.json`) uncovered a razor-sharp discriminator that beat the Nested-Prefix Echo mirage (`R² = 0.971–0.996` without a network):
- At the formatted answer boundary (`"a + b = "` for `Q/B/I/S`, `"a + b ="` fused-digit readout for `H`), the **nonlinear unique-sum variance** (`Unique sum`: variance explained by sum `k = a + b` AFTER projecting out the full one-hot additive operand plane `(a, b)`) ordered all 5 checkpoints in exact monotonic lockstep with arithmetic accuracy:
  - `H` (`0/36`): `0.0032` (`ADD↔SUB cos = 0.0623`)
  - `S` (`3/36`): `0.0172` (`0.1439`)
  - `Q` (`19/36`): `0.1162` (`0.1808`)
  - `B` (`34/36`): `0.2997` (`0.3814`)
  - `I` (`35/36`): `0.3177` (`0.4291`)

Now perform **Peel 5** directly at the **LIVE FORMATTED ANSWER BOUNDARY** (`"= "` for `Q/B/I/S` and `"="` fused-digit for `H`, PLUS checking `"="` feeding into `"= "`!) to resolve the `W11-A` `OPEN_BOUNDARY` with zero-confound held-out tests and **causal residual patching**:

## Pinned Checkpoints & Guardrails
- Exact same 5 pinned offline checkpoints (`Q, B, I, S, H`) verified by hash against `w11a_results.json` and `w11a_space_control.json`.
- Strictly offline CPU FP32: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, wrapped via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" ...` (NO `--require-gpu-idle`).
- **ZERO bare `assert` statements** (`ast.Assert == 0`), **3× R4 byte-identical verification** (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Five Core Questions & Exact Controls

### P1 · Layer-by-Layer Birth of Nonlinear `Unique sum` (`0..L-1`, Attn `y_l` vs MLP `h_l`) at the Live Answer Boundary
On the `36` disjoint `ADD` pairs (`a, b >= 1, a+b ∈ {2..9}`) and `7` disjoint `SUB` items (`(k+1) - 1` for `k ∈ {2..8}`), PLUS **non-symbolic relational control** if clean single-token formatted readout holds (e.g., `"After 1 is "` .. `"After 7 is "` vs `"Before 3 is "` .. `"Before 9 is "` — audit exact tokenization & accuracy, report honestly!):
- At EVERY layer `l = 0..L-1` (both post-Attn `y_l` AND post-MLP `h_l`) and Exit:
  1. Compute exact **Additive-Operand `R²_add(a,b)`** (one-hot `(a, b)` projection), **Full `R²_sum+add`**, and **Nonlinear `Unique sum` = `R²_sum+add - R²_add(a,b)`**!
  2. Compute exact **Attn step delta** `Δ_attn(Unique sum)` vs **MLP step delta** `Δ_mlp(Unique sum)` at every layer!
     - **Sharp Discriminator:** Does the **MLP** or **Attention** actually *create* the nonlinear `Unique sum` jump (`0.00 → 0.30+`) in `B` and `I`, and at what exact relative depth (`l / L`) does it ignite?!
  3. Compute exact **layer-by-layer `ADD ↔ SUB` centered cosine** (on the full state AND separately on the **nonlinear residual component `r_nl = h - P_{add(a,b)} h`**!) and layer-wise **Logit Lens** accuracy (`ADD` & `SUB`).

### P2 · Held-Out Pair-Order & Zero-Shot Cross-Operator Residual Transfer (Eliminating In-Sample Overfit!)
Implement Astra's exact `T4` falsification test from `W11-A`:
1. **Symmetric Pair-Order Holdout (on `ADD`):**
   - For each unordered pair `{a, b}` with `a <= b` (there are `20` unordered pairs across the `36` ordered pairs; hold out BOTH `(a, b)` and `(b, a)` together in leave-one-unordered-pair-out CV, or 4-fold grouped by unordered pair `{a, b}` with strict stratification across sums `k ∈ {2..9}`!):
   - Fit the one-hot additive operand baseline `P_add` AND a simple ridge/centroid sum decoder on training folds ONLY; evaluate **strictly out-of-sample** on held-out unordered pairs `(a, b)` & `(b, a)` (never seen in either order!):
     - Measure out-of-sample **exact sum classification accuracy** (top-1 & rank) and **predicted vs true `k` correlation** from BOTH full states and **additive-stripped nonlinear residuals `r_nl`**!
2. **Zero-Shot Cross-Operator Transfer (`ADD → SUB` and `SUB → ADD`, `k ∈ {2..8}`):**
   - Fit a linear centroid/ridge sum decoder ONLY on `ADD` (`36` pairs) at layer `l` (both full state `h` AND additive-stripped nonlinear residual `r_nl`!).
   - Apply it **ZERO-SHOT (zero refitting!)** to `SUB` (`7` items `3-1= .. 9-1=`)!
   - Compare against **500 label permutations** (`p = (1+count)/501`): can a decoder trained ONLY on addition read out the true answer of subtraction zero-shot, and at WHICH exact layer does zero-shot `ADD → SUB` accuracy jump from chance (`1/7 = 14.3%`) to high accuracy (`>= 5/7` or `7/7`)?!

### P3 · Causal Cross-Operator Mediation Patching (The Gold-Standard Mechanistic Proof!)
In the arithmetic-capable models (`B`, `I`, and `Q`, plus `S` & `H` as negative controls!):
- At candidate layers `l` (early `~0.25L`, mid-birth `l*_birth`, mid-peak `~0.55L`, late `~0.80L`, plus the exact peak layer of `Unique sum`!):
  - Extract the **pure `ADD` sum prototype vector** `v_add(k)` (mean centered state for `a + b = k` minus overall `ADD` mean) AND separately the **orthogonalized pure-nonlinear sum vector** `v_nl(k)` (using ONLY the residual orthogonal to the additive operand subspace `P_add`!).
  - Take a **`SUB` prompt with source answer `k_src`** (e.g., `6 - 1 = ` → `k_src = 5`) and intervene at layer `l` at the answer-boundary position by adding the **donor difference** `Δ(k_tgt, k_src) = v_add(k_tgt) - v_add(k_src)` (and separately `v_nl(k_tgt) - v_nl(k_src)`!), versus **two rigorous controls**:
    (a) **Norm-matched random orthogonal vector** `u_orth` of exact norm `||Δ||`, and
    (b) **Wrong-target donor** `Δ(k_wrong, k_src)` (steering toward an unrelated digit `k_wrong != k_tgt, k_src`)!
  - Propagate forward through ALL remaining layers to the live logits!
  - Measure exact **Flip Rate** (`argmax == k_tgt`), **Target Logit / Log-Prob Shift `Δ log P(k_tgt) - Δ log P(k_src)`**, and **Specificity** (`Δ log P(k_tgt) - mean Δ log P(k_wrong)`) across ALL valid `(k_src, k_tgt)` pairs (`7 × 6 = 42` directed transfers per layer per model)!
  - **Key Question:** Does patching the **addition-derived nonlinear sum residual `v_nl(k_tgt) - v_nl(k_src)`** into a **subtraction prompt** causally flip the model's live greedy output to `k_tgt` (far above `matched_orth` and `k_wrong`)?! If YES, we have **CAUSAL MECHANISTIC PROOF** of a shared operator-invariant latent magnitude variable (`OPEN_BOUNDARY → CERTIFIED_BEDROCK`)! If NO (e.g., only full `v_add` flips or only late layers flip), report the exact obstruction honestly!

### P4 · Live Answer-Boundary Causal Opposition Surgery (`cancel_off` `h - q` vs `matched_orth`)
Now test **SwiGLU negative attention–MLP opposition `q = min(0, g) a`** where arithmetic ACTUALLY HAPPENS (at the formatted `"= "` answer boundary, AND compare three intervention scopes in full forward propagation):
1. **`final_pos_only`:** Delete `q = min(0, g) a` across all layers ONLY at the final answer-boundary position (`"= "` for `Q/B/I/S`, `"="` for `H`).
2. **`equals_pos_only` (for `Q/B/I/S`):** Delete `q` across all layers ONLY at the preceding `"="` token position (testing Astra's exact `T4` hypothesis: does `"="` prepare a stabilized state that `" "` reads via attention?!).
3. **`all_positions`:** Delete `q` across all layers at ALL sequence positions.
Compare EVERY scope against exact **norm-matched orthogonal control `matched_orth`** (`u_orth ⊥ a`, deterministic seed) on:
- Live greedy accuracy (`ADD /36`, `SUB /7`),
- Mean true-digit log-prob `Δ ln P_vocab(k)` and `Δ ln P_10(k)`,
- Live Exit **`Unique sum` (`ΔR²`)** and **`ADD ↔ SUB` centered cosine**!
- **Crucial Question:** Does deleting `q = min(0, g) a` actually **crash live greedy arithmetic accuracy (`35/36 → ??`)** AND/OR **collapse `Unique sum` (`0.318 → ??`)**, and does that damage happen at `"="` or at `"= "` or across operand positions?!

## Deliverables
1. `scratch/lpi206_ml_campaign/scripts/probe_w12a_nonlinear_sum_and_mediation.py` (`0` bare asserts, deterministic seeds, exact `3× R4` parity under `-I -B`, `-I -O -B`, `-I -B -W error`).
2. `scratch/lpi206_ml_campaign/w12a_results.json` (byte-identical across all 3 R4 runs via `cmp` + `sha256sum`).
3. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W12A_NONLINEAR_SUM_AND_MEDIATION.md` — full ruthless SOP-27 Peel 5 report with exact numbers, tables, `T1`–`T4` certificate ledger, and exact reproduction commands.
4. `scratch/lpi206_ml_campaign/RECEIPT_W12A.md` (`<=25` lines: 3× R4 wall times, byte-identical check, AST asserts = 0, JSON & script SHA-256, headline P1–P4 metrics & T4 verdicts).
