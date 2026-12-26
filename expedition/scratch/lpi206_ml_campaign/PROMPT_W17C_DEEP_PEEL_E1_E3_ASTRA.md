# Task W17-C [FRONTIER_SCIENCE]: Deep Recursive SOP-27 Layer-Peeling, Future-Back Inversion & Puzzle-Artwork Synthesis of W16-A Breakthroughs (E1 Directional Bridge + E3 Gate-Switch vs Value-Brake)

You are running in `$HOME/Projects/expedition` on **Codex `gpt-6.3-astra`** (strict frontier science!). Do NOT write anything to `/tmp`; put any scripts/outputs in `scratch/lpi206_ml_campaign/w17c_peel8_deep_theory/`.
Do NOT run heavy PyTorch model inference (another worker `W17-A` is running local model probes right now) — use exact Python math / `fractions.Fraction` / `SymPy` / lightweight analytical verification on the ALREADY SAVED JSON artifacts!

## Primary Evidence Files Already On Disk (Read Carefully — Ground EVERY Number & Equation!)
1. `scratch/lpi206_ml_campaign/RECEIPT_W16A_PEEL8.md`
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md`
3. `scratch/lpi206_ml_campaign/w16a_results.json` (301 KB — FULL exact per-layer logit lens, JVP, SVD ranks, flip counts, interaction nats, scaling curves, cross-channel splits for BOTH `B` and `I`!)
4. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md` (Peel 7: `L0-11` Value-branch `q` damper, `Q` `SUB` Value-only `7/7` fix, `y23` `36/36` repair)
5. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W14C_RELU2_GAUGE_AND_WHITENING.md` (SwiGLU `V-` `52.24/52.53/53.06%` readout mass, `ReLU^2` non-negative finite opposition, `443x` covariance-aware whitening)

## Mission: Recursive "Why?" Peeling (Depth 1 -> 2 -> 3 -> 4 -> 5!) + Puzzle-Artwork Unification
Raz explicitly asked for full-strength recursive layer-peeling on BOTH brand-new ML breakthroughs from `W16-A`:
- **Breakthrough A (`E1`, `T4 H1`): Both Naive Stories Collapsed Simultaneously:**
  - `1.0 * ||U` = `0/0`, `1.0 * perp_U` = `0/0`, `Full = ||U + perp_U` = `30/48` (`+2.818 / +3.988` nats).
  - Energy-matched `~1.96 * ||U` = **`70/93`** (`127/130` at `3x`), killing "strictly simultaneous two-channel necessity" (`FALSE_BEDROCK_SUSPECT`).
  - Yet energy-matched `~1.16 * perp_U` = `0/0`, `||U + random_perp` = `0/1`, `random_par + perp_U` = `0/0`, killing "norm-only threshold" (`FALSE_BEDROCK_SUSPECT`).
- **Breakthrough B (`E3`): The Surgical Circuit Map in Layers `24–27` (`Gate`-Switch vs `Value`-Brake):**
  - Freeze all `Attn 24–27`: **`33/52`** (dispensable/slightly antagonistic); freeze all `MLP 24–27` or ONLY `Gate 24–27`: **`0/0`**; freeze ONLY `Value 24–27`: **`35/42`**.
  - `MLP 26` / `Gate 26` alone collapses `30/48 -> 1/3` / `2/5` and cuts interaction `71–73%` (`+2.818 -> +0.771`, `+3.988 -> +1.171` nats); `MLP 24` / `Gate 24` = `7/17` / `7/19`; `MLP 25` = `28/50`; **`MLP 27` / `Value 27` freeze MORE THAN DOUBLES wins `30/48 -> 63/78` / `63/75`** (while `Gate 27` freeze drops `30/48 -> 21/30`)!
  - Cross-channel split: `perp -> Gate, par -> Value` = `0/1`, whereas `par -> Gate, perp -> Value` = `8/21`!

### Execute ALL 5 Deep Peeling Operations:
1. **Deep Data Mining of `w16a_results.json` First (`0` guessing!):**
   - Write a zero-bare-assert analysis script `scratch/lpi206_ml_campaign/w17c_peel8_deep_theory/analyze_w16a_microstructure.py` (3x R4 byte-identical!) that extracts EVERY quantitative detail hidden inside `w16a_results.json`:
     - Exact per-sublayer `E2` logit-lens & JVP trajectories (`attn_24..mlp_27`), exact ratio of linear transport `J_{26}(perp_U)` vs `J_{26}(||U)`, exact LayerNorm scaling effects, exact `E4` SVD singular-value spectrum of the interaction residual `I_l`, exact `B` vs `I` cosine alignments and difference amplification!
2. **Recursive "Why?" Ladder to Certified Bedrock (Layers 1 -> 5, Mandatory `T1-T4` Sieve at EVERY Rung!):**
   - **Why #1:** Why does `1.0 * ||U` sit right below the `Gate 24`/`Gate 26` threshold, and how can `⊥U` (which has ZERO direct dot product with `W_U`!) drive the EXACT SAME `Gate 24`/`Gate 26` threshold that `1.96 * ||U` drives?
   - **Why #2:** Why does a **SwiGLU** block `W_down (SiLU(W_gate x) ⊙ (W_up x))` spontaneously self-organize across gradient descent into **`Gate` = Nonlinear Positive Amplifier Switch (`L24, L26`)** and **`Value` = Linear/Signed Negative-Feedback Brake (`L0-11` prefix `q`, `Q` `SUB` `"1"`-trap, `L27` final brake)** — instead of the opposite (`Value` switching, `Gate` braking) or symmetric mixing?!
     - Derive the **exact mathematical asymmetry** of `f(g, v) = SiLU(g) · v`! Compare its first/second derivatives (`∂f/∂g = SiLU'(g) v`, `∂f/∂v = SiLU(g)`, `∂²f/∂g² = SiLU''(g) v`, `∂²f/∂v² = 0`, `∂²f/∂g∂v = SiLU'(g)`):
       - **`v` is STRICTLY LINEAR (`∂²f/∂v² = 0`) and UNBOUNDEDLY SIGNED** -> ideal linear negative-feedback / Schur-damping / anti-overshoot restoring channel!
       - **`g` is ASYMMETRICALLY NONLINEAR (`SiLU(g) ≈ 0` for `g << 0`, `≈ g` for `g >> 0`, with sharp positive convexity peak `SiLU''(g) > 0` around `g = 0`)** -> ideal directional **threshold switch** (`0 + 0 -> positive` superadditivity ONLY possible through `g` or bilinear `g · v`, NEVER through pure `v` when `g` is fixed!!).
     - **WAIT A SECOND — CHECK THIS EXACT ALGEBRAIC PROOF!** Under `Value`-freeze (`v` fixed at `v_clean`), the MLP output is STILL **nonlinear in `g`** (`SiLU(g) ⊙ v_clean`), which STILL produces superadditive threshold jumps (`35/42` wins!). Under `Gate`-freeze (`g` fixed at `g_clean`), the MLP output becomes **STRICTLY AFFINE in `v`** (`SiLU(g_clean) ⊙ v`), which **MATHEMATICALLY CANNOT** generate any per-layer nonlinear superadditive threshold jump (`I_mlp_l = 0` identically up to RMSNorm!!), explaining WHY freezing `Gate 24..27` kills `30/48 -> 0/0`!!
     - Verify this exact mathematical theorem AND check how much of `30/48 -> 0/0` comes from **linearity of `v` vs actual `SiLU(g_clean)` magnitude** in `w16a_results.json`!
   - **Why #3 (Why `L27` specifically is a `Value`-Brake, while `L24/26` are `Gate`-Switches!):**
     - Apply **Future-Back Inversion (`SOP-27`)**: stand in the solved future where we understand the exact equilibrium of a residual-stream transformer trained under cross-entropy + tied `W_embed = W_unembed` + final RMSNorm!
     - Why does the **final MLP layer (`L_last = L27`)** uniquely become a `Value`-branch brake / logit-calibration damper (cutting steered wins `63/75 -> 30/48`), whereas layers `L_last-1` (`L26`) and `L_last-3` (`L24`) act as `Gate`-branch switches? What happens to cross-entropy loss / calibration / residual norm / competing token entropy right before the tied `W_U` projection?!
   - **Why #4 (Why `par -> Gate` beats `perp -> Gate` `8/21` vs `0/1`, AND what does the `||U` vs `⊥U` geometry imply about how neural networks internally store & route representations?):**
     - Explain the **Puzzle-Artwork Picture**: Why does the *unembedding subspace `||U`* (which is only 20-dimensional inside `d = 896`!) already couple directly into `W_gate` of `L24` and `L26` (so `1.96 * ||U` alone wins `70/93`!), while `⊥U` acts as a **contextual pre-conditioner / gain-modulator** that shifts the operating point of `Gate 24/26` onto the steep `SiLU'' > 0` knee?
   - **Why #5 (Math × ML × Architecture Unlocks — `SOP-22` + `SOP-22b` Braiding!):**
     - What does this **Gate-Switch / Value-Brake Asymmetry Theorem** unlock for:
       1. **Quantization & `SiliGlimmer` / `SiliQuant` / `lxe` (`W14-C` braid!):** Should `W_gate` (nonlinear threshold boundary sensitive to `SiLU''` knee shifts!) and `W_up` (`Value` linear negative-feedback damper sensitive to covariance-weighted readout direction!) use **DIFFERENT quantization scales / precision allocations / gauges**?! Formulate a sharp, falsifiable **Asymmetric Gate-vs-Value Quantization Hypothesis** with exact Stage-1 kill gates!
       2. **New Neural Mediums (`LPI-210`):** What architectural primitive does this point to (e.g., explicit separated switching vs linear damping branches, calibrated readout brakes, or `ReLU²` vs `SwiGLU` inductive bias)?
       3. **Exact-Operator Bridge Check (`Law 5` — 0 smuggling!):** Check honestly whether ANY exact operator from our math pillars (`Strassen/Cantor` `abc-lean`, `grh-lean` two-gauge shells, `Haynsworth` indefinite Schur complement `C1+C2+C8`, `Caelis` resolvent) actually commutes with `SiLU(g) ⊙ v` + `RMSNorm` — or mark any non-commuting analogy strictly `FALSE_BEDROCK_SUSPECT`!
3. **Exact-$\mathbb{Q}$ / Symbolic Verification Script (`3x R4` byte-identical, `0` bare asserts):**
   - Verify the exact **SwiGLU Hessian / Bilinear Superadditivity & Zero-`∂²/∂v²` Asymmetry Identity** + extract all microstructure invariants from `w16a_results.json` in `scratch/lpi206_ml_campaign/w17c_peel8_deep_theory/verify_swiglu_asymmetry_and_w16a.py` (`3x R4` byte-identical JSON SHA-256!).

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W17C_DEEP_PEEL_E1_E3_PUZZLE_ARTWORK.md` (the deep frontier synthesis + puzzle-artwork theory + architectural/quantization unlocks + Peel 10 experimental predictions!)
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W17C_E1_E3_BEDROCK.md` (complete recursive Why-1..Why-5 `T1-T4` false-bedrock certificate ledger)
3. `scratch/lpi206_ml_campaign/RECEIPT_W17C_DEEP_PEEL_E1_E3.md` (strictly `<=20` lines: top microstructure numbers from `w16a_results.json`, exact algebraic Gate-vs-Value theorem, `3x R4` SHA-256, falsifiable quantization/interp predictions, and `T4` verdicts).
