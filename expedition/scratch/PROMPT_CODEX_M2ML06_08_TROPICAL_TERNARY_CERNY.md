# LPI-120 Strikes M2ML-06, M2ML-07 & M2ML-08 — Tropical Newton-Polygon Quantizer Breakpoints, Trifference Ternary Codebooks & Reflected-Norm / Cerny KV-Reset Horizons (Exact-Q + CPU Stage-1 Benchmark, SOP-27 Peel & Org PR)

You are an autonomous frontier mathematical-ML engineer executing the remaining three exact-operator **Math -> ML** unlock strikes (`M2ML-06`, `M2ML-07`, `M2ML-08`) from our `LPI-120` 4M-context bridge radar (`scratch/math_to_ml_bridge_4m/`).

## Primary Inputs (Read Before Starting)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_ml_bridge_4m/` — read `MATH_TO_ML_UNLOCK_RANKING.md` (lines 105–180 covering `M2ML-06`, `M2ML-07`, `M2ML-08`), `STAGE_AB_OPERATOR_LEDGER.md`, `MATH_TO_ML_UNLOCKS.json`, and `verify_math_to_ml_bridge.py`.
2. Relevant math wave receipts (read-only):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/fs06_trifference_t8_receipt.txt` (`math0#155`: $T(8)=20$, balanced `(7,7,7)` columns, shared 6-coord base, $F \le \frac{373}{162} + 3(5/6)^n$),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_portfolio_sop27_pr_receipt.txt` (`math0#146`: reflected-norm variance $\ge 7V/20$, Černý connected-swap reset bounds),
   - `E6` tropicalization / Newton-polygon valuation notes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md` / `scratch/`.
3. Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL public GitHub prose.

## Hard Safety, Host, Isolation & Hygiene Constraints
- **STRICT `H4` COMPLIANCE:** Pure non-Claude execution (`codex` `gpt-6.3-astra`). NEVER invoke Claude anywhere.
- **NO SHARED LEDGER EDITS (ZERO RACES!):** Do NOT edit `cartography/*.md`, `PI_INBOX.jsonl`, or `verification/AUDIT_LOG.md`. Write ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_tropical_ternary_cerny/`, your isolated HTTPS clone `$HOME/.cache/aletheia-work/m2ml06-08-ship`, and your receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt`.
- **CPU-ONLY + LOW RAM (`K-06`):** `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, peak child RAM `< 500 MiB`.
- **`THIRD_PARTY_PRS=0`:** Push ONLY to one of our own public org repos (e.g., `Foundation-0/f0` or `siliconcordat/siliquant` on a dedicated non-conflicting feature branch `feat/tropical-ternary-cerny-ml-bounds` with its own study directory `studies/tropical-ternary-cerny-ml-bounds/`!).
- **Exact Verification & Brutal Law-4/5 Honesty:** ZERO bare `assert`s; `3× -I` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`); `$HOME/.local/bin/aletheia audit-check --safety-scan PASS` (`0` findings). **ZERO VOCABULARY SMUGGLING:** If any sub-claim of `M2ML-06`, `M2ML-07`, or `M2ML-08` fails its exact-operator check or Stage-1 kill gate, REJECT IT HONESTLY and prove the exact obstruction!
- **Public Hygiene:** Author+committer `Ahraz Arifuddin <shahid@askaconsult.com>`, `0` `Co-Authored-By` trailers, `0` internal IDs (`LPI-*`, `M2ML-*`, `SOP-*`, `K-*`, `EXP-*`, `FS-0*`, `E6`, `Track *`), `0` AI vendor/model names, `0` `/home/<user>` paths, `rm -rf` clone post-push (`CLEANUP_OK`).

## Scientific & Engineering Objectives (Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_tropical_ternary_cerny/`)

### 1. Exact Mathematical Analysis & Falsification Across All 3 Bridges
1. **`M2ML-06` — Tropical Newton-Polygon Breakpoints for Piecewise-Linear ReLU / Quantizer Regions:**
   - Formalize the exact tropical Legendre–Fenchel duality between a piecewise-linear convex potential / 1-hidden-layer ReLU / non-uniform Lloyd–Max / piecewise-linear quantizer $\max_{j=1}^m (\alpha_j x + \beta_j)$ and the upper/lower convex hull (Newton polygon!) of the dual point set $\{(\alpha_j, \beta_j)\}$.
   - Prove the exact **tropical vertex-retention theorem**: a hidden neuron / quantizer breakpoint $(\alpha_j, \beta_j)$ is active (non-redundant on $\mathbb{R}$) **iff** it lies strictly on the upper convex hull (exact Newton-polygon vertex!), AND prove the exact **perturbation stability radius** $\delta_{\text{trop}}(j)$ (the minimum weight/threshold quantization noise $\varepsilon_p$ that collapses a Newton-polygon vertex into an interior point, merging two linear regions or dropping a quantizer bin!).
   - Honestly state the exact obstruction separating 1D/convex tropical Newton polygons from deep non-convex multi-layer ReLU networks (difference of tropical polynomials — zero smuggling!).
2. **`M2ML-07` — Trifference Codes ($T(n)$) & Balanced Columns $\to$ Ternary `{-1, 0, +1}` 1.58-Bit Codebook Packing & Sparse Routing:**
   - Map ternary weight/codebook blocks $c \in \{-1, 0, +1\}^n$ under exact **3-way pairwise distinguishability / trifference** (every triple of codewords differs across all 3 symbols `{-1, 0, +1}` in at least one coordinate!):
   - Prove the exact codebook packing capacity & balanced-column sparsity law at $n \in \{1..8\}$ (`T(1..8) = 3, 4, 6, 9, 10, 13, 16, 20`, crediting S. Kurz `arXiv:2310.13563` as `N0`!) AND prove the exact **ternary inner-product separation / collision-free 3-way routing theorem** for trifferent codebooks vs. standard Hamming-distance ternary codebooks (including the exact tradeoff: trifference maximizes 3-way symbol diversity at the cost of much smaller cardinality $T(n) \ll 3^n$ vs. minimum Hamming distance — test honestly in CPU Stage-1!).
3. **`M2ML-08` — Reflected-Norm Variance Lower Bound ($\ge 7V/20$) + Černý Reset Automata $\to$ Sign-Flip/FWHT Variance Floor & Discrete Attention/KV State-Reset Horizons:**
   - **Part 8a (Reflected-Norm Variance Floor):** From `math0#146`'s exact reflected-norm variance bound $\ge \frac{7}{20} V$, prove the exact operational lower bound on residual variance when a random/quantized activation vector undergoes optimal coordinatewise sign-reflection (exact link to diagonal sign-flip randomization $D x$ used before Hadamard/FWHT transforms in `SiliQuant`/`QuIP#`!) — and prove **exact sharpness** AND exact where Hadamard rotation $H_d D x$ escapes the diagonal-only bound!
   - **Part 8b (Černý Synchronizing / Reset Horizon):** For a discrete finite-state cache/attention controller (e.g., deterministic eviction automaton or finite-state quantized recurrent cell with $n$ states and bounded input-action transition monoid), prove when a connected-swap / threshold-eviction policy has a **short synchronizing reset horizon $O(n)$ vs. worst-case quadratic Černý wall $(n-1)^2$** (proving exact state-reset bounds and explicitly tagging the obstruction to continuous-state softmax attention!).

### 2. Zero-Shared-Code Verifier & Controlled CPU Stage-1 Benchmark (`verify_m2ml06_08.py`)
- **Part A (Exact-$\mathbb{Z}/\mathbb{Q}$ Suite):**
  - Tropical Newton-polygon vertex survival & exact vertex-collapse radius $\delta_{\text{trop}}$ under exact rational/dyadic perturbations (`>= 300` exact checks),
  - Trifference `T(1..8)` witness verification, balanced-column sparsity / 3-way routing distinguishability vs. random/Hamming ternary codebooks (`>= 200` exact checks),
  - Reflected-norm variance $\ge 7V/20$ sharpness & sign-flip vs. FWHT comparison + Černý synchronizing word length verification for eviction/reset automata (`>= 200` exact checks).
- **Part B (Controlled CPU Stage-1 Benchmarks — `20` Held-Out Seeds):**
  - (i) Tropical quantizer/ReLU pruning & breakpoint-collapse rate under `FP8/INT4` weight rounding vs. naive magnitude-pruning null,
  - (ii) Ternary $n=8$ codebook (`20` trifferent codewords vs. random & greedy Hamming-distance ternary codebooks of size `20`) on exact 3-way collision-free retrieval & vector quantization distortion (report BOTH wins AND losses honestly!),
  - (iii) Diagonal sign-flip vs. FWHT variance concentration + discrete KV-eviction automaton reset horizon vs. worst-case Černý automaton.
- **Adversarial Controls:** `>= 10` mutation kills across all 3 bridges (interior point falsely marked active, wrong $\delta_{\text{trop}}$ formula, non-trifferent triple accepted, dropped $7/20$ sharpness factor, non-synchronizing automaton claimed synchronizing, etc.) that MUST fail!
- Enforce `3× -I`, emit `M2ML06_08_CERT.json` + `SHA256SUMS`, and pass `$HOME/.local/bin/aletheia audit-check --safety-scan`.

### 3. Mandatory `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` Neighbor Sweep (`U-1..U-5`) + Org PR
- Write `SOP27_WHY_PEEL_M2ML06_08.md` (`BEDROCK_MARKER: YES`) + `FUTURE_BACK_UNLOCKS.md`, and clear `K-15` via `breakthrough_autopeel_check.py --mark-peeled m2ml06_08_tropical_ternary_cerny --treatise ...` (and `__emergence` if flagged).
- Ship clean `apros` PR to `Foundation-0/f0` (or `siliconcordat/siliquant`, matching repo layout; branch `feat/tropical-ternary-cerny-ml-bounds`, `studies/tropical-ternary-cerny-ml-bounds/` + path-scoped 3-mode CI workflow!).
- Verify `3× -I`, `SHA256SUMS`, and `audit-check --safety-scan` inside the clone before pushing; open PR via `--body-file - <<'EOF'`; comment on that repo's open Breakthrough Tracker issue; `rm -rf` clone (`CLEANUP_OK`).

### 4. Final Receipt (`<=22L`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt` with: `VERDICT` (explicitly listing PASS / PARTIAL / REJECT per bridge `M2ML-06`, `M2ML-07`, `M2ML-08`), exact `N1` equations, exact CPU Stage-1 numbers vs nulls, honest obstructions, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER`, `K15_STATUS`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK`.
