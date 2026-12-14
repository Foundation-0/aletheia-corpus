# Astra Build 1 (`COMMERCIAL_PRODUCT`): Blueprint Quote Engine — Two-Order Purchase-Ambiguity Detector, Kantorovich Cutting-Stock Optimizer & Maxwell Reciprocal Statics Verifier

VALUE_GATE_CATEGORY: COMMERCIAL_PRODUCT
TANGIBLE_DELIVERABLE: One condensed PR on private aska-physical/[REDACTED_SECRET:private_org_ref] implementing and verifying the two-order purchase-ambiguity detector (catching tolerance-induced discrete BOM/cost flips), Kantorovich (1939) exact discrete cutting-stock optimizer with kerf sensitivity, and Maxwell (1864) exact-Q planar-dual reciprocal truss verifier (<5 ms), passing 1,000-case kill-gates with zero false releases and zero client bytes.
WHY_FRONTIER_ULTRA: Constructing exact rational sensitivity certificates across piecewise-constant integer purchasing thresholds (floor/ceil stock counts and kerf-coupled Kantorovich cutting-stock optima) coupled with exact planar-dual Maxwell graphic statics equilibrium verification requires deep combinatorial optimization, exact projective/rational algebra, and adversarial counterexample construction.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; builds core commercial safety and cost-accuracy engines directly on the private [REDACTED_SECRET:private_org_ref] product with falsifiable 1,000-case kill-gates.

## Context & Hard Privacy / Resource Rules
- **Target Repo:** `[REDACTED_SECRET:unix_home_path]/Projects/[REDACTED_SECRET:private_org_ref]` (`aska-physical/[REDACTED_SECRET:private_org_ref]`).
- **PRIVACY HARD GATE:** Verify `gh repo view aska-physical/[REDACTED_SECRET:private_org_ref] --json isPrivate` is `true` BEFORE pushing. **NEVER** read, copy, reference, or commit anything from `[REDACTED_SECRET:unix_home_path]/private-data/` or any client PDFs, spreadsheets, client names, or raw prices. All tests and benchmarks MUST use pure synthetic exact-$\mathbb{Q}$ / integer geometry cases.
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), RAM `< 1.5 GiB`, use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B` (zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` host paths, zero secrets, zero internal workflow IDs like `LPI-*`/`SOP-*`/`Track S*`, natural prose on PR/README/code).
- **Reference Context:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_ASTRA_F9_RUT_BREAKOUT_HISTORIA_DEC12.md` (specifically the Blueprint purchasing ambiguity, Kantorovich cutting-stock, and F3 mechanics sections) and inspect the existing codebase in `[REDACTED_SECRET:unix_home_path]/Projects/[REDACTED_SECRET:private_org_ref]`.

## Core Engineering & Mathematical Deliverables
1. **Two-Order Purchase-Ambiguity Detector (Exact-$\mathbb{Q}$ Tolerance-to-BOM Certificate):**
   - Problem: Even when geometric chain closure verifies at `100%` within drawing tolerance (e.g. `1/48` or `±0.25"`), distinct tolerance-feasible realizations can flip discrete purchasing quantities and total quote cost — e.g. synthetic `144+144` in vs `145+143` in runs both sum to `24 ft` and pass `1/48` tolerance, yet flip post counts from `6` to `7` (`3,000` -> `3,100` cents), and even a `0.25"` tolerance shift can trigger a discrete SKU/stock jump.
   - Implement an exact rational (`fractions.Fraction` / integer arithmetic, zero floating-point boundary rounding errors) **two-order ambiguity detector** that takes a blueprint specification + measurement tolerances + discrete purchasing rules (spacing rules, stock lengths, kerf, SKU tiers) and computes:
     - **Order 1 (Geometric Closure & Consistency):** Exact feasibility / tolerance envelope check.
     - **Order 2 (Purchasing-Decision Invariance):** Exact verification of whether the induced discrete BOM vector and total quote cost are **constant** across the entire tolerance polytope, OR construction of a **minimal explicit witness pair** `(x_a, x_b)` inside tolerance with `BOM(x_a) != BOM(x_b)` and exact `delta_cost_cents`, forcing a `HOLD_AMBIGUOUS` verdict instead of silent auto-release!
   - Include canonical regression tests reproducing both the `144+144` vs `145+143` (`6->7` posts, `3000->3100` cents) flip and the `0.25"` boundary flip.

2. **Kantorovich (1939) Exact Discrete Cutting-Stock Optimizer + Kerf Sensitivity:**
   - Implement an exact discrete cutting-stock solver (exact integer/rational pattern generation + branch-and-bound / exact LP relaxation dual lower bound, zero float-only heuristic claims) handling both **zero saw-kerf** and **arbitrary positive saw-kerf**.
   - Explicitly reproduce Kantorovich's (1939) classic two-stock benchmark as an exact test: **`161` kits** at zero cut loss and **exact `160` kits** for any positive kerf loss through `50 mm`!
   - Integrate with the Order-2 ambiguity detector so kerf tolerance uncertainty (e.g., saw blade width tolerance `[k_min, k_max]`) or cut-length tolerance automatically detects whether the optimal kit/bar count flips!

3. **Maxwell Graphic Statics (1864) Exact-$\mathbb{Q}$ Planar-Dual Reciprocal Truss Verifier (`< 5 ms`):**
   - Implement an exact rational planar-dual reciprocal force-diagram builder & static-equilibrium verifier for 2D pin-jointed trusses (checking Maxwell count, self-stress space, exact nodal equilibrium `sum F_x = 0, sum F_y = 0`, and reciprocal polygon closure in exact `Fraction` arithmetic).
   - Explicitly include the F9 mechanics counterexample (stiffness `39/4`, two-cell displacement giving `-1784/15` in the specified `F3` model despite positive stress on mechanisms) as a negative regression test proving the verifier does NOT conflate mechanism stress positivity with full structural stability!
   - Benchmark median and p95 verification time on realistic 2D trusses (target `< 5 ms` per truss on CPU).

4. **Falsifiable 1,000-Case Benchmark & Verification Gates:**
   - Build and run a reproducible, deterministic `1,000`-case synthetic benchmark suite (mix of genuinely invariant blueprints and adversarial near-threshold / tolerance-ambiguous / kerf-sensitive blueprints) measuring:
     - **False releases:** MUST be **`0 / 1,000`** (hard safety gate!),
     - **Auto-release coverage on genuinely invariant cases:** target **`>= 80%`**,
     - **Review speedup / manual-audit touch reduction** (auto-released invariant cases vs full manual audit): target **`>= 30%`**,
     - **Maxwell reciprocal verifier latency:** median & p95 `< 5 ms`.
   - Run full existing + new tests in 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library code), verify C11/Lean components remain clean if present, and run `$HOME/.local/bin/aletheia audit-check --safety-scan` on the repo (`PASS`).

## Shipping & Deliverable
- Create ONE clean feature branch off `main` (e.g. `feat/ambiguity-kantorovich-maxwell`), commit cleanly (zero `__pycache__`, zero client files, `WEIGHTS=0`, zero `/home/<user>` paths), verify `isPrivate == true`, push to `origin`, and open **ONE condensed PR** on `aska-physical/[REDACTED_SECRET:private_org_ref]` with clear engineering prose.
- Write a concise `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B1_BLUEPRINT_AMBIGUITY_DEC12.md` listing: PR URL + commit SHA, exact 1,000-case kill-gate metrics (false releases, invariant coverage, review speedup, Maxwell latency), Kantorovich `161/160` & `144+144` vs `145+143` & `-1784/15` witness checks, and 3-mode + `audit-check` verification verdicts.
