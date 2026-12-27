# Stage-2 ML, Quantization, Dynamics & Model-Editing Transfer of Packing, Golden-Ratio, Gyroscope & Fabrication Obstructions

Build a complete, self-contained, machine-checked + exact-rational CPU empirical transfer study in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/deliverable`

## Companion Pure-Mathematics Formalization (Reuse Verified Source Modules!)
The companion pure-math study lives at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication/deliverable`
Read `FINDINGS.md` and inspect `lean/PackingGyroFab/` (706 `Init`-only Lean 4.37.1 theorems across 22 modules, `454` theory + `252` certs).
You may reuse the relevant theory modules from `v19_packing_gyro_fabrication/deliverable/lean/PackingGyroFab/` (verifying SHA-256 identity of every copied source module, excluding `Suite/` if unneeded to keep Lean compile fast!) and add **20–35 new `Init`-only Lean 4.37.1 transfer theorems** bridging those exact operators directly to the 4 ML / quantization / optimization / model-editing mechanisms below!
(Note: in `README.md`, cite the companion pure-mathematics study as `[REDACTED_SECRET:private_org_ref]` study `studies/packing-gyro-fabrication/` — exact PR number will be filled cleanly on ship!)

## 4 Falsifiable ML / Quantization / Model-Editing Transfer Tracks (20 Preregistered Contrasts across 16 Paired Seeds!)
Design 4 concrete, exact-rational (`fractions.Fraction` / integer arithmetic, ZERO floats, 100% deterministic across all 3 Python modes!) multi-seed ML/optimization/quantization experiments with **20 preregistered contrasts across 16 paired seeds** (exact two-sided sign test + Holm-Bonferroni correction, preregistered in `PREREGISTRATION.json` + `PREREGISTRATION.sha256`), testing BOTH wins AND honest reversals/boundaries!

1. **Track A — Online Codebook / Phase Indexing (`Golden.lean`, `Rotation.lean`, `GoldenGaps.lean`):**
   - Compare golden-ratio sequential phase/anchor allocation ($k \varphi \bmod 1$, exact rational convergents / $\mathbb{Z}[\varphi]$ arithmetic) vs rational-step, $\sqrt{2}$-step, and fixed-grid allocation for **anytime / unknown-horizon** online rotary-phase / codebook slot insertion (`golden_spread`, `golden_versus_root_two`).
   - **Mandatory honest boundary contrast (`golden_never_best_for_known_count` & `ratio_jumps_after_eight`):** test FIXED known count $N$ where equal grid strictly beats golden angle (expected reversal!), AND test Fibonacci vs non-Fibonacci step counts (8 vs 9 jump!).

2. **Track B — Vector Quantization Packing & Discrete-Curvature Error (`Lattice.lean`, `Kissing.lean`, `Bearing.lean`):**
   - Compare exact vector quantization MSE / covering-packing efficiency of hexagonal $A_2$ vs $\mathbb{Z}^2$ (`4/3` squared density advantage), FCC vs BCC vs $\mathbb{Z}^3$ (`32/27`, `2`, `27/16`), and $D_4$ vs $\mathbb{Z}^4$ (`4`) on isotropic and structured activation/weight blocks!
   - **Mandatory honest boundary contrasts:**
     - `contacts_do_not_order_density`: verify a 6-contact lattice beats 8-contact BCC on packing/quantization efficiency!
     - `never_round` (`Bearing.lean:365`): verify piecewise-linear / polygonal lookup approximation on a curved norm-sphere keeps an irreducible $\ge 4^{-k}$ chord-arc error floor after $k$ table doublings!
     - Non-isotropic / axis-aligned sparse activation blocks where separable scalar $\mathbb{Z}^d$ quantization competes with or reverses isotropic lattice advantage!

3. **Track C — Orthogonal / Rotational Update Stability & Dissipative Attractor Selection (`Rigid.lean`, `Flip.lean`):**
   - Model 3-axis skew-symmetric / Euler-top rotational parameter dynamics (orthogonal / RoPE / multi-head subspace rotation updates) with unequal inertia/curvature eigenvalues $I_1 < I_2 < I_3$:
     - Show plain explicit Euler updates drift strictly upward in kinetic energy (`explicit_step_drifts`) vs energy-conserving symplectic/Cayley steps!
     - Show perturbation near the intermediate curvature axis $I_2$ undergoes **Dzhanibekov sign-flip reversal** (`middle_axis_flips`, `plate_flip`) while minor/major axes remain stable without dissipation!
     - Show **Explorer-1 internal dissipation** (weight decay / damping at conserved angular momentum) destabilizes the minor-inertia axis and routes trajectories toward the major-inertia minimum-energy axis (`friction_leaves_first_axis`), **PLUS honest boundary contrast (`loss_is_not_enough`)**: when damping decays too rapidly ($\sum \eta_t$ convergent), trajectories stall away from the major axis!

4. **Track D — Additive (LoRA/Adapter) vs Reductive (Pruning/Masking) Model-Editing Non-Containment (`Fabrication.lean`, `Solid.lean`, `Sight.lean`, `Channel.lean`, `Tool.lean`):**
   - Translate the 3 separating solids (`processes_differ`: 26-cell cavity vault = additive-only, 13-cell overhang jack = reductive-only, 38-cell hybrid = both required!) + `corner_remains` / `second_pass` + `joined_parts` into exact structured neural subnetwork / sparse-mask + low-rank-adapter reachability & editing benchmarks:
     - Additive-only edits (layer-by-layer monotone support growth / LoRA addition without cutting pre-existing connections) reach internal feature cavities unreachable by external pruning, yet fail overhang/ungrounded feature masks without temporary scaffolding!
     - Reductive-only edits (external ray / straight-tool pruning masks) carve overhang subnetworks cleanly, yet cannot hollow internal cavities (`enclosed_unseen`), fail bent channels (`connected_but_unreachable`), cannot preserve coupled modules jointly (`joined_parts`), and leave irreducible inner-corner residual error (`corner_remains`, with a second pass of the same pruning operator removing nothing more: `second_pass`)!
     - Hybrid additive+reductive editing strictly expands reachable target subnetworks over either process alone (`processes_differ`)!

## Mandatory Verification, Lean, Oracle & Packaging Requirements
1. **Lean 4.37.1 (`Init`-only, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`opaque`):**
   - Copy verified theory modules from `v19_packing_gyro_fabrication/deliverable/lean/PackingGyroFab/` (excluding `Suite/` if not needed so build stays fast!) + add 20–35 new transfer proofs in `Transfer/`.
   - Include `lean/check.sh` that verifies source-module SHA-256 identity, runs `lake build` (warnings fatal), `$HOME/.local/bin/leanchecker --fresh`, and prints axioms for EVERY named theorem (confirming standard `Init` axioms only). Save clean output to `lean_replay.txt`.
   - **CRITICAL:** Remove `lean/.lake/` completely AFTER `lean/check.sh` passes (`0` `.lake/` dirs anywhere in `deliverable/`!).
2. **Exact Stdlib Python (`fractions.Fraction` / `int`, 0 floats, 0 bare `assert`s in production code):**
   - `PREREGISTRATION.json` + `PREREGISTRATION.sha256`, `study.py`, `verify_exact_oracle.py`, `check_modes.py`, `replay.py`, CSVs, `contrasts.csv`, `oracle_replay.txt`, `mode_checks.json`.
   - Verify all 3 Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) pass with byte-identical outputs!
3. **Clean `apros` Documentation (`0` failures, `0` warnings via `verify_apros_gate.py --dupes --strict`):**
   - Write `README.md`, `FINDINGS.md` (`<= 30` lines, crisp, exact counts + honest reversals/ties + Law-4 `N0`/`N1` + scope limits), and `PACKING_GYRO_FAB_ML_TRANSFER_REPORT.md`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on ALL 3 markdown files until `0` failures and `0` warnings!
   - ZERO internal IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), ZERO `/home/` host paths, ZERO em-dashes (U+2014), ZERO `.html`, ZERO vendor/model/CLI names!
4. **Seal `SHA256SUMS`:**
   - Remove `.lake/`, `__pycache__/`, `.pyc` from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` covering EVERY file in `deliverable/` (excluding `SHA256SUMS` itself) and verify `cd deliverable && sha256sum -c SHA256SUMS` passes `100%` (`0` failures, `TOTAL_FILES = TRACKED + 1`)!

## Strict Hygiene
- `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `OPENBLAS_NUM_THREADS=2`, `python3 -I -B` (CPU-only; DO NOT touch GPU!).
- NEVER run `pkill`, `killall`, or `leanchecker --help`. Cap parallel jobs `<= 4`.
