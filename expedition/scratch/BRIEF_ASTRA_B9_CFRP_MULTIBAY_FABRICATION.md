# Astra Build 9 (`PRODUCTION_SYSTEM`): `aska-physical/cfrp-truss` — Multi-Bay Exact-Q Prestress Buckling, Tendon-Tolerance Ambiguity & Kantorovich CFRP Stock Cutting Engine

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One condensed PR on aska-physical/cfrp-truss (feat/multibay-buckling-and-fabrication) integrating an exact-Q multi-bay tangent-stiffness (K_mat + K_geo) Sylvester inertia buckling verifier (catching alternating multi-bay snap-through invisible to single-bay equilibrium and anchor checks), a fabrication-tolerance ambiguity detector for discrete CFRP tendon/anchor SKU jumps, and a Kantorovich exact discrete CFRP rod/laminate cutting-stock optimizer with saw-kerf sensitivity in Python and C11.
WHY_FRONTIER_ULTRA: Transferring exact rational Sylvester inertia multi-bay prestress buckling verification and piecewise-constant tolerance-to-BOM sensitivity certificates directly onto realistic anisotropic/pre-tensioned CFRP structural trusses (where tendon prestress, shear-anchor compliance, kerf waste, and discrete splice-kit counts couple non-smoothly) requires frontier structural mechanics, exact rational linear algebra, combinatorial optimization, and portable C11 verification.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; delivers practical structural-safety and manufacturing-cost certification software directly inside the aska-physical engineering repository.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/cfrp-truss-multibay` on fresh branch `feat/multibay-buckling-and-fabrication` off `origin/main` (`aska-physical/cfrp-truss`). Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4b-cfrp-truss`.
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX GPU has Xid 119, NEVER invoke CUDA!), peak RAM strictly `< 1.5 GiB`, total test + benchmark runtime `< 60s`. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B`, portable C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean).
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`Track S*`/`F9`), natural prose on PR/README/code.
- **Inspect Existing Code First:** Read `README.md`, `Makefile` / `pyproject.toml`, Python/C11 source modules, and `tests/` in `[REDACTED_SECRET:unix_home_path]/Projects/cfrp-truss-multibay` so all new structural/manufacturing modules compose cleanly with existing CFRP anchor load-sharing, shear, confinement, and sensing checks!

## Core Engineering & Scientific Deliverables
1. **Multi-Bay Exact-$\mathbb{Q}$ Tangent-Stiffness Prestress Buckling Certifier (Curing Single-Bay Blind Spots):**
   - Single-bay static equilibrium, member stress limits, and anchor load-sharing checks can ALL pass `100%` while a multi-bay prestressed CFRP truss (`2`-bay, `3`-bay, `4`-bay continuous spans) buckles via an alternating or sub-harmonic coupled mode where $u^\top (K_{\mathrm{mat}} + K_{\mathrm{geo}}(T)) u < 0$!
   - Implement an exact rational (`fractions.Fraction` / exact integer Sylvester/$LDL^\top$ inertia engine — zero floating-point pivot sign flips!) multi-bay prestressed truss stability certifier taking bay geometry, CFRP axial/joint stiffnesses, and tendon prestress $T$:
     - Computes exact Sylvester inertia `(n_pos, n_zero, n_neg)` for single-bay (`1`-bay) AND multi-bay (`2`-bay, `3`-bay, `4`-bay) continuous spans,
     - Certifies exact critical tendon prestress / stiffness ratio $T_{\mathrm{crit}} / k$ (to strict rational bracket `< 1e-9`) and emits an **independently verifiable exact rational buckling witness vector** $u \in \mathbb{Q}^n$ whenever unstable,
     - Explicitly checks **even vs odd bay-count parity blindness** (showing where a `3`-bay check misses an alternating `2`-bay / `4`-bay buckling mode!).
   - Run a deterministic **`500`-truss parametric engineering sweep** quantifying: (a) how many single-bay-safe CFRP truss designs fail multi-bay buckling, (b) `0 / 500` false-safe releases by the new certifier cross-checked against an independent floating-point eigensolver (`100%` inertia agreement!), and (c) CPU median/p95 verification latency.

2. **Fabrication-Tolerance Purchase-Ambiguity Detector + Kantorovich CFRP Stock Cutting Optimizer (Python + C11):**
   - Real CFRP pultruded rods/laminates come in fixed stock lengths (e.g., `6.0 m` / `12.0 m` standard lengths) with saw/diamond-blade kerf loss (`2–6 mm`), discrete splice-coupler / wedge-anchor packs, and shop-drawing tolerances (`±2 mm` / `±1/8"`).
   - Implement:
     - **Exact Kantorovich (1939) discrete cutting-stock optimizer** (exact integer/rational pattern solver with positive diamond-blade kerf sensitivity, verifying exact optimal stock-bar count & material waste %, plus fast portable **C11** kernel compiled with `-O3 -Wall -Wextra -Werror` & ASan/UBSan!),
     - **Exact two-order fabrication-tolerance ambiguity detector** that checks whether any geometry or kerf perturbation within specified shop tolerance (`[L - tol, L + tol]`, `[kerf_min, kerf_max]`) flips the discrete required stock bar count, splice-coupler count, or anchor-kit SKU count — emitting an explicit minimal worst-case witness pair `(spec_a, spec_b)` and exact delta cost (`HOLD_AMBIGUOUS` vs `CERTIFIED_INVARIANT`)!
   - Run a deterministic **`500`-job synthetic manufacturing suite** measuring: **`0 / 500` false invariant releases**, auto-release coverage on genuinely invariant jobs, exact kerf-induced stock-jump detection rate, and C11 vs Python throughput.

3. **Full Verification & Condensed PR:**
   - Run all existing + new tests in 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library code), build & run C11 with `-O3 -Wall -Wextra -Werror` AND ASan/UBSan (`-fsanitize=address,undefined`), and run `$HOME/.local/bin/aletheia audit-check --safety-scan .` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
   - Commit cleanly on `feat/multibay-buckling-and-fabrication`, push to `origin`, and open **ONE condensed PR** on `aska-physical/cfrp-truss`, confirming GitHub CI checks pass!

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B9_CFRP_MULTIBAY_DEC12.md` with: PR URL + commit SHA + CI verdict, `500`-truss multi-bay buckling sweep results (single-bay false-safe rate vs `0/500` compiler false-safe rate, exact parity-blindness witness, eigensolver agreement, latency), `500`-job fabrication ambiguity & Kantorovich kerf-jump results (`0/500` false releases, C11 throughput), and 3-mode + ASan/UBSan + `audit-check` receipts.
