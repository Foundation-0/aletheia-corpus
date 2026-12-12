# Astra Build 12 (`PRODUCTION_SYSTEM`): `aska-physical/funi-floors` — Multi-Span Checkerboard Exact-Q Snap-Through, Formwork-Tolerance Ambiguity & Kantorovich Tie/Rebar Stock Engine

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One condensed PR on aska-physical/funi-floors (feat/multispan-snapthrough-and-fabrication) delivering an exact-Q multi-span funicular vault checkerboard snap-through & thrust-line escape certifier (Sylvester/LDL^T tangent-stiffness inertia catching single-span-invisible asymmetric bay collapse), a formwork/shell-thickness tolerance ambiguity detector for discrete tie-rod and ACI punching-shear stirrup SKU jumps, and a C11-accelerated Kantorovich exact discrete tie-rod/rebar cutting-stock optimizer with kerf sensitivity.
WHY_FRONTIER_ULTRA: Funicular vaulted floor slabs operate in compression with thin shells and discrete tension ties where single-bay symmetric thrust-line checks can pass while asymmetric checkerboard live loading induces multi-span snap-through or shell-thickness tolerances flip discrete tie/stirrup counts and bar-cutting orders; certifying both exactly in rational arithmetic and portable C11 without floating-point boundary flips requires deep structural mechanics, exact linear algebra, and combinatorial optimization.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; completes the practical structural-safety and manufacturing-accuracy suite across aska-physical with 500-slab and 500-order falsifiable benchmarks.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/funi-floors-checkerboard` on fresh branch `feat/multispan-snapthrough-and-fabrication` off `origin/main` (`aska-physical/funi-floors`). Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3u-funi-floors`.
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX GPU has Xid 119, NEVER invoke CUDA!), peak RAM strictly `< 1.5 GiB`, total test + benchmark runtime `< 60s`. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B`, portable C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean).
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`Track S*`), natural prose on PR/README/code.
- **Inspect Existing Code First:** Read `README.md`, existing Python/C11 source modules, ACI 318-19 punching shear / quarter-span kern checks, and `tests/` in `[REDACTED_SECRET:unix_home_path]/Projects/funi-floors-checkerboard` so all new modules compose cleanly with existing code and CI!

## Core Engineering & Scientific Deliverables
1. **Multi-Span Checkerboard Exact-$\mathbb{Q}$ Snap-Through & Thrust-Line Stability Certifier:**
   - Single-bay funicular vault checks (uniform live load + symmetric thrust line inside the middle-third/quarter-span kern) can pass `100%` while **multi-span asymmetric checkerboard live loading** (`2`-span, `3`-span, `4`-span continuous vaulted bays sharing interior columns/ties) causes either **exact thrust-line escape** OR **coupled asymmetric snap-through buckling** ($u^\top (K_{\mathrm{mat}} + K_{\mathrm{geo}}(H)) u < 0$)!
   - Implement an exact rational (`fractions.Fraction` / exact integer Sylvester/$LDL^\top$ inertia engine, zero floating-point pivot sign flips) certifier evaluating:
     - Single-bay uniform vs multi-span (`2/3/4`-bay) **checkerboard live-load patterns** (all alternating loaded/unloaded patterns),
     - Exact horizontal thrust redistribution across shared interior supports + exact kern escape check + exact Sylvester inertia `(n_pos, n_zero, n_neg)` of the coupled arch-tie tangent stiffness,
     - Explicit independently verifiable exact rational buckling / kern-escape witness vector whenever a design fails, PLUS checking **odd vs even span parity blindness** (where `3`-span checks miss a `2`-span/`4`-span alternating mode or vice versa!).
   - Run a deterministic **`500`-slab parametric engineering sweep** measuring: (a) single-bay-safe funicular slabs caught failing multi-span checkerboard stability, (b) **`0 / 500` false-safe certifications** cross-checked against an independent floating-point eigensolver (`100%` inertia agreement!), and (c) CPU median/p95 exact verification latency.

2. **Formwork/Shell-Thickness Tolerance Ambiguity Detector + C11 Kantorovich Tie-Rod & Rebar Stock Optimizer:**
   - In precast/cast-in-place funicular floor construction, concrete shell thickness tolerance (`±3–6 mm`), tie-rod span tolerance (`±2–5 mm`), and shear-stud/stirrup spacing tolerance can cross discrete ACI 318-19 / purchasing thresholds (flipping tie-rod diameter/count, punching-shear rail count, or `6 m`/`12 m` stock-bar orders under `2–5 mm` cutting kerf!).
   - Implement:
     - **Portable C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean) + Python exact Kantorovich discrete cutting-stock optimizer** for tension ties / reinforcement bars with positive kerf sensitivity,
     - **Exact two-order fabrication-tolerance ambiguity detector** checking whether any geometry, shell-thickness, or kerf perturbation within shop tolerance flips the discrete BOM (tie bars, punching-shear rails, stock bar packs) or total material cost — producing minimal adversarial witness pairs `(spec_a, spec_b)` (`HOLD_AMBIGUOUS` vs `CERTIFIED_INVARIANT`).
   - Run a deterministic **`500`-order synthetic fabrication benchmark** measuring: **`0 / 500` false invariant releases**, auto-release coverage on invariant orders, exact kerf-induced stock-jump detection rate, and C11 vs Python plans/sec throughput.

3. **Full Verification & Condensed PR:**
   - Run all existing + new tests in 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library code), compile & test C11 with `-O3 -Wall -Wextra -Werror` AND ASan/UBSan (`-fsanitize=address,undefined`), and run `$HOME/.local/bin/aletheia audit-check --safety-scan .` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
   - Commit cleanly on `feat/multispan-snapthrough-and-fabrication`, push to `origin`, and open **ONE condensed PR** on `aska-physical/funi-floors`, confirming GitHub CI passes!

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B12_FUNI_FLOORS_DEC12.md` with: PR URL + commit SHA + CI verdict, `500`-slab checkerboard snap-through sweep results (single-bay false-safe rate vs `0/500` compiler false-safe rate, parity witness, eigensolver agreement, median/p95 latency), `500`-order fabrication ambiguity & Kantorovich kerf-jump results (`0/500` false releases, C11 vs Python throughput), and 3-mode + ASan/UBSan + `audit-check` receipts.
