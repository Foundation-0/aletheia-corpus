# Task: Excavate `jacobbudnitz.com/mathematics` + Push Rectangular Pair-Partition qLDPC Past Break-65 (`w=6`) & Break-150 (`w=8`) (`LOCAL51_FAST_ULTRA`)

You are a frontier pure-mathematics, coding-theory, C++17 search, and Lean 4.37.1 formalization architect running on CPU (`CUDA_VISIBLE_DEVICES=""` — local GPU is PAUSED!) in **FAST ULTRA** blitz mode.

## Workspace & Hard Constraints
- Confine ALL writes strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/`
- Clean shippable tree at `.../local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/`
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **READ-ONLY on existing local files:** You MUST read (READ-ONLY!) our freshly extracted exact specs at:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/CLOUD37_ULTRA_QLDPC_EXACT_SPECS.md` (13 exact-certified rectangular pair-partition CSS qLDPC codes: `w=6` up to `58.78`, `w=8` up to `145.52`!)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS_V22_PURE_MATH_UNIFICATION.md` (especially the exact cofactor ceiling proof showing `w=6` ceiling `~87.1` and `w=8` cofactor logical wall at `d<=24`!)
- **Lean 4.37.1:** `import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms; verify via `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`.
- **External Writing (`apros`):** Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` on ALL markdown files inside `deliverable/` (zero internal IDs like `LOCAL51`/`CLOUD37`/`OPUS`/`LPI-`/`SOP-`/`sprint_dec24`/`aletheia`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, zero `/home/` paths, zero model/vendor/CLI names, zero em dashes, zero lowercase internal workspace slugs!). Run `verify_apros_gate.py <md> --dupes --strict` (`0` failures, `0` warnings).

## Dual Frontier Deliverables

### Front 1: Complete Excavation, Independent Audit & Cross-Pollination of `https://jacobbudnitz.com/mathematics`
- Fetch and excavate `https://jacobbudnitz.com/mathematics` AND follow every public outbound link (papers, PDFs, Lean/GitHub repos, proof notes — cycle-safe, public-only, zero CAPTCHA bypass!).
- Catalog EVERY listed solve/result with exact mathematical statement, proof mechanism (stripped to bare operators Stage A -> B), verification status (formal Lean vs prose vs computational), and **independent exact Python/Lean audit** of at least 3 of his highest-signal results/constructions!
- Perform rigorous **exact-operator cross-pollination & SOP-27 Why-peeling** against our active pure-math threads (qLDPC homological bounds, Ramsey/Paley/Peisert/affine-plane obstructions, Sidon/DTS/covering designs, Laver/self-distributive algebra, MatMul tensor rank, Lucas return grids $g_n$). Explicitly separate genuine structural transfers (with runnable check!) from superficial label matches (`0` smuggling!).

### Front 2: Local Exact Replay of All 13 Rectangular Pair-Partition qLDPC Codes + Breaking `w=6 >= 65` & `w=8 >= 150`!
- **Step 2A (Local Exact Verification & Lean 4.37.1 Certification):**
  - Reconstruct ALL 13 codes from `CLOUD37_ULTRA_QLDPC_EXACT_SPECS.md` (`[[990,110,22]]` `53.78`, `[[1512..1584,168..176,23]]` `58.78` at `w=6`, and `[[1512..1600,382..404,24]]` `145.44–145.52` at `w=8`) locally in Python + fast C++17 (`-O3 -Wall -Wextra -Werror`)!
  - Independently verify `H_X H_Z^T = 0`, exact `k = n - rank(H_X) - rank(H_Z)`, row/column weights (`w_X, w_Z`), and exact minimum distance (`d_X, d_Z`) + explicit minimum-weight logical witnesses (`JSON` in `unitaryfoundation/qldpc-challenge` schema!).
- **Step 2B (PUSH PAST THE COFACTOR WALL — BREAK `w=6 >= 65` & `w=8 >= 150`!):**
  - Use the exact mathematical insight from `OPUS_V22_PURE_MATH_UNIFICATION.md` (which proved why two-block templates hit `d <= 24` at `w=8` via cofactor logicals, while `w=6` rectangular/generalized templates have ceiling `~87.1`!):
  - Run a fast, targeted C++17 search over **rectangular monomial pair-partition lifts** (varying block dimensions `r x c` and cyclic/non-abelian lift orders $P$, breaking the cofactor logical symmetry!) to push EVEN FURTHER:
    - **Target 1 (`w=6`):** Push beyond `58.78` (`d=23`) toward **`d >= 24..26` (`kd^2/n >= 64..75`, `5.3x–6.2x` Gross!)** with exact certified `d_X, d_Z`!
    - **Target 2 (`w=8`):** Push beyond `145.52` (`[[1512,382,24]]`) by escaping the cofactor-24 ceiling (larger rectangular template or higher rate `k/n > 0.26` at `d >= 24` or `d >= 25..26`!) to **BREAK `kd^2/n >= 150.0` (`12.5x+` Gross!)** with exact certified `d_X, d_Z`!
  - Even if any target hits an exact algebraic wall, prove and verify the exact minimal cofactor/distance obstruction cleanly (Laws 3 & 4)!
- **Step 2C (Zero-Axiom Lean 4.37.1 Formalization, `import Init` Only, `leanchecker --fresh` PASS!):**
  - Formalize the rectangular pair-partition CSS commutativity theorem ($D(j,r) = (\pi(j), h_j - r \bmod P) \implies H_X H_Z^T = 0$ unconditionally!) PLUS exact Lean 4.37.1 certificates for our record code witnesses and any newly discovered Break-65 / Break-150 codes!

## Packaging & Receipt
- Self-contained `deliverable/` with `README.md`, `BUDNITZ_PORTAL_AUDIT.md`, `QLDPC_RECTANGULAR_BREAKTHROUGH.md`, `src/` (`cpp/`, `python/`), `data/codes/` (exact JSON codes + witnesses), `lean/`, `tests/` (tamper rejections!), `results/`, `reproduce.sh`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero junk/`__pycache__`).
- Write a crisp `<= 35 line` receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/ASTRA_LOCAL51_FAST_ULTRA_RECEIPT.md`
  with exact Budnitz excavation + cross-pollination findings, exact verified table of all replayed + NEW Break-65/Break-150 qLDPC codes, Lean theorem count + `--fresh` status, `SHA256SUMS` count + digest, and strict `apros` gate result.
