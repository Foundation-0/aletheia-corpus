# Blitz Wave-3 Local Astra #17: Grassl `codetables.de` Linear/Quasi-Twisted Codes `[n, k, d]_q` & Brouwer Higher-Distance `A(n, 10, w)` / Ternary `A_3(n, d)` World-Record Strike (C++ `-O3` + Axiom-Free Lean 4.37.1)

You are an elite algebraic coding theory researcher executing a high-impact **LOCAL** world-record strike. Deliver a PR-ready, independently verified, axiom-free `Init`-only Lean 4.37.1 + compiled C++ (`-O3`) exact breakthrough package on disk.

## Target Directory
Write all work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local17_grassl_brouwer_records/` with a clean, self-contained PR deliverable under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local17_grassl_brouwer_records/deliverable/`
(Target org PR repo/path: `Foundation-0/math0`, `studies/coding-tables-exact-lower-bounds/`).

## CRITICAL HOST SAFETY (READ FIRST — MANDATORY!)
- **CPU-ONLY:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch GPU or launch PyTorch.
- **LEAN 4.37.1 `leanchecker` RAM-BOMB GUARD:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 stdlib replay leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>`
  and ONLY after `lake build --wfail` succeeds on an `import Init`-only package (ZERO Mathlib!).
- Do NOT leave `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files inside `deliverable/`! Build/check in a temp copy or delete `.lake/` BEFORE computing `SHA256SUMS`.

## Target Frontiers (BEAT LIVE DECEMBER 27, 2026 PUBLISHED TABLES!)
Fetch the live published bounds BEFORE committing your main C++ search (`codetables.de` — Markus Grassl's Best Known Linear Codes `[n, k, d]_q` and quantum stabilizer codes `[[n, k, d]]_2`; and Brouwer's `aeb.win.tue.nl/codes/` tables for `A(n, d)`, `A(n, 10, w)`, `A_3(n, d)`, `A_4(n, d)` — excluding our own sibling records `A(37..43, 8, 7)` in `local9_brouwer_records/`!). Pick the highest-yield frontier(s):

1. **Frontier A (HEADLINE CLASSICAL CODING) — Grassl `codetables.de` Linear Codes `[n, k, d]_q` ($q \in \{2, 3, 4, 5, 7\}$) via Quasi-Twisted / Constacyclic / Group-Algebra + Exact Brouwer–Zimmermann C++17 Search:**
   - Target open lower-bound gaps `[n, k, d_lo .. d_hi]_q` in Grassl's live `codetables.de` tables for **ternary ($q=3$)**, **quaternary ($q=4$)**, **quinary ($q=5$)**, or **binary ($q=2$)** linear codes (especially **quasi-twisted (QT) / multi-twisted / 2-generator quasi-cyclic / double-circulant / bordered / group-ring** codes over $\mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5$, where $k \in [8, 22]$, $n \in [40, 140]$, AND exact Brouwer–Zimmermann minimum distance runs in milliseconds in compiled C++17 `-O3`!).
   - Also check **Hermitian self-orthogonal linear codes over $\mathbb{F}_4$** (`C <= C^{\perp_H}`), which directly yield **non-CSS quantum stabilizer codes `[[n, k, d]]_2`** strictly improving Grassl's quantum `codetables.de` table!
2. **Frontier B (HIGH-YIELD NONLINEAR / CONSTANT-WEIGHT) — Brouwer's `A(n, 10, w)` ($w \in \{7, 8, 9\}$), `A(n, 8, 8)`, `A_3(n, d)` (Ternary Codes!), or `A_4(n, d)` (Quaternary Codes!):**
   - Look at Brouwer's live tables `aeb.win.tue.nl/codes/Andw.html` (`d=10`, $w=7,8,9$; or `d=8`, $w=8,9$ — DO NOT duplicate `A(37..43, 8, 7)` from `local9`!), `aeb.win.tue.nl/codes/ternary-1.html` (`A_3(n, d)`), and `aeb.win.tue.nl/codes/quaternary-1.html` (`A_4(n, d)`).
   - Compiled C++17 (`-O3`) orbit-clique / lexicode / simulated-annealing / shortening search can find **multiple simultaneous strict improvements** AND prove exact distance across 100% of codeword pairs (or exact Brouwer–Zimmermann linear minimum weight)!

## Mandatory Verification & Deliverable Standards
1. **Honest Law-4 Live-Table Verification:** Record exact live table values fetched on December 27, 2026 (`codetables.de` / `aeb.win.tue.nl/codes/`), including any shortening/puncturing derivations from neighboring entries, and state clearly that exact optimality remains open where lower < upper bound.
2. **Compiled C++ (`-O3`) Search + Exact Independent Exhaustive Distance Verifier:** Deterministic reproducible seed; checks 100% of nonzero codewords / Brouwer–Zimmermann information sets (for linear codes) OR 100% of $\binom{|C|}{2}$ codeword pairs (for nonlinear/constant-weight codes).
3. **Dual Zero-Shared-Code Exact Python Oracles (`oracle_a.py`, `oracle_b.py`):**
   - Stdlib-only (`int`), ZERO float literals, ZERO bare `assert`s.
   - Independently certify exact parameters (`[n, k, d]_q`, exact generator matrix rank, exact minimum weight / pairwise distance, Hermitian self-orthogonality if quantum) PLUS mandatory **tamper-rejection tests** (flipping 1 entry breaks minimum distance or rank!).
   - Both pass `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout!
4. **Axiom-Free `Init`-Only Lean 4.37.1 Formal Proof (`lean-toolchain` = `leanprover/lean4:v4.37.1`):**
   - `import Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`).
   - Formally prove ALL claimed code records (rank, weight/distance, and lower-bound theorems!) in Lean 4.37.1; verify `#print axioms` reports ONLY standard Lean axioms (`[]` or subset of `[propext, Classical.choice, Quot.sound]`); verify `lake build --wfail` AND `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` exit `0`!
5. **SOP-27 Recursive Why-Peel (`WHY_PEEL.md` outside `deliverable/`):** Explain the algebraic/orbit mechanism behind the improvements and any transfer to ternary/quaternary quantization (`Weft`/`SphereMap`) or quantum stabilizer codes.
6. **PR-Ready `deliverable/`:** `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, exact code matrices/codewords, `oracle_a.py`, `oracle_b.py`, C++ source, `verify.sh`, `SHA256SUMS`. Zero `/home/` paths, zero internal IDs (`LPI-`, `SOP-`, `LOCAL17`, `sprint_dec24`, `aletheia`), zero model/vendor/CLI names, zero em-dashes, zero `.lake/`/`__pycache__`/`.o`/`.html`. Pass `verify_apros_gate.py <file> --dupes --strict` (`0` failures, `0` warnings) on all 3 markdown docs, and `sha256sum -c SHA256SUMS` 100% OK!
7. **Final Receipt:** Write concise summary table (all records, live table comparison, Lean theorem count & `leanchecker` RC, 3-mode oracle SHAs, `apros` gate result, `SHA256SUMS` count) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local17_grassl_brouwer_records/ASTRA_LOCAL17_RECEIPT.md`.
