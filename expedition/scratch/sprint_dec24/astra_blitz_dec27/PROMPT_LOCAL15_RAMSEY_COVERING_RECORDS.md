# Blitz Wave-3 Local Astra #15: Small Ramsey Numbers (Radziszowski Dynamic Survey) & Covering Design (`C(v,k,t)`) World-Record Strike (C++ `-O3` + Axiom-Free Lean 4.37.1)

You are an elite extremal combinatorics and Ramsey-theory mathematician executing a high-impact **LOCAL** world-record strike. Deliver a PR-ready, independently verified, axiom-free `Init`-only Lean 4.37.1 + compiled C++ (`-O3`) exact breakthrough package on disk.

## Target Directory
Write all work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/` with a clean, self-contained PR deliverable under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/deliverable/`
(Target org PR repo/path: `Foundation-0/math0`, `studies/ramsey-and-covering-records/`).

## CRITICAL HOST SAFETY (READ FIRST — MANDATORY!)
- **CPU-ONLY:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch GPU or launch PyTorch.
- **LEAN 4.37.1 `leanchecker` RAM-BOMB GUARD:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 stdlib replay leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>`
  and ONLY after `lake build --wfail` succeeds on an `import Init`-only package (ZERO Mathlib!).
- Do NOT leave `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files inside `deliverable/`! Build/check in a temp copy or delete `.lake/` BEFORE computing `SHA256SUMS`.

## Target Frontiers (PRIORITIZE RADZISZOWSKI RAMSEY NUMBERS FIRST!)
Check the live published tables (Radziszowski's *Small Ramsey Numbers* Dynamic Survey DS1 rev. 17+, `erdosproblems.com`, and Dan Gordon's **La Jolla Covering Repository `ljcr.dmgordon.org`**) BEFORE committing your main C++ search, so every improvement strictly beats the LIVE December 27, 2026 published record!

1. **Frontier A (HEADLINE PRIORITY) — Strict Lower-Bound Record in Radziszowski's Small Ramsey Numbers Table:**
   - **Classical 2-color & Multicolor Clique Ramsey Numbers:**
     * $R(3, k)$ ($k = 10..15$), $R(4, k)$ ($k = 6..12$), $R(5, k)$ ($k = 5..9$), $R(6, 6)$ (known $\ge 102$), $R(3, 3, 4)$ (known $= 30$), $R(3, 3, 5)$ (known $\ge 45$), $R(3, 4, 4)$ (known $\ge 55$), $R(3, 3, 3, 4)$ (known $\ge 87$), $R(3, 3, 3, 3, 3)$ (5 colors, known $\ge 162$), $R(4, 4, 4)$ (known $\ge 128$).
     * **2-block / $k$-block circulant, Cayley over finite groups ($\mathbb{Z}_n$, $\mathbb{Z}_p \times \mathbb{Z}_q$, dihedral, semidirect products), and algebraic/Paley-perturbation graphs** searched via compiled bit-packed C++17 (`g++ -O3 -march=native`) simulated annealing + exact bitmask Bron–Kerbosch / clique verifier!
   - **Graph Ramsey Numbers ($R(C_4, K_n)$, $R(C_6, K_n)$, $R(K_4 - e, K_n)$, $R(B_n, B_m)$, $R(C_4, C_4, K_n)$, $R(C_4, C_4, C_4, C_4)$):**
     * Radziszowski's Dynamic Survey maintains exact tables for $R(C_4, K_n)$ ($n = 9..15$: e.g., $R(C_4, K_9) \in [30, 36]$, $R(C_4, K_{10}) \in [34, 42]$, $R(C_4, K_{11}) \in [39, 50]$, etc.), $R(K_4 - e, K_n)$ ($n = 7..12$), and multicolor cycle-clique Ramsey numbers! A bit-packed C++17 search over circulant, block-circulant, and general graphs with exact $O(1)$ bitmask $C_4$-free + clique-number checks can test millions of graphs per second and break live Radziszowski table bounds cleanly!
2. **Frontier B (HIGH-YIELD SECONDARY / PARALLEL) — Strict Upper-Bound Records in Dan Gordon's La Jolla Covering Repository (`C(v, k, t)`) or Turán Numbers `T(v, k, t)`:**
   - If Frontier A yields a strict Ramsey lower-bound record (even ONE!), focus all formalization effort on proving it rock-solid (plus adjacent cells if found!).
   - Otherwise (or alongside if fast), target **Covering Designs $C(v, k, t)$** (minimal families of $k$-subsets of $[v]$ covering all $t$-subsets, strictly beating live `ljcr.dmgordon.org` upper bounds for $t \in \{3, 4, 5\}$ via compiled C++17 orbit-sum / tabu / simulated-annealing search — e.g. $C(v, 5, 3)$, $C(v, 6, 3)$, $C(v, 6, 4)$, $C(v, 7, 4)$, $C(v, 8, 4)$!).

## Mandatory Verification & Deliverable Standards
1. **Honest Law-4 Live-Table Verification:** Cite the exact live published value (Radziszowski DS1 / `ljcr.dmgordon.org` / arXiv papers up to Dec 2026) for EVERY claimed improvement! Clearly state that exact optimality remains open where applicable.
2. **Compiled C++ (`-O3`) Search + Exact Independent Exhaustive Checker:** Reproducible seed, deterministic output, checks 100% of forbidden subgraphs (e.g., EVERY $C_4$ / $K_s$ / $K_t$ via bitmask Bron–Kerbosch or exact $t$-subset coverage).
3. **Dual Zero-Shared-Code Exact Python Oracles (`oracle_a.py`, `oracle_b.py`):**
   - Stdlib-only (`int`), ZERO float literals, ZERO bare `assert`s.
   - Independently certify the entire witness (e.g., exact absence of red $H_1$ and blue $H_2$ on ALL subsets, OR exact coverage of all $\binom{v}{t}$ $t$-subsets), PLUS mandatory **tamper-rejection test** (flipping 1 edge or removing 1 block MUST trigger failure!).
   - Both pass `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout!
4. **Axiom-Free `Init`-Only Lean 4.37.1 Formal Proof (`lean-toolchain` = `leanprover/lean4:v4.37.1`):**
   - `import Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`).
   - Formally prove the exact witness validity (and strict Ramsey lower bound / covering upper bound theorem!) in Lean 4.37.1; verify `#print axioms` reports ONLY standard Lean axioms (`[]` or subset of `[propext, Classical.choice, Quot.sound]`); verify `lake build --wfail` AND `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` exit `0`!
5. **SOP-27 Recursive Why-Peel (`WHY_PEEL.md` outside `deliverable/`):** Explain the exact structural/symmetry obstruction broken by the witness and what larger family / generalization it opens.
6. **PR-Ready `deliverable/`:** `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, `oracle_a.py`, `oracle_b.py`, C++ source, data, `verify.sh`, `SHA256SUMS`. Zero `/home/` paths, zero internal IDs (`LPI-`, `SOP-`, `LOCAL15`, `sprint_dec24`, `aletheia`), zero model/vendor/CLI names, zero em-dashes, zero `.lake/`/`__pycache__`/`.o`/`.html`. Pass `verify_apros_gate.py <file> --dupes --strict` (`0` failures, `0` warnings) on all 3 markdown docs, and `sha256sum -c SHA256SUMS` 100% OK!
7. **Final Receipt:** Write concise summary (exact table comparison, Lean theorem count & `leanchecker` RC, 3-mode oracle SHAs, `apros` gate result, `SHA256SUMS` count) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/ASTRA_LOCAL15_RECEIPT.md`.
