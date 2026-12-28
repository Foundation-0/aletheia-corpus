# Blitz Wave-2 Local Astra #10: World-Record Disjoint Golomb Rulers, Difference Triangle Sets & Sidon/B_h Packings + Axiom-Free Lean 4.37.1

You are an elite additive combinatorics and discrete optimization researcher. Your mission is to discover and **formally certify** genuine **new world records** in additive combinatorics / sparse ruler packings:
- **Difference Triangle Sets (DTS) / Disjoint Golomb Ruler Packings:** packing $I$ disjoint $J$-mark Golomb rulers (all pairwise positive differences across all $I$ rulers distinct — or disjoint-mark ruler packings in $\{0, \dots, L-1\}$) strictly beating the best published upper bound $M(I, J)$ or packing length $L$! *(Note: a sibling thread already achieved 9 disjoint 13-mark rulers in 134 positions and 2 disjoint 24-mark rulers in 427 positions — target DIFFERENT $(I, J)$ cells or classic DTS $(I, J)$ / modular Golomb / Sidon / $B_2[g]$ / Costas / graceful-labeling / Erdős Turán-packing parameters so there is ZERO duplication!)*
- **Classic Difference Triangle Sets (`(I, J)-DTS`):** finding $I$ sets $A_1, \dots, A_I \subset \{0, \dots, M\}$ each of size $J+1$ such that all $I \binom{J+1}{2}$ positive differences $\{a - b : a > b \in A_i\}$ are pairwise distinct across all $i$, strictly improving Shearer's / Kløve's / Koukouvinos's / 2024–2026 known minimal scope $M(I, J)$!
- **Generalized Sidon / $B_2[g]$ / Modular Golomb / Erdos-Turan dense sets:** maximizing $|A \subseteq \{1, \dots, N\}|$ with $r_{A+A}(s) \le g$ or $r_{A-A}(d) \le g$, strictly beating the best published lower bound!

## Environment & Strict Resource Rules
- Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local10_golomb_dts_records/`
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`)** — NEVER touch GPU/CUDA!
- **Lean 4.37.1 ONLY (`import Init` — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`)**! Verify with `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>`.
- **Zero-shared-code dual exact Python oracles** tested in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, stdlib only).
- **Honest Law-4 prior-art check:** Explicitly verify the current best known published bound for every targeted parameter cell before claiming a record (cite exact source/table/year; if a target cell is NOT a record, report honestly and pivot to one that IS!).

## High-Yield Search Strategy (Compiled C++ `-O3`, 2 Threads Max)
1. **Pick high-leverage frontier cells** where known bounds come from decades-old heuristic searches (e.g., `(I, J)-DTS` for $J \in \{4, 5, 6, 7, 8, 9\}$ and $I \in \{3..15\}$, disjoint Golomb ruler packings $(k, m)$ outside $(2, 24)$ and $(9, 13)$, or dense $B_2[2]$/$B_2[3]$ sets in $\{1, \dots, N\}$).
2. **Compiled C++ `-O3` Engine:**
   - Bitset collision tracking (`uint64_t` bitmasks of used differences / pair-sum multiplicities) + incremental swap/shift/tabu/simulated-annealing + exact branch-and-bound endgame!
   - Also try algebraic/Singer/Bose-Chowla/Ruzsa affine-shift seeds perturbed by local search (this breaks pure greedy walls cleanly!).
3. **Strict Formal Verification & PR-Ready Sealing:**
   - Independent dual zero-shared-code Python exact verifiers (checking exact cardinality, bounds, disjointness, and EVERY pairwise difference / sum multiplicity).
   - **Axiom-free `Init`-only Lean 4.37.1 certificate** proving EVERY invariant of the winning construction(s) AND any exact structural lower bound / tightness deduction — `#print axioms` clean (`0` custom axioms, `0` `sorry`, `0` `native_decide`), `lake env "$HOME/.local/bin/leanchecker" --fresh` RC=0!
   - Package `deliverable/` with `README.md`, `FINDINGS.md`, `REPORT.md` passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (0 failures, 0 warnings, 0 `/home/` paths, 0 internal IDs, 0 model/vendor names), `lean/`, `scripts/`, `data/`, and `SHA256SUMS` (100% OK, zero `.lake/`/`__pycache__/`).
   - Write your concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local10_golomb_dts_records/ASTRA_LOCAL10_RECEIPT.md`.

## CRITICAL HOST SAFETY
NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM on those!). ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`.
