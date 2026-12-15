# [FRONTIER_SCIENCE] Track 1A Phase 2 (`EXP-PALOMAR-2PT-ATY-BALA-1`): Finalize Section A (Hyperbolic Atiyah–Sutcliffe $n=4$ Exact Certificate) + Self-Audit Theorem B + Verify Both Pure-`Init` Lean Proofs

You timed out at `1560s` right at the finish line of an extraordinary breakthrough inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/`:
- **Section B (`FINDINGS.md` L1–156):** Already written! Complete global if-and-only-if classification of $v_{m,s}(np^r;c) - v_{m,s}(np^{r-1};c) \equiv 0 \pmod{p^{3r}}$ iff $c=0 \lor (c=-4 \land s\in\{1,2\})$, plus `BalaSupercongruence.lean` (`150L`) and `2,430` exact grid cases (`PASS`).
- **Section A (Hyperbolic Atiyah–Sutcliffe):** Already ran `conv.cpp`, `interior2.py`, `reduce.py`, `planar.py`, `verify_hyp_atiyah_sutcliffe.py`, `HypAtiyahSutcliffe.lean` (`111L`), and produced `verification/product.log` (`lower bound support 2019607 negative 0, L-independent 100510 PASS`) and `verification/convex.{1,2,3}.log` (`PASS`).

**DO NOT redo completed heavy computations unless verifying!** Finish cleanly within `700s`:
1. **Append Complete Section A to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/FINDINGS.md`:**
   - State the EXACT theorem proved for Hyperbolic Atiyah–Sutcliffe (exact dimension/configuration scope: planar/convex vs interior $n=4$, C1/C2/C3, exact coordinates/parametrization, exact angle bound, exact `2,019,607`-term positive lower bound polynomial, exact negative control `-1662`, and exact prior-art boundary vs Svrtan 2014 & Tarłowski `Challenge.lean` — honest Law-4 `N0`/`N1`/`N2` + exact scope!).
   - Document the exact bridge to `Foundation-0/point-charges` (Law 5 — or explicitly record any obstruction where it does NOT bridge!).
2. **Adversarial Self-Audit of Theorem B (`Law 3`):**
   - Double-check EVERY algebraic step of Section B (especially `S(1-y)^2 - 4z = (1-yS)^2 - 4zSy^2`, $W_j/W_{j-1}$ ratio for $s=1,2$, half-block unit sum $\sum j^{-2} \equiv 0 \pmod q$ for $p \ge 5$, joint Jacobsthal $R(x+y)$ precision $r+2t$, and the $p=5$ perturbation rigidity step for $s=1,2$ and $s \ge 3$!). Flag any edge case or gap honestly (zero hand-waving!).
   - Confirm whether **Theorem B** can be formalized completely (all $m, n, p \ge 5, r \ge 1$) in Lean `4.36.0` (either Pure-`Init` or Mathlib v4.36.0 in `Foundation-0/math0`) and outline the exact lemma dependency DAG!
3. **Verify Both Lean Files & `3x -I` Python Parity:**
   - Ensure `BalaSupercongruence.lean` and `HypAtiyahSutcliffe.lean` BOTH compile cleanly under `LAKE_SERIAL=1 flock /tmp/lean_build.lock lean <file>.lean` with `0` warnings, `0` sorry, and literal `[]` axioms (`#print axioms`).
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bala_s_wall.py` and `verify_hyp_atiyah_sutcliffe.py` (confirm `0` bare `assert`s).
4. **Write Receipt:**
   - Write a crisp <=12-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala_receipt.txt` summarizing Theorem B, Theorem A, Lean axiom checks, exact Law-4 novelty/scope tags, and recommended PR targets (`Foundation-0/math0` & `Foundation-0/point-charges`).
