# PR RECEIPT — Unconditional Selberg non-integrality

- **PR:** https://github.com/Foundation-0/math0/pull/198
- **Branch:** `feat/unconditional-selberg-nonintegrality` → `main`
- **Commit:** `5b51809` (3 files, +691 lines)
- **Files:** `studies/selberg-nonintegrality/README.md`, `lean/SelbergNonIntegrality.lean`, `scripts/verify_selberg_nonintegrality.py`
- **Lean 4.36.0:** exit 0; `leanchecker -v` exit 0; `#print axioms` = `[propext, Classical.choice, Quot.sound]` (42 theorems, 0 sorry/admit/axiom/native_decide)
- **Python 3× R4:** PASS (`-I -B`, `-I -O -B`, `-I -B -W error`)
- **Leak scan:** 0 matches pre- and post-README
- **Worktree `/tmp/wt_math0_selberg_nonintegrality`:** removed
