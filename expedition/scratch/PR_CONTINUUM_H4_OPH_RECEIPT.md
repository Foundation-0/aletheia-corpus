# PR Receipt — H4/600-cell isotropy audit

- **PR:** https://github.com/Foundation-0/continuum/pull/86
- **Commit:** `eae934d1dd03898ea2781b1b51b29f7fa250f44a`
- **Branch:** `feat/h4-600cell-b6-cancellation-and-oph-audit` → `Foundation-0/continuum`

## Lean certification
- `H4IsotropyCert.lean` — 27 theorems, pure Init, zero sorry/admit/axiom/native_decide/unsafe
- `lake build` — RC=0
- `leanchecker --fresh H4IsotropyCert` — RC=0
- `leanchecker --fresh VerifyAxioms` — RC=0; axioms: only `[propext, Classical.choice, Quot.sound]` (many theorems use none)

## verify.py (3x R4 parity)
- SHA-256 (all 3 runs identical): `c2269410431ff2832ca27646bd9b2d0743a75a749597edecc01044e1b1e5fff0`
- Gates: 85/85 passed (6 skipped, require `--oph-repo`)
- 0 bare asserts, 0 `__pycache__`
- Runs: `-I -B`, `-I -O -B`, `-I -B -W error` — all RC=0

## Leak scan
- `rg '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus'` → 0 hits

## Cleanup
- Probe files removed: YES
- Worktree removed: YES
