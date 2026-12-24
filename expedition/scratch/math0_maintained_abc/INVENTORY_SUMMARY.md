# Inventory: Improved `abc` proof — canonical maintenance in `Foundation-0/math0` (LPI-164)
## Upstream `lsernau/abc-lean`
- HEAD: `6b1a33c` "Initial release" (single commit; fetch shows no newer commits).
- License: Apache-2.0; README: "Not maintained and not accepting contributions."
- Upstream constant: `abc_explicit` gives `K = exp(2^(2^(12n+89)))`, radical exp `1 + 1/(n+1)`.
- Local clone `scratch/portal_lsernau_abc_lean/repo/`, kernel-verified 2026-12-18
  (`LOCAL_LEAN_VERIFY_RECEIPT.md`: `Theorems.Abc` rc=0, 3 standard axioms only).

## `Foundation-0/math0` status
- `main`: no `studies/abc-*` Lean proof yet (only `rational_abc_operator_peel`,
  `rational-abc-cutoff-constant`, `dec12_engines/abc` C scanner — unrelated).
- OPEN PR `#190` `feat/abc-erdos-closures-and-sharpened-bound` → `studies/abc-erdos-closures/`
  (standalone Lake pkg, Lean 4.36.0, pins abc-lean `6b1a33c`):
  - Sharpened `Abc.abc_explicit_sharp` (`lean/Astra/Rational.lean`):
    `c ≤ exp(2^(2^(⌊23n/2⌋+84))) * rad(abc)^(1+1/(n+1))`, stronger than upstream ∀ n ≥ 0;
    9 `lean/Astra/*.lean` modules, all `leanchecker` PASS, 3 standard axioms only.
  - Erdős closures (ABC-conditional): #936, #977, #367, #935, #393, #364, Fermat–Catalan/Beal;
    plus `PQ07TightMoves`, `SeedCatalytic`.
- OPEN PR `#196` `feat/effective-abc-silverman-hall-pillai-brocard` → `studies/effective-abc-bounds/`:
  `WieferichCount.lean` (Silverman, `D = 2^(2^101)`), `HallPillai.lean`, `BrocardBound.lean`
  (`n ≤ 2^(2^101)`); 2 Python verifiers, axioms clean, scripts 3x R4 PASS.
- OPEN draft PR `#147`: Alpöge rational-abc reading commentary (discussion only).

## Local scratch artifacts (unmerged/unconsolidated)
- `scratch/portal_lsernau_abc_lean/math0_fast_push/studies/abc-erdos-closures/` — local PR #190 tree.
- `scratch/portal_lsernau_abc_lean/` — PR bodies, verification receipts; `scratch/abc_lean_*` logs.
- `scratch/alpoge_dedekind159/` — Alpöge deobfuscated edition; v2+ bottlenecks: `2^35` Witt range, `j = 2900` aux polynomial.
- `scratch/portal_math0_pr147_rational_abc/` — PR #147 commentary portal.

## Recommended canonical layout for `Foundation-0/math0`
- Single `studies/abc-improved/` Lake package pinning `lsernau/abc-lean@6b1a33c`, with upstream
  Apache-2.0 `LICENSE` + attribution + versioned ledger (v0 `exp(2^(2^(12n+89)))` → v1
  `exp(2^(2^(⌊23n/2⌋+84)))` → v2+ targets); subdirs `lean/Astra/`, `lean/Erdos*FromAbc.lean`,
  `lean/effective/` (from #196). Merge #190 + #196 into it; zero internal IDs / host paths.
- Next sharpening: Witt `2^35` → `2^k` (k ≤ 10), aux `j = 2900` → < 100, collapsing `exp(2^(2^(O(n))))` → `exp(2^(O(n)))`.
