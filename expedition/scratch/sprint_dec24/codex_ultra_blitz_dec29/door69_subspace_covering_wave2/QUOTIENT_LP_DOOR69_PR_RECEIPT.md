# PR Receipt: Subspace Covering Infinite Families

## Live PR

- **URL:** https://github.com/Foundation-0/quotient-lp-bounds/pull/43
- **Commit SHA:** `99e82439fce950ce3165ef088b00cfa3d83950a8`
- **Branch:** `feat/subspace-covering-infinite-families`
- **State:** OPEN

## Lean Build

- **File:** `studies/subspace-covering-infinite-families/lean/SubspaceCoveringBounds.lean`
- **Toolchain:** `leanprover/lean4:v4.37.1`
- **Import:** pure-`Init` only
- **Build:** `lake build` RC=0
- **Kernel check:** `leanchecker --fresh SubspaceCoveringBounds` RC=0
- **Theorem count:** 53
- **Audit:** 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`
- **Fix applied:** `local48` theorem required explicit case analysis on `k` and `w` (the original `omega` invocation could not close the non-linear arithmetic goals after `rcases`).

## R4 Replay

- **Entry point:** `verify_subspace_covering_wave2_exact.py` (renamed from internal name)
- **Modes:** `-I -B`, `-I -O -B`, `-I -B -W error`
- **Parity:** 3/3 byte-identical stdout, empty stderr, exit 0
- **Mutations rejected:** 51,518 per run
- **Bare asserts:** 0
- **Floats:** 0 (except `search/cover_lower.py` which is exempt by design)

## SHA256SUMS

- **Files covered:** 64
- **Verification:** `sha256sum -c SHA256SUMS` RC=0

## Hygiene

- **apros gate:** 0 failures on README.md, PR title, PR body (`--dupes --strict`)
- **Em dashes:** 0 in all committed files
- **Internal IDs:** 0 (`Door *`, `Wave *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`)
- **Home paths:** 0
- **@-mentions:** 0 (Python decorators `@cache`/`@lru_cache` are code syntax, not mentions)
- **Forbidden files:** 0 `.log`, 0 `.zip`, 0 `.pdf`, 0 `__pycache__`, 0 `.pyc`, 0 `.lake/`, 0 `lake-manifest.json`
- **Third-party PDFs:** removed from `prior_art/`; text extractions and HTML snapshots required for offline replay retained

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/quotient-lp-door69/` deleted after live PR verification.
