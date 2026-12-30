# QLP F4 Hermitian PR Receipt

**PR:** https://github.com/Foundation-0/quotient-lp-bounds/pull/50
**Branch:** `feat/f4-hermitian-delsarte-bounds`
**Base:** `main`
**Commit:** `c47870f`
**Date:** 2026-12-29 UTC

## Mission Accomplished

### 1. Live Prior-Art Check (Law 4)

Queried live codetables.de for all 117 cells (6 strict wins + 112 improved cells + license
dependency cells). All live bounds match the pinned table exactly. No stale-pinned cells.

Cross-checked against PR #35's compiled prior-art data (8,515 q=4 entries from MinT,
Sambale, Maruta, Feulner, Grauman). Found one overlap:

- **[116,7]₄ d=83**: Already excluded in Sambale's lp_dual/changes.csv. Reclassified
  from N1 EXT_LICENSED to **N0 ALREADY KNOWN**.

Final classification of 6 strict wins:

| Cell | Live d_UB | New d_UB | Final Tag |
|------|-----------|----------|-----------|
| [191,10]₄ | 136 | 135 | N1 UNCONDITIONAL |
| [195,10]₄ | 139 | 138 | N1 UNCONDITIONAL |
| [98,16]₄ | 61 | 60 | N1 EXT_LICENSED |
| [143,13]₄ | 97 | 96 | N1 EXT_LICENSED |
| [196,7]₄ | 143 | 142 | N1 EXT_LICENSED |
| [116,7]₄ | 83 | 82 | N0 ALREADY KNOWN (Sambale) |

Of all 112 improved cells: 111 have no prior art coverage, 1 ([116,7]₄) is already known.

### 2. Zero-Float 3x R4 Verifier

`verify_f4_hermitian_bounds.py` passes all three modes with byte-identical output:
- SHA-256: `9973ffe82583b5260dd9289a4636733a574d93c2ba9c4a39e3d8ca70f939e5e7`
- 127 exclusions, 363 certificates verified
- License tags: 123 UNCONDITIONAL / 4 EXTENSION_LICENSED

### 3. Pure-Init Lean 4.37.1 Package

`F4HermitianBounds.lean` compiles under `import Init` only (no Std, no Mathlib):
- `lake build` RC=0
- `lake env leanchecker --fresh F4HermitianBounds` RC=0 (under flock on lean.lock)

Proves: norm-one classification (q in {2,3,4}), F4 Hermitian calculus, exact coset
counts, Hermitian cardinality bounds (3M/4, 5M/8, (1/2+2^{-m-1})M), Farkas positivity
lemma, landmark certificate data for [191,10]₄ and [195,10]₄.

### 4. PR Ship

- Staged at `$HOME/.cache/pr_stage/qlp_f4_hermitian` (not /tmp)
- SHA256SUMS: all 9 files pass `sha256sum -c`
- apros gate: README.md, PR title, PR body all PASS (0 failures, 0 warnings)
- Fresh-clone re-verification: SHA256SUMS OK, 3x R4 identical, lake build + leanchecker RC=0
- Staging directory deleted after push

## Key Files in PR

| File | SHA-256 |
|------|---------|
| `verify_f4_hermitian_bounds.py` | (in SHA256SUMS) |
| `f4_hermitian_full_hits.json` | (in SHA256SUMS) |
| `pinned_gf4_grassl.csv` | `1e80bb6abe0b0eb11130a203efc6175f5c727403d577bd8a1e7d721362ad90ba` |
| `F4HermitianBounds.lean` | (in SHA256SUMS) |
| `README.md` | (in SHA256SUMS) |
| `live_prior_art_results.json` | (in SHA256SUMS) |
| `prior_art_analysis.json` | (in SHA256SUMS) |

## Honest Limitations

- The 3 extension-licensed wins are conditional on single pinned-table cells at n+1.
  They are sound under the stated license but not unconditional.
- The [116,7]₄ win is reclassified as N0 (already known from Sambale's tables).
- N1 is a claim about searched sources through 2026-12-29, not a claim of first publication.
- The ordinary-LP witnesses prove LP feasibility, not code existence.
