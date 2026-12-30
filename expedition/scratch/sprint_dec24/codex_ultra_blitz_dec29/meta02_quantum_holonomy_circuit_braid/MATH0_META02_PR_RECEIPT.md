# MATH0_META02_PR_RECEIPT

## PR Reference

- **Repository:** Foundation-0/math0
- **PR number:** 489
- **URL:** https://github.com/Foundation-0/math0/pull/489
- **Branch:** feat/quantum-holonomy-circuit-qldpc
- **Title:** Add quantum holonomy circuit-distance certificates for bilayer qLDPC codes
- **headRefOid:** 5c97cd1a9ee955efc07a80c41a55bf4f72342647 (matches local HEAD)

## Staged Files (45 files, 2388 insertions)

Study directory: `studies/quantum-holonomy-circuit-qldpc/`

- `QuantumHolonomyCircuitLaw.lean` (40 theorems, pure Init, Lean 4.37.1)
- `verify_meta02_exact.py`, `run_r4.py`, `check_supplement.py`, `alignment.py`, `products.py`
- `lakefile.lean`, `lean-toolchain` (v4.37.1), `.gitignore`
- `README.md` (apros-gated, 0 failures)
- `SHA256SUMS` (43 entries)
- `alignment.txt`, `R4.txt`, `lean_check.txt`, `supplement.txt`, `costs.csv`, `sources.tsv`
- `evidence/` (20 JSON files + 3 .xz compressed certificates)
- `products/` (5 expanded product JSON files)

Excluded per task: `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_META02.md`, `__pycache__`, the full report MD.

## Verification Results

### R4 Parity (3 modes, exact committed bytes)

| Mode | Output SHA256 | Result |
|---|---|---|
| `-I -B` | `10a34783de5083d8ce4b9d93557a21a6f3a46e51d62b261cc9ec3d81a84820a0` | PASS |
| `-I -O -B` | `10a34783de5083d8ce4b9d93557a21a6f3a46e51d62b261cc9ec3d81a84820a0` | PASS |
| `-I -B -W error` | `10a34783de5083d8ce4b9d93557a21a6f3a46e51d62b261cc9ec3d81a84820a0` | PASS |

All three byte streams identical. Maximum child RSS: 641,696 KiB. Matches original R4.txt hash.

Coverage: 32 sector minima, 5 products, 172 cost rows, 248 rejected corruptions.

### Supplementary Checks

```
alignment.py 3/3 2a19db6b0f2deb86536bc62b3382d5a6a16e22e898a3e648da7b30921b097783
products.py 3/3 36683a9617d70c91c42e49c2c7e1725490385778fbd189336fef45c8d0435c81
PASS expanded circuits and timing witnesses
PASS manifest 43
```

### Lean Build and Kernel Replay

- `lake build`: PASS (5 jobs, exit 0)
- `lake env leanchecker --fresh QuantumHolonomyCircuitLaw`: PASS (exit 0, empty output)
- Zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` in source
- 40 theorems confirmed by grep

### Apros Gate (SOP-24)

| File | Failures | Warnings |
|---|---|---|
| README.md (staged) | 0 | 0 |
| PR title (local) | 0 | 0 |
| PR body (local) | 0 | 0 |
| PR title (live) | 0 | 0 |
| PR body (live) | 0 | 0 |
| All 25 evidence/products JSON | 0 | 0 |

Gate command: `python3 -I -B verify_apros_gate.py --dupes --strict <file>`

Constraints enforced: zero em dashes, zero @-mentions, zero internal IDs (Door *, META-*, CLOUD_*, LPI-*, SOP-*, CS-*, KG-*, Track S*), zero /home/<user> paths, zero model/vendor/CLI names.

## Cleanup

Staging directory `$HOME/.cache/pr_stage/math0-meta02` deleted after push and PR verification.

## Part 1 Deliverable

`PINGPONG_CRITIQUE_META02.md` written in workspace before PR packaging. Covers:
1. Exactness and circuit-distance audit of all 5 bilayer constructions, hook-holonomy criterion, 5,212 boundary-hook witnesses, flagged-CSE bound, 40 Lean theorems, META-06 672-qubit cross-check
2. Unitary Foundation qLDPC challenge eligibility and submission gaps
3. Round-2 amplification targets: non-Abelian metacyclic twisted-lift ansatz for escaping the 672-qubit cyclic-product wall
