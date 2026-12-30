# Binary single-deletion covering: exact M(2..7), an M(8) bracket, and pure-Init Lean certification

Internal working report. Companion public summary lives in the staged `README.md`.

## Problem

For window length `n = k+1 >= 2`, a cyclic binary word `w` of period `p` **covers by
single deletion** if every target `y in {0,1}^{n-1}` is obtained by deleting one position
from some cyclic length-`n` window of `w`. `M(n)` is the minimum such period, and
`B_D = limsup_n n*M(n)/2^n` is the leading constant. Prior art: `1 <= B_D <= 8`
(Pham–Ta–Vu) and `B_D <= 4` (product/VT threading). The gap `1 <= B_D <= 4` is open.

## Verified results (this strike)

### Exact minimal periods M(2..7)

| n | M(n) | witness (period p) | ratio n*M(n)/2^n | minimality |
|:-:|:----:|:-------------------|:-----------------|:-----------|
| 2 | 2  | `01` | `1` | Python brute force + C |
| 3 | 2  | `01` | `3/4` | Python brute force + C |
| 4 | 6  | `001011` | `3/2` | Python brute force + C |
| 5 | 10 | `0001101101` | `25/16` | Python brute force + C |
| 6 | 16 | `0001010111011001` | `3/2` | Python brute force (exhaustive) + C |
| 7 | 24 | `000100010110010101111011` | `21/16` | C forward-checking (`exact_mn_fc`); Python re-verifies coverage |

The ratio drops `1.5625 (n=5 is 25/16) -> 1.5000 (n=6) -> 1.3125 (n=7)`, i.e. the
per-target cost keeps falling. Minimality split, stated explicitly:
- **n = 2..6**: re-proved exhaustively in Python (`brute_min_period` enumerates every
  cyclic word with `w[0]=0` up to the claimed period).
- **n = 7**: minimality proved by the C forward-checking searcher `search/exact_mn_fc.c`
  (Python brute force at n=7 is infeasible, ~2^24 words); Python re-verifies only that
  the p=24 witness covers all 64 targets.

### M(8) bracket: 35 <= M(8) <= 44

- **Lower bound M(8) >= 35**: exhaustive forward-checking search (`search/exact_mn_fc.c`)
  proves no covering word exists for any period `p <= 34` (`./exact_mn_fc 8 2 34`).
- **Upper bound M(8) <= 44**: explicit cyclic witness
  `01101000011110111000100001010101011110100110` (period 44), whose coverage of all 128
  targets is re-verified exhaustively in Python. Ratio `8*44/256 = 11/8 = 1.375`.
- The exact value of M(8) is **not** claimed. An extensive stochastic local search
  (simulated annealing / WalkSAT, `search/anneal_n8.c`) found covers at p = 44, 45, 46,
  48, 52 but never below 44 across millions of steps, consistent with M(8) = 44, but this
  is heuristic evidence only, not a proof.

## Math notes corrections (MATH_NOTES.md)

- **L0 fixed.** The naive counting bound `p*n >= 2^{n-1}` gives only
  `n*M(n)/2^n >= 1/2` (an earlier draft wrongly concluded `>= 1`). The classical
  `B_D >= 1` is recovered by the typical-run-count argument: a window covering a typical
  target (runs ~ n/2) itself has runs ~ n/2 and so covers only ~ n/2 typical targets,
  forcing `p >= (1-o(1)) 2^n / n`. The exact finite bound (`>= 1/2`) and the asymptotic
  bound (`B_D >= 1`) are now stated separately and rigorously.
- **Law-4 honesty.** We did **not** break `B_D <= 4` asymptotically; `1 <= B_D <= 4`
  remains open. Concrete contributions are the exact new values M(6)=16, M(7)=24, the
  M(8) bracket, and the algebraic obstruction lemmas (runs-mod-3 density 1/3, VT_0
  de Bruijn shift-bridge Theta(log n) tax, local-statistic modulus bound m <= 3).

## Verification receipts

### Python verifier (`verify_deletion_covering.py`)
- Stdlib only, zero floats, zero bare `assert` (all checks via `require`).
- Sections: A (small-n witnesses + minimality + M(8) bracket), B (product cover,
  runs-mod-3 balanced cover, VT perfect cover), C (obstruction lemmas C1/C2/C3),
  D (tampered negative controls, including a flipped-bit n=8 witness that must fail).
- **4633 checks, RESULT PASS.**
- **3x R4 parity**: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` all
  exit RC=0 with 0 B stderr and byte-identical stdout
  SHA-256 `d5ba018dae8de8a961b48aecb24f91abb2b322e116eb9e1f3090c3cf9f7b8c89`.

### C searcher (`search/exact_mn_fc.c`)
- Forward-checking exact search; establishes M(2..7) minimality and the M(8) >= 35
  lower bound. Included in the PR so the lower bound is reproducible.

### Pure-Init Lean 4.37.1 (`lean/`)
- PENDING: child agent `leanformal` is producing `lean/lean-toolchain`,
  `lean/lakefile.toml`, `lean/BinaryDeletionCovering.lean` (pure `import Init`, zero
  Mathlib, zero sorry/axiom/native_decide/unsafe/partial). Receipts (lake build RC,
  leanchecker --fresh RC, #print axioms) to be filled in on completion.

## Honest status

- Proved here: exact M(2..7), the bracket 35 <= M(8) <= 44, obstruction lemmas
  C1–C3, and (pending) pure-Init Lean certification of the finite witnesses.
- Prior art (cited, not reproved): `1 <= B_D <= 8`, `B_D <= 4`.
- Not achieved: any certified `B_D <= c < 4`. The gap `1 <= B_D <= 4` remains open.
