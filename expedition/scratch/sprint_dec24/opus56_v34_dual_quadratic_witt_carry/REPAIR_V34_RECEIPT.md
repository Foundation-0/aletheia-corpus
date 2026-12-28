# Repair Receipt: opus56_v34 dual quadratic Witt carry (verify.py part_b blowup + missing verify_receipt.txt)

## Defect 1: combinatorial blowup in `src/verify.py` part_b – FIXED
- Root cause: `part_b` enumerated all tuples of nonzero vectors per mode (scalar-equivalent factorizations `(c*u, c^{-1}*v)` of the same rank-1 tensor counted separately) and iterated `combinations_with_replacement(range(len(pts)), delta)` directly. For `((2,2),5,4)`: `len(pts)=576`, `C(579,4)=4.63B` iterations (hangs for hours).
- Fix (100% exhaustive, zero sampling): canonical representatives - projective vectors (first nonzero coordinate 1) for modes `0..d-2`, all `p^n - 1` nonzero vectors for the last mode. This is an exact bijection with the distinct nonzero rank-1 tensors over `F_p`, verified in-code by `need(len(set(flat)) == len(pts))`. For `((2,2),5)`: `len(pts) = 6 * 24 = 144`.
- Enumeration: for each `delta`, iterate `combinations_with_replacement(range(len(pts)), delta - 1)`, compute `need_vec = -sum(flat[a]) mod p`, look up `last = by_vec.get(need_vec)`, keep when `last >= combo[-1]`, then test `carry_in_tangent`. Every cancelling multiset of distinct nonzero rank-1 tensors is enumerated exactly once.
- Correctness cross-check: the lookup enumeration was run against a brute-force sum-filter over the same canonical point set on `((2,2),3,3)`, `((2,2,2),2,4)`, `((2,3),2,3)`, `((2,2),5,3)` - identical `(tested, bad)` counts on all four.
- `((2,2),5,4)`: 4.63B iterations -> 518,664 dictionary lookups (dominated by `C(146,3)=508,080` at `delta=4`), 32,748 cancelling multisets tested, runtime 3.57s (was: hours).
- `part_a` left unchanged: already runs all 3 shapes in 15.15s total (< 60s bar) and reproduces the sieve receipt counts exactly.
- Hygiene: 0 bare `assert` statements and 0 shadowed nested loop variables across `src/verify.py`, `src/dual_sieve.py`, `src/exotic.py` (AST scan, `_` discards excluded); `verify.py` imports only `itertools`, `random`, `sys` - zero shared code with `dual_sieve.py` / `exotic.py`, exact integer arithmetic, stdlib only, lifts in `{p, ..., 2p - 1}`.

## Defect 2: missing `data/verify_receipt.txt` – FIXED
- `src/verify.py` run in all three modes with `PYTHONDONTWRITEBYTECODE=1`:
  - `python3 -I -B src/verify.py` -> exit 0
  - `python3 -I -O -B src/verify.py` -> exit 0
  - `python3 -I -B -W error src/verify.py` -> exit 0
- All three outputs byte-identical, `RESULT PASS` in each.
- 3-mode identical output SHA-256: `cae6cca1b4ceadb4a2ee442929545deb59046360f56ab641f730a54ba677e4c8`
- Exact runtime of one full `verify.py` run (`python3 -I -B`): 21.92s wall (part_a 15.15s + part_b ~4s + part_c remainder).
- Output written cleanly to `deliverable/data/verify_receipt.txt` (no timestamps, no host paths).
- `FINDINGS.md` and `README.md` updated to describe the canonical distinct nonzero rank-1 multiset enumeration accurately.

## Verifier summary lines (exact, from `data/verify_receipt.txt`)
Part A:
- `A 2x2x2 p=2 duals=256 max|S|=27 dimK>0=28 hits=0`
- `A 2x2x2 p=3 duals=6561 max|S|=64 dimK>0=705 hits=0`
- `A 2x2x3 p=2 duals=4096 max|S|=63 dimK>0=736 hits=0`

Part B:
- `B 2x2x2 p=2 Delta<=5 cancelling=1485 nonzero-classes=0`
- `B 2x2x3 p=2 Delta<=4 cancelling=2688 nonzero-classes=0`
- `B 2x2x2 p=3 Delta<=3 cancelling=576 nonzero-classes=0`
- `B 2x2x2x2 p=2 Delta<=3 cancelling=189 nonzero-classes=0`
- `B 2x2 p=5 Delta<=4 cancelling=32748 nonzero-classes=0`
- `B 3x3 p=2 Delta<=4 cancelling=1911 nonzero-classes=0`

Part C:
- `C matrices p=2 tuples=60 nonzero-classes=0` / `C order3 Delta<=3 p=2 tuples=120 nonzero-classes=0`
- `C matrices p=3 tuples=60 nonzero-classes=0` / `C order3 Delta<=3 p=3 tuples=120 nonzero-classes=0`
- `C matrices p=5 tuples=60 nonzero-classes=0` / `C order3 Delta<=3 p=5 tuples=120 nonzero-classes=0`
- `C matrices p=7 tuples=60 nonzero-classes=0` / `C order3 Delta<=3 p=7 tuples=120 nonzero-classes=0`

Final line: `RESULT PASS`

## Re-seal
- Zero `.lake/`, zero `__pycache__/`, zero `.pyc`, zero `.log` files inside `deliverable/` (verified by `find`).
- `deliverable/SHA256SUMS` regenerated: 21 entries (sorted relative paths, all files except `SHA256SUMS` itself, now including `data/verify_receipt.txt`).
- `sha256sum -c SHA256SUMS`: exit 0, 21/21 OK.
- `/tmp/v34_m*.txt` cleaned up.

## Prose gate
- `python3 -I -B .../scripts/verify_apros_gate.py FINDINGS.md README.md --dupes --strict`: PASS on both files, summary `0 failure(s), 0 warning(s)` (apros 0/0), exit 0.
