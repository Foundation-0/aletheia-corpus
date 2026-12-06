# Task: Clean-Room Discovery of a 24-Rectangle Disjoint Partition of Watson's `B ⊗ B` (`|P| + |Q| <= 157`)

## Strict Clean-Room Rule
- Work ONLY from the mathematical definition below. Do NOT access the internet, do NOT read any other repository or external files.
- Write ONLY to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/watson_24rect_witness.json` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WITNESS24_RECEIPT.md`.

## Mathematical Problem
Define Watson's `5 × 5` binary matrix `B` (`15` ones):
- Top `4 × 5` submatrix `T` is the vertex-edge incidence matrix of `K_4 \ {23}` (edges `(0,1), (0,2), (1,2), (0,3), (1,3)`):
  - Row 0: `[1, 1, 0, 1, 0]`
  - Row 1: `[1, 0, 1, 0, 1]`
  - Row 2: `[0, 1, 1, 0, 0]`
  - Row 3: `[0, 0, 0, 1, 1]`
- Row 4: `[1, 1, 1, 1, 1]`

Define the `25 × 25` Kronecker product `BB[5*i1 + i2][5*j1 + j2] = B[i1][j1] * B[i2][j2]` (`225` ones).

**Goal:** Find an explicit **24-rectangle disjoint partition** of `BB`:
- 24 pairs `(R_k, C_k)` for `k = 0..23`, with `R_k ⊆ {0..24}`, `C_k ⊆ {0..24}`, non-empty,
- Equivalently `P ∈ {0,1}^{25×24}` and `Q ∈ {0,1}^{25×24}` such that exact integer matrix product `P @ Q.T == BB` (every 1-entry of `BB` is covered by EXACTLY 1 rectangle, every 0-entry by 0 rectangles).
- **Wire-overhead target:** `|P| + |Q| = sum_k (|R_k| + |C_k|) <= 157` (so that `24*(q+1) + (|P|+|Q|) < 25*(q+1)` holds for `q >= 157`!). Even smaller `|P| + |Q|` is welcome if achievable; `<= 157` is required!

## Hints & Available Tools
- You have `gcc -O3`, `g++ -O3`, `python3`, and `[REDACTED_SECRET:unix_home_path]/.local/bin/aletheia-py` (which has `numpy`, `scipy` with HiGHS MILP).
- Keep RSS `< 500 MiB`.
- Think mathematically first! Notice:
  - `B` has `rank_R(B) = rank_+(B) = 4` (`row 0 + row 1 + row 2 + row 3 = 2 * row 4`) and `rank_SUM(B) = 5`.
  - `B` has an exact 4-rectangle partition after deleting any single entry in col 0: `(0,0)`, `(1,0)`, or `(4,0)`.
  - `B ⊗ B` has 100 maximal all-1 rectangles, and `|P| + |Q| = 157` (e.g. `|P| ≈ 59, |Q| ≈ 98` or dual) is achievable!
  - Try either: (a) algebraic/block decomposition of `B ⊗ B`, (b) a fast C solver using tabu search / WalkSAT / CDCL / simulated annealing with **pair-rectangle moves & exact-cover LNS** (note: plain bit-flip SA already hit `E = 2` out of 225 in 5s!), or (c) symmetry-broken MILP / branch-and-bound in C/HiGHS!
- Verify your found witness with an exact pure-Python integer check (`P @ Q.T == BB`, `len == 24`, `|P| + |Q| <= 157`), save it to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/watson_24rect_witness.json` with keys `{"B": ..., "rects": [{"r": [...], "c": [...]}, ...], "P_weight": ..., "Q_weight": ..., "PQ_sum": ...}`, and write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WITNESS24_RECEIPT.md`.
