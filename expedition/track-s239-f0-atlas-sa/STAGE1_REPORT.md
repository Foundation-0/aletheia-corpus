# Track S239 (`EXP-Q117a` + `EXP-Q117c`) Stage-1 Verification Report

- **Track:** `track-s239-f0-atlas-sa` (CPU-only, pure-`Init` Lean `4.36.0`, exact-`Q` Python)
- **Overall Pass:** `True` (`live-lean`)
- **Lean 4.36.0:** `49` theorems, `7` Challenge specs verified, `0` warnings, `0` `Classical.choice`, `0` `sorryAx` (`[propext, Quot.sound]`)
- **Part A (`EXP-Q117a`):** `F0` slice `30` nodes / `48` dedup edges (`1` components, `9` bridges, `4` APs, Tarjan == Oracle); triangle biconnected=`True`; retraction fail-closed=`True`; F0 slice retraction exercised=`True`.

## Part B (`EXP-Q117c`): Exact-Q Erdos #142 `r_3(N)` vs Sherali-Adams Level-1 (`4N/7`, `N=10..18, 21`)

| N | r_3(N) Exact | SA-1 Dual Upper Bound (Q) | 4N/7 Bound (Q) | SA-1 <= 4N/7 | Nonzero Duals |
|---:|---:|---:|---:|:---:|---:|
| 10 | 5 | `166/29` | `40/7` | `False` | 40 |
| 11 | 6 | `44/7` | `44/7` | `True` | 54 |
| 12 | 6 | `48/7` | `48/7` | `True` | 59 |
| 13 | 7 | `52/7` | `52/7` | `True` | 64 |
| 14 | 8 | `8/1` | `8/1` | `True` | 73 |
| 15 | 8 | `60/7` | `60/7` | `True` | 82 |
| 16 | 8 | `64/7` | `64/7` | `True` | 96 |
| 17 | 8 | `68/7` | `68/7` | `True` | 99 |
| 18 | 8 | `72/7` | `72/7` | `True` | 100 |
| 21 | N/A | `12/1` | `12/1` | `True` | 141 |
