# Task: Fast Seal of Track S256 / EXP-Q123 Arms B & D (Warm-Start CG + Verdict + 3x -I + Report)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
Target directory ONLY: `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/`.

## Critical Speed Rule (Finish in < 120s!)
1. First run `ls -lh "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/"` to inspect existing files (`solg_sim.py`, `ARM_B_RESULTS.json`, `fluid_physarum_sim.py`, `ARM_D_RESULTS.json`, etc.).
2. **Reuse `ARM_B_RESULTS.json` (`252 KB`) verbatim** — do NOT re-run `solg_sim.py` if `ARM_B_RESULTS.json` already has valid Arm B results (`N=10,20,30`, CMOS mismatch `0/5/10/20%`, thermal noise, `B0/B1/B2`, `R5-UNSAT 0%`, sign-flip control)!
3. If `ARM_D_RESULTS.json` is ALREADY saved & valid, reuse it verbatim! If `fluid_physarum_sim.py` still needs to run (or ran slowly on `V=600`), keep `V in {80, 160, 300}` (`10` graphs each = `30` chaotic porous/maze graphs with `50..75%` dead ends + wide-entrance blind traps + `10` disconnected `R5-DISCONN` graphs) and **warm-start** the sparse Conjugate Gradient potential vector `p` from the previous IRLS iteration (converges in ~10 iterations instead of 200 -> entire Arm D finishes in **`< 10 seconds`** in pure `python3 -I -B`!) + exact-`fractions.Fraction` conservation check (`max |Bq - s| == 0` exact on a small flow graph!).
4. Assemble `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/ARM_BD_VERDICT.json` combining Arm B + Arm D metrics, Kill-Gates (`KG-B*`, `KG-D1..D3`), and R5 controls.
5. Ensure `test_arm_bd.py` (`unittest`, `0` bare `assert`s) passes **3x `-I`**: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (fast `< 5s` unit tests verifying `ARM_BD_VERDICT.json`, exact Kirchhoff conservation, Dijkstra parity, `0%` false-SAT, `R5-DISCONN`, `R5-UNSAT`, sign-flip control!).
6. Write concise, publication-grade `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/ARM_BD_REPORT.md` (`0` raw home paths, complete Arm B CMOS mismatch table + Arm D fluid regime table `Darcy p=2` vs `Turbulent p=3` vs `Physarum p->1+` vs `Back-Pressure` vs `BFS/Dijkstra`, honest Law-4 `N0` citations & Law-5 non-local AND-coupling obstruction).
7. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum" --safety-scan` -> PASS!
8. Write `<=18` line receipt `$HOME/Projects/expedition/scratch/S256_ARM_BD_RECEIPT.md` with exact Arm B & Arm D summary tables, R5 results, `3x -I` counts, `audit-check` PASS, and SHA-256 hashes.
