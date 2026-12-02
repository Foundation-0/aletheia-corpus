# Task: Finish Sealing Track S256 / EXP-Q123 Arms B & D From Completed Results on Disk

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
Target directory ONLY: `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/`.
A prior run converged (`homing=CONVERGING`) and timed out while writing the final report!

## Exact Steps to Complete Cleanly
1. Run ONE command inspecting what files already exist in `arm_bd_solg_physarum/` (`solg_sim.py`, `ARM_B_RESULTS.json`, `fluid_physarum_sim.py`, etc.). Do NOT re-run slow benchmarks that already saved valid JSON results on disk!
2. If `fluid_physarum_sim.py` or `ARM_D_RESULTS.json` still needs to run, run it (fast pure Python `python3 -I -B`); assemble `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/ARM_BD_VERDICT.json` combining BOTH Arm B (`SOLG` CMOS `0/5/10/20%` mismatch + thermal noise vs `B0` random walk / `B1` WalkSAT / `B2` DPLL + `R5-UNSAT 0%` false-SAT + sign-flip control) AND Arm D (Darcy `p=2` vs Turbulent `p=3` vs *Physarum* Erosion `p->1+` vs Reflected Back-Pressure vs BFS/Dijkstra on chaotic dead-end mazes + exact-Q conservation `== 0` + `R5-DISCONN` zero-flux control).
3. Ensure `test_arm_bd.py` (`unittest`, `0` bare `assert`s) exists and passes **3x `-I`**: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
4. Finish writing publication-grade `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/ARM_BD_REPORT.md` (with full Arm B & Arm D comparison tables, CMOS mismatch breakdown cliff, fluid regime sweep `p->1+ / p=2 / p=3 / back-pressure`, exact-Q conservation check, honest Law-4 `N0` citations & Law-5 non-local AND-coupling obstruction).
5. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum" --safety-scan` -> PASS!
6. Write concise `<=18` line receipt `$HOME/Projects/expedition/scratch/S256_ARM_BD_RECEIPT.md` summarizing key Arm B (solve rates across CMOS mismatch `0..20%` vs WalkSAT/DPLL, `0%` UNSAT false-SAT) & Arm D (conservation residual, Dijkstra parity, dead-branch wasted flux `Darcy p=2` vs `Turbulent p=3` vs `Physarum p->1+` vs `Back-Pressure`), `3x -I` counts, `audit-check` PASS, and SHA-256 hashes.
