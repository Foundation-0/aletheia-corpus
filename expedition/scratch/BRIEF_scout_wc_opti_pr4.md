# Brief: scout-wc-opti-pr4 (Read-Only Deep Excavation of `Foundation-0/wc-opti` PR `#4`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` first.

## Strict Safety & Read-Only Rules
- Verify `isPrivate == true` on `Foundation-0/wc-opti`.
- **100% READ-ONLY on GitHub and `$HOME/Projects/wc-opti`!** Do NOT comment, review, approve, merge, push, or modify any files in `$HOME/Projects/wc-opti` (`council-wc-opti-r4-r2` is auditing `main@ec0ba764ecfa` right now!).
- Inspect PR `#4` via `gh pr view 4 -R Foundation-0/wc-opti --json ...` and `gh pr diff 4 -R Foundation-0/wc-opti` (or an isolated temporary clone/worktree inside `$HOME/.cache/aletheia-snaps/wc_opti_pr4/` that you delete cleanly before exiting so `SNAP_GONE=1`).
- **Strict `H4` & Privacy:** Private competition repo — ZERO external non-ZDR calls, ZERO Claude, ZERO public leaks, ZERO secret printing!

## Deep Excavation Checklist
1. Extract PR `#4` metadata: title, author, head branch, base branch, `headRefOid`, commit list, changed files & line stats, PR body/comments, CI/checks status, mergeability (`mergeable`/`mergeStateStatus`), and whether it conflicts with `main@ec0ba764ecfa`.
2. Read the actual code, kernels, benchmarks, verifiers, and reports in PR `#4` (`<=120L` slices via `rg -n`):
   - What exact systems / kernel / quantization / optimization / HALO contribution does PR `#4` bring (e.g. NVFP4, MXFP8, Triton/CUDA/Rust kernels, memory reduction, throughput speedups, compile/graph fixes, data pipeline)?
   - Run lightweight local CPU verification in the isolated temp copy if safe (`0` local GPU, `0` weight pulls, `0` Modal spend — e.g., syntax/unit tests/`pytest`, `nice -n 10`).
   - Check for any subtle bugs, precision/determinism traps, `BF16`/FP32 threshold mismatches, NVML/thermal-drift issues (`P393` ABBA co-timing!), or `round_01..04/` overlap!
3. **Convergence Map (`SOP-19` & `wc-opti` Round 05):**
   - Map exact synergies and exact compositional multiplication (`U-1`) between PR `#4` and our Round 03 (`2.4836x` NVFP4 / `16k <80G` / `57.2x` 24L / `5.66x` 16T Rayon) + Round 04 (`U_64` `3/3` `g64`, `BW_16^int` `10.1-14.2σ` + `Q_16` `0.000 dB`, `Sigma^{1/4} + U_64` `-36.2%` `31B` MSE, `mxfp8` row-0/`K=1152`) + `EXP-SIGMA-QUARTER` (`g16` `Sigma^{1/4} + Had.16.3` vs `g64` `Sigma^{1/4} + U_64`) + `P393`/`P396`/`P399` (`ABBA`/`Thue-Morse`, `192D=3×64`, `TangentOnly`/`donated_buffer=False`)!
4. Write a clean, comprehensive report `$HOME/Projects/expedition/scratch/WC_OPTI_PR4_EXCAVATION.md` + run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/WC_OPTI_PR4_EXCAVATION.md" --safety-scan --include-host-hygiene` (`0` findings), remove temp clone (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, PR `#4` summary/author/branch/commits/files, headline results/contributions, bugs/risks caught, Round 05 convergence plan, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
