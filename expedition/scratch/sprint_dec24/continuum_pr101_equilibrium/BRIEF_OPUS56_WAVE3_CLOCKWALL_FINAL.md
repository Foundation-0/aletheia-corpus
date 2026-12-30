# Task (Final Wrap-Up): Execute R4 3/3 on All 3 Completed `CLOCK_WALL.md` Scripts & Write Final Report

You are finishing the final verification & report stage of your pure mathematical physics audit (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
- **DO NOT** run `lake`, `lean`, `leanchecker`, GPU workloads, `git push`, or `gh`.
- **DO NOT** edit any files outside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/`.
- **STRICT BUDGET DISCIPLINE:** All three scripts (`clockwall_action.py` `38K`, `clockwall_bg_flux.py` `24K`, `clockwall_5d_spin.py` `47K`) are ALREADY written in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/`. **DO NOT rewrite them from scratch or expand scope!** Only finish whatever small edit `clockwall_5d_spin.py` was wrapping up at cutoff, verify all 3 run cleanly, run R4 3/3, write `SHA256SUMS`, and write the complete final report well within 15 minutes!

## Exact 4-Step Execution Order
1. **Run & Polish `clockwall_5d_spin.py` (and confirm `clockwall_action.py` + `clockwall_bg_flux.py`):**
   - Test all 3 scripts with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`). Fix only any unfinished edit or bug in `clockwall_5d_spin.py` (or `assert`/warning/host-path in any of the 3).
2. **Create `run_r4.py` & Execute R4 3/3 Verification:**
   - Run all 3 scripts (`clockwall_action.py`, `clockwall_bg_flux.py`, `clockwall_5d_spin.py`) across `-I -B`, `-I -O -B`, `-I -B -W error` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`.
   - Confirm: exit `0`, empty stderr, byte-identical stdout across all 3 modes, `0` bare `assert` statements (AST-checked), `0` `/home/<user>` paths in code or outputs.
   - Save `receipts/r4.json`, `receipts/clockwall_action.txt`, `receipts/clockwall_bg_flux.txt`, and `receipts/clockwall_5d_spin.txt`.
3. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/OPUS56_WAVE3_CLOCKWALL_REPORT.md`:**
   - Start line 1 with: `# VERDICT: OPUS56_WAVE3_CLOCKWALL_COMPLETE`
   - Include:
     - **§0 "Did we break it?"** — concise numbered list of every genuine falsification, qualification, confirmation, and new theorem across `CLOCK_WALL.md` §1–§7!
     - **§1 Full Claim-by-Claim Ledger** (`CONFIRMED` / `CONFIRMED_WITH_QUALIFICATIONS` / `PARTIAL` / `FALSIFIED` / `NEW_THEOREM` with exact check IDs and evidence tags `EXACT`/`NUM`/`HAND`).
     - **§2 Second-Order Action (§5) Audit:** odd & even parity, $\ell=0, 1, \ge 2$, kinetic determinant & zeros/strong coupling, gradient/sound speeds ($c_r^2, c_\Omega^2$), shadowy VCDM elliptic mode, coupled Maxwell $\delta A_\mu$ graviton–photon mixing, and multi-cycle wave amplification!
     - **§3 Background, Horizon-Matching Non-Uniqueness & Negative Steady Flux ($C < 0$):** exact comparison with Wave 2's logarithmic-wall blow-up!
     - **§4 5D Equal-Spins (§6) & Spin Waves (§7) Audit:** exact Berger-sphere derivation, minimum radius check, squashing/anisotropy/spin-wave stability, and honest 4D Kerr vs 5D limits.
     - **§5 Mandatory SOP-27 T1–T4 Bedrock Table:** why bounding a first-order clock rate avoids Ostrogradsky ghosts and the exact structural price paid.
     - **§6 R4 3/3 Receipt & Concise Draft Ping-Pong Reply for `#102` (and `#104` if relevant).**
4. **Write `SHA256SUMS`** covering `clockwall_action.py`, `clockwall_bg_flux.py`, `clockwall_5d_spin.py`, `run_r4.py`, `OPUS56_WAVE3_CLOCKWALL_REPORT.md`, and `receipts/*` (exclude `.log` files!), and verify `sha256sum -c SHA256SUMS` returns 100% OK.
