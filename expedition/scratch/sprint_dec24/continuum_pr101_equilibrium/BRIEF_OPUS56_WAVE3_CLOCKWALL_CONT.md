# Task (Continuation): Complete Zero-Shared-Code Adversarial Audit of `CLOCK_WALL.md` (§5–§7, 5D Spin & Spin Waves, R4 3/3 & Final Report)

You are continuing a pure mathematical physics audit (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
- **DO NOT** run `lake`, `lean`, `leanchecker`, GPU workloads, `git push`, or `gh`.
- **DO NOT** edit any files outside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/`.
- **REUSE YOUR ALREADY-COMPLETED WORK:** Read the original specification at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/BRIEF_OPUS56_WAVE3_CLOCKWALL.md` and inspect your already-written scripts inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/`:
  - `clockwall_action.py` (`38K` — already written!)
  - `clockwall_bg_flux.py` (`23K` — already written!)
  Do NOT redo them from scratch: run them (or inspect/polish only if any bug or bare `assert` exists) to capture their exact outputs cleanly!

## Remaining Deliverables to Finish Now (Strict Zero-Shared-Code, R4 3/3)
1. **Verify `clockwall_action.py` and `clockwall_bg_flux.py`** execute cleanly and capture their full verified outputs under `receipts/` (no bare `assert`s, no host paths, empty stderr, exit `0`).
2. **Write & run `clockwall_5d_spin.py`** (strictly zero-shared-code vs `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/delta4/files/{CLOCK_WALL.md,verify_clock_spin.py,verify_spin_waves.py}`):
   - Independently derive the homogeneous 5D two-equal-spins Berger-sphere / squashed-$S^3$ interior, Myers–Perry GR recovery, exact minimum radius $r^2 \ge (\sqrt{16 + 2E_c |J|^{2/3}} - 4)/E_c$, absence of inner horizon, and bounded curvature invariants.
   - Independently derive and stress-test **§7 (`d4782cb2` — why the clock wall keeps waves healthy, and include spin, `verify_spin_waves.py`)**: kinetic sign, gradient/sound speeds, squashing-mode stability, any strong-coupling / multi-cycle amplification / anisotropy / ghost / shadowy-mode issues, plus honest 4D Kerr vs 5D equal-spins limits.
3. **Run R4 3/3 (`run_r4.py`) across ALL three scripts** (`clockwall_action.py`, `clockwall_bg_flux.py`, `clockwall_5d_spin.py`) in `-I -B`, `-I -O -B`, `-I -B -W error` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`): confirm exit `0`, empty stderr, byte-identical stdout across all 3 modes, `0` bare `assert`s, `0` host paths, save `receipts/r4.json` + `.txt` receipts + `SHA256SUMS` (excluding `.log` files).
4. **Write the complete final report** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/OPUS56_WAVE3_CLOCKWALL_REPORT.md` starting with:
   `# VERDICT: OPUS56_WAVE3_CLOCKWALL_COMPLETE`
   Include:
   - Executive summary ("Did we break it?" — highlight every genuine falsification, qualification, confirmation, and new theorem clearly up front!),
   - Complete claim-by-claim ledger (`CONFIRMED` / `CONFIRMED_WITH_QUALIFICATIONS` / `PARTIAL` / `FALSIFIED` / `NEW_THEOREM`),
   - Exact §5 second-order action derivation (odd & even parity, $\ell=0,1,\ge 2$, kinetic zeros / strong coupling, gradient/sound speeds, shadowy elliptic mode, coupled Maxwell $\delta A_\mu$, multi-cycle amplification!),
   - Exact §6/§7 5D spin & spin-wave audit, horizon-matching non-uniqueness, and negative-flux comparison vs Wave 2,
   - Mandatory SOP-27 T1–T4 bedrock table (why bounding first-order clock rate avoids Ostrogradsky ghosts and what fundamental price it pays),
   - R4 3/3 receipts + concise ping-pong draft for `#102` (and `#104` if relevant).
   - **Budget discipline:** Aim to finish well inside 15–20 minutes so `OPUS56_WAVE3_CLOCKWALL_REPORT.md`, `receipts/r4.json`, and `SHA256SUMS` are 100% committed to disk with plenty of margin!
