# Task: Package & PR Real-Silicon RTX 3080 (sm_86) Step-0 & Step-0B Calibration Suite to `Moissanite-Labs/kernels` (SOP-11b, H4=0, ZERO GPU)

STRICT RULES:
- ZERO Claude (`H4=0`). ZERO GPU runs (pure CPU replay on the already-recorded RTX 3080 silicon measurements + source packaging!).
- Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (READ IT FIRST!) for ALL external prose (README, docstrings, PR title/body). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <files>` and confirm `0` violations / `0` dupes.
- ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `Track S*`, `AUDIT-*`, `#84xx`), ZERO `[REDACTED_SECRET:unix_home_path]` or username host paths, ZERO secrets, ZERO compiled ELF binaries, ZERO `generated/`, `obj/`, or `*.log` blobs!

## Primary T0 Sources
- Step 0: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0_sm86_calibration/` (`STEP0_FINDINGS.md`, CUDA/C++/Python scripts, CSVs/JSONs)
- Step 0B: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0b_static_cp_async/` (`STEP0B_FINDINGS.md`, `METHOD.md`, `benchmark.cu`, `generate.py`, `score_step0b.py`, `audit.py`, `Makefile`, `r4.sh`, `exact_scores.json`, `speedups.csv`, `isolation/contrast.csv`, `programs.csv`, `pairs.csv`, `reversals.csv`, `measured_static.csv`, `measured_fence.csv`, `predictions.csv`, `depth.csv`, `clocks.csv`)

## Execution Plan
1. **Isolated Clean Clone / Worktree:**
   - Clone `https://github.com/Moissanite-Labs/kernels.git` (or create a clean worktree off `origin/main` in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-worktrees/kernels-step0-sm86`, never touching any dirty checkout in `$HOME/Projects/silikernels*`).
   - Inspect repo layout, existing directories, `README.md`, `LICENSE`, `.github/workflows/`, and check `gh api repos/Moissanite-Labs/kernels/code-scanning/default-setup --jq .state 2>/dev/null` (SOP-14).
   - Checkout fresh branch `feat/sm86-bronze-dial-step0-calibration` off `origin/main`.
2. **Stage Clean Source-Only Benchmark & Exact-Replay Package:**
   - Choose a clean, idiomatic subdirectory matching repo layout (e.g. `benchmarks/sm86_dial_calibration/` or similar matching `Moissanite-Labs/kernels` conventions).
   - Include:
     - Clean, self-contained CUDA/C++/Makefile/Python source files for BOTH Step 0 (PCIe dual/serial + `cp.async` runtime vs immediate + XOR SMEM bank test) and Step 0B (SASS-verified static-immediate `cp.async.wait_group <K>` `0–7` template linearizer + exact rational judge + isolation contrast).
     - Recorded RTX 3080 (`sm_86`) measurement CSVs/JSONs needed to replay the exact rational scoring offline on CPU without needing a GPU! (Exclude `samples.csv` if huge >2 MiB or check total repo diff stays compact `<2-3 MiB` total; definitely exclude all ELF binaries, `generated/`, `obj/`, `*.log`, and scrub any `[REDACTED_SECRET:unix_home_path]` paths from `environment.txt` / scripts / CSVs!)
     - Deterministic CPU replay script (`verify_replay.py` / `r4.sh`) that independently verifies the exact rational fits, `STEP0_PCIE=PASS` (`186` blind probes, `1.757×` dual, `0/372` rev), `STEP0_CP_ASYNC=FAIL` (`3.602×` immediate vs `2.165×` `switch(k)`, `3.689×` XOR SMEM trap), and `STEP0B_CP_ASYNC_STATIC=FAIL` (`6.90%` vs `5.0%` gate, `1/404` rev, while confirming `294/294` static linearizer wins at `3.123×` median vs naive / `1.452×` vs batched fence & depth-6 saturation plateau). ZERO bare `assert`s!
     - `README.md` written cleanly in Raz's voice per `apros` (honestly foregrounding both the silicon speedups AND the strict calibration gate failures and why automated planner deployment stays gated).
     - `SHA256SUMS` covering all added files in the new directory (`sha256sum -c SHA256SUMS` = 0).
3. **Strict Verification Gates:**
   - Run `3×` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on the CPU replay verifier and confirm identical SHA-256 stdout across all 3 modes.
   - Grep entire staged diff for `/home/`, `shahid`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, secrets, or binaries -> MUST BE `0`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <README + PR body>` -> MUST BE `0/0`.
   - Save PR body to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/KERNELS_STEP0_PR_BODY.md`.
4. **Push & Open PR (if allowed, else leave committed branch ready):**
   - Commit cleanly on `feat/sm86-bronze-dial-step0-calibration`.
   - Try `git push -u origin feat/sm86-bronze-dial-step0-calibration` and `gh pr create --repo Moissanite-Labs/kernels ...` (using `KERNELS_STEP0_PR_BODY.md`). If push/gh succeeds, verify PR URL + commit SHA and remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-worktrees/kernels-step0-sm86` cleanly. If blocked by network/auth, keep the clean worktree and report exact branch + commit SHA so coordinator can push.
5. **Receipt:**
   - Write a compact (`<=30` lines) receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/KERNELS_STEP0_PR_RECEIPT.md` with PR URL (or branch/worktree path), commit SHA, total file count & size, `3×` R4 stdout SHA-256, `apros` `0/0`, and `SHA256SUMS` verification.
