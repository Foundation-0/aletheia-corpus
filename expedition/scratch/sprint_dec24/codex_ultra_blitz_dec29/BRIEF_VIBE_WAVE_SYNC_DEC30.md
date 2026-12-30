# BRIEF: Closed-Wave SOP-7 / SOP-8 Ledger & `aletheia-corpus` Sync (Dec 30, 13Z)

You are executing a mechanical, verified SOP-7 (disk-backed ledgers), SOP-8 (`Foundation-0/aletheia-corpus` secret-scrubbed sync), and `kaizen_delta_manifest.json` reconciliation for the completed Dec 30 morning wave.

## Inputs to Read First
Read these verified receipts and reports completely before editing:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KAGOME_SAW_MATH0_SHIP_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KG3_WERNER_MATH0_SHIP_RECEIPT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/HEISENBERG_PHYSICS0_SHIP_RECEIPT.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/HF_GROTHENDIECK_SHIP_RECEIPT.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra30_gpu_contextual_router/ASTRA30_GPU_REPORT.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra31_gpu_clause_gru/ASTRA31_GPU_REPORT.md`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra32_gpu_eq_window_nl4/ASTRA32_GPU_REPORT.md`
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/kaizen_delta_manifest.json` (if present)

Also locate the existing corpus sync / compiler script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/` or `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/` and follow the exact established SOP-8 sync flow used in prior waves.

## Required Deliverables (Execute All In Order)
1. **Update all 4 disk-backed ledgers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (SOP-7):**
   - `cartography/frontier_portals.md`: Record the closed-wave live PRs (`Foundation-0/math0#505` Kagome SAW `5de49de2`, `Foundation-0/math0#506` $K_G(3)$ Werner `902a96c6`, `Foundation-0/physics0#40` 2D Heisenberg LTI `3601dc8`, `Moissanite-Labs/kernels#95` `a4918a3f`), live public HF dataset `ahrazzle/grothendieck-exact-certificates` (`e7f27087`), and active follow-ups (`ASTRA-33` quantum spin liquids, `OPUS-27` exact coding bounds, `ASTRA-30/31/32` Spinor+Graph ML ladder).
   - `cartography/EXPERIMENTATION_QUEUE.md`: Move completed items (`Kagome SAW`, `K_G(3) Werner`, `Heisenberg 2D LTI`, `HF Grothendieck bundle`, `ASTRA-30/31/32`) to closed/archived status and strictly enforce the **`<= 25` open WIP cap** (archive/close stale completed rows so total open WIP is `<= 25`).
   - `cartography/PI_IDEAS_LEDGER.md`: Append concise, accurate progress updates under the active LPI threads (`LPI-424`..`LPI-427` or matching active rows; NEVER close an LPI thread merely because a sub-task shipped — keep living threads `ALIVE` with concrete verdicts, SHAs, and honest `N0`/`N1`/`N2` tags).
   - `verification/AUDIT_LOG.md`: Append a structured closed-wave audit block recording:
     - `math0#505` (`5de49de2`, Kagome SAW `N1`, `110/110` mutations killed, `3x R4` hashes, double-family audited)
     - `math0#506` (`902a96c6`, $K_G(3)$ Werner `N2`, `148/148` mutations killed, double-family audited)
     - `physics0#40` (`3601dc8`, 2D Square $J_1$–$J_2$ Heisenberg LTI `N2` on 5/5 positive couplings + 5 honest `N0` controls + 6 variational upper bounds, `242/242` mutations killed, `30/30` boundary checks, `F1`-`F7` hardened via `candidate_hardening_v2.patch`, double-family audited)
     - `ahrazzle/grothendieck-exact-certificates` (`e7f27087`, `46/46` `SHA256SUMS` local + re-fetched, `apros 0/0`, `0` leaks)
     - `ASTRA-30-GPU` (`5/6` PASS, `92.59%` Eq-only 3-word window, `1,978/1,978` mutations), `ASTRA-31-GPU` (`3/6` PASS, clause GRU falsified `77.07%`, bare-embedding removal law replicated `+7.94 pp`, `3,314/3,314` mutations), `ASTRA-32-GPU` (`4/6` PASS, Eq-only 5-word window `94.62%` `7,267/7,680`, `9/10` cells `>= 90%`, `20/20` G5 ablations, `4,089/4,089` mutations, honest G4 `17` dense-only `B=128` tiebreaks matching `11` `ASTRA-31` rows).
     - `OPUS-27 perm_track`: honest `N0` closure on $M(n,d)$ permutation codes (binary/Johnson/ternary track still running).

2. **Crystal Check (SOP-17 / SOP-21):**
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md`: update ONLY Slot 4 (`Living PI Threads`) and Slot 5 (`Next-Wake Queue`) concisely while keeping Slot 1 (`Verbatim Formulae`) 100% verbatim untouched.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` and confirm `rc=0`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (or the repo's equivalent script if located under `expedition/scripts/`) and capture its exact summary line and open WIP count.

3. **SOP-8 `Foundation-0/aletheia-corpus` Secret-Scrubbed Compile & Sync:**
   - Locate and run the established `aletheia-corpus` compiler (do NOT invent a bespoke copy; use the existing script in `expedition/scripts/` or `expedition/publish/aletheia-corpus/`).
   - Verify `3x -I --verify-only` (or the compiler's exact deterministic verify gate), `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` (`0` secrets), and `0` git conflicts.
   - Push the synced commit to `Foundation-0/aletheia-corpus` (check `git status` and remote first; if branch protection requires a PR, open a clean PR; if direct push to `main` is standard for `aletheia-corpus`, follow the existing repo convention and verify remote commit SHA).
   - Run `aletheia audit-check` on `verification/AUDIT_LOG.md` with `--safety-max-file-bytes 33554432` (skip `--include-host-hygiene` on `AUDIT_LOG.md` per SOP-11) and confirm clean pass.

4. **Write Final Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/WAVE_SYNC_DEC30_13Z_RECEIPT.md` (concise, `<= 80` lines) containing:
     - Exact SHA-256 of the 4 updated ledgers + `coordinator_crystal.md`
     - `EXPERIMENTATION_QUEUE.md` open WIP count (`<= 25`)
     - `crystal_formula_check.py` exit code & `epistemic_health_check.py` summary
     - `Foundation-0/aletheia-corpus` synced commit SHA (or PR URL), `SHA256SUMS` verdict, and `SECRET_SCRUB_RECEIPT.json` `0` secrets check
     - `aletheia audit-check` exit code.

## Strict Guardrails
- CPU-only (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch GPU or Lean locks.
- Zero `WEIGHTS` committed to `expedition/` or `aletheia-corpus`.
- Zero secrets, zero `chabi/*`, zero raw Meta ToS files, zero `/home/<user>` paths in any public corpus output.
- Do NOT touch `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus27_exact_coding_bounds/` or `astra33_quantum_spin_liquids_lti/` (active workers own those directories).
