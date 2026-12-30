# Resume & Ship PR — `Foundation-0/math0` (Bilayer qLDPC Circuit Co-Design Rescue)

The previous run ALREADY verified that `BilayerCircuitCoDesign.lean` (`40.8 KB`) compiles cleanly in 17 seconds on Lean 4.37.1 (`lean_build_rescue.log`: `✔ [3/5] Built BilayerCircuitCoDesign (17s), EXIT=0`)! It timed out only because `run_r4_all.py` tried to re-run a slow brute-force enumeration.

**DO NOT run slow search/enumeration scripts (`hunt.py`, `frontier.py`, `hooksat.py`, `gross_orders.py`, or slow `run_r4_all.py`).** Your job is strictly to verify the already-found exact witnesses and Lean proofs cleanly and ship to `Foundation-0/math0` in <= 15 minutes:

1. **Lean 4.37.1 Verification:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door76_beat_gross_circuit_codesign/`, verify `BilayerCircuitCoDesign.lean` has `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, `import Init` only, and run ONCE under `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh BilayerCircuitCoDesign'`. Record exact theorem count and axiom print output!
2. **Fast Exact 3-Mode R4 Verification of Saved Witnesses:**
   - Inspect `benchmark_notes.md`, `bench/`, `check_geometry.py`, `check_memory_exact.py`, `check_presentations.py`, `certify.py`, and `distance.py`.
   - Write or run a fast deterministic verifier (<= 30 seconds per run!) that checks the exact saved witnesses (`[[180,4,14]]` weight-5 depth-5 circuit, 12 verified schedules, geometry/presentations/exact memory witnesses) across all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`), confirming byte-identical stdout and `0` bare `assert`s across all staged `.py` files!
3. **Stage Cleanly in `$HOME/.cache/pr_stage/math0-door76/`:**
   - Clone `Foundation-0/math0` fresh (`origin/main`), create branch `feat/bilayer-qldpc-circuit-codesign`, stage under `studies/bilayer-qldpc-circuit-codesign/` (including `BilayerCircuitCoDesign.lean`, `lakefile.lean`, `lean-toolchain`, verified exact witness files + `benchmark_notes.md` scrubbed clean as `REPORT.md`, fast verifier + `R4.txt` + `SHA256SUMS`, `README.md`).
   - EXCLUDE `.lake/`, `lake-manifest.json`, `tmp*`, `*.log`, `PINGPONG_*`, `__pycache__`, and scrub any internal IDs (`Door 76`, `META-*`, `LPI-*`, `/home/<user>`, model/vendor/CLI names).
4. **Gate Prose (`apros`) & Ship:**
   - Write PR body to `$HOME/.cache/pr_stage/door76_PR_BODY.md` (OUTSIDE the repo!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, AND `$HOME/.cache/pr_stage/door76_PR_BODY.md` until ALL pass `0/0`. PR body ends with automated-posting disclosure line.
   - Commit cleanly, push standalone, open PR on `Foundation-0/math0`, verify live PR URL, `headRefOid`, and live PR body via `gh pr view`.
5. **Receipt & Cleanup:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door76_beat_gross_circuit_codesign/MATH0_DOOR76_PR_RECEIPT.md` with live PR URL, commit SHA, files changed, Lean 4.37.1 receipt, 3x R4 receipt, `apros 0/0` receipt, and cleanup confirmation.
   - Delete `$HOME/.cache/pr_stage/math0-door76`, `$HOME/.cache/pr_stage/door76_PR_BODY.md`, and any `tmp*` temp dirs created in the workspace.
