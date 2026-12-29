# Mechanical Finalization of `QldpcKunneth` (`Init`-Only Lean 4.37.1)

The Lean package in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/deliverable/` ALREADY compiles cleanly (previous `work/build.txt`: `12 modules, 1066 constants, 564 theorems: only propext and Quot.sound occur; Build completed successfully (31 jobs)`).

Your job is strictly mechanical verification, cross-checking, cleanup, checksums, `apros` check, and updating the report so an independent blinded audit can run next. **Do NOT alter any theorem statement or weaken any proof.**

## Step-by-Step Procedure
1. Inspect `work/verify_full.sh`, `work/gates.sh`, `work/Export.lean`, `work/Params.lean`, and `work/crosscheck.py` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/`.
2. Wrap EVERY Lean/Lake command in the Lean pool guard:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --wait-seconds 600 -- <cmd>`
   Run these as **separate synchronous commands** (do NOT chain multiple long Lean commands in one shell call or poll in a sleep loop):
   - Step 2a: Inside `deliverable/`: `lake build --wfail` (record RC and runtime).
   - Step 2b: Inside `deliverable/`: `lake env lean AxiomAudit.lean` (record RC, module/constant/theorem count, and exact axiom list — must be `[propext, Quot.sound]` ONLY).
   - Step 2c: Inside `deliverable/`: `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcKunneth` (record exact RC and runtime).
   - Step 2d: Inside `deliverable/`: `lake env lean ../work/Params.lean` and `lake env lean ../work/Export.lean` (record RCs), then run `python3 -I -B ../work/crosscheck.py` (confirm 100% match with `math0#441` study data!).
3. Clean isolated-copy check:
   - Recreate `work/isolated_check/` copying ONLY the clean source files from `deliverable/` (excluding `.lake/` and any old `SHA256SUMS`).
   - Run 3 separate guarded synchronous commands inside `work/isolated_check/`:
     (i) `lake build --wfail`
     (ii) `lake env lean AxiomAudit.lean`
     (iii) `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcKunneth`
   - Confirm ALL THREE return RC=0!
4. Clean up build caches:
   - Delete `work/isolated_check/`.
   - Delete `deliverable/.lake/`.
   - Confirm `find deliverable -name ".lake" -o -name "__pycache__" -o -name "*.pyc"` returns empty.
5. Check `deliverable/README.md` against the exact verified counts (`12` modules, exact lines, `1066` constants, `564` theorems, `[propext, Quot.sound]`, `leanchecker --fresh` RC=0, cross-check result):
   - Update only stale counts/statements if needed (in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: zero em dashes, zero internal IDs, zero host paths).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> require `0/0`.
6. Generate `deliverable/SHA256SUMS` over every file in `deliverable/` (sorted, excluding `SHA256SUMS` itself) and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes 100%.
7. Replace `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/OPUS56_QLDPC_KUNNETH_LEAN_REPORT.md` with a crisp `STATUS: COMPLETE` report (<= 45 lines) documenting:
   - Exact file/module/line/constant/theorem counts
   - Exact RCs and runtimes for `lake build --wfail`, `AxiomAudit.lean`, and `leanchecker --fresh QldpcKunneth` on both `deliverable/` and isolated copy
   - Exact `Params.lean`, `Export.lean`, and `crosscheck.py` results
   - Exact `verify_apros_gate.py --dupes --strict` result (`0/0`)
   - Exact `sha256sum -c SHA256SUMS` count and confirmation of `0` `.lake/` files in `deliverable/`
   - Summary of every unconditionally proved theorem (including the refutation of general `k_LP = 2K` at `L=7` and `L=3`, the general SNF/diagonal Künneth formula, hypergraph product formula, and `P=127` / Panteleev-Kalachev instances).
