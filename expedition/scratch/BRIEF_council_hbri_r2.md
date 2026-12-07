# Brief: `council-hbri-r2` — Blinded Multi-Arch Tier-P1 R2 Audit of Rebuilt `HBRI` Stage-1 Verifier & Report (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only)
- `$HOME/Projects/expedition/scratch/PORTAL_PLATOS_KEY_REPORT.md` (`a7186f5c`)
- `$HOME/Projects/expedition/scratch/CARDS_PORTAL_PLATOS_KEY.json` (`c97fe207`)
- `$HOME/Projects/expedition/scratch/platos_key_probe/verify_platos_key_generator.py` (`b248b764`)
- `$HOME/Projects/expedition/scratch/platos_key_probe/STAGE1_RECEIPT.md` (`2b60c44b`)
- Tests (`96d0eade`) & verdict (`358b8ac4`) inside `$HOME/Projects/expedition/scratch/platos_key_probe/`.
- Verify R1 closures (`P0-1` Gustavson CSR `A_r0@A_r1` + disjoint `V24` entities, `P0-2` zero-oracle MLP-Jacobian `fit_hbri_balanced_q` w/ exact `M@M==Sigma`, `P1-1..5` non-gauge cross-width seeds, real `mKNN`/`PCA-3`/`CCA-3`/`VecMap` baselines, non-orthogonal `k=3` edit test, `d_B<d_A` bottleneck holonomy, honest `Law 4` narrowing & `N0/N1/N2` split) WITHOUT leaking prior verdicts into the external CLI snapshot/prompts!

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only):**
   - Verify SHA-256 hashes of all target files.
   - Independently run `verify_platos_key_generator.py` **`5x -I`** (`3x -I -B`, `-I -O -B`, `-I -B -W error`, bit-exact `358b8ac4`, `8/8` gates, `16/16` R5, `0` floats/divs/pows/asserts) + `3x -I` test suite (`8/8`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/platos_key_probe --safety-scan` and on `PORTAL_PLATOS_KEY_REPORT.md`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/hbri_r2_audit/` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_STAGE1_R2_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HBRI_R2_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`PASS` / `REVISE_STAGE1`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
