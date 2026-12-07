# Brief: `council-ti-scale-r2` — Blinded Independent External-CLI Audit (R2) of `EXP-TI-SCALE-01` (`scale-14b-31b/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools.

## Mission
Run a blinded, independent R2 external-CLI audit of `$HOME/Projects/transverse-interp/scale-14b-31b/` (`feat/exp-ti-scale-01@e8dc896e54bd`; `0` push/PR, never touch `main`/PR `#6`/`#7`/`#2`!) verifying closure of ALL `3/3` P1 + `8/8` P2 findings from `verification/reports/AUDIT_EXP_TI_SCALE_01_R1.md`, using `scripts/ext_worker_run.py` pinned to **`qwen`** / **`qwen4-max`** (`<=500L` slices, `--max-session-turns 36 --max-wall-time 900`, ZERO `--workflow-mode off`).

## Strict Blindness & Snapshot Discipline (`SOP-11`)
1. Copy `$HOME/Projects/transverse-interp/scale-14b-31b/` into ONE read-only snapshot `$HOME/.cache/aletheia-snaps/ti_scale_14b_31b_audit/r2/` (with a sanitized R1 checklist containing ZERO model/vendor/CLI names).
2. **ZERO model/vendor/tier/CLI names** in the prompt sent to the external auditor! Require explicit check of every R1 finding (`P1-1..3`, `P2-1..8`), live `results.json` payload immutability (`27cfc9fc...`), `3x -I` zero-arg parity, `aletheia mutate`, public-repo hygiene (`0` internal IDs, `0` host paths), and `PASS`/`NEEDS-FIX` verdict.
3. Independently confirm `sha256sum -c SHA256SUMS`, zero-arg `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), and `audit-check $HOME/Projects/transverse-interp --safety-scan --include-host-hygiene` (`0` findings).
4. Write `$HOME/Projects/expedition/verification/reports/AUDIT_EXP_TI_SCALE_01_R2.md` + append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up `$HOME/.cache/aletheia-snaps/ti_scale_14b_31b_audit/` (`chmod -R u+w`, `rm -rf`, `rmdir`). Run `audit-check --safety-scan --include-host-hygiene` on `AUDIT_EXP_TI_SCALE_01_R2.md` (`0` findings).
6. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, R2 verdict + P0/P1/P2 counts + report path & SHA-256) AND `swarm_wait(since=5903)` in the same turn.
