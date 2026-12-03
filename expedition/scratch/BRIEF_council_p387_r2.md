# Brief: `council-p387-r2` — Blinded Independent External-CLI Audit (R2) of `EXP-P387-BW16-HAD16`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools.

## Mission
Run a blinded, independent R2 external-CLI audit of `$HOME/Projects/expedition/studies/p387_bw16_had16/` verifying closure of ALL `5/5` P1 + `15/15` P2 findings from `verification/reports/AUDIT_P387_BW16_HAD16_R1.md` (`58/58` Lean 4.36.0 theorems, exact-`Q` Fincke-Pohst CVP & LLL lattice search, vendored Selenite receipt, zero-env `3x -I` parity), using `scripts/ext_worker_run.py` pinned to **`qwen`** / **`qwen4-max`** (RO snapshot, `<=500L` slices, `--max-session-turns 36 --max-wall-time 900`, ZERO `--workflow-mode off`).

## Strict Blindness & Snapshot Discipline (`SOP-11`)
1. Copy `$HOME/Projects/expedition/studies/p387_bw16_had16/` (excluding `.lake/` & `__pycache__`) into ONE read-only snapshot `$HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/r2/` (plus sanitized prior-findings checklist with ZERO model/vendor/CLI names).
2. **ZERO model/vendor/tier/CLI names** in the prompt sent to the external auditor! Require explicit check of every R1 finding + any newly introduced P0/P1 regressions + `PASS`/`NEEDS-FIX` verdict.
3. Independently confirm `lake build` + `VerifyAxioms` + `leanchecker --fresh` + `env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS` `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bw16_had16.py` + `audit-check` (`0` findings).
4. Write `$HOME/Projects/expedition/verification/reports/AUDIT_P387_BW16_HAD16_R2.md` + append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up `$HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/` (`chmod -R u+w`, `rm -rf`, `rmdir`). Run `audit-check --safety-scan --include-host-hygiene` on `AUDIT_P387_BW16_HAD16_R2.md` (`0` findings).
6. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, R2 verdict + P0/P1/P2 counts + report path & SHA-256) AND `swarm_wait(since=5899)` in the same turn.
