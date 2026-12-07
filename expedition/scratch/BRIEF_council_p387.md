# Brief: `council-p387` — Blinded Independent External-CLI Audit (R1) of `EXP-P387-BW16-HAD16`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools.

## Mission
Run a blinded, independent R1 external-CLI audit of `$HOME/Projects/expedition/studies/p387_bw16_had16/` (`57/57` Pure-`Init` Lean 4.36.0 theorems in `BW16Hadamard.lean`, exact-`Q` & CPU quantizer benchmark `verify_bw16_had16.py`, `results.json`, `REPORT.md`) using `scripts/ext_worker_run.py` pinned to **`qwen`** / **`qwen4-max`** (native CLI -> native model; `<=500L` slices, `--max-session-turns 36 --max-wall-time 900`, ZERO `--workflow-mode off`).

## Strict Blindness & Snapshot Discipline (`SOP-11`)
1. Copy `$HOME/Projects/expedition/studies/p387_bw16_had16/` (excluding `.lake/` build caches & `__pycache__`) into ONE read-only snapshot `$HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/r1/`.
2. **ZERO model/vendor/tier/CLI names** in the prompt sent to the external auditor! Instruct the auditor to inspect EVERY file in the snapshot, check EVERY Lean 4.36.0 theorem statement/proof/axiom/non-vacuity (especially `BW_16^int = 2 D_16 + RM(1,4)` vs `2Z^16 + RM(1,4)`, `Q_16 = (1/4) H_16` automorphism invariance, `RM(1,4)` weight enumerator, and `SOP-23` catches), check `verify_bw16_had16.py` for any R1-R5 flaw, tautology, data leak, or mismatch with `REPORT.md`/`results.json`, and emit `P0/P1/P2` findings + `PASS`/`FAIL` verdict.
3. Also independently run `lake build` + `leanchecker --fresh` + `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on the source tree if not already verified by the external CLI, and cross-check every reported P0/P1 finding objectively.
4. Save the full audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_P387_BW16_HAD16_R1.md` (CLI/model provenance recorded ONLY in this report & `AUDIT_LOG.md`, never in prompts!) and append a concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up `$HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/` (`chmod -R u+w`, `rm -rf`, `rmdir`). Run `audit-check --safety-scan --include-host-hygiene` on the new audit report (`0` findings).
6. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict + P0/P1/P2 counts + report path & SHA-256) AND `swarm_wait(since=5890)` in the same turn.
