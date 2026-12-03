# Brief: `council-ti-scale` — Blinded Independent External-CLI Audit (R1) of `EXP-TI-SCALE-01` (`scale-14b-31b/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools.

## Mission
Run a blinded, independent R1 external-CLI audit of `$HOME/Projects/transverse-interp/scale-14b-31b/` (committed on local branch `feat/exp-ti-scale-01@ad2120cc3c7b`; NEVER push or touch `main`, PR `#6`, PR `#7`, or Issue `#2`!) using `scripts/ext_worker_run.py` pinned to **`opencode-go`** / **`glm-5.3`** (multi-architecture diversity; fallback `qwen` / `qwen4-max` ONLY if `opencode-go` returns transient error).

## Strict Blindness & Snapshot Discipline (`SOP-11`)
1. Verify git branch of `$HOME/Projects/transverse-interp` is `feat/exp-ti-scale-01` (read-only! Do NOT run `git checkout` or modify the repo). Copy `scale-14b-31b/` (plus `SHA256SUMS` and `$HOME/Projects/expedition/verification/prereg/PREREG_EXP_TI_SCALE_01.json` as `PREREG_LOCKED.json` with any internal IDs stripped? Actually keep `scale-14b-31b/` strictly public-clean!) into ONE read-only snapshot `$HOME/.cache/aletheia-snaps/ti_scale_14b_31b_audit/r1/`.
2. **ZERO model/vendor/tier/CLI names** in the prompt sent to the external auditor! Instruct the auditor to audit EVERY file in `scale-14b-31b/` for:
   - Exact mathematical soundness of `W_white` ZCA/polar alignment, Henrici non-normality, `PR`, `kappa_64`, Gemma-4 `512.0` RoPE handling, and `Arm 3E` `Had.16.3` vs `Block-H4` spectral perturbation & BF16 rounding probes.
   - R1-R5 verification discipline: disjoint train/eval splits (`>= 512` tok/split), shuffled-token & random-orthogonal nulls, honest evaluation of ALL 3 kill gates (`MIXED_PARTIAL_FALSIFICATION_AT_SCALE`: 1 PROMOTE, 2 FALSIFIED_AT_SCALE — verify zero spin/overclaiming!), `3x -I` determinism, `results.json` <-> `REPORT.md` numeric exact parity, NVML telemetry integrity, and public-repo hygiene (`0` internal IDs, `0` host paths, `0` secrets).
   - Emit `P0/P1/P2` findings + `PASS`/`FAIL` verdict.
3. Save the full audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_EXP_TI_SCALE_01_R1.md` (recording external CLI/model provenance ONLY in this report & `AUDIT_LOG.md`, never in prompts!) and append a concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. Clean up `$HOME/.cache/aletheia-snaps/ti_scale_14b_31b_audit/` (`chmod -R u+w`, `rm -rf`, `rmdir`). Run `audit-check --safety-scan --include-host-hygiene` on `AUDIT_EXP_TI_SCALE_01_R1.md` (`0` findings).
5. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict + P0/P1/P2 counts + report path & SHA-256) AND `swarm_wait(since=5892)` in the same turn.
