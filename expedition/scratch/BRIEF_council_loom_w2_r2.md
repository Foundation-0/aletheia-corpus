# Mission: Cross-Architecture Blinded External CLI R2 Audit of `EXP-HALO-LOOM-CREATIVE-PRIME` (`studies/halo_loom_creative_prime/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
R1 was run by `hermes (tencent/hy4)` (`FAIL P0=0 | P1=3 | P2=9`), and all `12/12` findings have been fixed (`SHA256SUMS=488e26621db293f104ae2ac069d3c31e8edca171aec037f61d0bab760d44aaf0`, `143/143` mutate, `20/20` R5).
Run an independent **cross-architecture blinded R2 audit** via **`scripts/ext_worker_run.py`** using **`qwen`** (`qwen4-max`, `--max-session-turns 40 --max-wall-time 1200`; fallback `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**, `$0` cloud spend).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/halo_loom_w2_audit/r2/` (`chmod -R u+w` any prior dir first; exclude `.lake/build` if present, include ALL study files cleanly — zero weights/secrets).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO mention of R1 or prior fixes, ZERO hints to pass!):
   - Instruct the auditor to read snapshot files in `<=500L` slices and verify:
     - `src/benchmark_xt10.py` live `_extract_13grams()` (`0` exact dups, `290` `eval&harvest`, `34` `eval&keep` honestly reported), `src/pure_init_purifier_v2.py` & `src/loom_gate_v2.py` nested-comment/string Lean lexer + single-decl check (rejecting `Classical./- x -/choice`, appended `opaque`/`constant`/`theorem`, `1=1`, while avoiding `my_sorry_var` FP).
     - `h200_w2_truss_handoff.json` 5-matrix parity + fail-closed loading in `truss_model/` & `halo_env/` + honest `truss_16x32_handoff_admit=False` (`cos=-0.479189`) disclosure.
     - Exact reconciliation of live H200 `Arms 0-3` (`Arm 2` keep `p@4=0.888889 < 0.95` vs `Arm 3` `1.0000`), `12/12` `xt12_dual_gate` thresholds bound from `PREREGISTRATION.json`, live 4L H200 `XT-12` (`2/2` benign + `3/3` real adv rejected), live Baseten `gVisor` (`9/9` blocked + `32/32` fresh `RC=0`), Modal `$6.5931` (`ACTIVE_CONTAINERS=0`) & Baseten `$0.002149` (`active_sandboxes=0`), honest `FALSIFIED_OR_HELD_HONEST` verdict, `20/20` R5 controls, strict JSON, zero bare asserts.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Independently run host verification gates (`3x -I` bit-identical on `--check`, `--r5-only`, `--skip-baseten` `rc=1`, and tests; `mutate --guards require`; `audit-check --safety-scan --include-host-hygiene --strict-ancestors`; `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R2 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_LOOM_W2_R2.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/halo_loom_w2_audit/r2/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Modal/Baseten calls / ZERO GPU.** **ZERO edits** to `studies/halo_loom_creative_prime/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
