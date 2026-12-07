# Brief: Targeted Blinded R2 External Verification (`SOP-11`) — `siliquant@586d988d` & `math0@0d35611c` (`P1 -> PASS`)

## Mission
Run a fast, strict **blinded 2-architecture external R2 verification** (confirming closure of the 2 P1 findings from `verification/reports/AUDIT_WAVE_B_CORE_DEC04.md`) on:
1. `siliquant`: `feat/beehive-e8-bw16-posttrain-kn @ 586d988d347a10bbcc061d7ebaf2bee5f7c29192`
2. `math0`: `feat/quasimetric-holonomy-universal-jerk @ 0d35611c188b192b5ed43f14cce0a84862f99e63`
(See `$HOME/Projects/expedition/scratch/WAVE_B_CORE_P1_FIX_RECEIPT.md`; `silikernels@9ce31a26` and `silitrain@205fc199` already passed R1!)

## Hard Guardrails (`SOP-11` + `H4` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPOS (`0` edits, `0` pushes, `0` PRs).**
- **HARD `H4` NO-CLAUDE RULE:** ZERO Claude (`claude`, Anthropic, hosted, or aggregators)!
- **External CLI Routing (2 independent non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36 --max-wall-time 600`)
  (Optional tie-breaker: `hermes` CLI `tencent/hy4` if split.)
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_core_r2/` with ONLY the changed/added files of `siliquant` and `math0` (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Verify:**
  - `siliquant`: `_scalar_z1_quantize_row` uses exact `4/16` symmetric levels, cardinality tests are non-vacuous, reported `-14.923%`/`-11.717%` gains match live execution, `3x -I` bit-exact, zero P0/P1 regressions.
  - `math0`: `VerifyAxioms.lean` checks all `127/127` public decls (`ZeroAxiomInt.*` included), verifier parses exact names with non-trivial negative control, live `lake build` + `leanchecker --fresh RC=0`, zero P0/P1 regressions.
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_CORE_R2_DEC04.md` + run `audit-check --safety-scan --include-host-hygiene` (`PASS`) + verify snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, and exact R2 verdicts (`siliquant` & `math0`), then call `swarm_wait`.
