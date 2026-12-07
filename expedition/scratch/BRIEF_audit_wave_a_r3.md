# Brief: Targeted Blinded R3 Verification (`SOP-11` / `SOP-11b`) — Wave A (`wc-opti@0adba21d` & `wc-spec@9d3823ed`)

## Mission
Run a fast, strict **blinded 2-architecture external R3 verification** confirming closure of ALL `10/10` P1 findings from `verification/reports/AUDIT_WAVE_A_R2_DEC04.md` (see `$HOME/Projects/expedition/scratch/WAVE_A_PRIV_R3_FIX_RECEIPT.md`) on:
- `Foundation-0/wc-opti`: `main @ 0adba21dab86fe6230a12f72694504665ed42242` (`18f`)
- `Foundation-0/wc-spec`: `main @ 9d3823ed7bd69afad6c1cb181296b3f1f25ad01c` (`3f`)
To upgrade Wave A to `[BLINDED PASS]` (`0 P0 | 0 P1`)!

## Hard Guardrails (`SOP-11` + `H4` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPOS (`0` edits, `0` pushes).**
- **HARD `H4` NO-CLAUDE RULE:** ZERO Claude (`claude`, Anthropic, hosted, or aggregators)!
- **External CLI Routing (2 non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36 --max-wall-time 600`)
  (Optional tie-breaker: `hermes` CLI `tencent/hy4` if split.)
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_a_r3_audit/` containing the exact `18 + 3 = 21` touched files from R3 (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Verify Closure of ALL 10 P1s:**
  - `P1-1` `cayley_bent4:555` `W_K` gradient (`dk[s]`) + central-FD gradcheck (`worst_abs <= 1e-6`), `P1-2` RO-dir `verify_harmonic_gauge_e8`, `P1-3` `COMPENDIUM` SHAs/paths/25 Lean, `P1-4` `FUSION` `3/3` `2×2` + `5.62e-13`, `P1-5` `kn_df0 <= 6.3e-7`, `P1-6` per-seed `vals_rot`, `P1-7` `FLORA` `4,488`, `P1-8/9` `WILD` `OpB` parity + JSON key, `P1-10` `wc-spec` `beta=0.55` docstring, plus `7/7` `SHA256SUMS`, `3x -I`, `leanchecker RC=0`, `audit-check PASS`.
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_R3_DEC04.md` + `audit-check --safety-scan --include-host-hygiene` (`PASS`) + verify snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and exact R3 verdict (`PASS` or residual `P0`/`P1`), then call `swarm_wait`.
