# Brief: Blinded R2 Multi-Architecture External Verification (`SOP-11`) — `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ cd4b4c955eeaa716`)

## Mission
Run a strict **blinded multi-architecture external R2 audit (`SOP-11`)** of the R2-hardened local branch `feat/cs33-cs34-cite-audit @ cd4b4c955eeaa716c143c6f575e55a0986f02efb` in `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (verifying closure of ALL `4` `P0`, `13` `P1`, and `7` `P2` findings from `verification/reports/AUDIT_WAVE_B_ALETHEIA_DEC04.md` — see `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R2_FIX_RECEIPT.md`).

## Hard Guardrails (`SOP-11` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPO (`0` edits, `0` pushes, `0` PRs).**
- **External CLI Routing (2–3 independent non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`, avoid depleted `commandcode`/`opencode-go`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..900s`)
  3. `hermes` CLI (`tencent/hy4`) if needed for tie-break or 3rd verification pass.
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r2/` containing the changed/added files (`git diff --name-only main..HEAD`) (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Adversarial Verification Checklist:**
  - Verify ALL `4/4 P0` are truly closed (`O(N)` PDF parser, `O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC` + `O_NONBLOCK` + `lstat/fstat` parity, ALL 7 Zone-B PDF airlock bypasses closed, no new bypasses introduced!).
  - Verify ALL `13/13 P1` are truly closed (Lean lexer `r#"\""#`/`s!"{sorry}"`/inline `axiom`, 11/11 signature+kernel binding + `lakefile.lean` ban + no static `PASS`, `/EF` obj refs, strict manifest types + monotonic `--require-zero-axioms`, `1.5e-3`/`U+2212`, homoglyphs, CS-33/34, `WARNING` `rc=1`).
  - Confirm `3x -I` `run_all.py` `427/427`, `mutate` `100%`, `leanchecker --fresh RC=0`, zero host paths/secrets/pycache/.lake.
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R2_DEC04.md` + run `audit-check --safety-scan --include-host-hygiene` (`PASS`) + verify snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and exact R2 verdict (`PASS` or residual `P0`/`P1`), then call `swarm_wait`.
