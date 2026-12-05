# Brief: Final Blinded R4 Multi-Architecture Verification (`SOP-11`) — `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ 0fba6017`)

## Mission
Run a strict **blinded multi-architecture external R4 verification (`SOP-11`)** on `feat/cs33-cs34-cite-audit @ 0fba6017927c0a9a2fb745d0f155d4d70af6dbce` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` confirming closure of ALL `4/4 P0`, `9/9 P1`, and `8/8 P2` findings from `verification/reports/AUDIT_WAVE_B_ALETHEIA_R3_DEC04.md` (see `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R4_FIX_RECEIPT.md`).

## Hard Guardrails (`SOP-11` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPO (`0` edits, `0` pushes, `0` PRs).**
- **External CLI Routing (2–3 non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`, avoid depleted `commandcode`/`opencode-go`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..900s`)
  3. `hermes` CLI (`tencent/hy4`) as 3rd verifier / tie-breaker.
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r4/` containing the changed/added files (`git diff --name-only main..HEAD`) (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Verify Structural Closure:**
  - All `4 P0` (shared `Cc`/`Cf`/`Mn..Cn`/`Lo`-filler scrubber + `ZONE_B_CONTROL_BYTE_INJECTION`, `<=18`-digit `/Length` & `<=32`-char `Decimal` parser caps, monotonic `/ObjStm` + cumulative budget + `16 KiB` Flate flush cap `<2 MB RAM`).
  - All `9 P1` (CS-34 unseparated framing, CS-33 compound clauses, `law2b` symlink `AUDIT_LOG.md` fail-closed, `q×64` overflow, `b`/`b*` `bg_fill_rgb`, zero-match `citation_queries` & empty/garbage `axiom_log` FAIL, `O(N)` `build_coordinate_index`).
  - `3x -I` `run_all.py 439/439`, `mutate` `201/201` (`100%`), Lean `22/22 []` `RC=0`, `audit-check PASS`, `0` host paths/leaks/pycache/.lake.
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R4_DEC04.md` + `audit-check --safety-scan --include-host-hygiene` (`PASS`) + verify snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and exact R4 verdict (`PASS` or residual `P0`/`P1`), then call `swarm_wait`.
