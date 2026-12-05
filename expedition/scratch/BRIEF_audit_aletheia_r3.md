# Brief: Final Blinded R3 Multi-Architecture Verification (`SOP-11`) — `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ dc66c7bd`)

## Mission
Run a strict **blinded multi-architecture external R3 verification (`SOP-11`)** on `feat/cs33-cs34-cite-audit @ dc66c7bdc1ca66effbd3e8e3d1e883c3e2d64d4f` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` confirming closure of ALL `3/3 P0`, `5/5 P1`, and `6/6 P2` findings from `verification/reports/AUDIT_WAVE_B_ALETHEIA_R2_DEC04.md` (see `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R3_FIX_RECEIPT.md`).

## Hard Guardrails (`SOP-11` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPO (`0` edits, `0` pushes, `0` PRs).**
- **External CLI Routing (2–3 non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`, avoid depleted `commandcode`/`opencode-go`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..900s`)
  3. `hermes` CLI (`tencent/hy4`) as 3rd verifier / tie-breaker.
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_r3/` containing the changed/added files (`git diff --name-only main..HEAD`) (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Verify Closure:**
  - All `3 P0` (`_find_preceding_dict` strings/hex/comments, `/Length`+`endstream`+`zlib.eof`, 3-view `Tj`/`TJ`), all `5 P1` (`[1-2-3]`, CS-34 intra-sentence, `diagnose.py` safe walk, `q`/`Q`+zero-axis `Tm`/`cm`+`1 Tr RG`+`scn`+near-bg `<0.08`, fail-closed manifests), `3x -I` `run_all 436/436`, `mutate` `143/143+8/8+22/22`, Lean `22/22 []` `RC=0`, `audit-check PASS`, `0` host paths/leaks/pycache/.lake.
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R3_DEC04.md` + `audit-check --safety-scan --include-host-hygiene` (`PASS`) + verify snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and exact R3 verdict (`PASS` or residual `P0`/`P1`), then call `swarm_wait`.
