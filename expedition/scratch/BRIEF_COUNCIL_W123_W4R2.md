# Worker Brief: `council-w123-w4r2` (Blinded 2-Arch H4 Audit: `astra-ws-sprint` W1/W2/W3 + `W4` R2 Re-Audit)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture external audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go` due to monthly `429`) covering:
1. **`studies/astra-ws-sprint/`** (`W1` `WSCompilerCert.lean` `106/106 []` + `W2` `OrthNull-SVD` + `W3` `FULL_BRAID` — full R1 blinded audit).
2. **`studies/astra-ws-wave2/w4_cwc_siliquant/`** (`W4` `CWCSiliQuantCert.lean` `162/162 []` — targeted R2 re-audit confirming closure of R1's single Law-4 scope P1 from `#6985` -> `#6988`, plus full regression verification!).

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model names, vendor names, tier names, or CLI names inside prompts sent to external reviewers! Only put model/CLI names in `verification/reports/AUDIT_ASTRA_W123_W4R2_DEC05.md` and `verification/AUDIT_LOG.md`.
- **Isolated Read-Only Snapshot:** Stage ONE clean snapshot at `$HOME/.cache/aletheia-snaps/w123_w4r2_audit/` (`chmod -R a-w` before invoking reviewers, `chmod -R u+w` + `rm -rf` + verify `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`** over `$HOME/Projects`, `expedition`, or `/tmp`.

## Host Independent Verification (Run Locally Alongside External Panel)
1. **Lean `4.36.0` Fresh Check (`W1` & `W4`):**
   - Isolated `lake build` (`RC=0`, `0` warnings) in temp copy (leave `0` `.lake/` in `studies/`!).
   - Live `#print axioms` verification confirming Pure-`Init` (`0` disallowed axioms, `0` `sorry`/`admit`).
   - `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on every compiled module.
2. **3x `-I` Bit-Exact Python & R5 Controls (`W1/W2/W3` & `W4`):**
   - Run under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` -> `0 B` stderr, bit-exact canonical JSON & SHA-256 parity, `--check` passes, `0` bare `assert`s, R5 mutant suite passes.
   - Verify `W4` R1 P1 closure specifically: `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, and `ASTRA_WS_WAVE2_RECEIPT.md` honestly state that `A(24,8,6)<=88` is conditional on `cliques.length <= 65` at `deg=23` (unconditional `<= 92`), with zero scope overclaims remaining.
3. **Hygiene:**
   - Run `$HOME/.local/bin/aletheia audit-check` on `studies/astra-ws-sprint`, `studies/astra-ws-wave2/w4_cwc_siliquant`, the report, and critiques (`--safety-scan --include-host-hygiene` on reports/studies). Confirm `PYCACHE=0`, `0` `.lake/`, `0` `/home/` leaks, `SNAP_GONE=1`.
4. **Outputs:**
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_W123_W4R2_DEC05.md`
   - Raw critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_W123_W4R2_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (use `append`, never read whole file!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, separate verdicts for `astra-ws-sprint` (`W1/W2/W3`) and `W4` R2 (`P0|P1|P2` per reviewer), Lean `leanchecker --fresh` counts, `3x -I` + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
