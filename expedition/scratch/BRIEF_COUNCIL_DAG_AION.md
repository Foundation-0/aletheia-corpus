# Worker Brief: `council-dag-aion` (Blinded 2-Arch H4 Audit of Wave-5 `astra-dag-aion`: `W9` DAGGuardCert + `W10` SWAYaRNQKNormCert)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture external audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go` due to monthly `429`) of Wave-5 (`#6995`, receipt `$HOME/Projects/expedition/scratch/ASTRA_DAG_AION_RECEIPT.md`):
- Locate the exact study directory from `ASTRA_DAG_AION_RECEIPT.md` (`W9` `DAGGuardCert` `118/118 []` + `W10` `SWAYaRNQKNormCert` `180/180` Pure-`Init` = `298/298` Lean `4.36.0` theorems).

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model names, vendor names, tier names, or CLI names inside prompts sent to external reviewers! Only record them in `verification/reports/AUDIT_ASTRA_DAG_AION_DEC05.md` and `verification/AUDIT_LOG.md`.
- **Isolated RO Snapshot:** Stage ONE snapshot at `$HOME/.cache/aletheia-snaps/dag_aion_audit/` (`chmod -R a-w` before reviewers; `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`** over `$HOME/Projects`, `expedition`, or `/tmp`.

## Host Independent Verification
1. **Lean `4.36.0` Fresh Check (`W9` & `W10`):**
   - Isolated `lake build` (`RC=0`, `0` warnings, leave `0 .lake/` in `studies/`).
   - Live `#print axioms` check verifying `298/298` Pure-`Init` (`0` disallowed axioms, `0` `sorry`/`admit`, `0` private loophole).
   - `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on all compiled `.olean` modules.
2. **3x `-I` Bit-Exact Python & R5 Controls (`W9` & `W10`):**
   - Verify `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (`0 B` stderr, bit-exact JSON + SHA-256 parity, `--check`, `0` bare `assert`s, `16/16` R5 mutants caught).
   - Verify Law-4 scope honesty: confirm `W9` AGPL clean-room wall (zero copied EOS code) and `W10` `PARTIAL` (`SOP-22b` local SWA `-4.11 dB` honestly disclosed alongside asymmetric `4bK2bV/2bK2bV < 3b` win!).
3. **Hygiene:**
   - `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on study dir, report, and critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `SNAP_GONE=1`).
4. **Outputs:**
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_DAG_AION_DEC05.md`
   - Raw critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_DAG_AION_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, verdicts for `W9` and `W10` (`P0|P1|P2` per reviewer), Lean `leanchecker --fresh` counts, `3x -I` + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
