# Worker Brief: `council-r2-w789` (Blinded 2-Arch H4 R2 Sign-Off: `W7` P1-1 + `W8` P1-2 + `W9` P1-1)

**Mission:** Run a focused, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture R2 re-audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) confirming full, regression-free closure of all three R1 P1s:
1. **`W7` (`studies/astra-ws-wave4/`, `P1-1` from `#7010` -> closed `#7012`):** Verify `verify_w7_mla_spec.py` `CircularCheckpointRing` (cap `gamma+1`, wrap/replay, independent closed-form refs, evicted/undersized checks in `R5_CTRL_4/5`, zero `f(x)==f(x)` tautology!).
2. **`W8` (`studies/astra-ws-wave4/`, `P1-2` from `#7010` -> closed `#7012`):** Verify `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `ASTRA_WS_WAVE4_RECEIPT.md` honestly attribute Lean witness (`+581769/609725 -> -327/3536 -> +581769/609725`) vs Python exact-Q witness (`+3/25 -> -1/2 -> +3/25`).
3. **`W9` (`studies/astra-dag-aion/`, `W9-P1-1` from `#7003` -> closed `#7005`):** Verify `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, and `ASTRA_DAG_AION_RECEIPT.md` relabel `"plan.ts P1 Defect Certification"` cleanly to the clean-room `PlanNode` model boundary (`DAGGuardCert.lean:766-867`, AGPL-3.0 wall intact).

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside external reviewer prompts!
- **Isolated RO Snapshot:** Stage ONE RO snapshot at `$HOME/.cache/aletheia-snaps/r2_w789_audit/` (`chmod -R a-w` before reviewers; `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`**.

## Host Independent Verification
1. Re-verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` + unit tests + R5 controls across `studies/astra-ws-wave4/` (`W7` & `W8`) and `studies/astra-dag-aion/` (`W9`) -> `0 B` stderr, bit-exact JSON, `0` bare `assert`s.
2. Confirm zero Lean files changed since R1's `leanchecker --fresh RC=0` SHA-256 hashes (or re-run `leanchecker --fresh` if any `.lean` changed!).
3. Run `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on both study directories, the report, and critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `SNAP_GONE=1`).
4. Outputs:
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_R2_W789_DEC05.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_R2_W789_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, R2 verdicts for `W7`, `W8`, `W9` (`P0|P1|P2` per reviewer), `3x -I` + Lean SHA/fresh parity + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
