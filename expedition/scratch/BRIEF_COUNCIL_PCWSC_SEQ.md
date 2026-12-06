# Worker Brief: `council-pcwsc-seq` (Blinded 2-Arch H4 Audit of `EXP-PC-WSC-SEQ`: Depth-$L$ Telescopic Compilation & `OVERFIT_OBSTRUCTION`)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture external audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) of **`$HOME/Projects/expedition/studies/pc-wsc-seq/`** (`#7019`, receipt `$HOME/Projects/expedition/scratch/PCWSC_SEQ_DEPTH_RECEIPT.md`):
- `PCWSCSeqDepthCert.lean` (`237/237 []`) + `SmolLM2SeqDepthCert.lean` (`20/20 []`, `24` real layers) = `257/257 []` Pure-`Init` Lean `4.36.0` theorems.
- Synthetic `L=4/8/16` (`10` seeds, `1.486x/1.723x/1.907x`, `p=0.000977`) + live offline `SmolLM2-360M` `24L o+down` honest **`H5 PARTIAL/FRAGILE` (`OVERFIT_OBSTRUCTION` when `N_cal=738 < K=2560`)**!

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside external reviewer prompts!
- **Isolated RO Snapshot:** Stage ONE RO snapshot at `$HOME/.cache/aletheia-snaps/pcwsc_seq_audit/` (`chmod -R a-w` before reviewers; `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`**.

## Host Independent Verification
1. Isolated `lake build` (`RC=0`, `0` warnings) + live `#print axioms` (`257/257 []`) + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on BOTH `PCWSCSeqDepthCert.lean` and `SmolLM2SeqDepthCert.lean` (leave `0 .lake/`!).
2. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `--check`, unit tests (`19/19`), and `12/12` R5 mutants -> `0 B` stderr, bit-exact JSON, `0` bare `assert`s, `0` tautologies.
3. Verify Law-4 honesty: confirm `OVERFIT_OBSTRUCTION` (`N_cal=738 < K=2560`, `REAL-ID/OOD = False`, `H5 PARTIAL/FRAGILE`) and exact bit-budget parity (`S2 == S3 == 244,500,480` bits) are synced verbatim across `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `PCWSC_SEQ_DEPTH_RECEIPT.md`.
4. Run `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on `studies/pc-wsc-seq`, report, and critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `SNAP_GONE=1`).
5. Outputs:
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_SEQ_DEC05.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_SEQ_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, verdict (`BLINDED_PASS` / `HOLD` + `P0|P1|P2` per reviewer), Lean (`257/257 []` + `leanchecker --fresh RC=0`) + `3x -I` + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
