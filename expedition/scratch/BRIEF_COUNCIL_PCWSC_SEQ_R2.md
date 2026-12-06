# Worker Brief: `council-pcwsc-seq-r2` (Blinded 2-Arch H4 R2 Re-Audit of `EXP-PC-WSC-SEQ`: A-Priori Cert `P0-1` + `P1-1..5` Closure)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture R2 re-audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) of **`$HOME/Projects/expedition/studies/pc-wsc-seq/`** (`#7026`, receipt `$HOME/Projects/expedition/scratch/PCWSC_SEQ_DEPTH_RECEIPT.md`), confirming full closure of `P0-1` and `P1-1..5` from `AUDIT_PCWSC_SEQ_DEC05.md` (`#7021`) with zero new P0/P1 regressions!

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside external reviewer prompts!
- **Isolated RO Snapshot:** Stage ONE RO snapshot at `$HOME/.cache/aletheia-snaps/pcwsc_seq_r2_audit/` (`chmod -R a-w` before reviewers; `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`**.

## Key Verification Targets
1. **Confirm `P0-1` Closed:** True a-priori `cal`-only certificate bounds (ZERO eval back-fitting!), explicit R5 negative controls rejecting `S1` & `S3_overfit`, and honest `KG-CERT-REAL=False`, `H5=PARTIAL/FRAGILE` reporting when `N_cal=738 < K=2560`.
2. **Confirm `P1-1..5` Closed:** strict finite JSON (`parse_constant` NaN/Inf + `-0.0`/overflow/underflow), emitter audited in pure-$\mathbb{Q}$ AST (`shutil` removed), `ast.Pow` negative/non-int/non-const + `pow`/dunder/`AST_DUP_DEF` bans, nested/raw/interp Lean lexer catching `s!"{sorry}"` & `partial`, exact `237`-thm/`24`-sig lib + `29`-thm cert manifest + live-default verifier (`--static-lean` never claims `PASS`).
3. **Host Independent Verification:**
   - Isolated `lake build` (`RC=0`, `0` warnings) + live `#print axioms` (`266/266 []`) + `$HOME/.local/bin/leanchecker --fresh RC=0` on BOTH `PCWSCSeqDepthCert.lean` and `SmolLM2SeqDepthCert.lean` (`0 .lake/` left behind!).
   - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on oracle/emitter/verify/UT+R5 (`72/72`, `0 B` stderr, bit-exact JSON, `--check` PASS, `0` bare `assert`s).
   - `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on `studies/pc-wsc-seq`, report, and critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `SNAP_GONE=1`).
4. **Outputs:**
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_SEQ_R2_DEC06.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_SEQ_R2_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, R2 verdict (`BLINDED_PASS` / `HOLD` + `P0|P1|P2` per reviewer), Lean (`266/266 []` + `leanchecker --fresh RC=0`) + `3x -I` + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
