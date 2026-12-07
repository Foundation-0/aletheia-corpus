# Worker Brief: `council-pcwsc-seq-r3` (Blinded 2-Arch H4 R3 Sign-Off of `EXP-PC-WSC-SEQ`: `P1-1..3` Closure in `studies/pc-wsc-seq/`)

**Mission:** Run a focused, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture R3 sign-off (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) confirming full, regression-free closure of all 3 R2 P1s (`#7028` -> `#7032`) in **`$HOME/Projects/expedition/studies/pc-wsc-seq/`**:
1. **`P1-1`:** `verify_cert_json_parity` checking all `14` Lean arrays + `26` scalar/computed defs vs JSON + byte parity vs re-emitted `.lean`.
2. **`P1-2`:** `_load_audited_study_modules` eliminating `--study-dir` AST-audit vs execution split-brain.
3. **`P1-3`:** `audit_pure_q_ast` `ImportFrom` allowlists, `_resolve_dotted_ref` alias tracking, shadow/bare-module bans, non-float `json.loads`, `sys.path`/`os.environ` bans (`test_r5_m18..m20`).

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside external reviewer prompts!
- **Isolated RO Snapshot:** Stage ONE RO snapshot at `$HOME/.cache/aletheia-snaps/pcwsc_seq_r3_audit/` (`chmod -R a-w` before reviewers; `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`**.

## Host Independent Verification
1. Confirm `.lean` SHA-256 hashes unchanged since R2's `266/266 []` `leanchecker --fresh RC=0` (`lib 27e84e0cf0b9`, `cert 01ae56256e5a`).
2. Re-run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on oracle, emitter, `verify --static-lean`, live `--check`, and `test_pcwsc_seq.py` (`27/27x3 = 81/81`, `0 B` stderr, bit-exact JSON, `0` bare `assert`s).
3. Run `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on `studies/pc-wsc-seq`, report, and critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `SNAP_GONE=1`).
4. Outputs:
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_SEQ_R3_DEC06.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_SEQ_R3_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, R3 verdict (`BLINDED_PASS` / `HOLD` + `P0|P1|P2` per reviewer), Lean SHA parity + `3x -I` + `81/81` UT/R5 + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
