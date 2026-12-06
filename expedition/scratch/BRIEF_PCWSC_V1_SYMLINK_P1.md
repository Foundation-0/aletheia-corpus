# 5-Line Surgical Fix: `EXP-PC-WSC-V1.1` R5 `P1-1` (Symlink / Absent `pcwsc_oracle.py` Fail-Closed Guard)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_R5_DEC06.md` (`sha256:4b7c2aecdb8f89a6bee34d2a14b58b073944c85bb49fddf89b3b6da229860676`).
- **DO NOT touch `studies/pc-wsc-seq/`, `pcwsc_oracle.py` (`0e09590a`), `pcwsc_real_model.py`, `tier2a_smollm2_results.json` (`28b23b2c`), or Lean `275 []` files!** (Zero GPU/SmolLM2 re-runs needed.)

## Surgical Fix Required (`$HOME/Projects/expedition/studies/pc-wsc-v1/`)
1. **Close `P1-1` (`pcwsc_verify.py:911-960` — `audit_python_hygiene_and_oracle_ast`):**
   - Reject ANY symlink encountered during `os.walk(..., followlinks=False)` (both symlinked files AND symlinked directories -> fail closed, NEVER `continue` silently!).
   - Read every audited `.py` file via `os.open(..., os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)` + `os.fstat(fd)` confirming `stat.S_ISREG(st.st_mode)`!
   - Track `oracle_audited = False` explicitly and ONLY set `oracle_zero_floats_ast_ok = True` when `pcwsc_oracle.py` is confirmed present as a regular non-symlink file AND passed `audit_pure_q_oracle_ast` with zero violations! If `pcwsc_oracle.py` is absent, symlinked, or non-regular, fail closed (`oracle_zero_floats_ast_ok = False` + explicit hygiene error!).
   - Also check for any similar symlink-skip/absent-target vacuity across `pcwsc_verify.py` (e.g., Lean/C11/JSON hygiene walks) and close them with the exact same `O_NOFOLLOW` + explicit `seen` invariant!
2. **Add R5 Negative-Control Tests in `test_pcwsc.py` (`R5-M29`):**
   - Test 1: missing `pcwsc_oracle.py` in temp study copy -> `audit_python_hygiene_and_oracle_ast` returns `oracle_zero_floats_ast_ok == False` and `--check` FAILS CLOSED.
   - Test 2: symlinked `pcwsc_oracle.py` pointing to clean oracle -> FAILS CLOSED (symlink rejected!).
   - Test 3: stray symlink file or symlink directory in study dir -> FAILS CLOSED.
3. **Full Verification Gates:**
   - Re-run `pcwsc_verify.py` -> update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c` `26/26 OK`).
   - Run `3x` `python3 -I -B` bit-exactness on `pcwsc_oracle.py`, `pcwsc_verify.py --check`, and `test_pcwsc.py`.
   - Confirm Lean `275/275 []` (`4/4` `leanchecker --fresh RC=0`), C11 `-O2` + ASan/UBSan (`2/2 RC=0`, `0 B` err), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS`.
   - Write concise receipt to `$HOME/Projects/expedition/scratch/PCWSC_V1_SYMLINK_P1_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, receipt path + SHA-256 + parity/test counts) AND `swarm_wait` in the same response.
