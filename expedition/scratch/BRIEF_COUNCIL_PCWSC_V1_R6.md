# Final Blinded 2-Arch H4 Sign-Off (R6): `EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/`)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT H4 (0 CLAUDE):** ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage `$HOME/Projects/expedition/studies/pc-wsc-v1/` in `$HOME/.cache/aletheia-snaps/pcwsc_v1_r6_audit/`, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Target (`$HOME/Projects/expedition/studies/pc-wsc-v1/` ONLY)
- Prior R5 Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_R5_DEC06.md` (`4b7c2aec`, `0|1|17`).
- Fix Receipt: `$HOME/Projects/expedition/scratch/PCWSC_V1_SYMLINK_P1_RECEIPT.md` (`sha256:7f009860083e0482d661365399e900c82839474fbf515ca3cdbf92741bc59dc5`).
- Verify R5 `P1-1` closure (`pcwsc_verify.py 70e4519d`, `test_pcwsc.py 9dfed945`):
  - `O_DIRECTORY|O_NOFOLLOW + O_RDONLY|O_NOFOLLOW|O_NONBLOCK + fstat S_ISREG` across all I/O; symlink files/dirs/FIFOs rejected fail-closed; explicit `oracle_audited=False` top-level `pcwsc_oracle.py` guard + imported `__file__` inode lock; `R5-M29` (`29/29` mutants) + e2e `--check` fail-closed tests.
  - Confirm `22/26` files untouched (`pcwsc_oracle.py 0e09590a`, `pcwsc_real_model.py ec86bf34`, `tier2a 28b23b2c`, Lean `275 []`).

## Host Independent Parity Checks
- `3x` `python3 -I -B` bit-exactness on `pcwsc_oracle.py`, `pcwsc_verify.py --check`, and `test_pcwsc.py` (`12/12x3`, `29/29` R5).
- Live `$HOME/.local/bin/leanchecker --fresh` (`4/4` V1 `275/275 []`, `RC=0`), C11 `-O2` & ASan/UBSan (`2/2 RC=0`, `0 B` err).
- `sha256sum -c SHA256SUMS` (`26/26 OK`), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `SYMLINKS=0`, `0` `/home/<user>` literals, `$HOME/.local/bin/aletheia audit-check` `PASS`.

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_R6_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V1_R6_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact verdict `BLINDED_PASS (0|0)` or `FIX_REQUIRED`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
