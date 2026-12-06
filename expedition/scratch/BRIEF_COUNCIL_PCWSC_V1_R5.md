# Final Blinded 2-Arch H4 Sign-Off (R5): `EXP-PC-WSC-V1.1` (`studies/pc-wsc-v1/`)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT H4 (0 CLAUDE):** ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage `$HOME/Projects/expedition/studies/pc-wsc-v1/` in `$HOME/.cache/aletheia-snaps/pcwsc_v1_r5_audit/`, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Target (`$HOME/Projects/expedition/studies/pc-wsc-v1/` ONLY; `pc-wsc-seq/` already `BLINDED_PASS 0|0`)
- Prior R4 Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_R4_FINAL_DEC06.md` (`059b6a35`, `V1.1 0|1|11`).
- Fix Receipt: `$HOME/Projects/expedition/scratch/PCWSC_V1_FINAL_P1_RECEIPT.md` (`sha256:030e7a6d46bba253abf4ba701190deab4feb2bbf2ccc2d3c03970d76078a3e11`).
- Verify R4 `P1-1` closure (`pcwsc_verify.py 04b86657` + `test_pcwsc.py 930c9f96` `R5-M28` 37 probes):
  - Adversarially probe `audit_pure_q_oracle_ast` for ANY remaining float/NaN/JSON/format/unpacking/shadow/MatchAs/nested-attr/import escape!
  - Confirm `pcwsc_oracle.py` (`0e09590a`), `pcwsc_real_model.py`, `tier2a_smollm2_results.json` (`28b23b2c`), and Lean `275 []` files remain untouched.

## Host Independent Parity Checks
- `3x` `python3 -I -B` bit-exactness on `pcwsc_oracle.py`, `pcwsc_verify.py --check`, and `test_pcwsc.py` (`11/11x3`, `28/28` R5).
- Live `$HOME/.local/bin/leanchecker --fresh` (`4/4` V1 `275/275 []`, `RC=0`).
- C11 `-O2` & ASan/UBSan (`2/2 RC=0`, `0 B` stderr).
- `sha256sum -c SHA256SUMS` (`26/26 OK`), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS` (study, report, critiques, `AUDIT_LOG.md` tail).

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_R5_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V1_R5_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact verdict `BLINDED_PASS (0|0)` or `FIX_REQUIRED`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
