# Blinded 2-Arch H4 Final Sign-Off Audit: `EXP-PC-WSC-V1.1` (R4) & `EXP-PC-WSC-SEQ` (R5)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT H4 (0 CLAUDE):** This track involves quantization, weight-space compilation, and LLM inference. ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to the external reviewers.
- **SINGLE SNAPSHOT:** Stage snapshot in `$HOME/.cache/aletheia-snaps/pcwsc_r4_audit/`, run blinded audits against the snapshot, and delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Targets to Verify
1. **`$HOME/Projects/expedition/studies/pc-wsc-v1/`** (Prior R3 report `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_FINAL_DEC06.md` had **0 P0 | 1 P1**; fix receipt `$HOME/Projects/expedition/scratch/PCWSC_SURGICAL_P1_RECEIPT.md` `sha256:6e1c88321bc337329b383bce4f1edab1f0b6c61fd5538abbfd4b68366e96b5b2`):
   - Verify R3 `P1-1` closure: `pcwsc_real_model.py` (`ec86bf34`) emits `executed_dense_mode`/`actual_quant_path` (`16/16`), `tier2a_smollm2_results.json` (`28b23b2c`) includes it, `pcwsc_verify.py` (`9a638d7b`) enforces strict presence with zero `.get()` fallback AND bans `str.format`/`format_map`, and `test_pcwsc.py` R5 negative control fails closed on missing/tampered `executed_dense_mode`.
2. **`$HOME/Projects/expedition/studies/pc-wsc-seq/`** (Prior R4 had **0 P0 | 1 P1**):
   - Verify R4 `P1-1` closure: `pcwsc_seq_verify.py` (`d61c7861`) enforces strict exact-Q `q_allowed_attr_calls` allowlist + bans `format`/`format_map`/`Formatter` escapes; adversarially probe `audit_pure_q_ast` for any remaining AST escape; verify `test_pcwsc_seq.py` (`ba3a4ab0`) `28x3` incl. `test_r5_m21` (`57` bad + `4` good).

## Host Independent Parity Checks
- `3x` `python3 -I -B` bit-exactness on both studies (verifiers + test suites, `0` bare `assert`s).
- Live `$HOME/.local/bin/leanchecker --fresh` (`4/4` V1 `275 []` + `3/3` SEQ `266 []` = `541/541 []`, `RC=0`).
- C11 `-O2` & ASan/UBSan (`2/2 RC=0`, `stderr == ""`).
- `sha256sum -c SHA256SUMS` (`26/26` V1, `18/18` SEQ), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` `/home/<user>` literals.
- `$HOME/.local/bin/aletheia audit-check` `PASS` on both studies, final report, critiques, and `AUDIT_LOG.md` tail.

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_R4_FINAL_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_R4_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact verdicts `BLINDED_PASS (0|0)` or `FIX_REQUIRED`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
