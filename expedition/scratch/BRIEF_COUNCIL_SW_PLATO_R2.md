# Blinded 2-Arch H4 Re-Audit (R2): `EXP-BRAID-SW-PLATO-V1 -> V1.1` (`studies/braid-sw-plato/`)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT H4 (0 CLAUDE):** ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage `$HOME/Projects/expedition/studies/braid-sw-plato/` in `$HOME/.cache/aletheia-snaps/sw_plato_r2_audit/`, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Targets to Verify (R1 `FIX_REQUIRED 1|3|10` -> Fix Receipt)
- Prior R1 Report: `$HOME/Projects/expedition/verification/reports/AUDIT_BRAID_SW_PLATO_DEC06.md` (`ea74979b`).
- Updated Receipt: `$HOME/Projects/expedition/scratch/BRAID_SW_PLATO_RECEIPT.md` (`sha256:a3482478fc0a0b445ee034e387041375d5a7729578a73298ef431383bcbb9c5f`).
- Adversarially verify ALL closures:
  - `P0-1`: Locked V1 prereg (`f35aca2e`/`dbb39fdb`) untouched & hash-locked; V1 reports `H-U2_V1_RAW_COS = FALSIFIED_BORDERLINE_ON_RAW_COS` (`+0.1440 < +0.15`) honestly; formal `PREREG_AMENDMENT_V1_1.md` (`36f7f766`) & `.json` (`fe9f0bad`) evaluate `cos_centered +0.6555` / `R^2 +0.7666` side-by-side (`0` metric swapping).
  - `P1-1`: Leak-free 2-fit/2-OOF `cal` CV (`kd 1.00..1.25`, `kq 1.87..2.94`) + true drift-binding exact-$\mathbb{Q}$ cone cert vs `0.50*B0_cal` where `B0`/`B1`/`B2` FAIL `0/4` and `B3_*` PASSES `3/4` bypass & `4/4` natural (`0` `X_eval` peeking!).
  - `P1-2` & `P1-3`: Adversarially probe `audit_pure_q_ast` (incl. `json.loads`, `str.format`, symlink/`O_NOFOLLOW`, absent oracle) AND nested/char/raw/interp Lean lexer (`--live-lean` default; `--static-lean` never claims `PASS`).

## Host Independent Parity Checks
- Re-run `lake build` (`0w`), live `VerifyAxioms.lean` (`155/155 []`), and `$HOME/.local/bin/leanchecker --fresh` (`2/2 RC=0`); clean `.lake/` (`0 .lake/`).
- Re-run `3x` `python3 -I -B` bit-exactness on exact-$\mathbb{Q}$ oracle, synthetic runner, `--check` verifier (live-lean), and `17/17x3` UT+R5 (`-W error`, `0` bare `assert`s).
- Verify `sha256sum -c SHA256SUMS` (`16/16 OK`), `PYCACHE=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS` (study, report, critiques, `AUDIT_LOG.md` tail).

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_BRAID_SW_PLATO_R2_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SW_PLATO_R2_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact verdict `BLINDED_PASS (0|0)` or `FIX_REQUIRED`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
