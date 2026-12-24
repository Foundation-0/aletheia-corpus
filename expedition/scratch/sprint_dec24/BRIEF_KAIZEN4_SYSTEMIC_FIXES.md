# Kaizen-Delta-4 Systemic Fixes: Claim Ledger Gates + Autopeel & Sync Scripts

Do NOT touch `cartography/PI_IDEAS_LEDGER.md` or `cartography/PI_INBOX.jsonl` (another task is updating them concurrently). Do NOT touch `AGENTS.md` (currently 23,994 B / <24,000 B ceiling). Do NOT push or edit `publish/aletheia-corpus` (awaiting PI ruling on `aletheia-corpus#5`).

## 1. Fix `claim_ledger.py` and Populate Real Decoy/Perturbation Gate Verdicts
- Inspect `$HOME/.gemini/config/plugins/aletheia-research/scripts/claim_ledger.py` (around line 42 `ID_RE` and lines 167-172 `record`).
- Allow `+` in `ID_RE` so compound IDs like `LPI-324b+325b-GPU-V2` are accepted cleanly; add a unit test in the plugin test suite covering `+` IDs.
- Inspect all 12 rows currently in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/claim_ledger.sqlite` and their corresponding transcripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/claim_evidence/` plus `SUMMARY_HOUSEKEEPING_WAVE.md`, `SUMMARY_WEFT_PAIRED_ROPE_PR.md`, and `scratch/sprint_dec24/gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V2_REPORT.md`.
- Record honest `--decoy pass|fail` and `--perturbation pass|fail` verdicts ONLY where directly evidenced in those transcripts/reports:
  - `LPI-324b/325b-GPU-V1`: Shuffled Null beat MCP at all 3 batches -> record `--decoy fail` (honestly surfaces `DECOY_FAILED`, never mask as `UNGATED`).
  - `Paired-RoPE`, `LPI-323`, `LPI-324` (CPU sensor), `LPI-325` (`ankhdjet` P0-fixed), `LPI-326` (and any PR rows with evidenced planted-fault/null gates in `claim_evidence/`): record exact evidenced `--decoy` / `--perturbation` verdicts (leave NULL only if genuinely no decoy or perturbation test exists for that claim!).
  - Add missing claims for `Moissanite-Labs/weft#529` (`acc187f`, 419/419 checks, 6/6 faults, 14/14 CI green) and `LPI-324b+325b-GPU-V2` (`GPU_ASYNC_HARDWARE_MCP_V2_REPORT.md`, `--decoy fail --perturbation pass`, 19/19 faults, shuffled null beat MCP at all 3 batches).
- Run `runtime_doctor.py claims` (find its exact path under `$HOME/.gemini/config/plugins/aletheia-research/scripts/` or `$HOME/Projects/expedition/scripts/`) and verify clean output showing honest `verified`, `ungated`, and `failed` counts.

## 2. Fix 3 Bugs in `breakthrough_autopeel_check.py`
Locate `breakthrough_autopeel_check.py` (under `$HOME/.gemini/config/plugins/aletheia-research/scripts/` or `$HOME/Projects/expedition/scripts/`):
- Around line 776: allow `peeled_state` to satisfy `__surprise` clusters too when `marked_ts >= newest["mtime"]` (so `lpi297_1337_solved_conjectures__surprise` stops falsely firing after `--mark-peeled`).
- Around line 110 (`_NEG_PATH_TOKENS`): add `summary_housekeeping` so housekeeping receipts quoting `PARTIAL` do not shadow real unpeeled experiment reports.
- Around line 423 (`cluster_for`): cluster nested `sprint_*` directories by `rel_parts[:2]` (when `len(rel_parts) >= 2` and `rel_parts[0].startswith("sprint_")`) so sub-experiments inside `sprint_dec24/<subdir>/` are tracked independently rather than collapsed into one bucket.
- Add unit tests covering all 3 fixes, run `breakthrough_autopeel_check.py` (and mark `track2_quotient_lp_gen__surprise` peeled if its `SOP27_WHY_PEEL_QUOTIENT_LP_EXCURSION.md` already covers the finding, confirming only genuinely unpeeled clusters remain!).

## 3. Fix `kaizen_mechanical_sync.py` Corpus Dirtying on Non-Push Runs
Locate `kaizen_mechanical_sync.py` (lines ~937-986):
- Right now it writes `kaizen_delta_manifest.json` (`dirty_files["aletheia-corpus"]=0`) BEFORE running `corpus_step` (`push=off`, 90.7s), which immediately leaves 22 dirty files in `publish/aletheia-corpus`.
- Make the smallest clean fix: either default `--skip-corpus` when `--push` is false (unless `--force-corpus` is explicitly passed) OR verify in `--verify-only`/temp mode without dirtying `publish/aletheia-corpus` when `push=off`, and ensure `dirty_files` reflects reality. Check existing tests for `kaizen_mechanical_sync.py` first so you preserve expected CLI behavior and pass all tests!

## 4. Validate Plugin & Write Receipt
- Run all plugin unit tests (in `$HOME/.gemini/config/plugins/aletheia-research/tests/`) and `agy plugin validate --strict` (confirm PASS).
- Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --selftest`.
- Write concise receipt (`<= 30` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_KAIZEN4_FIXES.md` with exact files changed, test counts, `runtime_doctor.py claims` summary, and `breakthrough_autopeel_check.py` summary.
