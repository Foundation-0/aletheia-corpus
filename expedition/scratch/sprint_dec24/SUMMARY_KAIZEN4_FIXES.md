# Kaizen-Delta-4 Systemic Fixes Receipt (2026-12-24)

## Files changed
- `~/.gemini/config/plugins/aletheia-research/scripts/claim_ledger.py`: `ID_RE` now allows `+` for compound IDs.
- `~/.gemini/config/plugins/aletheia-research/tests/test_claim_ledger.py`: `test_compound_plus_ids_are_accepted` (+1).
- `~/Projects/expedition/cartography/claim_ledger.sqlite`: 11 evidenced gate updates + 2 new claims (`Moissanite-Labs/weft#529`, `LPI-324b+325b-GPU-V2`), now 14 claims.
- `~/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py`: `peeled_state` satisfies `__surprise`; `summary_housekeeping` in `_NEG_PATH_TOKENS`; nested `sprint_*` dirs clustered by `rel_parts[:2]`.
- `~/.gemini/config/plugins/aletheia-research/tests/test_breakthrough_autopeel.py`: 3 new tests.
- `~/.cache/aletheia-state/autopeel_state.json`: marked `track2_quotient_lp_gen__surprise` peeled via its existing SOP-27 excursion treatise.
- `~/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py`: added `--force-corpus`; non-push runs default to skipping corpus so they never dirty `publish/aletheia-corpus`; refreshes `dirty_files` after an explicit corpus compile.
- `~/.gemini/config/plugins/aletheia-research/tests/test_kaizen_sync_and_scanner.py`: 1 new honesty test (+ compiler flag coverage via `--force-corpus`).

## Gate verdicts (evidence-only)
- `--decoy fail`: `LPI-324b/325b-GPU-V1`, `LPI-324b+325b-GPU-V2` (shuffled null beat MCP at all 3 batches); both carry `--perturbation pass` (15/15 and 19/19 faults).
- `--decoy pass --perturbation pass`: `LPI-324`, `LPI-325`, `Paired-RoPE-Hermitian-Lift`, `Moissanite-Labs/weft#529`.
- `--perturbation pass` only (no decoy/null test evidenced): `exact-obstructions#1` (58/58), `exact-obstructions#2` (38/38 Lean + 33/33 Py), `quotient-lp-bounds#29` (37/37), `counterfactual-harness#1` (13/13), `LPI-322` (10/10), `LPI-323` (8/8), `LPI-326` (7/7).
- NULL decoy/perturbation: `weft#528` (review-fix commit has no gate evidence).

## Validation
- `runtime_doctor.py claims`: `claims verified=4 ungated=8 failed=2`, `status=PROBLEM` from the two honest `DECOY_FAILED` rows (`LPI-324b/325b-GPU-V1`, `LPI-324b+325b-GPU-V2`).
- `breakthrough_autopeel_check.py --scan`: 132 candidates, 3 breakthroughs, 37 peeled, `unpeeled=0`, 34 surprises; `lpi297_1337_solved_conjectures__surprise` cleared by `--mark-peeled` state, `track2_quotient_lp_gen__surprise` marked peeled; a concurrent V2 peel cleared the last GPU V2 surprise.
- Plugin unit tests: 14/14 files pass (`test_claim_ledger.py` 12/12, `test_breakthrough_autopeel.py` 26/26, `test_kaizen_sync_and_scanner.py` 6/6).
- `agy plugin validate --strict`: PASS (1 skill, 4 rules, 6 hooks, 1 mcpServer).
- `select_pareto_model.py --selftest`: PASS (28/28 R5 controls, `live_db=7/7`).
- `kaizen_mechanical_sync.py --self-test`: PASS.
