# Surgical Round-3 README.md-Only Precision Fix (2 Exact Lines) for `QldpcHook`

Target directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/`
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK_R2.md`.

## HARD INVARIANTS
1. Edit **ONLY** `deliverable/README.md` (and regenerate sorted, self-excluding `deliverable/SHA256SUMS`). Do NOT touch ANY other file; verify 30/30 non-README file hashes remain byte-identical.
2. Make ONLY these TWO surgical fixes (do NOT touch any text governing Items 1, 2, 4, 6, 7, 8, 9 which already PASSED):
   - **Item 3 (`README.md` line 14; check `QldpcHook/Hook.lean:24,29,60` and `QldpcHook/Pauli.lean:95`):** Clarify that the hook spread rule applies to a **matching-type ancilla fault** (a Pauli type-`k` fault on a type-`k` ancilla — an X fault on an X-ancilla or a Z fault on a Z-ancilla; an opposite-type fault such as an X fault on a Z-ancilla does not spread onto data).
   - **Item 5 (`README.md` line 78; check `QldpcHook/Hook.lean:99,119,249,286`):** State explicitly that the check-weight bound `w`, the data distance `d`, the effective hook distance, and the logical fault list `F` all share the **same Pauli sector / type `k`** (e.g., X-check weight bounds X-sector distance under X faults on X-ancillas, and likewise for Z).
3. Verify zero regressions:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> MUST exit `0` with `0` failures and `0` warnings.
   - Verify 0 em dashes, 0 host paths, 0 usernames, 0 internal IDs, 0 `.lake/` or `__pycache__/`, and all local references resolve.
   - Regenerate `deliverable/SHA256SUMS` (31 entries, sorted, self-excluding) and run `cd deliverable && sha256sum -c --strict SHA256SUMS` -> MUST exit `0` (`31/31 OK`).

Write a concise receipt (`<= 18 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/FIX_QLDPC_HOOK_README_V3_RECEIPT.md`.
