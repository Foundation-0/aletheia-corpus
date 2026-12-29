# Blinded Gate-3 Delta Re-Audit (Round 3): `QldpcHook` Deliverable

Package root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/`
Prior re-audit checklist: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK_R2.md`

## Scope (Adversarial, Independent Verification — Zero Rubber-Stamping)
1. **Integrity & Manifest:**
   - Run `cd deliverable && sha256sum -c --strict SHA256SUMS` (must exit 0, 31/31 matches, sorted, unique, self-excluding, 0 strays/symlinks/`.lake/`/`__pycache__/`).
   - Verify all 26 `.lean` files contain 0 `sorry`, `admit`, custom `axiom`, or `native_decide`, and that all 30 non-README payload hashes remain byte-identical.
2. **Prose & Hygiene:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` (must exit 0, 0 failures, 0 warnings).
   - Verify 0 host paths, 0 usernames, 0 internal IDs, 0 em dashes, and all local file/directory/module references resolve.
3. **Gate 3 Verbatim Alignment Against Lean Signatures (Items 3 & 5 + Regression Check 1, 2, 4, 6, 7, 8, 9):**
   - **Item 3 (`README.md` lines 14 & 76 vs `Hook.lean:24,29,60`, `Pauli.lean:95`):** Confirm matching Pauli type `k` (type-`k` fault on type-`k` ancilla) is explicitly required in line 14 (and line 76 retains `Depth τ D`, `t ≤ D`, suffix parity, simple-graph support).
   - **Item 5 (`README.md` line 78 vs `Hook.lean:99,119,249,286`):** Confirm shared Pauli sector/type `k` across check-weight bound `w`, data distance `d`, effective distance, and logical fault list `F` (so Shor's 9-qubit cross-sector counterexample is cleanly ruled out!).
   - Confirm ZERO regression on Items 1, 2, 4, 6, 7, 8, and 9.

Write a crisp verdict report (`<= 24 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK_R3.md` starting with `# VERDICT: PASS` or `# VERDICT: FAIL`.
