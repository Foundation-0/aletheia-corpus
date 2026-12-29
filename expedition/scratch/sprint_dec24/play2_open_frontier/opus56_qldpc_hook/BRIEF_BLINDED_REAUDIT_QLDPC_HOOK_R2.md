# Blinded Gate-3 Delta Re-Audit (Round 2): `QldpcHook` Deliverable

Package root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/`
Prior re-audit checklist: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK.md`

## Scope (Adversarial, Independent Verification — Zero Rubber-Stamping)
1. **Integrity & Manifest:**
   - Run `cd deliverable && sha256sum -c --strict SHA256SUMS` (must exit 0, 31/31 matches, sorted, unique, self-excluding, 0 strays/symlinks/`.lake/`/`__pycache__/`).
   - Confirm all 26 `.lean` files contain 0 `sorry`, `admit`, custom `axiom`, or `native_decide`.
   - Confirm only `README.md` and `SHA256SUMS` were updated since the initial audit (timestamps / unchanged hashes vs prior report).
2. **Prose & Hygiene:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` (must exit 0, 0 failures, 0 warnings).
   - Verify 0 host paths, 0 usernames, 0 internal IDs, 0 em dashes, and that every local file/module link resolves.
3. **Gate 3 Verbatim Alignment Against Lean Signatures (Items 1–9):**
   - Re-verify ALL 5 previously failing items directly against the Lean source files:
     - Item 3: `QldpcHook/Hook.lean:24,29,60` vs `README.md` propagation statement (`Depth τ D`, `t ≤ D`).
     - Item 4: `QldpcHook/Circuit.lean:297,305,314` vs `README.md` circuit transfer (initial X error on X-ancilla).
     - Item 5: `QldpcHook/Hook.lean:249,286` vs `README.md` hook distance (`w` upper bound on Pauli check weight for simple graphs, explicit `d ≤ ⌊w/2⌋ · F.length` conclusion).
     - Item 6: `QldpcHook/Averaging.lean:355,382` vs `README.md` main statement + label-schedule equivalence (`Colours` premise in main statement, `Proper`/`Depth D`/`Commutes` on both schedules, both directions of `iff`).
     - Item 8: `QldpcHook/Bicycle.lean:57` vs `README.md` generalized bicycle depth (`m + n + (m * n mod 2) ≤ D` iff existence at depth bound `D`).
   - Confirm ZERO regression on Items 1, 2, 7, and 9 (`Averaging.lean:452`, `Bicycle.lean:90,137`, `LiftedProduct.lean:362`, `Averaging.lean:276,318`).

Write a crisp verdict report (`<= 28 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK_R2.md` starting with `# VERDICT: PASS` or `# VERDICT: FAIL`. Fail on ANY remaining omitted hypothesis, mismatched direction, or hygiene violation.
