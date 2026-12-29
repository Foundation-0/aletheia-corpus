# Surgical Round-2 README.md-Only Precision Fix for `QldpcHook`

Target directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/`
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## HARD INVARIANTS
1. Edit **ONLY** `deliverable/README.md` (and regenerate `deliverable/SHA256SUMS` in sorted path order, self-excluding). Do NOT touch any `.lean`, `.py`, `lakefile.lean`, or `lean-toolchain` file; record before/after SHA-256 of all 30 non-README files to prove byte-identity.
2. Read the exact Lean theorem signatures verbatim at these 5 locations BEFORE editing:
   - `QldpcHook/Hook.lean:24,29,60` -> Fix **Item 3** (`README.md` line 76): explicitly state `Depth τ D` and `t ≤ D` in the propagation statement for rounds `t` through `D - 1`.
   - `QldpcHook/Circuit.lean:297,305,314` -> Fix **Item 4** (`README.md` line 74): explicitly state that the initial X error is on an **X-ancilla** (not on data, since a data X error can reach a Z-ancilla as a syndrome).
   - `QldpcHook/Hook.lean:249,286` -> Fix **Item 5** (`README.md` line 78): in the last sentence explicitly call `w` an upper bound on Pauli check weight for simple graphs, AND include the explicit `d ≤ ⌊w/2⌋ · F.length` conclusion for fault lists causing a logical error.
   - `QldpcHook/Averaging.lean:355,382` -> Fix **Item 6** (`README.md` lines 20-26, 81, 89-90): state the colouring premise inside the main statement at lines 20-26 as well, specify collision-free commutation for **both** schedules at line 90, and state **both** directions of the Lean equivalence (if and only if).
   - `QldpcHook/Bicycle.lean:57` -> Fix **Item 8** (`README.md` line 94): state the exact Lean depth formula: existence at depth bound `D` holds if and only if `m + n + (m * n mod 2) ≤ D`.
3. Do NOT regress Items 1, 2, 7, or 9 (which already passed verbatim alignment!).
4. Run strict prose + hygiene + integrity verification (zero failures, zero warnings):
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/README.md`
   - Verify 0 em dashes, 0 host paths, 0 usernames, 0 internal IDs, 0 `.lake/` or `__pycache__/`, 0 broken local file links.
   - Regenerate `deliverable/SHA256SUMS` (31 entries, sorted, self-excluding) and verify `cd deliverable && sha256sum -c --strict SHA256SUMS` exits 0 (`31/31 OK`).

Write a concise receipt (`<= 25 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/FIX_QLDPC_HOOK_README_V2_RECEIPT.md` listing the exact diff summary for Items 3, 4, 5, 6, 8, `apros` exit code/warnings, `30/30` unchanged non-README hash check, and new `README.md` + `SHA256SUMS` hashes.
