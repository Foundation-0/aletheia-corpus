# VERDICT: FAIL

## Integrity and prose

- `sha256sum -c --strict SHA256SUMS` returned 0 with 31/31 matches. The manifest is sorted by path, unique and self-excluding. There are zero strays, symlinks, `.lake/` or `__pycache__/` entries.
- All 30 non-README payload files have modification and change times before the prior audit report. Only `README.md` and the regenerated `SHA256SUMS` postdate it. Git history and a separate prior manifest were unavailable, so timestamps are the evidence for the historical delta. The current hashes verify the current file contents.
- All 26 Lean files contain zero `sorry`, `admit`, `axiom` or `native_decide` constructs. The four text hits for `axiom` occur in comments or diagnostic strings.
- The strict apros check with `--dupes` returned 0 with 0 failures and 0 warnings. The README scan found zero host paths, usernames, internal IDs, em dashes or broken links. All 16 local file and module references resolve.

## Gate 3

Lean file paths below are relative to `deliverable/QldpcHook/`. README line numbers refer to the current file.

1. **Block order.** README lines 28–30 and 92–93 give regularity, the weight floors, properness and square pairing for the general bound. They give square-freeness and proper commutation for the two-term special case, with the correct threshold and a single schedule that block-orders all checks. Square-freeness supplies pairing through commutation. `Averaging.lean:452`, `Bicycle.lean:90`.
2. **Mixed hook.** README lines 104 and 139 give the one-by-one, 2+2, square-free case with properness, commutation and depth at most 5. The cut leaves one gate of each block at each check. `Bicycle.lean:137`.
3. **Paths and hook support.** README lines 12, 14 and 76 correctly count paths with multiplicity, use suffix parity on multigraphs and require `T.Simple` for exact support. Line 76 still omits `Depth τ D` and `t ≤ D` from the propagation statement for rounds `t` through `D − 1`. `Base/Tanner.lean:30,47`, `Hook.lean:24,29,60`.
4. **Circuit transfer and holonomy.** README line 74 correctly tests final transfer and allows intermediate cancellation, but omits that the initial X error is on an X-ancilla. An X error on data can reach a Z-ancilla as a syndrome. Line 75 gives properness, depth, copying from the base and both parity tests for each X/Z pair and group element. `Circuit.lean:297,305,314`.
5. **Hook distance.** README line 78 gives orthogonality, the incident gate count bound in the chosen sector, `w ≥ 2`, the data distance premise and the ceiling bound. Its last sentence should still call `w` an upper bound on Pauli check weight for simple graphs. The row also omits the explicit `d ≤ ⌊w/2⌋ · F.length` conclusion for fault lists that cause a logical error. `Hook.lean:249,286`.
6. **Exact depth and label schedules.** README lines 20, 81 and 89–90 restore both positive row counts. The colouring premise appears in lines 89–90 and 137, outside the main statement at lines 20–26. Line 90 says “if any schedule” without specifying collision-free commutation for both schedules, and gives only one direction of the Lean equivalence. `Averaging.lean:355,382`.
7. **Colour lift and balance.** README line 86 gives `LabProper`, pairing, depth and `Colours`. Lines 87–88 give regularity, square pairing, properness and the respective depth conditions. The zero-sum conclusions agree with Lean. `LiftedProduct.lean:362`, `Averaging.lean:276,318`.
8. **Generalized bicycle depth.** README line 94 restores the finite abelian group and distinct products. The row gives no depth formula. Lean states existence at depth bound `D` exactly when `m + n + (m*n mod 2) ≤ D`. `Bicycle.lean:57`.
9. **Li et al. attribution.** README lines 109–111 credit the finite abelian two-block 3+3 distinct-product optimum, including the gross code, and acknowledge repeated-product depth-6 examples and the component obstruction. Verified against the local PDF of arXiv:2509.26494v5, Theorems 1–3 and the discussion.

Gate 3 still has omitted conditions and conclusions. The README does not meet verbatim statement alignment.
