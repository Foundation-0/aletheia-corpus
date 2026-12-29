# VERDICT: FAIL

- Integrity passed. `sha256sum -c --strict SHA256SUMS` exited 0 with 31/31 matches. Paths are sorted, unique and self-excluding. Zero strays, symlinks, `.lake/` or `__pycache__/` entries.
- Only `README.md` and `SHA256SUMS` postdate the initial audit by mtime or ctime. All 30 other payload hashes match the manifest recorded in the prior re-audit log.

- All 26 Lean files contain zero `sorry`, `admit`, custom `axiom` or `native_decide` constructs. The four `axiom` text matches are in comments or diagnostics.
- Strict apros with `--dupes` exited 0 with zero failures and warnings. Across 32 files, zero host paths, usernames, internal IDs or em dashes. All 19 local file, directory and module references resolve.

## Gate 3

Lean paths below are relative to `deliverable/QldpcHook/`.

1. PASS. README 28–30 and 92–93 retain regularity, weight floors, properness, pairing or square-free commutation, the exact threshold and the witness that orders every check. `Averaging.lean:452`, `Bicycle.lean:90`.
2. PASS. README 104 and 139 retain the square-free 2+2 case with properness, commutation and depth at most 5. Each check has a cut leaving one gate from each block. `Bicycle.lean:137`.

3. FAIL. README 76 gives `Depth τ D`, `t ≤ D`, suffix parity and simple-graph support. README 14 still gives the spread rule for any ancilla fault. An X fault on a Z-ancilla leaves the data unchanged. `Hook.lean:24,29,60`, `Pauli.lean:95`.

4. PASS. README 74–75 specify initial X on an X-ancilla, final transfer with possible intermediate cancellation, and both holonomy parity tests for each X/Z pair and group element under the proper copied schedule. `Circuit.lean:297,305,314`.

5. FAIL. README 78 gives the simple-graph Pauli weight bound and `d ≤ ⌊w/2⌋ · F.length`. It omits the shared type `k` for the data distance, effective distance and logical fault list. `Hook.lean:99,119,249,286`.
   Shor’s nine-qubit code has data distance 3 and Z-check weight 2. In a proper commuting schedule that runs all X gates first, one X hook is logical. The unqualified bound gives `3 ≤ 1`.

6. PASS. README 20–24 and 89–90 give both positive row counts, regularity, square-freeness and both `Colours` premises. The label-schedule equivalence is bidirectional with `Proper`, `Depth` at bound `D` and `Commutes` for both schedules. `Averaging.lean:355,382`.

7. PASS. README 86–88 retain `LabProper`, pairing, depth and `Colours` for the lift, and regularity, pairing, properness and the respective depth bounds for both balance conclusions. `LiftedProduct.lean:362`, `Averaging.lean:276,318`.

8. PASS. README 94 gives a finite abelian group, distinct products, and existence of a proper commuting schedule at bound `D` iff `m + n + (m * n mod 2) ≤ D`. `Bicycle.lean:57`.
9. PASS. README 109–111 retain attribution for the distinct-product 3+3 optimum including the gross code, repeated-product depth-6 examples and the component obstruction. [Li et al., §§III–IV](https://arxiv.org/html/2509.26494v5)
