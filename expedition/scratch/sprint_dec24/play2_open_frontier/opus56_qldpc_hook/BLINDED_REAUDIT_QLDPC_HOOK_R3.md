# VERDICT: PASS

- `sha256sum -c --strict SHA256SUMS` exited 0 with 31/31 matches. Paths are sorted, unique and self-excluding. Zero strays, symlinks, `.lake/` or `__pycache__/` entries.
- All 30 non-README payload hashes match the archived manifest and the recorded Round 2 manifest. The Round 2 README snapshot confirms that only lines 14 and 78 changed.

- All 26 Lean files have zero `sorry`, `admit`, custom `axiom` or `native_decide` constructs. The four textual `axiom` hits are in comments and diagnostics.
- Apros `--dupes --strict` exited 0 with zero failures and warnings. Across all 32 files, zero host paths, usernames, internal IDs or em dashes. All local file, directory and module references resolve.

## Gate 3

1. **Pass.** README 28–30 and 92–93 retain regularity, weight floors, properness and pairing or square-free commutation. The exact bound is `D ≥ n + 4`, with a witness ordering every check. `Averaging.lean:452`, `Bicycle.lean:90`.
2. **Pass.** README 104 and 139 retain square-freeness, properness, commutation and depth at most 5 for the 2+2 case. Each check has a cut leaving one gate per block. `Bicycle.lean:137`.

3. **Pass.** README 14 requires a type-`k` fault on a type-`k` ancilla. README 76 retains `Depth τ D`, `t ≤ D`, suffix parity and exact support under `T.Simple`. `Hook.lean:24,29,60`, `Pauli.lean:95`.
4. **Pass.** README 74–75 retain X on an X-ancilla, final transfer with intermediate cancellation, and both holonomy parities per X/Z pair and group element under a proper depth-`D` pullback. `Circuit.lean:297,305,314`.

5. **Pass.** README 78 ties `w`, data distance `d`, effective distance and logical fault list `F` to one sector `k`. It retains `T.Orth`, `w ≥ 2`, the simple-graph weight interpretation and `d ≤ ⌊w/2⌋ · F.length`. `Hook.lean:99,119,249,286`.
   In Shor’s nine-qubit code, the one-fault X logical uses the X-check bound `w = 6`, yielding `3 ≤ 3`. The Z-check bound `w = 2` belongs to the Z sector.

6. **Pass.** README 20–24 and 89–90 retain both positive row counts, regularity, square-freeness, both colourings and the iff with `Proper`, `Depth D` and `Commutes` on both sides. `Averaging.lean:355,382`.
7. **Pass.** README 86–88 retain `LabProper`, pairing, depth and both colourings for the lift, plus regularity, pairing, properness and the balance bounds. `LiftedProduct.lean:362`, `Averaging.lean:276,318`.

8. **Pass.** README 94 retains a finite abelian group, distinct products and a proper commuting schedule at bound `D` iff `m + n + (m * n mod 2) ≤ D`. `Bicycle.lean:57`.
9. **Pass.** README 109–111 retain attribution for the distinct-product 3+3 optimum including the gross code, repeated-product depth-6 examples and the component obstruction. [Li et al., §§ III–IV](https://arxiv.org/html/2509.26494v5).
