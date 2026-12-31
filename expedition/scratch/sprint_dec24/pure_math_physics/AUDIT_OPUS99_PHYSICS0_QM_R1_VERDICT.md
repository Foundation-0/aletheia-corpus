VERDICT: PASS_WITH_FIXES | P0:0 | P1:0 | P2:11

## Method and execution limits

**Files read in full.** All nine: `MANUSCRIPT.md`, `README.md`, `verify_quantum_magnetism.py`, `independent_oracle.py`, `mutate_quantum_magnetism.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`. A search found no hidden files. Nothing was modified and no file outside the snapshot was consulted.

**No execution.** This session had only read and search tools. I ran no program, so these are not confirmed by me:
- the SHA-256 values, stdout digests, check counts (6998 / 6969) and three-mode byte equality
- the overlap sums over the 16-spin amplitudes
- the positivity of the 12 Gram blocks
- the mutation results, which I judged by tracing each edit through the source; "dies" below means a traced rejection
- behaviour on a real read-only mount, or the file modes

**Derived by hand.**
- **Part I:** all five crossings from the printed slopes and intercepts, the $g=3/4$ anchor, the dimer eigenstate, tile geometry, both positivity algorithms, and part of the operator cover from the raw coefficients.
- **Part II:** all signed counts, $U(x)$, $x_*$, $U(x_*)$, and every old, new and margin value.
- **Part III:** normalization, both recurrences, the coefficient induction, the moment and tail bounds, the elimination identity and the seed remainders.

## Findings

### P0
None.

### P1
None. I found no algebra, sign, normalization, tail-bound or boundary-case error in the three proofs.

### P2

1. **One mutant arm dies on a stored table, and digest mismatches are typed as mathematics.**
   - For "omit a spatial reflection" (`mutate_quantum_magnetism.py:56-58`), the oracle stops at `independent_oracle.py:188`. That line only compares the recomputed actions with the stored `permutations`.
   - The primary's check (`verify_quantum_magnetism.py:217-220`) also contains a live group-law test, which the mutant fails.
   - Without the stored comparison, the oracle mutant would still die live. The nearest-neighbour coefficient total drops from 7,500,000 to 6,757,078.
   - Gram SHA-256 mismatches raise `MathematicalRejection` (`verify_quantum_magnetism.py:353-354`, `independent_oracle.py:347`). No current mutant reaches them, but a future one would be miscounted as a mathematical kill.
   - `mutate_quantum_magnetism.py:222-223` accepts any mathematical reason, not the expected one.
   - *Fix:* add a group-law check to the oracle, give digest mismatches their own exception, and pin the expected reason per mutant.

2. **The suite does not test the soundness allowances.** By tracing, these unsound edits would survive:
   - Deleting the upper tail (`verify_quantum_magnetism.py:490`, `independent_oracle.py:518-519`). The omitted tail is about $2\times10^{-20}$ in energy, so both grid endpoints are unchanged. The existing tail mutant only makes the bound looser.
   - Deleting the Schur safety shift (`independent_oracle.py:305`).
   - Deleting `slack[j] -= error` (`verify_quantum_magnetism.py:299`).
   - There are also no mutants for the character projection, and none that tamper with `inputs`. The certificate mutants have no case for `results.patch`.
   - The proofs are correct; this is a coverage gap.

3. **The patch section has no unmodified control.** `mutate_quantum_magnetism.py:209` checks only `witnesses`, `magnets` and `kitaev`, while six semantic mutants run on `patch`. The separate full replay in `verify_bundle.py` mitigates this, but the mutation program alone does not show that its patch baseline passes.

4. **Crash controls cover one location.** All 12 injections (six exceptions × two engines) sit at the first statement of the Kitaev section (`mutate_quantum_magnetism.py:204-207`).
   - That code is active, but no `try/except` inside the section surrounds it.
   - The two places where swallowing could happen are untested: the JSON decoder, which converts `ValueError` to a refusal, and the indefinite-matrix controls.
   - The witness, patch and magnet sections have no crash control.

5. **The verifiers are not literally free of shared code.**
   - Neither imports the other, but `integer_power` is identical at `verify_quantum_magnetism.py:60-69` and `independent_oracle.py:37-46`. `input_types` is identical at `:87-92` and `:66-71`.
   - `integer_power` feeds the π and logarithm series in both programs, so an error there would be common to both.
   - Both also use the same upward $c_n$ and $N_n$ recurrences and the same coefficient lemma. Only the $M_n$ half of Part III is computed differently.

6. **Symlink rejection exists in one entrypoint only.**
   - `verify_bundle.py:51-61` correctly calls `os.lstat` on every path component before `.resolve()`.
   - The other three resolve immediately: `verify_quantum_magnetism.py:550`, `independent_oracle.py:579`, `mutate_quantum_magnetism.py:196`. They take no `--root`, but they silently follow a symlinked location.
   - The primary's `--write` (`:554-556`) then writes the certificate with no symlink, inventory or temp-directory guard.

7. **A relative `TMPDIR` bypasses the guard.** `verify_bundle.py:62-66` resolves it against the caller's directory, but the children run with `cwd=root` (`:133`). With `TMPDIR=.` set from elsewhere, the guard passes while the child sees the bundle root. I saw no code that writes temporary files, and `marks()` would detect a lasting change. *Fix:* reject relative values or pass the resolved path to the children.

8. **The exactness scanner is an incomplete denylist with no negative tests.**
   - It rejects float and complex literals, `/`, non-literal exponents, asserts and the listed names.
   - It would accept `x.__float__()` and `vars(int)["__truediv__"]`, because `__float__` and `vars` are not in `INEXACT` (`verify_bundle.py:30-35`).
   - No test shows that the scanner rejects a bad source.
   - I found no inexact arithmetic in the shipped programs.

9. **Mutation thresholds are stale.** `verify_bundle.py:159-161` requires only 28 semantic, 8 certificate and 6 crash cases, against 35, 13 and 6 shipped. `--check` catches a reduction through the receipt, but `--write` would reseal a smaller suite.

10. **Internal provenance labels remain in public prose.**
    - `MANUSCRIPT.md:27` names `ss_3_4` "in the spin-liquids study".
    - Lines 45, 105, 169 and 171 refer to "source files", "source blocks" and "file-level" bounds.
    - Line 191 cites "the Kagome and Kitaev study" without a reference.
    - `README.md:8` repeats "file-level".
    - I found no host paths or audit tags.

11. **Two scope statements are loose.**
    - `MANUSCRIPT.md:261` calls a fraction the "exact upper value" at the kagome point $q=-1/10$. No Hamiltonian, state or derivation is supplied, and both programs hard-code the fraction as a rounding example. It should be labelled as such.
    - The title (`MANUSCRIPT.md:1`) promises variational bounds for three systems, but Part III is a conditional enclosure of a formula. The body and README do state the condition.

## Confirmed strengths

### Part I: Shastry–Sutherland
- **Crossing:** $-3/8-b=-11223529618243007/28686226176323696$, and dividing by $a$ gives exactly $g_*=11223529618243007/15706160136742410\approx0.71459$. The other four roots also reproduce, and $g_*$ is the smallest.
- **Strict dominance:** $E(g)+3/8=a(g-g_*)$ with $a<0$, so the inequality is strict for every $g>g_*$ and an equality at $g_*$. The text correctly limits the claim to the supplied states and discloses the stronger 697/1000 endpoint.
- **Operator cover:** summing the raw one-swap coefficients by hand gives $2971688+4528312=7500000$ for square edges and $1438232+1061768=2500000$ for dimers.
- **Cancellation:** three nonphysical orbits cancel: $4988-4988$, $-6564+6564$ and $-14196+14196$. I did not sum the two-swap orbits.
- **Lower endpoint:** $-5000000+241921+354636=-4403443$. The block dimensions sum to 3432 and 924.
- **Positivity proofs:** the diagonal-dominance argument is sound and charges each residual to both rows. The Schur argument is also sound, with entry error below $3/4$ and a shift equal to the row length.

### Part II: three-dimensional magnets
- $A=-5/2+6j$, $-1/2-2j$ and $-3/2$ are correct for the three orders.
- $x_*=-1/(2A)$ and $U(x_*)=(4A^2-2A+1)/(16A)$ are correct. Since $A\le-1/2$, $0<x_*\le1$ and the amplitude $t$ is realizable, including the case $x_*=1$.
- All ten strict improvements and the one equality are exact. The margins are $1/408040$, $1/4624$ (three times), $5/3718$, $1/32856$ (five times) and $0$.
- The primary checks Pauli expectations; the oracle checks all six swap expectations and sums a literal torus.

### Part III: pure Kitaev point
- The coupling $J=-K/4$ and the prefactor $-1/8$ are correct, and the result is the same for both signs of $K$.
- The induction reduces to $3n-4>0$. The tail bounds $1/(4m^3)$ and $5/(24m^3)$ both hold.
- As a cross-check from memory, the average is the three-step planar random-walk mean distance, $1.57459723755189365749\ldots$ Dividing by 8 gives $0.196824654693986707187\ldots$, which lies inside the stated interval.
- The estimated computed enclosure stays inside the grid cell with the full tail allowance.

### Verification design
- **Semantic mutants:** the list has exactly 35 pairs. By tracing, 34 reach a live computed check in both engines; the exception is finding 1. The "accept an indefinite matrix" pair dies on the built-in 2×2 negative control, which is a legitimate test but not one of the 12 real blocks.
- **Certificate mutants:** all 13 trace to `CertificateRefusal` and are counted separately.
- **Crash controls:** all six classes, including `OSError`, trace to `crash` in both engines, so `crash_as_kill` stays 0.
- **Integrity checks:** manifest and receipt comparisons are byte-exact, so CRLF conversion is refused. Extra, missing and nonregular entries are refused.
- **Read-only mode:** `--check` contains no writes to the bundle and disables bytecode, so it is compatible by design with `0444/0555` permissions.
- **Exact inputs:** both parsers reject JSON floats, duplicate fields, noncanonical encoding and booleans used as integers.
