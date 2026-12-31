VERDICT: PASS_WITH_FIXES | P0:0 | P1:4 | P2:8

## Method and execution limits

**Read in full:** `MANUSCRIPT.md`, `README.md`, all four `.py` files, `CERTIFICATE.json`, `RECEIPT.json` and `SHA256SUMS.txt`.

**Read in part:** `BINARY_DUALS.json` (367 KB, one line). I extracted:
- all parameters, constants, LP witnesses and linear multipliers
- the full block index lists
- the leading `Y_{0,0}` entry for all three codes, and a few small blocks

I did not inspect most dual matrix entries.

**Not executed:** I had no shell. I did not run any verifier, recompute any SHA-256, reproduce the recorded mutation or refusal counts, or check positive semidefiniteness (PSD) of all 81 dual blocks. The seal hashes agree between receipt and manifest by eye only. I had no way to check the cited papers, including "Theorem 22" and "Table 4.1".

**Re-derived by hand, all correct:**
- **Section 1:** the Weyl product law, adjoint and orthogonality; the formula for `G`; PSD; the diagonal, zero-column and row-sum identities; `ΣA_i = D/K`.
- **Section 2:** orbit transitivity; `C³ = 1` and the weight map `(i,j,w)→(j,w,i)`; phase invariance for both alphabets; qubit odd-`s` vanishing; the qutrit witness (raw value 1, orbit mean 2/56 = 1/28).
- **Section 3:** all contractions with `u`, `c` and `v`; index ranges; degree separation; `L_{h,j} = V_hᵀ Ḡ V_j`. The necessity proof is complete and needs no block-diagonalisation claim.
- **Section 5:** the MacWilliams row, `B_j ≥ A_j`, the shadow row and its normalisation, the dual sign logic, subcode inheritance, and block counts 20, 25 and 36.
- **Certificate samples:** qubit `n=1`; qutrit `n=1` (3/112 and 15/1792); the qutrit `n=2`, rank 2, `(0,1)` block (9/512).
- **Dual constants:** the coefficient of `g_{0,0,0,0}` matches the stated constant exactly for all three codes. For `(7,1,4)` the rows force `Y_{00}[0][0] = 50448962053/2^46`, which is the stored value. The other two constants also match, at −16432472773/(9·2^46) and −25016647/(5·2^41).
- **LP witnesses:** total mass and the `j=1` equality hold for all three.

**Inspected statically only:** cancellation on the other orbit variables, PSD of the dual blocks, digests, and mutation outcomes.

**Scope:** the bundle has no qutrit dual or qutrit bound, and it says so. The exact duals are binary only.

## P0

None.

## P1

1. **The sampled moment matrices never exercise the Weyl phase, so the qubit parity check on them is vacuous.**
   - Both programs use only projectors onto computational basis states (`verify_qec_g1.py:194-208`, `independent_oracle.py:303-309`). A nonzero moment then needs zero shift at every site, so `[a,b]=0` and every Pauli phase is 1 whenever the entry is nonzero.
   - Qubit entries with odd `s` vanish because the `f` factors vanish, not because the phase is imaginary. "Raw moment parity" and "Pauli parity" therefore pass trivially.
   - By static analysis, two real mutants in `moment_matrix` (line 251) should survive every stage: `-2 * alternating(x, y)` → `2 * alternating(x, y)`, and `pauli_phase(x, y) if q == 2` → `0 if q == 2`.
   - The single-site phase law is checked separately in the `local` stage. Its multi-site use is not.
   - **Fix:** add non-diagonal projectors with exact entries, such as a qubit with Bloch vector (2/3, 2/3, 1/3) and the qutrit state (|0⟩+|1⟩)/√2, plus an entangled `n=2` case. Add the two mutants above.

2. **The mutation suite does not show that a mutant is killed by both engines, and it merges two kinds of kill.**
   - `PRIMARY` edits run only against the primary and `ORACLE` edits only against the oracle (`mutate_qec_g1.py:226-239`). No fault is planted in both engines as a matched pair, and no mutant is compared with the other engine's live result.
   - `classify` (line 122) counts any difference from the sealed certificate as "killed", the same as a failed mathematical check.
   - For example, the primary's "alternating form sign" mutant passes every internal check and is caught only by the stored digest.
   - **Fix:** define a common fault list implemented in both engines, compare mutant output with the other engine's live evidence, and report "mathematical failure" and "evidence mismatch" separately.

3. **Internal tracking material appears in public code and prose.**
   - `verify_bundle.py:30-32` ships a list of internal prefixes (`ASTRA`, `OPUS`, `AUDIT`, `SOP`, `LPI`, `SOL`, `W18`, `W19`, `CS`, `EXP`), plus `#509` and a split-string `R4`. Line 268 assembles another tracking token from fragments to evade the file's own scanner.
   - The scanner misses the undefined internal terms actually in the prose: "N0 attribution" (`MANUSCRIPT.md:179`, `README.md:36`) and "math0 study" (`MANUSCRIPT.md:138`).
   - **Fix:** move the token scan to private release tooling, and replace both terms with plain descriptions.

4. **Attribution is incomplete.**
   - The study that supplied all three duals (`MANUSCRIPT.md:138`) has no author, date, link or reference entry.
   - No reference is cited at the point of use. This includes Schrijver and Gijswijt–Schrijver–Tanaka for the block structure and Rains for the shadow inequality.
   - The table column "Published result reproduced" names no source for any row.
   - The text does not separate what is prior from what this note contributes.
   - **Fix:** add the missing entry, cite in the text, give a source per table row, and add one sentence on the contribution.

## P2

1. **Symbol clashes.** Several symbols change meaning without notice:
   - `x,y,z`: Weyl labels, then markers
   - `e`: a marker, and the basis vectors `e_r`
   - `a`: a word, then the contrast count
   - `b`: a word, then a real vector
   - `s`: `t-p`, then a free-site variable
   - `c`: the contrast vector, then the dual constant
   - `M`: the marker matrix, then `M_j(i)`
   - `h`: a row index, then the generating variable
   - `j`: a weight, then a column index

2. **Missing formal statements.** The distance `d` and the error-detection condition `PW_bP ∝ P` for `1≤|b|<d` are used in Section 5 without an explicit definition. Section 6 refers to "the universal theorem", but no theorem is stated. The bullet list at lines 157–163 also mixes noun phrases with an imperative.

3. **Python and platform requirements are understated.** The README says "Python 3". The code needs at least 3.9 (`functools.cache`, `Path.readlink`) and a POSIX system (`os.fchmod`, `/tmp`). There is no version guard, and the receipt records neither version nor platform.

4. **There is no `TMPDIR`-inside-root guard.** The exposure is limited because temporary directories use a fixed `/tmp` and ignore `TMPDIR`. That choice is not portable, and it is written as `Path("/").joinpath("tmp")` to avoid the bundle's own path scanner. Use the normal temporary directory with an explicit check that it lies outside the root.

5. **Root and manifest checks have small gaps.** A symlinked final `--root` is correctly rejected by `lstat`, with no `.resolve()` call. A symlinked parent directory is accepted silently. The manifest comparison is byte-exact and would reject CRLF, but no probe tests this.

6. **Crash controls omit `OSError`.** Six exception types are injected, all into one function per engine (`mutate_qec_g1.py:138`). `crash_as_kill` counts only these controls. Crashes in real mutants are tracked separately and do fail the run.

7. **The static arithmetic scan is narrower than it looks.** `scan_python` catches float literals, true division and constant negative exponents. It misses `float()` calls, inexact library functions and variable negative exponents. I found none of these in the current code, and every variable exponent I checked is nonnegative.

8. **One check is close to a self-comparison.** `matrix == direct_matrix` (`verify_qec_g1.py:324`) regroups the same sum from the same `coefficients_by_word` output and orbit table. It tests degree placement only. The meaningful check is `expanded == direct` at line 311. Applying the vectors to an explicitly group-averaged raw `G` would make line 324 independent.
