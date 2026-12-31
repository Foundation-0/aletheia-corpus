VERDICT: PASS_WITH_FIXES | P0:0 | P1:3 | P2:5

## Method and execution limits

- **Files read:** I read all nine files in full and changed nothing.
- **Tools:** I had only file search and read tools, with no shell. I did not run any program or compute any SHA-256 digest. `R4_RECEIPT.json` and `SHA256SUMS.txt` are therefore checked for structure only.
- **Mathematics (derived by hand):**
  - I re-derived the constant-term identity, the contour, the sum of squares and the endpoint limit.
  - I re-derived identity (2), Lagrange inversion, the Liouville and Pringsheim steps, and both errata. All are correct.
  - I confirmed the 15-digit `alpha` bracket: `p` at the upper bound is about `+3.4e-15`, which places the root about `3.3e-16` below it.
  - I confirmed all nine coefficients of `Q`, but checked the bracket for `s_0` only approximately.
  - I checked `disc(chi_t) = 16p^3` by hand only at `t = -1, 0, 1`. The primary checks it symbolically, and the oracle's 11-point grid is large enough for its degree.
  - I confirmed some certificate entries, including `f_7(-1/2) = 275/8`, `f_8(-1/2) = -5477/8` and several small Hankel determinants. I did not confirm the large-index witness signs.
- **Code (static only):**
  - I found no floats and no bare `assert`s, and the two verifiers share no code.
  - I traced all 28 source-mutation pairs by hand. The anchors look unique, and the expected rejection labels are consistent.
  - A traceback, or a rejection with the wrong label, cannot count as a kill.
  - `--check` has no write path into `--root`. A `TMPDIR` inside the root is skipped. `--write` refuses a partial or altered seal. A relative `--root` is handled and probed.
- **References:** I did not check the arXiv paper or the GitHub study, so attribution is unconfirmed.

## P0

None. I found no counterexample and no gap in the theorem, including at `t = 0`, `t = -1` and `t = alpha`.

## P1

**P1-1. Several "exact checks" compare a typed expression with itself.** The underlying statements are true, and the manuscript proves them. However, `README.md:34` says the polynomial identities are "recomputed by both programs", and these are not:

| Location | Problem |
|:---|:---|
| `verify_hagihara_positivity.py:142-143` | `imag_times_r` is the same polynomial as `radial` (line 136) with its terms reordered. |
| `independent_oracle.py:109-110` | `imag` is `radial` rewritten through `saddle`. |
| `independent_oracle.py:103,106` | `radial_c = 2*t*r**3` is compared with the literal `2*t*r**3`. It is never derived from `radial`. |
| `independent_oracle.py:118-119` | Both conditions hold for every `t` and refer to no computed quantity. |
| `verify_hagihara_positivity.py:193,213-214` and `independent_oracle.py:160-162` | The numerator `v^2` is typed in, then its order is "found" to be 2. The headline `z_order` in Erratum 1 is therefore not recomputed. |

Neither program derives the real or imaginary part from `lambda(r e^{i theta})`.

*Repair:*
- Expand `r*lambda(r(c+iy))` and reduce with `y^2 = 1-c^2`. Then check that the real part is `2r+2c-tr^3+cD` and the imaginary part is `y*D`.
- In the oracle, get `radial_c` from a difference in `c`, which is exact because `radial` is linear in `c`. Get the endpoint slope and value by evaluating the function at `r = 1`.
- Compute the branch order as `deg(phi) - 1` from the reversed numerator.

**P1-2. The figure of 40 semantic mutants is overstated.** There are 28 source mutants.

- `mutate_hagihara_positivity.py:252-254` adds 12 certificate edits (lines 120-133) and reports the total as `semantic_mutants`. `run_r4.py:324` prints that total as `mutants=40`. The certificate edits are data-tamper refusals, caught by comparing fields, and mutate no mathematical logic. The JSON does list the 28 and 12 separately.
- "Radial derivative in c" (lines 38-40) is not a valid pair. The primary edit changes an operand inside the `identity(...)` assertion at `verify_hagihara_positivity.py:147`, and does not touch the derivative in `c`. The oracle edit is killed only by the self-comparison in P1-1.
- "Imaginary contour sign" (lines 44-47) is likewise killed by a self-comparison.

*Repair:*
- Set `semantic_mutants` to the source count, and report certificate refusals separately with their own kill counts.
- Update `check_counts` (`run_r4.py:107-120`), the printed summary and the receipt.
- Replace the two weak mutants once P1-1 is fixed. For example, mutate the coefficient of `t*w^2` in `lambda`.

**P1-3. The errata do not state the claims they correct.**

- `MANUSCRIPT.md:180` mentions "Lemma L5" without quoting it.
- Erratum 2 (`MANUSCRIPT.md:208-257`) never says which earlier statement was wrong or where it appears.
- `MANUSCRIPT.md:273` says of the earlier study, "Its continuation statement uses finite nonzero points". This reads as though that study was already correct, which conflicts with Erratum 1.

A reader of this bundle cannot tell what is being corrected.

*Repair:* Begin each erratum with the original statement quoted, its location and a pinned commit, followed by the corrected statement. Rewrite line 273 to say whether it describes the original or the corrected text.

## P2

**P2-1. Both programs use the same formula for the large witnesses.** `verify_hagihara_positivity.py:284-285` and `independent_oracle.py:223-224` use the same hand-derived term ratio, and only the summation method differs. I confirmed the ratio is correct. Ten of the 13 witnesses have `n > 24`, and neither program compares its witness routine with `coefficient_rows` at `n = 7, 8, 19`.
*Repair:* Add that comparison, and use a different method in the oracle for at least the moderate indices, such as truncated powers of `phi`.

**P2-2. A symlinked root is accepted.** `run_r4.py:315` calls `resolve()` before any `lstat`, so `--root link` is silently followed. The target is still fully checked, so integrity is not lost, but this is not strict refusal. No probe covers a root symlink or a CRLF-altered file, although the byte comparison would catch the latter.
*Repair:* Refuse if `settings.root.is_symlink()`, and add both probes.

**P2-3. There is no `OSError` crash control.** `mutate_hagihara_positivity.py:134` lists five exception types and omits `OSError`. The classifier would treat an `OSError` traceback as a crash, so this is only a missing control. Also, `crash_as_kill` is counted only over the injected controls, not over the mutants.
*Repair:* Add `OSError`, update the expected control count, and document what the metric covers.

**P2-4. Internal tracking vocabulary is shipped.** `run_r4.py:30-31` contains a list of internal identifier prefixes. Two more tokens are split by string concatenation, so the file passes its own scan. The label "R4" in file names and output is never explained.
*Repair:* Move the hygiene vocabulary to private release tooling or use a generic pattern. Rename or explain "R4".

**P2-5. The manuscript reuses symbols.**

| Symbol | Uses |
|:---|:---|
| `D` | `G_t - 1` (line 62) and the polynomial `D(v)` (line 195) |
| `h` | the map `w/phi` (line 134) and a small increment (line 174), then the map again (line 206) |
| `b` | the zero of `phi` (line 134) and a cubic coefficient (line 216) |
| `d` | the differential (line 93), a cubic coefficient (line 216) and a cube root (line 220) |

*Repair:* Rename the later uses, for example `D_infinity(v)`, `epsilon`, `a_2` and `delta`.
