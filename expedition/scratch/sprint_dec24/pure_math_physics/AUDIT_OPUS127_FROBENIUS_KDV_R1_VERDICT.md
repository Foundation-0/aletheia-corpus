VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 5 | P2: 9

# Referee report

**Limits of this review.** This session had only file reading and search, so I executed nothing. I did not run the engines, the mutation suite, `sha256sum` or the `-O` runs. SHA-256 digests, live process death and timings are therefore **not independently confirmed**. Everything below comes from reading all nine files and calculating by hand. The mutants I say survive are predicted by argument, not observed.

**Summary.** I found no error in Theorems I–III or in the algebraic obstruction examples. The faults are in the evidence. The finite checks miss the distinctive parts of Theorems I and II, two "mutants" do not alter a derivation, and one timeout path can leave orphans.

## 1. Mathematical soundness

**Theorem I: correct.**
- **Upper bound.** `BT ≅ (σB)S` as sets, and `C=(BT+BS)/BS` is a quotient of both `T/H` and a submodule of `R^r`. The layer bound `Σ_j min(r, #{b_i≥j})` equals `Σ_{i≤r} b_i`.
- **Attainment.** The extension step is valid because `ann(π^{k-a}) = (π^a)`.
- **Edge cases.** `r=0`, `r>n`, `S=0`, `n=0` and fields are all covered. The absolute-gap remark is correctly limited to `σ²=1`.
- **Examples.** The mixed graph has parts `(2,1)`, and the `GR(8,2)` graphs give 3, 2, 1. I recounted these census rows by hand and they match:
  - `F4^2`: 7 submodules, 5 fixed.
  - `F4^3`: 44 submodules, 16 fixed.
  - `F8^2`: 11 submodules, 5 fixed.
  - `GR(4,2)^2`: 33 submodules, 15 fixed, histogram 10 and 8.

**Theorem II: correct.**
- Bounded runs guarantee an unmarked vertex within distance `L` of every marked one. The triangle inequality for `d_∞` then gives sufficiency.
- The linear witness (interval −1 to L) and the periodic witness (−2 to L−1, period `L+2`) both fail first at `L+1`, including the wrap and `L=0`.
- The height-zero cutoff of one is correct.

**Theorem III: correct.**
- I re-derived `BA=D²`, `L`, `P`, `Q_mQ_n=Q_{m+n}` and `c_m(n)`.
- The values at `n=0` and `n=m−1` are `±m(m−2)!`, and the other `m−1` test inputs give zero. The order-`(m+1)` difference then fixes the divisor for all `n`.
- The composite-modulus kernel, the characteristic-`p` dimension and the first-loss result via `m!=(m−1)g_m` all follow.
- I checked kernel rows m = 2, 3, 5, 8–11 (rows 8–11 at the moduli that matter) and all four tuple spectra by hand. They match.

**Obstructions: correct.**
- This covers the norm-three argument, including rational norms, the doubled origin, the trait, the product localization and the repeated-phase height.
- The weight-gap statement is correctly scoped. `c=1` occurs only at `(p,D)=(2,1)`, and nonvanishing of `x^n` is claimed only for `c>1`.
- The "dimension-gloss" remark is not checkable (see P2-7).

## 2. P1 findings

### P1-1. The census never tests the "largest r" rule or the direction of σ
**Where:** `CERTIFICATES.json:1` (`parts_histogram`, `signed_optimum_totals`); `verify_frobenius_kdv.py:124-133,162,191`; `MANUSCRIPT.md:172-184`.

Every module in all seven censuses has at most one positive part, so the optimum is constant for `r≥1`. Two wrong primary programs would reproduce the certificate exactly:
- **Truncation:** replacing `sum(parts[:r])` at line 191 with `sum(parts[:min(r,1)])`, or with `sum(parts) if r else 0`.
- **Orientation:** replacing `inverse[x]` at line 162 with `ring.sigma[x]`. For `σ²=1` the two agree. The only order-three case is over a field in rank two, where only a dimension is visible.

The mixed graph does test `r=1` against parts `(2,1)`, but it is a single module with an involution. Order-three Frobenius and chain length at least two are never tested together.

**Fix:** add one module that separates both errors.
- Take `R=GR(4,3)=(Z/4)[w]/(w³+2w²+w−1)`, `σ(w)=w²`, `u=(1,w,w²)` and `S=⟨u, 2σ(u)⟩ ≤ R³`.
- Then `T=⟨σ^{-1}u, 2u⟩` and `H=⟨2u⟩`.
- `T/H` has parts `(2)`, while `S/H` has parts `(1,1)`. The one-row optimum is 2, but the wrong orientation predicts 1.
- Running the same `S` with `σ^{-1}` gives parts `(1,1)` and tests truncation.
- A full one-row sweep is `64³ = 262,144` rows.

Until this is added, state in §"Exact verification ranges" that every censused quotient is cyclic.

### P1-2. `two_row_optimum` is not computed as an optimum by either engine
**Where:** `verify_frobenius_kdv.py:224`; `independent_oracle.py:201-215`.

- The primary returns `sum(graph_parts)`, which is the theorem's formula.
- The oracle evaluates one hand-chosen matrix that kills `S`. That gives only the lower bound 3.
- Neither engine checks an upper bound, and the oracle's second part is derived from this value.

**Fix:** in the oracle, enumerate `S` and `S∩σ(S)` and require `ℓ(S)−ℓ(S∩σS)=3`. This bounds every gap and certifies the optimum.

### P1-3. The 16,875-case clock census uses only determinant-one matrices
**Where:** `verify_frobenius_kdv.py:289-290`; `independent_oracle.py:262-265,270`; `MANUSCRIPT.md:188-190`.

- All five arrows have determinant 1. For such 2×2 matrices the inverse has the same entries up to order and sign, so the second lattice inclusion adds nothing.
- In the oracle, `inverse_order` always equals `denominator_order`. Deleting the third argument of `max` at line 265 would change no output.
- The oracle's sharpness test (lines 305-334) counts arrow crossings and builds no matrices. The advertised adjugate bound is therefore never tested there.
- The primary does test it, through `diag(2,1)` in its witnesses.

**Fix:** add `diag(2,1)`, with numerator `(16,0,0,8)`, to both alphabets. This gives `6⁴·27 = 34,992` cases. Alternatively, run the oracle's sharpness family through `matrix_walk`. Add the deleted-inverse mutant.

### P1-4. Some "semantic" mutants do not break a derivation
**Where:** `mutate_frobenius_kdv.py:138-140,147-149`.

- **Pair 5, primary.** It changes `expected`, the reference value in an assertion (`verify_frobenius_kdv.py:377-378`). The derived `divisor` and kernels are untouched. This shows only that the assertion is live.
- **Pair 1, oracle.** It reverses the output list after all optima are computed. The primary half is likewise caught only by the printed order of the mixed graph's parts, because of P1-1.

The receipt's `semantic_rejected: 14` therefore overstates the coverage.

**Fix:**
- For pair 5, mutate `falling` or the Leibniz coefficient `comb(j, i)` in `ore`. In the oracle, mutate the exponent step in `darbouxs`.
- For pair 1, mutate the intersection or the twist.
- Add the survivors named in P1-1 and P1-3 once the new cases exist.

### P1-5. An outer timeout can orphan the suite's children
**Where:** `verify_bundle.py:139-149`; `mutate_frobenius_kdv.py:105-106,273-274`.

- `run_script` kills only the suite's own process group. The suite starts every engine and the sleeper in a **new session**, so those children are outside that group.
- If the 120 s limit fires, the child then running survives. A sleeper blocked in `signal.pause()` would survive indefinitely.
- The suite launches roughly 70 children with 40 s limits each, so the outer limit can fire before an inner one on a slow host.
- The live sleeper control tests `mutate_frobenius_kdv.py:end_session` only. The separate timeout branch in `verify_bundle.py` is never tested.

The sleeper control itself reads as sound. It checks PIDs and group membership, uses `killpg`, reaps as subreaper and confirms `ProcessLookupError` for both PIDs.

**Fix:** make `verify_bundle.py` a subreaper that kills and reaps all remaining descendants on timeout. Or have the suite handle `SIGTERM` by calling `end_session` on its active child, with a grace period before `SIGKILL`. Then add a nested-session timeout control for `run_script`.

## 3. P2 findings

1. **Tautological crash counter** (`mutate_frobenius_kdv.py:130-131`). `scored_kill` already requires exit code 3, no timeout and empty stderr. The added condition can never be true, so `crash_as_kill` is always 0 in the mathematical and certificate stages. Rejection still fails closed at line 132, and the counter is live in `crash_controls`. **Fix:** classify the raw outcome separately from the scorer.
2. **Closed form typed into the oracle** (`independent_oracle.py:387,393`; `MANUSCRIPT.md:192`). `m·(m−2)!` is written in and then checked against `m+1` values. The check is sufficient, but the kernel column is the theorem's own formula. **Fix:** set `fixed_divisor = gcd(*values)` and compare afterwards.
3. **Vacuous check** (`verify_frobenius_kdv.py:215-220`). `untwisted == [0, 0]` holds by construction of `negative`. **Fix:** remove it, or test `BS=0` on generators.
4. **Narrow certificate mutations** (`mutate_frobenius_kdv.py:169-185`). Only the `kdv` section is altered. **Fix:** add one wrong value each for `frobenius`, `clock` and `obstructions`.
5. **Incomplete source guard** (`verify_bundle.py:118-134`). It would accept `float(...)`, `math.sqrt` and `from math import pow as p`. None of these occur in the current sources. **Fix:** allowlist imports and reject the name `float`.
6. **Undefined terms** (`MANUSCRIPT.md`).
   - Line 89, "formal spectral algebra": say it is the subalgebra generated by `L` and `P`.
   - Line 77, "one-step endpoint graphs": define it.
   - Line 79, "orbit lemma": this appears to mean Theorem II.
   - Lines 158-160, "the clock's ordinary cosimplicial algebras": define or cite.
7. **Uncheckable citations** (`MANUSCRIPT.md:202-204`).
   - The Chojecki paper has no date, version or link, and *Shtukas over Spec Z* has no author either.
   - Line numbers in a "text edition" (1751, 1752, 2144–2146) are useless to readers.
   - The §10 "dimension gloss" is located but never stated, so the implied criticism is unsupported here.
   - **Fix:** give full references, quote the sentence and state the objection, or delete it.
   - I could not check the Goss or Burban–Zheglov references online.
8. **Wording** (`MANUSCRIPT.md:67,166-168`). "has exactly product of order one" should read "has product of order exactly one". The limit `1/3` needs positions indexed from 1; from 0 it would be `4/3`.
9. **No standalone engine commands** (`README.md:15-26`). Only bundle-level commands are given. **Fix:** document `python3 -I -B verify_frobenius_kdv.py --root . --check`, the same for the oracle and suite, and note that `-B` is required (exit 2 without it).

## 4. What checked out

- **Exact arithmetic.** There are no float literals, true division, `**`, `pow` or plain `import fractions`. The primary uses `from fractions import Fraction`, and the oracle uses integers only. Every JSON load rejects floats and non-finite constants.
- **Independence.** The engines import nothing from each other. Apart from the fields in P1-2 and P2-2, their methods are distinct:

| Area | Primary | Oracle |
| --- | --- | --- |
| Frobenius | cyclic adjunction | row-kernel intersections |
| Clock | prefix frames | direct scaled products |
| KdV | Ore products | monomial recursion with Newton differences |

- **Check counts.** I rebuilt both totals from the source by hand, and both equal the receipt exactly:

| Engine | Frobenius | Clock | KdV | Obstructions | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Primary | 70,346 | 22,655 | 53,843 | 62 | **146,906** |
| Oracle | 66,624 | 84,401 | 109 | 62 | **151,196** |

- **Clock data.** All four failure histograms sum to 16,875, and the least-height counts sum to the 2,877 regular cases.
- **Suite counts.** The loops give 14 semantic, 6 certificate, 16 path, 8 temp, 2 manifest and 5 staged-crash controls, as recorded. All mutation anchors I searched are unique.
- **Path and temp guards.** All four entry points walk unresolved components with `os.lstat` before normalizing. In-bundle temp directories are rejected before anything is created.
- **Manifest and parity logic.** CRLF and digest-mismatch controls expect distinct messages. The three interpreter modes must produce byte-identical output.
- **Timings.** They are integer nanoseconds and mutually consistent: 22.60 s total less 18.00 s for the suite leaves 4.60 s, plausible for 12.83 s of engine time across three workers. Replay checks only that they are positive integers, so whether they were really measured cannot be proved from the file.
- **Hygiene.** I found no host paths, internal tool names or carriage returns. File counts and links are consistent.

## Recommendation

Accept after the five P1 fixes. The theorems can stand as written. P1-1 matters most, because the current finite evidence would also agree with a wrong version of Theorem I. Resealing is required after any change, and the fixed bundle should be run on a machine where its digests and process controls can be observed.
