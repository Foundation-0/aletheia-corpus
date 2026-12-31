VERDICT: PASS_WITH_FIXES | P0:0 | P1:5 | P2:8

The theorem holds. I re-derived it in every regime and found no counterexample or unrepairable gap. One identity written in the proof is false, though the estimate it supports is true. The remaining P1 findings concern errata labelling and what the verifiers and mutation suite actually establish.

## Method and execution limits

**Files read in full (all 9):** `MANUSCRIPT.md`, `README.md`, `verify_conj33_dichotomy.py`, `independent_oracle.py`, `mutate_conj33_dichotomy.py`, `run_r4.py`, `CERTIFICATE.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`.

**Re-derived by hand**
- **§1:** what the comparison relations mean, the allowed ranges of `p_i`, and which `e` can occur in each case.
- **§2:** the coefficients `-(L-3), -(L-2), -2L`, and the counterexample `f_6 = 40`.
- **§3:**
  - Cone invariance, contraction, and visits to both sign intervals.
  - Existence by compactness, uniqueness, and `z_n → 0`.
  - The orientation identity `ℓ det T`, including when the limiting real root is zero.
- **§4:** `27(r_0+p_0^3) = (1+s)^2 s^3(s-2)`, `z < -p_0`, and `|λ|^2 - z^2 = -p_0 - z`.
- **§5:** both triple-root scalings, the indicial cubic, its discriminant and `-400` example, and the location of the real root.
- **§6:**
  - All nine refined matrix entries and their orders.
  - `M_s` and its discriminant, linked to `b`.
  - `c_1`, the commutator shear, all cross-entry orders, and both `a = 1` gaps.
  - The W8 values `8/9`, `15/4`, `5/2`.
- **§7:** the forcing cancellation and `|W|/|r| = o(n^{-m})`.
- **§8:** all the exact witnesses.
- **Regime trajectories:** all six do lie in the regimes they are named for.

**Checked statically only**
- Program control flow, mutation anchors, and refusal paths.
- The receipt's internal counts: 34 mutants, 8 tampers, 10 crash controls, 19 hygiene probes and 12 refusal probes all match the source.
- A few certificate entries, recomputed by hand.

**Not done**
- With no shell, I ran no program, mutant, or probe and recomputed no SHA-256 value. The receipt's PASS claims and hashes are therefore unconfirmed.
- I did not check the arXiv paper or the GitHub links. Attributions to Hagihara and to the earlier studies are taken as stated.

## P0

None.

## P1

**1. False identity in the proof that `N_12 = O(x²)` (`MANUSCRIPT.md:227`).**
- The text says "In `N_12`, `B_p/k = μ` and the remaining expression is `O(x²)`."
- From the manuscript's own definitions, `B_p = -β/k + α/k²` and `μ = -β/k³ + α/k⁴`. So `B_p/k = kμ`, which equals `μ` only when `k = 1` or `μ = 0`.
- Taken literally, the argument leaves `(1-k)μ'`, which is of order `x`. In the W8 example that is `(4/9)x`. The cross entry `(n+1)x^{1/2}N_12` would then be `O(x^{1/2})`, and the smallness hypothesis of §3 would fail.
- The conclusion is still correct, because `N_12 = (k-1)(μ-μ') - B_vμ/k + μ'B_p - μ'(B_v-ν')μ = O(x²)`.
- Both verifiers check the correct result ("middle right order 1/2"), so they do not reveal the bad prose.
- **Fix:** replace the sentence with `B_p/k = kμ` and the line above.

**2. The errata are advertised but not identified.**
- `README.md:5` promises "three errata". The manuscript labels only one, "the third erratum" (line 335).
- The first two are never numbered, and the text does not say which document each one corrects.
- At least three other passages could qualify: the comparison index shift (line 59), the two-sided cubic bound (line 187), and the W8 `O(x³)` coupling estimate (line 287).
- The incorrect prior claims are not quoted.
- **Fix:** add an errata list giving, for each item, the source, the original claim, the correction, and its effect.

**3. Several load-bearing steps are typed into both verifiers, omitted, or tautological.** `README.md:5` says the verifiers "check the algebra", which is too broad.
- **Endpoint moduli at `a = 1`:** both programs type in the expansions of `|λ|` and `|ρ|` and only subtract them (`verify…py:250-255`, `independent_oracle.py:257-265`). Neither derives them from `N_11`, `N_22`, `k = 2`, or the factors `(1+x)^{1/2}` and `(1+x)^{1/4}`.
- **`c_1 = 1/2 + β_1/k + η²/k`:** never derived. Only its `k = 2` value is typed in, so an error there would pass both programs.
- **Threshold `b`:** appears in neither program. The step from the discriminant of `M_s` to `4s(q_2+b)/(a⁴k²)`, which decides the `e = -2` double-root case, is not checked. "Slow correction discriminant" covers only `as = a + p_0`.
- **Primary only:** "Euler slow characteristic" compares a factored form with its expansion and builds no matrix. "Rotation equalisation" types in the commutator result.
- **Tautologies counted as checks:** "Vieta real part" is `z + 2·(1-z)/2 = 1`. "Vieta modulus" in the oracle drops `u²+v²` and reduces to the distributive law.
- **Fix:** derive these quantities from the refined matrix in each program, or state in the README that they are proved only in prose.

**4. The W8 witness is not tied to the refined matrix, and two of its mutants are killed only by the stored certificate.**
- Both programs type in formulas for `neg_mu` and `lower`, along with the scaling exponent. The only check is a sign and `order < 3`.
- "W8 mu" gives `4/9` and "W8 coupling" gives `3`. Both still pass that check in both programs.
- Those mutants therefore die only at `certificate content`, yet they are counted under `source_logic_kills`. The classifier accepts `algebra` and `certificate` rejections alike (`mutate…py:64`).
- **Fix:** evaluate `refined(...)` and `block(...)` at the W8 parameters and compare coefficients. Also require source mutants to die with `REJECT algebra`, or report the two kinds of kill separately.

**5. The crash accounting is partly vacuous.**
- `mutate…py:103-104` counts a result that is `semantic` and also has a return code other than 3 or non-empty stderr. `classification` already excludes that combination, so the counter can never increase there. The published `crash_as_kill: 0` is not a measurement.
- The injected exceptions are placed directly after `if __name__ == "__main__":`, before the `try:` (lines 109-110). They never reach the `except Rejected` or `except Mismatch` handler. If a verifier's handler were widened to `except Exception`, all ten controls would still pass.
- `OSError` is not among the injected types.
- The classifier itself is sound, since it needs exit code 3, empty stderr, and a matching message. I found no actual crash counted as a kill.
- **Fix:** inject inside `certificate()` and `derive()`, add `OSError`, and compute the counter from raw return code and stderr.

## P2

1. **README scope.** It describes the result as applying whenever the threshold "fails strictly". It omits the required range of `P`, the requirement `Q(n) ≠ 0`, and the no-poles condition. The manuscript states all three.
2. **Notation clashes.**
   - `s` means both `√(1+3p_0)` and `1+9p_2`.
   - `d_n` is a cone ratio in §3 and a matrix diagonal in §7.
   - `L`, `u`, `v`, `b`, `c`, `e` and `h` are also reused.
   - A prime means "next index", but in §5 `F'` is a derivative.
3. **Python version and platform.** The README asks only for "Python 3", but `is_relative_to` and `readlink` need 3.9 or later. The temporary directory is fixed at `/tmp`, so Windows is unsupported. Neither limit is documented or guarded.
4. **Untested guards.**
   - By inspection, three protections look correct: symlinked `--root` refusal before `.resolve()`, independence from `TMPDIR`, and byte-exact manifest comparison that rejects CRLF.
   - None of the three has a probe among the 12.
   - Only the last component of `--root` is tested for being a symlink, so a symlinked parent directory is accepted.
5. **Narrow exactness check.** `exact_sources` rejects float literals only. It would miss `float(...)`, `int/int`, and `int ** negative`. I read both verifiers for these and found none.
6. **Internal labels in public files.**
   - "W6 control" (`verify…py:280`) is undefined.
   - `run_r4.py` and `R4_RECEIPT.json` carry a round label.
   - `run_r4.py:21` publishes the full list of private tracking prefixes that it is meant to screen out.
7. **Weak or unexplained witnesses.**
   - The six regime trajectories are checked only for `Q(n) ≠ 0`. Nothing asserts `c_D < 0`, the value of `e`, or any sign behaviour.
   - All three triple-root trajectories stay positive for all 23 terms, so they do not illustrate the theorem.
   - The `s = C = 0` example at `MANUSCRIPT.md:187` appears without saying that it is a boundary case outside strict failure.
8. **Unpinned references.** The two GitHub links point to `main` and to a pull request, both of which can change. Pin them to commits. Quoting Conjecture 3.3 and condition (II) verbatim would let readers check the transcription of `R_P`.
