VERDICT: PASS_WITH_FIXES | P0:0 | P1:6 | P2:9

## Method and execution limits

- **No execution.** This session had only read and search tools. I ran no Python, recomputed no SHA-256 digest, and observed no `--check`, mutation or interpreter-mode run. Every statement about program behaviour comes from reading source. The receipt's "passed" entries and the 47/21/26 probe totals are the bundle's claims, not my observations.
- **Files read.** I read all 10 files in full, including the whole certificate. No hidden or extra files showed up in the listing. The digests agree with each other across the manifest, receipt and certificate.

**Vector 1, re-derived by hand and correct**
- The bound 45, remainder 15 and `d >= 30`.
- Both cube traces (20490 ≡ 2 and 20475 ≡ 3 mod 4), and `T^- = 32055`.
- The Tier 3 congruence, the switching argument, all Gram values and counts, and the three factorizations.
- **Trace saturation versus PARTIAL:** there is no contradiction. Saturation plus `|S'_ij| <= 1` forces signs. The bundle claims neither a realization nor a witness.

**Vector 2, re-derived by hand and correct**
- The 2A gauge formula, frame recovery, and the fixed-vector counts for `c = 1` and `c = i`.
- All three rank-two examples, the count of 31 positive forms, and the curve invariants.
- The width-4 table in full, and every width-7 entry I spot-checked.
- The full width-4 Pascal determinants:
  - For `A^+`: `6b^5-386b^4-2060b^3-704b^2+146b+2`. This gives exactly 106320622 at `b=70` and is negative at 69.
  - For `A^-`: `6b^5+406b^4-4122b^3-1738b^2+226b+2`. This is -125620 at 9 and 366462 at 10. I solved its `b^2` coefficient from the certified value at 70.
- The tail argument and the R2 exclusion.

**Vector 3, re-derived by hand and correct**
- Seed feasibility, incidences 14 and 8, and the 3f² facet count.
- Normal incidences 270 and 264, and determinant `40·4·4 = 640`.
- All Target 3B slopes, both norm conventions, and the `X∘X^#` witness.
- Hessian ranks 10, 18 and 27, plus `3^26` and `2^48`.
- Selected chart entries, including (C,C,C) and (C, star(B,C), star(B,C)).

**Checked only as code logic, not recomputed**
- The width-7 thresholds, the shift-three thresholds, the diagonal-background obstruction counts, the orbit enumeration, and the remaining chart entries.

**Independence.** The two programs share no imports. Their algorithms differ materially wherever the work is non-trivial. The only shared material is the declared inputs.

## P0

None.

## P1

**1. The open problem behind the PARTIAL status is never defined.** `MANUSCRIPT.md:11`, `:64-66`
- "The proposed moment-matrix witness with the real positivity and eigenspace constraints" has no variables, index set, moment order or constraint list.
- "The separate fourth integrality condition proposed in Target 1B" refers to a target and a condition that appear nowhere in the bundle.
- Lines 59-62 show that a saturated bounded `S'` is already a Seidel matrix. A reader therefore cannot tell whether the open witness differs from realizing the spectrum.
- **Repair:** state the matrix, its constraints and the fourth condition explicitly, and say how a witness relates to realizability. Otherwise delete both references and define PARTIAL as "realizability of the passing spectrum is undecided".

**2. A claim is scoped but never stated.** `MANUSCRIPT.md:248-250`
- "The coordinate prime claim is in the declared octonion basis" has no antecedent. No claim about coordinate primes appears in the manuscript.
- The data exist only as `polar_denominators` and `polar_numerator_primes` in the certificate.
- **Repair:** state it. For example: "In the declared basis, polar vertex coordinates have denominators in {1,2} for the first orbit and {1,3} for the second, so 5 divides no coordinate denominator. The factor 5 enters only through the determinant of the chosen normals." Add that unimodular changes preserve the denominator bound but not the numerator primes.

**3. "The normal matrix" is undefined, and 640 depends on an undisclosed choice.** `MANUSCRIPT.md:245-248`, `:355`
- The cone has 1,133,740,800 facets. The manuscript never says that 27 were selected, by what rule, or that the determinant depends on the selection.
- The rule exists only in code, at `verify_hg_r4.py:656-677` and `independent_checks.py:565-583`. The polar seeds are also missing from the manuscript.
- **Counterexample to any invariant reading:** replace the two scaled slot-0 rows with the rows built from `e_2+e_0` and `e_2+e_1`, as already used in slots 1 and 2. These are still primitive facet normals and still form a basis. The slot-0 factor falls from 40 to 4, so the determinant becomes 64 and the prime 5 disappears.
- **Repair:** give the seeds and the selection rule, call it "a chosen basis of 27 facet normals", and state that 640 is not an invariant of the cone.

**4. The octonion multiplication is not in the manuscript.** `MANUSCRIPT.md:207-209`
- The text defers to "the oriented Fano lines in the generator". The signs in Target 3B, the values -2 and 2 at line 283, and the entries 12 and -12 at line 358 all depend on that orientation.
- **Repair:** list the seven oriented triples from `verify_hg_r4.py:547`: (1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5). Also give the doubling formula `(a,b)(c,d) = (ac - conj(d)b, da + b conj(c))`.

**5. I/O failures can be counted as semantic kills.** `independent_checks.py:888-890`
- The checker catches `OSError` and `UnicodeError` together with `VerificationFailure`, and prints `MATH REFUSE` with exit 1.
- `mutate_hg_r4.py:85-89` maps that output to `("math", False)`, so `run_probe` records a semantic kill. `run_r4.py:201-207` likewise reports it as a non-crash refusal.
- A missing or unreadable certificate would therefore look like a mathematical detection. Both exception controls inject a `TypeError`, so neither covers this path.
- `crash_as_kill` is computed only for the two control probes (`mutate_hg_r4.py:344-346`), so it would stay 0.
- **Repair:** catch only `VerificationFailure` as `MATH REFUSE`. Let I/O errors propagate, or emit a distinct prefix that both harnesses treat as a crash. Add a third exception control that raises `OSError` inside the checker.

**6. Generator-mutant kills can be created by the harness rather than by a verifier.** `mutate_hg_r4.py:236-240`
- Seven of the 11 source-logic mutants edit `verify_hg_r4.py`. When such a mutant exits normally, the harness compares its output with the sealed certificate. It then builds its own `MATH REFUSE "changed mathematics"` result.
- The independent checker is never run on the mutated output. The baseline is the generator's own earlier output.
- This contradicts the comment at line 24 ("Expected mathematics comes from the other implementation"). It also contradicts `STUDY_REPORT.md:77-78` ("at the intended detector").
- When the baseline has already passed the independent checker, the outcome should be equivalent. The reported detection is still not what was exercised.
- **Repair:** write the mutated vector into a certificate copy, run `independent_checks.py --cert <copy> --vector v`, and classify that process's real output.

## P2

1. **Newline tampering of the manifest passes.** `run_r4.py:67-68` uses `read_text`, which translates CRLF to LF. A CRLF-converted `SHA256SUMS.txt` therefore satisfies `check_manifest`. A CRLF receipt also passes once the manifest is rehashed. Compare raw bytes, as `json_object` already does.
2. **Read-only purity is conditional.** `run_r4.py:256` and `mutate_hg_r4.py:332` use the default temporary directory. If `TMPDIR` points into the bundle, or no system temporary directory is writable and Python falls back to the current directory, `--check` writes inside the bundle. That contradicts `STUDY_REPORT.md:107`. Refuse when the resolved temporary directory lies under the root.
3. **Undocumented requirements.** `hashlib.file_digest` (`run_r4.py:64`, `independent_checks.py:869`) needs Python 3.11 or later, and `fcntl` needs a POSIX system. Neither is stated in the README.
4. **One 300-second limit covers the whole mutation suite.** See `run_r4.py:190` and `:233`. With the default `--jobs 1` on a slow host, this would be reported as a crash. Give the suite its own larger limit.
5. **Inaccurate certificate description.** `STUDY_REPORT.md:11-12` says the certificate includes the inputs. The passing spectrum, the excluded polynomial and the three denominators are absent; only the factorizations of the denominators appear. Add them or narrow the sentence.
6. **A typed-in certificate entry.** `gram_signature: [1, 1, 0]` is a literal in both programs (`verify_hg_r4.py:508`, `independent_checks.py:370`). The adjacent negative-determinant check implies it, but it is not computed. Derive it from the determinant sign.
7. **Undefined or loose wording.**
   - `MANUSCRIPT.md:13-14` omits the needed bound `|S'_ij| <= 1`.
   - "Graph" (`:55`), "anchor order" (`:68`) and "regulator" (`:107`, `:121`) are undefined.
   - The "earlier input denominators" (`:69`) are not listed.
   - `c4` and `c6` appear unlabelled in the results row at `:350`.
   - The gauge at `:103` does not say it starts from `c=1`.
   - "The sign" at `:263` should be "the sign of t".
   - `X^#` is used at `:284` before its definition at `:288`, and the trace pairing is defined only at `:330`.
   - "Earlier external tallies" at `STUDY_REPORT.md:33` has no referent.
   - `K`, `P`, `T` and `A` are each reused for unrelated objects.
   - The certificate field names omit the `independently_computed.<vector>` prefix.
8. **Coxeter citation lacks a pinpoint.** `MANUSCRIPT.md:240-241` and `:382-384` rest facet completeness on reference [3] without a section or page, unlike [2] and [4]. I could not confirm offline that Part I contains the `4_21` facet classification. Add the exact location, or cite the paper that does contain it.
9. **The exactness scan has gaps.** `run_r4.py:100-116` would miss floats produced by an integer raised to a negative power, or by functions such as `math.sqrt`. I found no float in the current code; its `** -1` uses act on `Fraction` values. Extend the scan or state the limitation.
