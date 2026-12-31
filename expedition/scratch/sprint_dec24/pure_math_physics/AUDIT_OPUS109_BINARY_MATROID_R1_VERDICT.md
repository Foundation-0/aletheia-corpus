# Audit report: circuit splitting and short dependencies in simple binary matroids

**This was a static audit.** My session had only file reading and searching, with no way to run anything. I read all 9 files in full and re-derived the mathematics by hand. I did not run `verify_bundle.py --check`, recompute any SHA-256 digest, or observe runtimes. Statements about what the code would do come from reading it, and the receipt's outcomes are reported, not reproduced.

## Result in brief

The theorem and its proof are correct in every rank, with no restriction on the number of points. I found no mathematical error and no wrong certificate value among those I could check. The six P1 findings all concern verification controls or release hygiene.

## Verified by hand

**Definitions.** `s` is the maximum size of an independent flat, not a chord parameter or a codimension.

**Splitting step**
- Take a circuit `C` of size `ℓ ≥ s+3` and `I ⊂ C` with `|I| = ℓ−2`. `I` is independent and larger than `s`, so it is not closed.
- The two omitted points lie outside `span(I)`, so any extra closure point `x` lies outside `C`.
- Write `x = ΣJ` with `J ⊆ I`. Simplicity gives `2 ≤ |J| ≤ ℓ−2`.
- `J∪{x}` and `(C∖J)∪{x}` both sum to zero and have size at most `ℓ−1`. Each is minimal, because `x` has a unique full-support expression in each independent part.

**Generation and inequality**
- `D_k = K` for `k ≥ s+1`, so `b_k = r` there, and `b_k ≥ r` always.
- Exactly `(r−1−s)_+` indices contribute `(t−r)_+` each. No upper bound on `|S|` is used.

**Boundary cases**
- `s = 0` occurs only when `r = 0`.
- `r = 1`, `r = 2`, `s ≥ r−1` and `t ≤ r` all reduce to nonnegativity.

**Sharpness**
- `PG(r−1,2)` for `r ≥ 3` and `AG(r−1,2)` for `r ≥ 4` attain equality in the Φ bound.
- A single `(r+1)`-circuit attains the generation endpoint `s+2`.
- The `K_5`, `K_6`, Fano and dual-Fano values are correct.

**Counts**

| Item | Check |
|---|---|
| Spanning subsets, ranks 2, 3, 4 | 4, 92 and 31,232 by Möbius inversion |
| Rank-4 histogram | Totals match at every size from 4 to 15 |
| Orbits `2, 6, 36` | Both generator sets generate GL, and 36 agrees with complement symmetry and the orbit-size divisibility constraints |
| Balanced subsets | 455 subsets, `168·C(10,7) = 20,160` long circuits, 201,600 deletions |
| Chord patterns | `1+…+61 = 1,891` |
| Named totals | 31 configurations, 5,044,866 long circuits, 2,372 split representatives, 41,931 deletions |
| Flat and circuit counts | `PG` and `AG` values, and Bell numbers for complete graphs, agree |

I did not independently check the seeded point sets and their circuit counts, or the rank-4 long-circuit total of 74,529.

**Oracle and exactness**
- The oracle shares no code with the primary. It uses hyperplane intersections, dense RREF, an explicit kernel, submask minimality and different GL generators.
- All arithmetic in both engines is `int`. `Fraction` is not used, and I found no float.

**Hygiene that holds up on reading**
- All four entrypoints have their own `lstat` walk and their own temporary-directory containment check.
- CRLF rejection, the digest-mismatch control and the exact 9-file inventory are all present.
- Exit codes are distinct: 20 math, 21 certificate, 22 guard, 23 suite, 24 bundle.
- UTF-8 handling is consistent, and I found no host paths.

## P0

None.

## P1

**P1-1. The exactness scanner accepts code that produces floats.**
- **Location:** `verify_bundle.py:234-295`
- The scanner rejects `ast.Div` and restricts the name `pow`, but never inspects `ast.Pow`. `x = 2 ** -1` passes and evaluates to `0.5`.
- Attribute checks apply only directly on a module name (`:266`). `os.path.getmtime(p)` and `os.path.os.getloadavg()` therefore also pass, although `os.getloadavg()` is a listed negative control (`:310`).
- None of the 69 AST controls covers `**`.
- The shipped uses are safe, because their exponents are nonnegative (`independent_oracle.py:365,367`).
- **Fix:** reject `ast.Pow` unless the exponent is provably nonnegative, or replace those uses with shifts. Restrict chained attributes on `os.path`. Add negative controls for both.

**P1-2. The math-stage `SyntaxError` control never reaches the math stage.**
- **Location:** `mutate_matroid_splitting.py:99`, applied at `:305-316`; `BUNDLE_RECEIPT.json:304-308,342-346`
- The injected fault is the literal text `if :`, so the whole file fails to compile before `main()` runs. The receipt still records it as `math-SyntaxError`.
- Only 5 of the 6 classes are tested at the math stage, or 10 genuine controls rather than the reported 12.
- **Fix:** inject `raise SyntaxError("control")`, and have the control confirm that execution reached `probes()`.

**P1-3. Certificate-stage crash accounting covers one exception class out of six.**
- **Location:** `mutate_matroid_splitting.py:317-330`; `verify_bundle.py:77`
- Only `OSError` is injected at the certificate stage, giving 2 controls instead of 12.
- **Fix:** loop over all six classes for both engines, and update the expected counts.

**P1-4. Timeouts have no label, exit code or cleanup.**
- **Location:** `mutate_matroid_splitting.py:197,286,364-369`; `verify_bundle.py:374-376,380,509,608,627-632`
- `subprocess.TimeoutExpired` is never caught, so a timeout ends in a traceback with exit code 1, the same as a crash. The scanner's own allowlist also omits `TimeoutExpired` (`verify_bundle.py:42`).
- Limits are tight: 5 s per probe, 40 s per engine and 45 s for the whole mutation suite. That suite includes full recomputation by both engines.
- The certificate batch has no timeout of its own. If the outer 45 s limit kills the mutator, its engine processes and temporary directory can be left behind.
- The behaviour fails closed, but a slow machine would get a misleading failure.
- **Fix:** add a `TIMEOUT` label and exit code, raise the limits, and kill and reap children.

**P1-5. The public verifier publishes the internal-label deny-list.**
- **Location:** `verify_bundle.py:548-550,558`
- Eleven internal markers appear as split string literals such as `"XX" + "YY"`, which any reader can rejoin. Splitting them hides them only from the bundle's own scan.
- The path check covers only `/home/` (`:556`), so other host-path forms would pass.
- **Fix:** move this check to a private pre-release step, or ship only salted digests. Broaden the path patterns.

**P1-6. Some mutation "pairs" do not inject the same fault.**
- **Location:** `mutate_matroid_splitting.py:17-95`
- **Clear mismatch, `:69-72` ("all prefix columns contribute"):** the primary drops a column from the sum. The oracle instead drops the mod-2 reduction and keeps every column.
- **Weaker mismatch, `:77-79`:** a sign error in one coefficient is paired with a removed `% q`.
- **Weaker mismatch, `:21-23`:** a corrupted stored basis vector is paired with a skipped candidate row.
- **Weaker mismatch, `:80-82`:** an off-by-one count is paired with a predicate that can never be true.
- Every mutant is a real fault with a recorded math-mode kill, but `semantic_pairs: 24` overstates the pairing.
- **Fix:** align these four pairs.

## P2

**P2-1. Nonbinary results are partly asserted in both engines.**
- **Location:** `verify_matroid_splitting.py:392-393`; `independent_oracle.py:418`
- Both hardcode `s = 1`, and the primary also hardcodes `b = [n, 2]`. The values follow from the pair and triple checks, but neither engine computes flats or ranks over 𝔽₃ or 𝔽₇.

**P2-2. The field contrast does not show the splitting step failing.**
- **Location:** `MANUSCRIPT.md:85-93`
- In `U_{2,4}` and `U_{2,6}`, `s = 1` and every circuit has size 3, below `s+3 = 4`. The splitting claim is vacuous there. They are not counterexamples to the theorem, and the manuscript correctly says they satisfy the inequality.
- What they do show is that `1_C` need not be a dependency, and that `Φ ≥ r(r−s)` fails.
- A real failure of the local step over 𝔽₃: take `C = {e₁, e₂, e₃, e₁+e₂+e₃}` and `x = e₁+2e₂`. Then `x ∈ span(e₁,e₂)`, but `{e₃, e₁+e₂+e₃, x}` is independent.
- The "stronger benchmark" on line 91 is never motivated. It also fails for binary examples: Fano gives 3 < 6, and `PG(3,2)` gives 8 < 12. The certificate field `positive_unshifted_bound` names a refuted quantity as a bound.

**P2-3. There are no references or prior-work statement.**
- **Location:** `MANUSCRIPT.md:1-123`; `README.md:1-44`
- Nothing is misattributed and no novelty is claimed. Even so, the independent-flat parameter and chord-splitting in binary matroids have existing literature.
- From memory and unchecked, relevant work includes Nelson and Norin on matroids with no large independent flat, Nelson and Nomoto on claw-free binary matroids, and Cordovil, Forge and Klein on chordal binary matroids.

**P2-4. Some engineering properties are designed in but not tested.**
- **Location:** `verify_bundle.py:365-371,407-434`; `README.md:44`
- `-O` flags are forwarded to children, but no control runs `-O` or `-OO` or compares stdout across the three modes.
- No control uses a 0444/0555 copy.
- The no-write signature covers only the temporary fixture, not the real root. On reading, `--check` writes nothing to the root.

**P2-5. A receipt field is a constant, not a measurement.**
- **Location:** `verify_bundle.py:615`; `BUNDLE_RECEIPT.json:602`
- `python_cache_entries=0` is a literal. The inventory check at `:622` does imply it.

**P2-6. `crash_as_kill` can never be recorded as nonzero.**
- **Location:** `mutate_matroid_splitting.py:310-314,323-326`
- A counted kill needs exit code 20 or 21, but the next check demands exit code 1. A misclassification would abort the suite before any count was reported. This is safe, but the field carries no information.

**P2-7. "Primary engine" and "oracle" are not defined in the prose.**
- **Location:** `MANUSCRIPT.md:97,101`; `README.md:40`
- Neither document says which script each term refers to.

VERDICT: PASS_WITH_FIXES | P0:0 | P1:6 | P2:7
