VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:6

The mathematics holds up: I found no false theorem, count or identity among the items I could re-derive. The one P1 is that the manuscript never identifies the claims it repairs. **I could not run any code**, so every statement about runtime behaviour below comes from reading the source.

## Method and execution limits

**Files read in full (all 9):** `README.md`, `MANUSCRIPT.md`, `verify_repairs.py`, `independent_oracle.py`, `mutate_repairs.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`. Nothing was modified, and nothing outside the snapshot was consulted.

**Not done, because I only had file search and read tools:**
- No Python was run. `PASS`, 32 kills, 16 tampers, 12 crashes and `crash_as_kill == 0` are receipt claims that I traced through the source but did not observe.
- No SHA-256 was recomputed. I only checked that the certificate hash in the receipt equals its manifest line.
- File modes were not inspected, so `0444/0555` compatibility is a code-reading conclusion.
- No citation was opened, so the attributions and the cited question, lemma and page numbers are unchecked.

**Re-derived by hand, Part I:**
- the tetrahedron, the pair-cover lemma, and the core counts 180 and 90
- the τ=1, τ=2 and τ=3 cases, all ten link-table rows, and the 43 link selections
- the threshold and the n=3 to 7 boundary cases

**Re-derived by hand, Part II:**
- all ten distances, the ranks and determinants, and the minimum residual dimension
- the wall measure
- the ownership coefficient table and the barycentric formula

**Finite counts not derived by hand:**
- the τ=2/τ=3 split at n=6 (48,937 / 4,178) and n=7 (1,017,317 / 32,615); I checked only that the rows sum to the stated totals
- the n=7 total of 1,278,686
- the cross-link counts 635 and 5,141

The infinite-range proof does not depend on these counts.

## Findings

### P0
None.

### P1

**P1-1. The claims being repaired are not identified.** `MANUSCRIPT.md:13-17, 148, 198, 202, 222`
- "C1" is used three times and "Lemma 3.4" once, with no source, citation or statement.
- "The failed inference" gives the tetrahedron but never says which inference failed.
- A reader cannot check that the counterexamples hit their targets, for example "contradicts the asserted equivalence" at line 202. "C1" also reads as an internal tag, which the clean-prose requirement rules out.
- **Fix:** state each faulty claim in full, cite its source, and replace "C1" with a descriptive name.

### P2

**P2-1. A step is missing before the volume criterion is applied.** `MANUSCRIPT.md:200-202`
- The text shows the lifted motion has affine rank `j` at interior times, then applies the criterion for `j ≤ d+2`. It does not show that the moving `j`-dimensional span can be carried analytically into one fixed `R^(d+2)`, and it does not treat the endpoints.
- **Fix:** a fixed basis of joint differences stays independent for `s > 0`. Apply Gram–Schmidt analytically, then use continuity of volume at the endpoints.

**P2-2. One mutant pair tests only literal arithmetic.** `mutate_repairs.py:31-33`, `verify_repairs.py:92`, `independent_oracle.py:100`
- The "incidence total" pair changes `3 * 10 < 5 * 7` and `5 * 7 > 10 * 3`. Neither side uses a computed value.
- These two mutants do die as `MATH REJECT`, but only 30 of the 32 exercise live computation.
- **Fix:** build the inequality from the computed family size and degree bound.

**P2-3. The AST scanner has bypasses.** `mutate_repairs.py:99-100, 112-150`
- These would pass: `m = math; m.tan(1)`, `vars(math)["sqrt"](2)`, `int.__truediv__(1, 2)`, `__builtins__` lookups, and `json.loads("1.5")`.
- Line 114 exempts `mutate_repairs.py` from the `exec`/`compile` ban, although it calls neither.
- The shipped code uses none of these bypasses. Import aliases (`import math as m`) are caught, but assignment aliases are not.
- **Fix:** ban bare references to the `math` module, `vars`, `globals`, `__builtins__` and `__truediv__`, and remove the exemption.

**P2-4. The temp-directory guard can write before it rejects.** `verify_bundle.py:48`, `mutate_repairs.py:271`
- Only `TMPDIR` is checked first. `tempfile.gettempdir()` also honours `TEMP` and `TMP`, and it probes by creating a file.
- If either points inside a writable root, a transient file is written there before rejection. A `0555` root is not affected.
- **Fix:** check all three variables before calling `gettempdir()`.

**P2-5. Coverage floors are below actual coverage.** `verify_bundle.py:97-99`
- The floors are 28 semantic mutants and 10 certificate cases, against an actual 32 and 16. `--write` could reseal a bundle with reduced coverage.
- **Fix:** require exactly 32 and 16.

**P2-6. Two reported results are asserted rather than derived in the first engine.** `verify_repairs.py:279, 405`
- Line 405 emits the literal `{"7": True, "8": False}`. The real check is at line 396, so the value is correct but is not the computed output.
- Line 279 encodes the point mass as `projected == 0 and s == 0`, which is its definition rather than a pushforward. The oracle does better by evaluating the norm on the singleton (`independent_oracle.py:291-293`).
- **Fix:** return the search results directly, and compute the mass from the projected point.

## Confirmed strengths

### Part I
- **Tetrahedron:** every three triples share a point, all four do not, and τ=2.
- **Pair-cover lemma:** there are at most seven covers, and seven forces exactly the three stated triples, including on larger ground sets.
- **τ=1:** at most one vertex is high.
- **τ=2:** for n ≥ 8, at most two vertices outside the cover are high, so at most four overall. The bound 3n−8 is sharp, and saturation is never assumed.
- **τ=3:** degree is at most 7 and size at most 10. At n=8 a high vertex forces 30 incidences, below the 35 needed. For n ≥ 9, 7 < n−1.
- **Threshold:** n ≥ 8 is sharp, because all triples on five points give degree 6 > n−2 for n=5, 6, 7. The n=3 and n=4 remarks are correct.

### Part II
- **Five-centre example:** all ten distances strictly increase. The ranks are 1, 3, 4 and both determinants are 128.
- **Why three residual dimensions:** the minimum is j−r = 4−1 = 3, and both directions of that proof are sound.
- **Wall:** the projected space is {0}, so the radial pushforward is δ₀ and has no density. The volume coefficients 1, 3, 3, 1 and ω₆ = π³/6 are correct.
- **Ownership:** the full coefficient table is correct, the cyclic sum is −16Δ², and Φ_{ij|l} = −16Δ²λ_l when the centres are noncollinear.
- **Collinear guard:** it is necessary. Both the inconsistent example and the nonunique-weights example check out.

### Verification code (by reading)
- **Independence:** neither engine imports the other, and the algorithms differ. One uses bitmasks, elimination and sparse polynomials; the other uses frozensets, permutation determinants, polarization and maximal cliques. Only the guard and command-line structure is parallel.
- **Exactness:** I found no floats or approximations in the mathematical code.
- **Mutants:** all 32 run with `--pure-math` in a scratch directory before any certificate exists there, so a stored-digest kill is impossible. The harness requires exit 1 and the exact reason text.
- **Separation:** the 16 certificate tampers must exit 2. The 12 crashes, over 6 exception classes, are injected inside the guarded math call and must exit 3.
- **Root safety:** all four entrypoints `lstat` every path component before `.resolve()`, and all check for POSIX and Python 3.10 or later.
- **Line endings:** the bundle checker rejects any carriage return in any file, and a search found none in the snapshot.
- **Read-only use:** `--check` writes only to external scratch space and uses `-B`, so it should work on a read-only tree.
- **Prose:** there are no host paths. The only suspected internal tag is "C1" (P1-1).
