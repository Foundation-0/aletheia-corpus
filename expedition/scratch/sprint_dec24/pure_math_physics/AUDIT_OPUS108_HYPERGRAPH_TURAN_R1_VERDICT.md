# Independent audit: 3-graph bounds bundle

## Verdict in brief

I found no mathematical error. The finite bound, the 1/3 density, C₅⁽³⁾-freeness and the 2√3−3 recursive optimum all hold on re-derivation. Five P1 issues should be fixed before release: four in the verification tooling, wording and labels, and one in the citations.

**This was a static audit.** I had file-reading and search tools but no local shell, so I ran none of the bundle's programs. The following are not reproduced:
- the eight SHA-256 digests and the receipt's stdout digest
- run times
- `-O` behaviour and three-mode stdout parity
- a clean run under `0444/0555` permissions

A hosted sandbox was available, but I did not upload the bundle to it. I read all 9 files, changed nothing, and found exactly the 9 expected files and no CR bytes.

## What I checked and found sound

**Part I**
- The local codegree bound (n−3)+3 = n, the double count, the Lagrange identity and the floor are all correct.
- Equality at n = 3–6 and the table moments are correct. All 11 permitted four-vertex patterns match the certificate.
- The flag example values are correct: 𝒬 = −1 and slack 3/2.

**Part II**
- The freeness argument is sound for any integer part sizes.
- The square identity, uniqueness of the optimum, the varying-weight bound, the Pell recurrence and the error estimates are correct.
- All 7 explicit edge counts and the 1,331-vertex count (182,126,756) match by hand.
- The formula in your checklist simplifies to 1−x. The manuscript's denominator, 1−y³, is the correct one.

**Code**
- **Oracle:** it imports nothing from the primary verifier, and its algorithms differ in substance.
- **Exactness:** all shipped arithmetic is `int` or `Fraction`.
- **Mutations:** I traced all 52, and each reaches its expected `MATH-REJECT` reason in pure-math mode.
- **Crash accounting:** `crash_as_kill` is a real check. A looser `is_kill` that accepted crashes would make it 24, and the bundle check would fail.
- **Control counts:** 77 AST and 54 guard controls match the code.
- **Paths and manifest:** all four entry points do an `lstat` walk and check temp-directory containment. CRLF and digest-mismatch controls are present.
- **Denylist:** it contains no private labels.

## P0

None.

## P1

**P1-1. The exactness scanner accepts code that produces floats.**
- `verify_bundle.py:70` allows `Pow` with no limit on the exponent, and `pow` is missing from `BLOCKED` (`verify_bundle.py:59-63`). Both `2 ** -1` and `pow(2, -1)` pass and return `0.5`.
- Module attributes are checked only one level deep (`verify_bundle.py:199-201`), and `os.path` is allowed (`:43`). So `os.path.os.sys.modules["operator"].truediv(1, 2)` also passes.
- None of the 77 negative controls (`verify_bundle.py:232-264`) covers these cases.
- The shipped sources do not use these routes, so current results are unaffected.
- *Fix:* block `pow`, restrict exponents, reject chained access through modules, and add controls for each.

**P1-2. Several mutation pairs do not contain the same mathematical error.** `mutate_hypergraph_bounds.py:18` claims only the "same mathematical mechanism", which falls short of your criterion.

| Lines | Primary mutant | Oracle mutant |
|---|---|---|
| 20-22 | Rejects valid two-edge sets | Accepts forbidden three-edge sets (the opposite error) |
| 43-45 | Flips the sign of r² | Swaps the exponent rule |
| 54-58 | Builds triples inside B with repeated vertices | Builds a true ABB pattern |
| 63-65 | Corrupts the recurrence | Selects the upper convergents |
| 91-93 | Allows any two unequal triples | Uses the same triple twice |

- The primary mutant at lines 54-58 dies only because B has one vertex at n = 5, which leaves no edges.
- *Fix:* align these five pairs, or relabel them as related but different faults.

**P1-3. Timeouts are tight, unlabelled and uncaught.**
- `verify_bundle.py:313` gives the whole mutation suite 15 seconds. That suite starts 114 child processes, four at a time, and each may take up to 12 seconds (`mutate_hypergraph_bounds.py:206`, `:323`).
- A slow or low-core machine could therefore fail a valid bundle. I could not measure the actual margin.
- `TimeoutExpired` is not caught at `verify_bundle.py:482`, so the user sees a traceback and exit code 1. No `TIMEOUT` label exists anywhere.
- Killing the suite can also leave its temporary directory behind.
- *Fix:* give the suite its own larger limit, and add a distinct label and exit code.

**P1-4. An internal label appears in public prose.** `README.md:3` opens with "This Foundation-0/math0 study". Remove it.

**P1-5. Key attributions cannot be checked from the citations given.**
- `MANUSCRIPT.md:83` credits de Caen and Frankl–Füredi only through a link to a different, 2026 paper. No title, journal or DOI is given for either.
- `MANUSCRIPT.md:83`, `:85` and `:165` link to `hexagonmath.org`, a host I do not recognise, using arXiv-style identifiers. Line 165 also uses `arxiv.org` directly.
- I could not confirm the November and December 2026 results. I am not saying they are wrong.
- *Fix:* cite the original papers directly and use one canonical host.

## P2

1. **Failure labels merge at the top level.** `verify_bundle.py:407-414` and `:482-485` report a child's math or certificate failure as `GUARD-REJECT` with exit code 4. The README does not document the exit codes.
2. **"Stronger" is too broad.** `MANUSCRIPT.md:85` calls (n³−n)/21 a stronger finite bound. Before flooring it is weaker for n = 3, 4, 5, equal at n = 6, and stronger only from n = 7. After flooring, the first improvement is at n = 9.
3. **Constants appear without explanation.** These are the "specified rational flag bound" (`MANUSCRIPT.md:46-50`) and "a previous rational weight" (`MANUSCRIPT.md:153`), which is actually the tenth convergent weight. Code names carry the same history: `old_bound` (`verify_hypergraph_bounds.py:321`), `historical` and "archived weight" (`independent_oracle.py:375`, `:382`).
4. **The oracle hardcodes one side of the square identity.** `independent_oracle.py:216` types in the left-hand coefficients. Only the primary derives them from L(y).
5. **One primary check is always true.** `verify_hypergraph_bounds.py:161-162` defines the slack, then checks the same equation rearranged. Compare it with 3/2, as the oracle does.
6. **One math-stage crash never reaches the math stage.** `mutate_hypergraph_bounds.py:279-280` makes the file uncompilable for `SyntaxError`. Only five of the six classes are tested there at run time.
7. **The engines decode certificates differently.** `verify_hypergraph_bounds.py:58` accepts a UTF-8 BOM or UTF-16, while `independent_oracle.py:77` rejects them.
8. **Temp-directory fallback stops too early.** If `/dev/shm` is a symlink or unwritable, `verify_bundle.py:110-117` and `mutate_hypergraph_bounds.py:185-192` fail instead of trying `/tmp`.
9. **Receipt theorem entries are fixed strings.** `verify_bundle.py:429-436` writes them without deriving them. Label them as manuscript claims, not machine-verified results.
10. **`-O` parity is inherited, not tested.** `verify_bundle.py:309` and `mutate_hypergraph_bounds.py:202` pass the flag on, but a normal run never starts an `-O` child or compares output.
11. **The literature context has gaps.** `MANUSCRIPT.md:83` omits Mubayi's improvement below 1/3 (from my recall, not looked up). `MANUSCRIPT.md:161` names Mubayi, Pikhurko and Sudakov without a citation.
12. **Symbols are reused.** In `MANUSCRIPT.md`, `h` is a graph size (`:73`) and a depth (`:104`), `v` is a vector (`:75`) and a denominator (`:136`), and `p,q` are pair indices (`:37`) and convergents (`:129`).

VERDICT: PASS_WITH_FIXES | P0:0 | P1:5 | P2:12
