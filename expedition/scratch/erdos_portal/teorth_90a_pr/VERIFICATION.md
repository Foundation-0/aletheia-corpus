# Verification of the proposed 90a upper bound

The two calculations excluded minimum modulus 13082. The proposed provisional upper bound is **13081**, a gain of 17 over 13098. The lower bound remains 48. The checks below were automated on the submitter’s side. The author’s review of the argument, references and submission is pending.

## Review files and provenance

| Item | Revision or outcome |
| --- | --- |
| [Upstream at the comparison](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/90a.md) | 42 (48\*) and 13999 (13098\*) |
| [Proof and verifiers](https://github.com/Foundation-0/math0/tree/294c8ffe1aa0f28273e8b3b142148710b0cdf4ae/teorth_c90a) | [Foundation-0/math0#179](https://github.com/Foundation-0/math0/pull/179), all 25 files under `teorth_c90a/` |
| [Fork branch](https://github.com/ahrazzle/optimizationproblems/tree/90a-bound-improvement) | `cf2e23fa776cb5dc07e380c939e4bbf90bcad3b0`, two commits on `965c866653906f1a4bf5373ff30e21528bca0b3c`; the second only moved the math0 pin from `d006272` to `294c8ff` |
| `diff.patch` | Applied to an archive of that base. The three resulting files matched the branch byte for byte. |
| `body.md` | Proposed upstream submission text, including AI disclosure. No upstream PR was opened. |

The first `gh pr list --repo teorth/optimizationproblems --state open --search "90a"` returned no matches. A separate file scan found no open PR changing `constants/90a.md`. The check was repeated before preparing the branch. The only edits were the 90a README cell, the description, row and citation on the constant page, and the first progress entry. All earlier rows stayed in place. `git diff --check` passed. The output of `python3 -B scripts/check_pages.py` on the branch matched the output on upstream `main` at `49382f8`, with zero errors, one existing W6 warning for 13a and three existing notes for 104a, 106a and 36b. On 18 December 2026 the open-PR scan was repeated after the pin update and again found no open PR changing `constants/90a.md`. Upstream `main` had moved ten commits past `965c866`, and `diff.patch` no longer applies cleanly to `progress.md` there. The branch will need a rebase before submission.

## Upper estimate

[Wright’s one-prime replay](https://github.com/d3lefts/d3lefts/tree/2652e8d15945e2c2caf46db946866679b7b11fd7/research/optimization/2026-12-16-replays/90a) reproduced the exclusion of 13099 using [Sonny’s pinned inputs](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/tree/1114c5b51b0cd78d1145a5005fed5047445457e1). Both source manifests passed. The parameter file had SHA-256 `5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707`.

The [new proof](https://github.com/Foundation-0/math0/blob/294c8ffe1aa0f28273e8b3b142148710b0cdf4ae/teorth_c90a/PROOF.md) keeps $K=13100$ throughout the parent calculation. It charges the possible 13090 class outside the initial conditioning, changes the Bellman input at seventeen different primes and takes the two savings from different terms of the parent estimate. Each implementation read the individual directed dyadics. The new integer and rational calculations shared no implementation code.

| Quantity | MPFR inputs and integer floors | Arb inputs and independent rational check |
| --- | --- | --- |
| Extra smooth integers | 3,745,563 | 3,745,563 |
| Lower bound on the divisor credit | 0.000088465440535088 | 0.000088465440535088594512735069 |
| Upper multiplier on the tail | 0.218636568 | 0.216766 |
| Upper cost for eighteen moduli | 0.000335173961669 | 0.000335173961668025437917052548 |
| Lower bound on the final margin | 0.000003855460398 | 0.000004180545626352 |
| Printed $L_{\rm tail}^+$ minus recomputed cubic majorant | $198\cdot2^{-256}$ | $297\cdot2^{-256}$ |

The extra divisor term uses only primes through $13100/16$ and integers above $10^{10}$, outside the earlier enumeration for those primes. The two bounds on the cubic multiplier used a symmetric sum inequality and a separate convolution of 32 coefficients. The omitted mass in the latter received full cost. The second-moment sum used a separate upper bound of $1/50000000$ beyond $10^7$ before backward propagation. The relevant lower estimate on the $j$th prime is [Dusart, Proposition 6.7](https://arxiv.org/pdf/1002.0442#page=8). In that version Proposition 6.6, cited in the earlier calculation, is an upper estimate.

A blinded referee report on `d006272` found no critical gap and listed five minor fixes. All five were applied in `294c8ff`:

1. Both checks now recompute the cubic moment and require the printed tail endpoint to dominate the cubic majorant.
2. The assertions now enforce the exact constants stated in the proof.
3. The convexity comparison is expanded into a lemma.
4. The proof states explicitly that the parent $G$ bound gives zero weight to $n>10^{10}$ at the 130 primes it shares with the divisor credit.
5. `tilt.py` checks the block size.

A preliminary implementation charged the largest prime twice for some composite moduli. The cost test rejected that run. Restricting the additional factors to the cofactor $n/p$ as required by equation (3) corrected it. The final eighteen costs agreed after rounding upward to $10^{-15}$.

## Lower bound and repair attempts

Both implementations checked the [Zhao–Bi data at `46a5ade`](https://github.com/Naszt/covering-system-papers/tree/46a5adeb6056beb03b9e2d354ee0f158590237b9/verifier/lean48). One rebuilt the missed-point formula and matched every clause. The other interpreted its clauses on a quotient of the prime digit trees, recursively checking 19,404 contexts. Each checked all 656,991 reverse unit propagation steps of the same pinned proof, ending in the empty clause. They separately checked the exponent sets for distinctness, the unique least class and the 491 completion. These were direct integer checks of the construction and proof data. The Lean build was outside the replay.

| Invariant | Both checks |
| --- | --- |
| Nodes and outer tables | 18,849 and 70 |
| Body paths before expanding the arrows | 438,105,746,061,241,995 |
| Closing classes | 71,195 on 145 prefixes |
| Minimum | $22+48\mathbb Z$ |
| Duplicate moduli and uncovered LCM residues | 0 and 0 |
| LCM length | 369,537 bits |
| SHA-256 of the LCM, unsigned big-endian | `bdb784db884ccc98b5aa8ab7f713f6689cdbb806ed2725c34b7d1ab7c347127f` |

Deleting the least class exposed 1894. Two exact restrictions apply when every other class stays fixed.

* [Bounded repairs](https://github.com/Foundation-0/math0/blob/294c8ffe1aa0f28273e8b3b142148710b0cdf4ae/teorth_c90a/lower/OBSTRUCTION.md) require a new modulus of at least 249001. A distribution on 819 products of residue sets bounds the mass of all 3,951 available 491-smooth moduli through 249000 by $70822191691284/75499000000000$. Every larger prime can avoid all the additions involving it because $249000<499^2$.
* [Unrestricted exponents](https://github.com/Foundation-0/math0/blob/294c8ffe1aa0f28273e8b3b142148710b0cdf4ae/teorth_c90a/lower/LOWER.md) still do not suffice on the primes through 19 together with 491 and any five primes above 491. The available mass in that test was below $941/1000$.

Neither restriction rules out rearranging other branches or finding a new cover. The checks in [math0#166](https://github.com/Foundation-0/math0/pull/166) concern a two-dimensional exponent quotient. The [finite coverage tools](https://github.com/Foundation-0/math0/tree/3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a/projects/covering-min-modulus/tools) use a period bitmap and recursive splitting. The new checks instead track the full prime-power quotient using the compressed construction.

## Reproducibility

The [replay instructions](https://github.com/Foundation-0/math0/tree/294c8ffe1aa0f28273e8b3b142148710b0cdf4ae/teorth_c90a#reproduce-the-upper-bound) include the hashes, dependencies and commands. All 24 supporting files matched `SHA256SUMS`. With `PYCACHE=0` the combined driver obtained the same SHA-256 of standard output in all three modes.

| Mode | SHA-256 |
| --- | --- |
| `python3 -I -B` | `ea2355b48b15918b0501f7399f8cf098e445f092af5fd9c9c52044fae3a5eeb7` |
| `python3 -I -O -B` | `ea2355b48b15918b0501f7399f8cf098e445f092af5fd9c9c52044fae3a5eeb7` |
| `python3 -I -B -W error` | `ea2355b48b15918b0501f7399f8cf098e445f092af5fd9c9c52044fae3a5eeb7` |

The checks rejected 44 of 44 negative controls. The 20 lower controls included duplicate moduli, the failed minimum-49 test, the uncovered point after deletion, invalid arrows, a changed clause and invalid proof hints. The 24 upper controls covered:

- a changed distortion parameter;
- altered dyadic endpoints;
- invalid prime counts;
- an inadmissible tail;
- incomplete schedules, including a tilt block missing one prime;
- a printed tail endpoint lowered by one part in $10^9$;
- a raised distortion in the cubic moment;
- final terms that miss the stated constants. The new verification code used integers and exact fractions. The syntax scan found no floating-point literals, float calls or bare assertions. There was no bytecode cache. These counts apply to the new verification package. The earlier published calculations use directed MPFR and Arb intervals.

