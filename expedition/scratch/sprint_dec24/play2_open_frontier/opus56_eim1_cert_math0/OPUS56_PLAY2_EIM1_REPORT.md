# Play 2, EIM-1 certification: final report

**Result:** complete and sealed in `deliverable/`. Nothing was committed, pushed or posted.

## Checks
| Check | Result |
|---|---|
| Lean | 29 modules, 661 theorems (helpers included), Lean 4.37.1, Init only |
| `lake build --wfail` (guarded, clean copy) | RC=0, 63 jobs |
| `leanchecker --fresh` (guarded) | RC=0 on all 30 targets (29 modules and the root) |
| Python, modes `-I -B`, `-I -O -B`, `-I -B -W error` | RC=0 in each, byte-identical output, 24 checks, about 25 s |
| Tamper test | 50 of 50 damaged claims refuted |
| Python output hash | `12c3e9a5d9e1d42d2bb413da63a913911a9f34c0e7bd4ee27aa72bb48468b285` |
| apros `--dupes --strict` | 0/0 on post, README and PR body |
| `math0` blog builder tests, with the new post | 36 of 36 |
| `SHA256SUMS` | 39 of 39 OK; no `.lake`, caches, host paths, em dashes or internal IDs |

Axiom audit (`deliverable/axiom_audit.txt`):
`[]` 260 theorems, `[propext]` 352, `[Quot.sound, propext]` 49. No `sorryAx`, `ofReduceBool`, `Classical.choice` or declared axiom.

## Main result
`period_law`: for every m >= 1, every p/q in lowest terms and every age n >= 1, the clock is home exactly when q divides
gcd(U_n, U_(n-1) - 1). The live post listed this as open question 1 (Lean had only m = 1, q <= 40). The proof uses no reals.

All brief items are proved, with one limit: for Q1, Lean has the 26/27 failure (8 digits, 4 letters) and 27 as the first failing
denominator. The twenty-digit bracket of gamma_3 is checked by the Python search (depth 161), not by Lean.

## The 39 missing items
- **The baseline is out of date.** #341 has merged since the audit, and the live post now states these items in prose.
  What was missing was proof: the post said its program and proofs were not published.
- **Certification is 39 -> 3 with no Lean proof, not 39 -> 0:**
  - 22 have their core statement in Lean.
  - 14 are partly in Lean. The rest is named item by item (for example the kappa limit and the Kraft step).
  - 3 have none: E24 (Lambert-W) and E35 (variance bounds) need real analysis; E69 is a permutation test on archive data.
- Per-item table: `work/ITEM_ACCOUNTING.md`.

## Findings along the way
- The exact mean of the two-level code is 9,689.81 bits. The audit's 9,687.36 came from sampling.
- With all voices in step at p = 6/25, eight places is the dearest of 1, 2, 4, 8, 16 and 32.

## Where it should go
- **Branch:** `study/eim1-exact-certificates`, from `main`.
- **Study:** `studies/eim1-exact-certificates/` gets `lean/`, `verify/`, `README.md`, `axiom_audit.txt`, `SHA256SUMS`.
- **Post:** `math0_post05_upgrade.md` replaces `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`.
- Regenerate `SHA256SUMS` there, because the post and `PR_BODY.md` will not be in the study folder.
- Compare `main` with f194310 first. The post was edited from that commit.

| Open PR | Effect |
|---|---|
| #325 | Overlapping theorems on blocks, unequal letters, batches and bursts; no shared files |
| #351, #358 | Edit the same post; the text merges cleanly |
| #359 | One conflict: both add the p = 6/25 example. Keep one paragraph |
| #348, #387 | Related studies (timed dials, golden return grids) |

## Limits
No person has reviewed the proofs. Novelty is not claimed. The Python program covers most of the Lean subjects, not all of them.
