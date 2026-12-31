VERDICT: PASS_WITH_FIXES | P0:0 | P1:0 | P2:2

# Delta verification: Grothendieck bridge and exceptional Jordan geometry

All 7 prior items meet their closure criteria. I found no regression and no mathematical error. Two new P2 items remain: one on how prose coverage is described, one on citation provenance. Neither affects a theorem, a certificate or a calculation.

## Closure table

| Item | Status | Deciding evidence |
|---|---|---|
| P1-1 facets and cone | CLOSED | Both routes enumerate all 196608 facets. Every halving and hardcoding attack failed under a fresh `--write`. |
| P1-2 table-only Theorem 5 | CLOSED | Both inverses take only `table`. They agreed on 60 fresh random triples, 25 of them with `h = 0`. |
| P1-3 prose bindings and mutants | CLOSED, residual in P2-A | All requested resealed edits failed with a `prose.*` tag. 212/212 mutants killed. |
| P2-1 identifiers and scanner | CLOSED | None found in the shipped files. A host path injected into each of the 8 files was caught 8/8. |
| P2-2 reproduction command | CLOSED | Full command in both files. Both variables are named on failure. |
| P2-3 citations and novelty tags | CLOSED, residual in P2-B | Both citations present in both documents. Tags scoped. |
| P2-4 tautological checks | CLOSED | Prior ones gone. No constant-only check, no dead function. |

## Open findings

### P2-A. Prose coverage is narrower than the report says
`STUDY_REPORT.md` says the verifier "compares numerical claims and selected logical clauses in both documents with live calculations". Only the clauses are qualified as "selected".

I incremented each numeral in turn and ran the live binder:

| Document | Numerals | Bound | Unbound |
|---|---|---|---|
| `MANUSCRIPT.md` | 885 | 130 | 755 |
| `STUDY_REPORT.md` | 125 | 64 | 61 |

Most unbound numerals are structural (indices, exponents, theorem numbers), but some are substantive results. These false edits, once resealed, **passed** a complete `run_r4.py --write --jobs 2`:

- **Manuscript, 8 edits in one copy:**
  - Smith list `(1,1,2,4,12)` to `(1,1,2,4,24)`
  - `C_8` list `(1,1,1,1,2,2,4,8)` to `(1,1,1,1,2,2,2,8)`
  - spectrum multiplicities `45, 20` to `44, 21`
  - 8 curve points to 9
  - power traces `-2,-6,22` to `-2,-6,23`
  - Chern degree 60 to 72
  - 12 differing positions to 13
  - values `-4,0` to `-5,0`
- **Study report, 2 edits in one copy:** 8 points to 9, and 12 places to 13.

This is P2 because the shipped values are correct, nearly all of them are already certified in the JSON, an unsealed edit still fails the digest check, and the report disclaims "unparsed prose".

**Fix:** bind these values (most have live fields: `sym4`, `cyc8`, `spectrum`, `count`, `adams`, `degree`, `differences`, `ordinary`), or write "selected numerical claims".

### P2-B. The provenance of Theorem 5's question is misattributed
- The manuscript says the inverse-Lefschetz question "originates in" #523. The report says it was "posed in" #523 and "revisited in" #531.
- I read the live GitHub thread. #523 is an open **issue** on sharp vector bounds and invariant reduction. Neither its body nor its two comments mention the inverse Lefschetz map or the table question.
- The question is stated in #531's follow-up list, which files it under the label `math0#523`.
- The links use `/pull/523`. GitHub redirects this to `/issues/523`, so they work, but the type is wrong.

**Fix:** say that #531 formulates the question as a follow-up to issue #523, and link `/issues/523`.

## 1. Custody and replay

- `SHA256SUMS.txt`: 8/8 OK before and after testing. The manifest's own hash did not change.
- Certificate SHA-256 is `e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909`, as required.
- `run_r4.py --check --jobs 2` exited 0 in 73 s: `total=143 independent=PASS`, `mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0`, `PYCACHE=0`, `R4 CHECK PASS files=8`.
- An unmodified copy run with `--write` reproduced the receipt and manifest byte for byte.
- My own AST scan of the 4 scripts found 0 `assert` statements and 0 float or complex literals.
- For runtime floats, I instrumented every `+ - * / **` expression in both arithmetic modules to abort on a float or complex result. The full replay passed, with about 6.4 million checked operations in the primary module alone.

## 2. Prior P1 items

### P1-1
- **Primary:** loops over 3 x 65536 sign masks and evaluates all 51 rays on each. It requires a minimum of 0, 34 tight rays and 65536 distinct evaluation vectors per family. Rank 26 is checked on 8 masks per family.
- **Independent:** a separate Gray-code walk with packed evaluations over rays it builds itself. Rank 26 is checked on 9 facets per family.
- **Membership:** both test interior, boundary and exterior points using explicit ray weights and compare with the facet minima.
- **My own enumeration:** 196608 facets, all nonnegative on the 51 rays, 34 tight each. The ray set is invariant under all 24 slot sign changes, so rank 26 on one facet per family gives rank 26 on every facet.
- **51 versus 723:** clearly separated in both documents. I counted 240 minimal vectors of E8, which gives 3 + 720 = 723. In the binder the 240 is a literal, not a derived value.

| Attack (fresh `--write`) | Result |
|---|---|
| Primary loop halved, certificate halved | FAIL `facet coverage` |
| Independent loop halved, certificate halved | FAIL `cone.facets` |
| Both loops and certificate halved | FAIL `facet coverage` |
| As above, with prose changed to 98304 and resealed | FAIL `facet coverage` |
| Primary and certificate halved, prose resealed, coverage check weakened | FAIL `facet membership` |
| As above, independent loop halved too | FAIL `facet membership` |
| Primary loop visits duplicate facets | FAIL `facet coverage` |
| Primary loop skipped, count hardcoded to 196608 | FAIL `facet membership` |
| Independent loop halved, count hardcoded | FAIL `independent.inequalities` |

### P1-2
- `recovered(table)` and `reconstruct(table)` have no other argument. Each recovers the eigenvalues, the diagonal of `B`, the slot lengths and the real triple product from the table before solving the two systems.
- **Cross-route test:** 60 random triples, rotated by rational orthogonal conjugation and octonion triality. Each route inverted the table produced by the other, and both equalled the directly computed `Q_8^2`. 35 were nonzero and 25 were zero. All 25 zero cases had `h = 0`.
- **Built-in tests:** both modules cover all 6 eigenvalue orders, 6 repeated-root spectra, 5 missing-slot patterns and degenerate transverse volumes. Singular cases return 0 before any division by `h`.
- **Four readings:** `033, 036, 066, 333` recover 16 in both routes.
- **Sign ambiguity:** the two collision triples have identical 84-entry tables with `Q_8 = +4` and `-4`.
- **Limit, disclosed by the authors:** the executable tests need rationally split pencils and rational normal coordinates. The general real case rests on the written proof.

### P1-3
- `compare` calls `bind` before the digest loop, so prose failures are attributed to content and not to a hash.
- The suite has 181 cached faults and 31 fresh `--write` faults: 16 in the primary module, 7 in the independent module and 8 resealed prose edits. A kill requires the exact expected diagnostic. Tracebacks are not credited.

Each of these resealed edits failed under a fresh `run_r4.py --write --jobs 2`, in both documents:

| Edit | Tag |
|---|---|
| `-512` to `-521` | `determinants` |
| `-8192` to `-8129` | `determinants` |
| `630` to `640` | `margin` |
| `51` to `53` (all occurrences) | `cone` |
| `51=3+48` to `53=3+48` | `lattice` |
| `=723` to `=733` | `order` |
| 240 units to 24 | `order` |
| 150 to 151 | `length` |
| `h = 0` rule deleted | `singular` |

Deleting the manuscript's "does not determine the sign" clause, or the report's "including h = 0" clause, also failed (`conclusion`).

## 3. Prior P2 items

- **P2-1:** I found no account name, email, host path or private identifier. The only GitHub references are to the public Foundation-0 repositories. *Note, not counted:* the scanner has no rule for account names. A resealed copy with an invented `github.com/<user>/...` link passed `--write`, so that part of cleanliness still relies on review.
- **P2-2:** the full command is in `STUDY_REPORT.md` and in `reproduce_command` in the receipt. Running with neither variable, or with only the first, gives `FAIL CPU environment requires CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.
- **P2-3:** #523 and #531 are cited beside Theorem 5 in the manuscript and beside the tag definitions in the report. `N1_prov` is defined as a candidate contribution with no priority claim. Standard facts are tagged `N0`, and mixed rows are split.
- **P2-4:** `gcd(6, 0) == 6` is gone. The index now comes from the image of the source lattice. Ray checks now test the adjoint, primitivity and the trace gate, and the ray identity is checked by an actual congruence count on a non-coordinate line. I did not have the earlier version to compare against. I found no new vacuous check.

## Method and limits

- CPU only. The snapshot was not modified. All perturbations ran on copies in `/tmp/audit_groth_delta/`, which was deleted before this file was written.
- The GitHub lookups for P2-B were read-only.
- This was a delta review. I did not re-derive the proofs of Theorems 1 to 6, which the prior full review covered.
