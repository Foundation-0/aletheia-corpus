VERDICT: PASS

Static read-only audit of `feat/fermat-catalan-beal-from-abc` at local HEAD `7082116683d4612b81ad74fc9e6e2a6f3cdee193`,
one commit on `origin/main` `696b1189bef69016b9ea711fa068979f635f58c8`. Nothing modified, nothing pushed.

## Blocking issues

None.

## Verified

* Diff is exactly 4 added files (454 lines): `AbcConjecture.lean`, `FermatCatalanBealFromAbc.lean`, two `graph/references/*.bib`.
  No `docs/references.bib` (absent on main), no generated graph, links or taxonomy files touched.
* Byte identity: `AbcConjecture.lean` (d7dc2b8d...), `granville2002abc.bib` (d4133b08...), `chan2023powerful.bib` (b2e1c9a4...)
  match by `cmp` and `sha256sum` in working trees and committed HEADs of `atlas-clean-59229` and `atlas-wt-59231`.
* `AbcConjecture` body (AbcConjecture.lean:68-70) is token-for-token the `abc_conjecture` statement in
  `WantedExt/NumberTheory/AbcConjectureWanted.lean:37-39`. Neither module imports `WantedExt`; both theorems take it as `habc`.
* `AbcConjecture.finite_le` matches the hypothesis of `goormaghtigh_primes_finite_of_abc` (GoormaghtighPrimes.lean:193-195).
* No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern` in either module.
* Math: 41/42 max at (2,3,7) is correct; d = 1 - (41/42)(85/84) = 43/3528 > 0, so c^k <= K^(1/d); all three
  components bounded. Beal: FLT3 removes (3,3,3), sum <= 1/3+1/3+1/4 = 11/12, subset of the Fermat-Catalan set.
  Set is nonempty (1^7 + 2^3 = 3^2), so not vacuous. Ordered triples of powers, gcd(a,b)=1, counterexamples allowed: all stated.
* Docstrings match code: rad(0)=1 convention, gcd(A,B)=1 vs no common prime (equivalent under the equation),
  "derived here" on the unequal-exponent argument, no 1/12 Beal estimate anywhere.
* Pinned Formal Conjectures locators fetched at 052e4108: ABC.lean 63-65 (`abc`), FermatCatalanConjecture.lean 37-49
  (`FermatCatalanSet'`, `FermatCatalanSet`, `fermatCatalanConjecture`), BealConjecture.lean 30-32 (`bealConjecture`). All exact.
* Graph/Place: `Graph: new` precedes two plain-line `Place:` lines (draft lines 12-16), per working.md:38-49.
  Field exists in `graph/taxonomy.json`; topics match `AbcConjectureWanted.json` ("abc conjecture") and
  `GeneralizedFermatExponents.json` ("Generalized Fermat equation"). The `AbcConjecture` Place line is identical in the
  59229, 59231 and 59233 drafts. No planned page states Fermat-Catalan or Beal finiteness (graph grep hits are unrelated).
* `scripts/graph/fragments.py check --base origin/main`: 0 problems (checkout and `--rev HEAD`).
* `scripts/checks/check_public_references.py` on the commit range with draft body and reply as metadata: 0 findings each.
* Draft hygiene: 0 em dashes, 0 CLA mentions, 0 internal IDs, 0 `/home/` paths; has both PR body and review reply.
  Commit author and committer are the contributor; commit message has 0 em dashes.

## Non-blocking notes

1. DRAFT_ATLAS_59233_REPLY.md:39: stray blank line splits the Checks bullets into a loose list; delete it.
2. DRAFT_ATLAS_59233_REPLY.md:1: drop the `## Proposed PR body` wrapper heading when pasting, so the body starts at `## Summary`.
3. I did not rerun `lake build` or `#print axioms`; the build and axiom claims in the draft rest on the fixer's logs.
4. The live PR is still at the old head (CONFLICTING, public-references CANCELLED). After the force push, confirm CI reruns green
   before posting the reply.
5. Three PRs add the same `AbcConjecture.lean`; after the first merges, the others must rebase so those files drop out of their diffs.
   The duplicated `Place:` line is harmless, since only the PR that brings the module in is read.
