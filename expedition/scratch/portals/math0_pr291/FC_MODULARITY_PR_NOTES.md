# PR draft — fix(Wikipedia/ModularityConjecture): use cusp width one and intrinsic coefficients

**Local preparation. Submission is blocked by existing open PRs.** Both [#10567](https://github.com/google-deepmind/formal-conjectures/pull/10567) and [#5519](https://github.com/google-deepmind/formal-conjectures/pull/5519) touch `FormalConjectures/Wikipedia/ModularityConjecture.lean` and implement the width-one correction. The review on #5519 also identifies the denominator issue. The additional arithmetic change could be discussed with the existing contributors or reconsidered against the merged statement. Credit for the existing width-one correction and refutation belongs with the already-open PRs.

The locally committed branch is `fix/modularity-conjecture-qexpansion-width-one`, based on `e688457d92e4b8e29c5b1d9929df72c01d00191a` (Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`). Commit `f9eea086bb17b66c5168012dfdf1b8b2ad4aaeb5`. The separate upstream reproducer is [fc_live_refutation_repro.lean](fc_live_refutation_repro.lean).

## Upstream reconnaissance

Read-only open issue and PR searches on 2026-12-20 (title, body and comments):

| Query | Open issues | Open PRs |
| --- | --- | --- |
| `ModularityConjecture` | #3596 (docstrings) | #10567, #5519 |
| `qExpansion` | none | #10567, #5519 |
| `HasseWeil` | #10277 (BSD variant), #8549 (type audit) | #9714 (BSD statement) |
| `"modularity conjecture"` | #167 (original formalisation request), #3596 | #5519 |
| `ratRed`, `"WeierstrassCurve.ap"` | none | none |

The existing width-one PR #10567 supersedes #5519. PR #5519 contains a direct Lean refutation and a reviewer suggestion to correct the `ratRed` docstring. Both are open. The Hasse–Weil matches concern other statements. The open-pull-request API reported 1,554 open PRs at the initial check, above the supplied preflight script’s enumeration limit of 1,000.

## Contribution conventions

- [CONTRIBUTING.md](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/CONTRIBUTING.md) expressly welcomes fixes to misformalisations. It requires the Google CLA, an issue if one does not already exist, source references, compilation and review. Actual CLA status is unverified.
- The file uses the existing Apache 2.0 copyright header, `module`, `public import FormalConjecturesUtil`, `@[expose] public section`, the `ModularityConjecture` namespace, and `@[category research solved, AMS 11]` on the theorem. The problem is a solved mathematical theorem and the statement repository permits the proof placeholder. `lakefile.toml` disables `warn.sorry` for problem files and enables the style, AMS, category, docstring and import linters.
- The recent upstream commit style is `fix(Wikipedia/Name): description`. The scoped build follows `AGENTS.md` (`lake --wfail build <module>`). A full local build of all problem files is outside the repository's instructions for a single problem-file change.
- [PROOFS.md](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/PROOFS.md) and CONTRIBUTING.md allow short, useful proofs and counterexamples (roughly 25–50 lines). Longer proofs should be hosted externally and cited via `@[formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=..."]` for a solved research theorem. An external Lean repository is eligible, subject to statement equivalence, reproducible axiom checks and an accepted Palomar entry. The rational Hasse–Weil theorem `HasseWeil.exists_hasAnalyticContinuation_rat` is already `research solved`; any long proof contribution should follow that path. A proof of a general number-field statement would be a separate result. No external proof link is proposed in this patch.
- CONTRIBUTING.md adopts [Mathlib's AI usage conventions](https://mathlib.org/contribute/index.html). This material is AI-assisted and prepared for review. The submitter should write the visible issue and PR in their own words, disclose the actual tools and their roles, and place retained AI-generated prose below the divider in a collapsed section. A human review and comprehension check remain pending, including the CLA.

---

<details>
<summary>AI-assisted technical draft for review</summary>

## Change

`modularFormAn` currently expands in $e^{2\pi i\tau/N}$, although $\Gamma_0(N)$ has strict width one at infinity. At $N>1$ this makes the coefficient at index one vanish; at $N=1$ there are no nonzero weight-two cusp forms. Hence the present `modularityConjecture` cannot hold for any elliptic curve. Use `qExpansion 1` and check that the resulting coefficients reconstruct the cusp form in the width-one expansion.

The arithmetic comparison can also use Mathlib's `E.LFunction p`. The existing `ap` counts points on the reduction of the supplied Weierstrass equation, so its value at a prime can change under a rational variable change, even among integral equations. `WeierstrassCurve.LFunction` instead forms the Euler product from local minimal models, including its good-reduction Frobenius coefficients. It is the arithmetic function underlying `E.LSeries` in Hasse–Weil. Keeping the comparison at primes away from the unspecified modular level preserves the scope of the stated modularity consequence.

The raw `ap` definition remains available for Sato–Tate, whose limiting distribution is unaffected by finitely many exceptional primes. Its documentation describes its range of validity. The L-function’s isomorphism invariance is the mathematical justification for using that API. The formal checks here establish the coefficient expansion test and compilation. The theorem retains its existing `sorry`.

## Diff and verification

One file, 17 insertions and 10 deletions. The change updates the module description, replaces `qExpansion N` with `qExpansion 1`, adds `modularFormAn_hasSum` as a `category test` theorem, corrects the `ratRed` and `ap` docstrings, and replaces `E.ap p` with `E.LFunction p` in `modularityConjecture`. The solved theorem's AMS and category tags and proof placeholder are preserved.

- Baseline `lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture` passed (9,217 jobs, zero warnings). The separately saved reproducer proved the negation of the actual upstream proposition and the arithmetic checks with only `[propext, Classical.choice, Quot.sound]`.
- Patched `lake --wfail build FormalConjectures.Wikipedia.ModularityConjecture FormalConjectures.Wikipedia.SatoTateConjecture` passed (9,218 jobs, zero warnings). It ran the configured Lean style linters.
- Plain `lake build FormalConjectures.Wikipedia.ModularityConjecture` also passed (9,217 jobs). The test `modularFormAn_hasSum` depends only on `[propext, Classical.choice, Quot.sound]`.
- `lake --wfail test` passed (9,228 jobs). The CI build wrapper running `lake --wfail build FormalConjecturesForMathlib FormalConjecturesUtil` passed (9,223 jobs). Both completed with zero warnings.
- The pinned workflow linter (`actionlint` v1.7.7, verified archive checksum), copyright checker (2,648 tracked Lean files), and Python tests (48 script tests and 6 site tests) passed. `git diff --check` passed. The full problem-library and documentation publishing workflows were outside the single-file local build scope prescribed by AGENTS.md.
- The requested preflight returned `{"details": ["open PR list incomplete or too large"], "exit_code": 1, "verdict": "FAIL_ERROR"}`. Direct, paginated file-list checks at 08:08 UTC confirmed that both open PRs #10567 and #5519 touch the same file. Main was still `e688457d92e4b8e29c5b1d9929df72c01d00191a`. Submission remains blocked by these confirmed collisions.

</details>
