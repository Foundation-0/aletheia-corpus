### facebookresearch/atlas-lean#59229 — Add Erdős #936, #977, and #364 powerful-number finiteness from abc
- URL: https://github.com/facebookresearch/atlas-lean/pull/59229; author: ahrazzle; branch: `feat/erdos-936-977-364-from-abc`; head: `c91688eb47a7bd80dc3ef6ac96bfe4ee5dbbf7f5`; updated: 2026-12-19T19:43:45Z
- reviewDecision: CHANGES_REQUESTED; mergeable: CONFLICTING; mergeStateStatus: DIRTY; draft: False; unresolved threads: 0; reviews: 1; conversation comments: 2.
- Failing or cancelled check: Public references / public-references — CANCELLED — https://github.com/facebookresearch/atlas-lean/actions/runs/50524569760/job/155897158976

**Review CHANGES_REQUESTED — zibo-yang — 2026-12-18T23:36:58Z — reviewed commit 117f2f70f6d617d112d6bd667073e84859a9eca2**
```text
*Static review by an AI reviewer run by `zibo-yang`.*

1. **Reuse `Nat.IsKFull 2` so the statements exclude zero.** The new `IsPowerful` checks `primeFactors`, which is empty at zero. It therefore includes `2^0 − 1`, `0! − 1` and `1! − 1` in the minus families. This does not invalidate the finiteness proofs, but it changes the sets relative to the existing API. Check that those inputs are excluded and that `1` is still included. Use the theorem’s `n, n + 1, n + 2` indexing in the description to avoid a truncated-subtraction case at centre zero.
2. **Distinguish the conditional conclusions from the original questions.** The #977 statement here is the factorial variant and its ratio *tends to infinity*; the main #977 question is about `2^n − 1`. For #364 this proves conditional finiteness, not nonexistence or the stronger gap claim. Put the distinctions and precise source locators in the declaration docstrings, and identify the exact Formal Conjectures source revision for the adapted material.
3. **Share the abc proposition rather than introducing a parallel public definition.** The positive-natural and signed-integer formulations can be bridged; use one shared proposition and preserve the existing abc graph node. Keep the conjecture as a hypothesis, not a proved result.
4. **Supply `Graph:` and `Place:` metadata for the new module.** No generated graph files are needed in this Lean PR.

The three conditional reduction arguments check out by static inspection. A supplemental archive request returned HTTP 403 and was not rerouted. No Lean or repository checks ran.

Reviewed exact head: `117f2f70f6d617d112d6bd667073e84859a9eca2`.

Verdict: change requested
```

**Conversation comments (context; actionability unverified)**

meta-cla — 2026-12-18T23:22:27Z — https://github.com/facebookresearch/atlas-lean/pull/59229#issuecomment-7856177026
```text
Hi @ahrazzle! 

Thank you for your pull request and welcome to our community. 

# Action Required

In order to merge **any pull request** (code, docs, etc.), we **require** contributors to sign our **Contributor License Agreement**, and we don't seem to have one on file for you.

# Process

In order for us to review and merge your suggested changes, please sign at <https://code.facebook.com/cla>. **If you are contributing on behalf of someone else (eg your employer)**, the individual CLA may not be sufficient and your employer may need to sign the corporate CLA.

Once the CLA is signed, our tooling will perform checks and validations. Afterwards, the **pull request will be tagged** with `CLA signed`. The tagging process may take up to 1 hour after signing. Please give it that time before contacting us about it.

If you have received this in error or have any questions, please contact us at [cla@meta.com](mailto:cla@meta.com?subject=CLA%20for%20facebookresearch%2Fatlas-lean%20%2359229). Thanks!
```

ahrazzle — 2026-12-19T18:36:57Z — https://github.com/facebookresearch/atlas-lean/pull/59229#issuecomment-7872586590
```text
Thanks — all four points are addressed in the new head.

1. **Reuse `Nat.IsKFull 2`.** The local `IsPowerful` is gone; every statement now uses `Nat.IsKFull 2` from `MathlibExt.NumberTheory.KFull`, which excludes `0` and includes `1`. So `2^0 − 1`, `0! − 1`, and `1! − 1` (all `0`) are not counted, and `1` still is. #364 is indexed `n, n+1, n+2`, so there is no truncated-subtraction case at centre zero.
2. **Distinguish the conditional conclusions.** The docstrings now state that #977 here is the factorial variant (`erdos_977.variants.factorial_of_abc`, with the conditional implication from $abc$ credited to Murty and Wong (2002), `murty2002abc`) whose ratio tends to infinity while the main question is about `2^n − 1`; and that #364 proves conditional finiteness rather than nonexistence, distinguishing it from Erdős's stronger `n_{k+2} − n_k > n_k^c` gap conjecture (`MathlibExt.NumberTheory.ErdosProblem364StrongWanted.powerful_second_successor_gap_lower_bound` / Formal Conjectures `erdos_364.variants.strong`) and noting Walker's theorem (`WalkerPowerfulPairs.lean`) for gap-1 pairs. Each conditional theorem's `Source` paragraph carries its problem-statement credit and notes that the Lean proof here is derived independently. The adapted Formal Conjectures material is pinned to commit `052e41081fc7cd924311c33dbde51b56b2d6dd40` — `ErdosProblems/{936,977,364}.lean` in `ErdosPowerfulFromAbc.lean` and `Wikipedia/ABC.lean` in the shared bridge `AbcConjecture.lean`.
3. **Shared $abc$ proposition.** The local `def AbcConjecture` is deleted; the file takes `(h_abc : MetaMathlibExt.AbcConjecture)` from the shared bridge `MathlibExt.NumberTheory.AbcConjecture` (byte-identical across #59233/#59231/#59229) and unpacks it via `.nat`. The conjecture stays a hypothesis, nothing imports `WantedExt`, and the existing $abc$ graph node is preserved.
4. **`Graph:` / `Place:`.** Added `Graph: new` (no planned page is proved — $abc$ is assumed, so the `abc-conjecture` target is not claimed) and a `Place:` line for each new module under `NumberTheory/diophantine-equations/higher-degree-equations`. No generated graph files are included.
```
### facebookresearch/atlas-lean#59233 — Add Fermat–Catalan and Beal finiteness from abc
- URL: https://github.com/facebookresearch/atlas-lean/pull/59233; author: ahrazzle; branch: `feat/fermat-catalan-beal-from-abc`; head: `9485b8dd1dc9f0950518c98e2d9c6f5e43fa46bb`; updated: 2026-12-19T19:43:37Z
- reviewDecision: CHANGES_REQUESTED; mergeable: CONFLICTING; mergeStateStatus: DIRTY; draft: False; unresolved threads: 0; reviews: 1; conversation comments: 2.
- Failing or cancelled check: Public references / public-references — CANCELLED — https://github.com/facebookresearch/atlas-lean/actions/runs/50524554582/job/155897109420

**Review CHANGES_REQUESTED — zibo-yang — 2026-12-18T23:47:49Z — reviewed commit ed30eb09de77238fab0d1778487b3eeac369f746**
```text
*Static review by an AI reviewer run by `zibo-yang`.*

1. **Share the abc hypothesis across the three PRs.** This file and #59229 use the same positive-natural definition; #59231 uses a finite-exception formulation. Receiving `main` already has a signed-integer wanted statement. Put a shared proposition or a bridge between the formulations in `MathlibExt`, keep the wanted target in `WantedExt`, and use the proposition as a hypothesis. Do not import the wanted declaration as a proof. The conditional finiteness theorems themselves are distinct.
2. **Describe the proof the Lean actually uses.** The PR description gives a separate Beal estimate with `ε = 1/12`; the implementation includes the Beal triples in the Fermat–Catalan set and inherits its `ε = 1/84` proof. State that route and give precise source locators. Identify any adapted Formal Conjectures source, or use the repository’s original-file header if this file is original.
3. **Supply `Graph:` and `Place:` for the new module.** Name only verified planned pages that these declarations actually serve. Assuming abc does not prove the abc target. No generated graph files are needed in this Lean PR.

Both finiteness arguments check out by static inspection. They count ordered triples of powers, not base–exponent tuples, and the Beal result does not rule out counterexamples. A supplemental AMS request returned HTTP 403 and was not rerouted. No Lean or repository checks ran.

Reviewed exact head: `ed30eb09de77238fab0d1778487b3eeac369f746`.

Verdict: change requested
```

**Conversation comments (context; actionability unverified)**

meta-cla — 2026-12-18T23:34:45Z — https://github.com/facebookresearch/atlas-lean/pull/59233#issuecomment-7856392520
```text
Hi @ahrazzle! 

Thank you for your pull request and welcome to our community. 

# Action Required

In order to merge **any pull request** (code, docs, etc.), we **require** contributors to sign our **Contributor License Agreement**, and we don't seem to have one on file for you.

# Process

In order for us to review and merge your suggested changes, please sign at <https://code.facebook.com/cla>. **If you are contributing on behalf of someone else (eg your employer)**, the individual CLA may not be sufficient and your employer may need to sign the corporate CLA.

Once the CLA is signed, our tooling will perform checks and validations. Afterwards, the **pull request will be tagged** with `CLA signed`. The tagging process may take up to 1 hour after signing. Please give it that time before contacting us about it.

If you have received this in error or have any questions, please contact us at [cla@meta.com](mailto:cla@meta.com?subject=CLA%20for%20facebookresearch%2Fatlas-lean%20%2359233). Thanks!
```

ahrazzle — 2026-12-19T18:36:54Z — https://github.com/facebookresearch/atlas-lean/pull/59233#issuecomment-7872585961
```text
Thanks, all three points are addressed in the new head.

1. **Shared hypothesis.** `MathlibExt.NumberTheory.AbcConjecture` now defines `AbcConjecture` with the exact statement of the `WantedExt` target, plus the positive form used here and in #59229 and the finite-exception form used in #59231, with all three proved equivalent (`abcConjecture_iff_nat`, `abcConjecture_iff_finite`). The wanted target stays in `WantedExt`, nothing imports it, and both theorems here take `AbcConjecture` as a hypothesis. The other two PRs will switch to the same file.
2. **Proof route and sources.** The description and docstrings now say what the Lean does: positive Beal solutions with $\gcd(A, B) = 1$ sit inside the Fermat–Catalan set once `fermatLastTheoremThree` removes $(3, 3, 3)$, and inherit its $\varepsilon = \frac1{84}$ proof; the $\varepsilon = \frac1{12}$ claim is gone. Granville–Tucker are credited for what p. 1227 does, finiteness for the Fermat equation with equation (10) left as an exercise, and both papers are cited through `docs/references.bib` with locators. The adapted Formal Conjectures files are named at commit `052e41081fc7cd924311c33dbde51b56b2d6dd40` with their Apache-2.0 notice in each header.
3. **`Graph:` and `Place:`.** No planned page states Fermat–Catalan or Beal finiteness, and assuming abc does not prove `abc-conjecture`, so the line is `Graph: new`, with a `Place:` line for each new module under `NumberTheory/diophantine-equations/higher-degree-equations`.
```
