# Alpöge’s Lean proofs, deobfuscated

**Work in progress.** We are making all 41 [Alpöge–Anonymous–Claude results](https://math.mit.edu/~drew/alpoge-anon-claude/) readable in Lean. The [proof library](Edition/) keeps the authors’ statements, hypotheses and proof steps. Each renamed file can be converted back to the published source, byte for byte.

**Review branch.** Rational abc passed Lean with the [revised names](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/321). The six-digit identifiers in proof bodies have been replaced across the library. We are rechecking the other results and reviewing what the names mean. The counts below include only checks that still match this revision. The [last fully checked revision](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/tree/39b84ff7eb41ca90fff24c2e70e7a3136bcb5999) covers all 41 results.

[Open the theorem](Edition/Statements/AbcInequalityRationalsProved.lean#L21-L22) · [Follow the argument](RATIONAL_ABC.md) · [Browse all results](Edition/STATUS.md#proofs) · [Contribute](CONTRIBUTING.md)

## What has Lean checked?

**Entry checks** · **2 of 41 statements** checked in full · [2 of 56 entries](EntryPoints/README.md#results)

![Published statements with every part checked](.github/statement-progress.svg)

Some statements have several parts. We count a statement only when **every part** builds, matches the published type and passes the axiom check. [See the results by statement](EntryPoints/README.md#results).

**Lean builds** · [11,486 of 44,128 library modules](Edition/README.md#lean-build-records) compiled with their renamed imports (26.03%). [See each proof](Edition/STATUS.md#proofs)

![Renamed proof library compiled with Lean](.github/edition-progress.svg)

These bars track the published proofs. A successful build checks that Lean accepts the renamed code. The entry check also compares the conclusion with the published statement and reports its axioms. A name can still be unclear or misleading even when both checks pass.

<details>
<summary>Source coverage and how the counts work</summary>

<!-- edition-coverage -->
**[Proof library drafts](Edition/)** · 100,481 of 100,481 original paths (100.00%) · 44,128 reading modules · 282,394 proposed names

Coverage measures byte-for-byte source recovery. It includes the 41 unchanged statement files. Lean checks and mathematical review are tracked separately.
<!-- /edition-coverage -->

The 14 [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) contain 15 projects. Many files occur in several projects. The inventory has 39,600 distinct file contents. [How to restore a file](Edition/README.md#look-up-an-original-module) · [How to read the counts](Edition/README.md#how-to-read-the-counts)

[MIT’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/) cover the original proofs. The checks above apply to this edition. Lean can verify a theorem’s type and proof. Judging whether a name or explanation captures the intended mathematics still takes human review.

</details>

## Rational abc progress

The original proof ends with these two lines in [project 11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved).

```lean
theorem w072955.w765667 : AbcInequalityRationals.Statement :=
  w439130.w398142
```

The [same lines in the reading edition](Edition/Statements/AbcInequalityRationalsProved.lean#L21-L22) point to a theorem you can follow by name.

```lean
theorem AbcProof.published_result : AbcInequalityRationals.Statement :=
  ArithmeticCore.rational_abc
```

**The renamed proof passed Lean.** All 2,511 modules in its import tree compiled. The [entry check](EntryPoints/project-11/AbcInequalityRationals.lean) matches the published statement and finds only `propext`, `Classical.choice` and `Quot.sound`.

Follow [`rational_abc`](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L56) one step further. The proof takes the first half of [a pair of inequalities](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L30). The first bounds $c$ in terms of the distinct primes dividing $abc$. The second bounds a logarithmic gap. [See why the same cutoff works for both](RATIONAL_ABC.md#1-one-cutoff-two-estimates).

The [selection lemma](Edition/P/PrimeSelection/P/PrimeSelectionAndExplicitAbcBounds.lean#L22-L28) needs a local estimate and a family of lifts. The [original assembly](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L30-L36) supplies both. You can follow the [local estimate](Edition/P/PrimeSelection/A/AuxiliaryHeightEstimateAssembly.lean#L33) and the [lift construction](Edition/P/Arithmetic/P/PrimeParameterLiftFamily.lean#L70) directly in the renamed proof.

## Read another argument

| Published result | Renamed Lean proof | Guide |
| --- | --- | --- |
| Effective Roth | [Theorem](Edition/Statements/EffectiveRothProved.lean) | [Rational approximations](Guides/EffectiveRoth.md) |
| Effective Subspace | [Theorem](Edition/Statements/EffectiveSubspaceProved.lean) | [Exceptional subspaces](Guides/EffectiveSubspace.md) |
| Mordell for plane curves | [Theorem](Edition/Statements/MordellPlaneCurvesProved.lean) | [Plane curves](Guides/MordellPlaneCurves.md) |
| Class groups and fields | [Theorem](Edition/Statements/ClassGroupsAndFieldsProved.lean) | [Field discriminants](Guides/ClassGroupsAndFields.md) |
| Rational Szpiro | [Part B](Edition/Statements/SzpiroConjectureProvedB.lean) | [Elliptic curve invariants](Guides/SzpiroConjecture.md) |

## Contribute

Pick a passage in the [proof library](Edition/STATUS.md#proofs). Improve an unclear identifier, explain a key step where the proof uses it, or compile an unchecked import tree. Keep the proof and all its assumptions intact. See the [contribution guide](CONTRIBUTING.md) and [open claims](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues).

To find the line in the original release corresponding to a renamed theorem, run

```sh
python3 scripts/edition.py --find project-11 P.M51623
python3 scripts/edition.py --restore project-11 P.M51623 | cat -n
```

## Follow the source

[Proof entry points](data/targets.tsv) · [Name correspondences](data/names.tsv) · [Name evidence](data/name-evidence.tsv) · [Archive checksums](data/tarballs.sha256)

The [project 11 import tree](data/rational-abc-imports.tsv) lists the dependencies of rational abc. [Source lookup](Edition/README.md#follow-a-source-citation) explains how to move between the two sets of line numbers.

## Contributors

Levent Alpöge, Anonymous and Claude wrote the original [Lean proofs](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). Andrew Sutherland published the [verification records at MIT](https://math.mit.edu/~drew/alpoge-anon-claude/).

GPT Astra and [Cinna Davis](https://github.com/1337isnot1337) prepared this reading edition with help from the community.

Thank you to [555tery](https://github.com/555tery), [aadrianvv](https://github.com/aadrianvv), [ahrazzle](https://github.com/ahrazzle), [arihantbansal](https://github.com/arihantbansal), [deepqntm](https://github.com/deepqntm), [Deicyde](https://github.com/Deicyde), [EpsilonPhoenix](https://github.com/EpsilonPhoenix), [georgiiic](https://github.com/georgiiic), [innov8ion](https://github.com/innov8ion), [mack-dot](https://github.com/mack-dot), [navinor](https://github.com/navinor), [orda-aska](https://github.com/orda-aska), [RobertBarnettProjects](https://github.com/RobertBarnettProjects), [sangxsh](https://github.com/sangxsh), [sparklesviii23](https://github.com/sparklesviii23), and [wamlat](https://github.com/wamlat) for [contributing pull requests](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pulls?q=is%3Apr+is%3Amerged). The [commit history](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/graphs/contributors) also credits [mackiannii](https://github.com/mackiannii) and [mithrax-exo](https://github.com/mithrax-exo).

## License

Original contributions to the reading edition are licensed under [Apache-2.0](LICENSE). The [upstream source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) retains its own terms. See [NOTICE](NOTICE) for attribution and scope.

<details>
<summary>Credit and citation</summary>

If you use this edition, please credit its authors and cite [itsdavis.com](https://itsdavis.com/) and [this repository](https://github.com/1337isnot1337/alpoge-lean-deobfuscated), ideally linking the exact revision and declaration you used. For mathematical claims, cite the [original proofs](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the relevant [verification record](https://math.mit.edu/~drew/alpoge-anon-claude/). For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
