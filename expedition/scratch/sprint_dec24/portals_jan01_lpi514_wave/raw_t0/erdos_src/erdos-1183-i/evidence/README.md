# Verification record for 1183(i)

1 January 2027 UTC · [Return to the project guide](../README.md)

*Compute sponsored by [Luminal](https://www.luminal.com/)*

## The question tested

The target is the order of the largest size guaranteed in **every** two-colouring of the Boolean lattice. A sublattice must be closed under union and intersection of every pair. A colour class can be empty. The empty set is in the colouring domain. The solution does not impose a rank condition on the universal quantifier over colourings. A rank colouring is the witness for the upper bound.

[StatementReview](../validation/StatementReview.lean) defines the guaranteed size by its supremum independently of the factorization used in the proof. It checks the function and the proposed answer by definitional equality. It also proves the order statement with both operations written out inside the supremum. The reference was [Formal Conjectures, problem 1183](https://github.com/google-deepmind/formal-conjectures/blob/e0fc400b1cac0ea1fe28463a0f98848337c88849/FormalConjectures/ErdosProblems/1183.lean), source blob `e87493b9ed36f3a3714b05d06126318ce05ddc1a`. This package re-expresses the target on Mathlib and supplies the explicit answer n. No upstream conjecture is imported as a premise.

[Endpoints](../validation/Endpoints.lean) combines the elementary lower guarantee and the single-word upper bound in one statement with no asymptotic notation. It also establishes that both extrema in the minimum-of-maxima definition are attained. [Explicit](../Erdos1183/Explicit.lean) proves equality with the version using Mathlib's `IsSublattice` and checks the boundary value f(0) = 1. [Original](../validation/Original.lean) additionally verifies the exact-size and minimum-size readings with both conventions for using two colours. [Corollaries](../validation/Corollaries.lean) verifies the formulation starting at dimension one, arbitrary support, the weighted interval inequality and a simultaneous estimate for the two colours. [Paired](../validation/Paired.lean) proves a sharper paired statement with a single word and the optimal finite paired coefficient. This last quantity concerns a sum of maxima.

[Blocks](../validation/Blocks.lean) proves the converse to the reduction to weighted posets. A block of coordinates for each element realizes its weight. A fixed block accounts for the offset. Distinct ideals remain distinct even when their ranks agree. The equivalence holds with the same threshold for each word and dimension.

[Intervals](../validation/Intervals.lean) gives a canonical charge for each step of a fixed word. Take successive differences of the sum of the two separate prefix maxima. The shared-endpoint argument of [Uyar](https://www.aliuyar.dev/papers/math/erdos-ulam-1183-monochromatic-sublattices.pdf) gives a bound on the paired score in any translated interval by one plus the charges there. Every prefix realizes equality and hence minimizes the total among all such assignments. For the word from `Paired` the sum of charges up to n is at most Γn. This last estimate concerns prefixes. No uniform Γ bound for the average on arbitrary later intervals is required.

## Proof and kernel

The main library has 1,437 local modules, 118,831 lines and 4,790,079 bytes, ending in [Universal](../Erdos1183/Universal.lean). The separate one-line library root and the tests are outside that count. The distributed source set is the transitive import closure. The [proof inventory](sources.tsv) identifies every module and its direct local imports. [SHA256SUMS](../SHA256SUMS) covers the archive members other than itself. The stored hashes allow comparisons with an unpacked copy. They do not confer a public timestamp.

The build used Lean 4.36.0 on Apple silicon, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Mathlib checkout and all eight transitive dependency revisions were checked against the [manifest](../lake-manifest.json).

The library was rebuilt from source in an isolated directory using the pinned compiler and prebuilt dependencies. Development objects were absent from the search path. The completed run re-elaborated 1,237 modules and retained 200 modules from earlier isolated checks. Retained modules had matching source, transitive input and environment digests, a verified object digest and unchanged dependencies. No proof changes, failed modules or blocked imports remained. A second audit checked the accepted source, object, dependency and log records for all 1,437 modules. There were 113 [warning diagnostics](warnings.log) in 65 modules and no admissions. These include unused arguments, deprecated names and tactic suggestions.

The isolated kernel replay reconstructed 23,680 safe entries and skipped 32 unsafe or partial implementation helpers. The companion files were checked again in a separate copy of the Lake project whose only local proof objects came from the isolated build. Every reachable external package revision was checked.

A [comparison of the two local builds](term-differences.log) found 19 of the 1,437 module objects differed in their binary representation. All declaration names, kinds, universe parameters and types matched. When the values were compared, 13 theorem proofs differed. The differences in referenced constants include different ways to obtain the same typeclass instances. No definition bodies changed. The proof checks and inventories here use the isolated build.

The [one-file proof](../single/Erdos1183i.lean) was also compiled in a different directory with no local proof modules on the search path. It uses only the 88 Mathlib imports and reproduces all [25 core axiom reports](single.log) with 134 [warnings](single-warnings.log) and no errors. The combining script in the extracted archive regenerates this file byte for byte.

The [Lake build](lake.log) compiled the 1,437 proof modules and the library root from sources extracted from the earlier ZIP. Those sources and the project configuration match this edition byte for byte. The 113 warning locations and diagnostic headers matched the isolated build exactly. The build used the local, prebuilt dependency libraries through Lake package overrides so that it would not rebuild shared libraries. The distributed project has git pins and no local overrides. Dependency downloads on a new machine were not tested.

The [verification driver](lake-validation.log) was also run directly under Lake on that separate build, using the companion sources from this edition. A check of the search path confirmed that only this new Lake build supplied the project objects and verified all nine dependency revisions. Its 46 reports and its kernel replay of the 1,437 proof modules passed.

A further [leanchecker replay](leanchecker-fresh.log) started from an empty kernel environment, including the imported libraries. That full-library run used the original development objects. The local kernel replay and the independent exports in this edition use the rebuilt objects.

[KernelReview](../validation/KernelReview.lean) reads the object dependency graph and starts from the 89 direct external imports, counting the default initial import. It refuses local axioms, occurrences of the admission constant in the safe declarations and any target that is already in the external environment. It replays the local declarations in dependency order and requires the 23 named endpoints to be theorems. See the [kernel transcript](kernel.log). The count measures entries over modules and includes generated helpers. The checker omits unsafe and partial implementation helpers from logical replay. The independent term checks below cover all actual dependencies of the listed conclusions.

The [type and axiom report](statements.log) contains exactly the 46 requested axiom reports, each using only `propext`, `Classical.choice` and `Quot.sound`. [The driver](../validation/verify.py) verifies each expected name and the set of axioms. There are no unproved lemmas in this library or its companion results.

## Independent checkers

Proof terms were exported using lean4export 3.1.0. Each stream includes the transitive dependencies of its targets, including library proofs. The main three are `Erdos1183.erdos_1183.parts.i`, `Erdos1183.explicit_order` and `Erdos1183.one_rank_colouring`. The extended test adds the twenty-one declarations itemized in its inventory. An inventory checks the list of names and axioms. The separate type checkers check the proof terms.

**Main export** with 3 targets. The [inventory](main-inventory.log) covers 8,244,709 lines and 441,082,821 bytes. [Nanoda](main-nanoda.log) checked 54,018 constants. [lean4lean](main-lean4lean.log) checked 51,355 non-axiom declaration records.

SHA256  
`7414d5f2a6202f2ee04e65739d133edf38acfa56291af57cd51fd39b63876c85`

**Extended export** with 24 targets. The [inventory](extended-inventory.log) covers 8,306,073 lines and 444,402,205 bytes. [Nanoda](extended-nanoda.log) checked 54,466 constants. [lean4lean](extended-lean4lean.log) checked 51,781 non-axiom declaration records.

SHA256  
`113c063d1da2bd0961742cae3cab1ecb17cab5afa57183e35b93c29b80c55c3c`

The extended export begins with an exact byte-for-byte copy of the 441,082,821 bytes in the main export. All the proof terms from the main export are thus covered by both sets of checks.

The [default Lean kernel in export mode](extended-leanchecker.log) also accepted the same extended stream.

**Single export** with 5 targets. The [inventory](single-inventory.log) covers 8,261,494 lines and 442,100,857 bytes. [Nanoda](single-nanoda.log) checked 54,114 constants. [lean4lean](single-lean4lean.log) checked 51,429 non-axiom declaration records.

SHA256  
`5ea7c2ba95460509948cf1a2051adb9885ee1c02fcc2a7fc365a185dd87ad253`

The single-file export covers the three main theorems together with `StatementReview.direct` and `StatementReview.literal`. This stream came from the separate object built from the combined source, with its own declaration names for generated helpers.

Nanoda counts the axiom declarations and the constants inside inductive groups individually. The lean4lean count is the number of non-axiom declaration records, including one record per inductive group. To reconcile the counts, subtract one per inductive group, add its types, constructors and recursors, then add the three axioms. The inventories report each term of this calculation. Each stream has exactly the same three permitted axioms. The underscores printed for proof bodies in Nanoda's display come from turning off proof printing. The checker received the proof bodies. The archive ships the source and the reproduction commands, without the large exports.

In the exported types, Nanoda prints `Max.max` and `Min.min` for the two lattice operations on finite sets. The following additional check passed both after the modular import shown and with `import Erdos1183i` in a separate directory containing the compiled single file. It applies also to incomparable sets.

```lean
import Erdos1183.Universal

example (n : ℕ) (A B : Finset (Fin n)) (i : Fin n) :
    (i ∈ Max.max A B ↔ i ∈ A ∨ i ∈ B) ∧
    (i ∈ Min.min A B ↔ i ∈ A ∧ i ∈ B) :=
  ⟨Finset.mem_union, Finset.mem_inter⟩
```

## Controls and limitations

The [control transcript](controls.log) covers an export of `Erdos1183.Explicit.zero`. Its valid type states that the explicit guaranteed size in dimension zero is one. The second stream changes just the theorem's type to `False`, leaving its proof in place. All three programs accepted the valid export and failed on the altered one. The default kernel and lean4lean reported the declaration type mismatch. Nanoda stopped on its definitional-equality assertion. The lean4lean diagnostic on the altered file also reported a pretty-printing failure and fell back to a raw expression. The machine backtrace was omitted. See the [control commands](../README.md) to reproduce this test.

A supplemental Lake comparison used a separate Mathlib-only question with the three expected types. It compared the proof from the development build and the proof from the isolated rebuild in two separate runs. For this test the two sides must explicitly export additional built-in primitives such as `String.mk`. A minimal theorem export alone was insufficient for this comparison. The comparison log records the exact expanded export command. Both comparisons accepted all three statements. The same test rejected the altered zero-case type in a separate control. On macOS this comparison of locally generated static files ran without Lake's Linux sandbox. Its warning is preserved in [the comparison log](comparison.log). Treat that comparison as a local statement check. Independent type checking was performed separately. The incomplete question template used by the comparator is neither included in the archive nor imported into the solution.

During development, the local replay detected an earlier module-name collision that an axiom report alone had missed. The two constructions were separated into different modules and the missing import was repaired before the successful checks recorded here. For a new verification, start in a fresh directory with the pinned dependencies. A different compiler, a changed import order or a different choice of instances can change proof terms or export hashes. The criteria are correct hypotheses and conclusions, complete kernel checking and the stated axiom set.

Verification of these formal statements does not certify the historical discussion, priority or the informal exposition. No claim of a small constant, a numerical value of the optimal paired coefficient, or convergence of the normalized one-colour optimum is made.
