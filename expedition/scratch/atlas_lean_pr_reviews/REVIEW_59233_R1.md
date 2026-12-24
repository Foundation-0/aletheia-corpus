VERDICT: PASS
Audited 46aa44f544095c9524fea32b6f96b7a8500178ba on feat/fermat-catalan-beal-from-abc
Merge base 90a31f493077b2db5adb070acf5cc9507a269a68 · 5 files · 548 additions
AbcConjecture.lean SHA-256 d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599
The frozen file and sibling heads (#59231 33e89bb064, #59229 a4a19c45f4) match byte for byte.
Both BibTeX entries match the contract at the required positions in all three heads. Only #59233 adds the bridge test.

## Independent receipts
Fresh Lean 4.36.0 (611c117bfaf7) with pinned Mathlib fc4f59e577fe and repository options. Zero warnings.
Goormaghtigh and GoormaghtighPrimes built from source, both exit 0.

| Module | lean exit | leanchecker -v exit |
| --- | --- | --- |
| MathlibExt.NumberTheory.AbcConjecture | 0 | 0 |
| MathlibExt.NumberTheory.FermatCatalanBealFromAbc | 0 | 0 |
| MathlibExtTest.NumberTheory.AbcConjecture | 0 | 0 |
| MathlibExtTest.NumberTheory.FermatCatalanBealFromAbc | 0 | 0 |

Independent `#print axioms` exited 0. Each of these ten MetaMathlibExt names returned exactly [propext, Classical.choice, Quot.sound].
- abcConjectureNat_iff_finite, abcConjecture_iff_nat, abcConjecture_iff_finite
- AbcConjecture.nat, AbcConjectureNat.abcConjecture, AbcConjecture.finite, AbcConjectureFinite.abcConjecture
- AbcConjecture.finite_le, fermat_catalan_of_abc, beal_finite_of_abc

Zero sorry, sorryAx, admit, axiom, native_decide, unsafe or implemented_by. Both unusedArguments runs found zero errors.

## Maintainer review
1. Addressed. The signed proposition matches WantedExt.abc_conjecture token for token. Both results assume it. No WantedExt import or edit.
   The equivalences preserve ε > 0, uniform C > 0, signs and rad(0) = 1. Strict exceptions match ABC.abc. The Goormaghtigh test checks finite_le at ≤.
2. Addressed. The draft and Lean agree on ordered power triples. Positive bases and exponents, gcd(a,b) = 1 and the equation imply pairwise coprimality.
   The real reciprocal sum < 1 gives ≤ 41/42, attained by (1,8,9) with exponents (7,3,2). At ε = 1/84 the remaining exponent is 43/3528 > 0.
   Beal requires all exponents > 2. FLT for cubes excludes (3,3,3), giving ≤ 11/12 and inclusion. Only conditional finiteness follows.
   Checked the three cached Formal Conjectures sources for 052e41081fc7cd924311c33dbde51b56b2d6dd40 and both Apache adaptation notices.
   [Chan, Conjecture 5, p. 2](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf#page=2) supports signed abc. [Granville–Tucker, p. 1227](https://dms.umontreal.ca/~andrew/PDF/abc.pdf#page=4) gives the Fermat bound and leaves (10) as an exercise.
3. Addressed. Draft lines 30–34 give `Graph: new` and both valid `Place:` lines under NumberTheory/diophantine-equations/higher-degree-equations.
   Upstream roadmap and link searches found no matching planned finiteness page. The abc target remains open. No generated graph changes.

The context records a passing CLA check alongside the bot notice. No inline review comments.

## Hygiene and non-blocking notes
Preflight exited 0 including health, imports, copyright and quotations. Its 50 advisory findings concern unchanged WantedExt files.
Public-reference scan exited 0 with zero findings across 3 commits, 5 files and supplied metadata. Clean status and diff check. No tracked .lake or .olean.
No local paths, internal IDs or named AI tools in code or draft. Meta copyright and google-deepmind source credits are provenance. The draft discloses generic AI assistance.
FIX_59233_SUMMARY.md records the superseded 438a269270 and old hash. The current contract matches HEAD.
Local review only. Autoform search was stopped before results, so graph checks used direct searches and taxonomy inspection. Full merge CI was outside scope.
