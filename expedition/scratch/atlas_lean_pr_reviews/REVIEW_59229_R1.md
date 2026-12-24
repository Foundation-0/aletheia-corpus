VERDICT: PASS
Commit c91688eb47a7bd80dc3ef6ac96bfe4ee5dbbf7f5
Merge base 90a31f493077b2db5adb070acf5cc9507a269a68
Bridge SHA-256 d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599
Both sha256sum results agree. cmp confirmed byte identity with SHARED_ABC_BRIDGE.lean.
Blocking defects found — none.

## Independent verification
- Reviewed the full three-file diff, both Lean modules, all four maintainer requests and the proposed body and reply.
- Lean 4.36.0 with repo options and pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Fresh isolated builds of KFull, AbcConjecture and ErdosPowerfulFromAbc each exited 0 without warnings.
- leanchecker -v MathlibExt.NumberTheory.AbcConjecture replayed successfully (exit 0).
- leanchecker -v MathlibExt.NumberTheory.ErdosPowerfulFromAbc replayed successfully (exit 0).
- #print axioms exited 0 for 20/20 public results (4 bridge theorems, 4 aliases, 12 application theorems).
- Each reported exactly propext, Classical.choice and Quot.sound. Both unusedArguments lint runs passed.
- No sorry, sorryAx, admit, axiom, native_decide or unsafe in the Lean sources. Six boundary probes passed.

## Maintainer requests and statement integrity
1. Nat.IsKFull 2 rejects 0 and accepts 1. The minus families exclude 2^0−1, 0!−1 and 1!−1 and include 2^1−1 and 2!−1.
   #936 proves all four finiteness results under abc. Formal Conjectures counts 0 as powerful, but removing those finite exceptions preserves eventual failure.
2. #977 matches factorial_of_abc exactly in conclusion. P(n!+1)/n tends to infinity. The docstring distinguishes the main Mersenne question and credits Murty–Wong via Formal Conjectures.
   #364 bounds n+1 by 64 K^4 for positive powerful n, n+1, n+2. It asserts only conditional finiteness and distinguishes nonexistence, second-successor gaps and Walker pairs.
   Checked saved Bloom pages #936, #977, #364 (live access blocked) and Formal Conjectures 052e41081fc7cd924311c33dbde51b56b2d6dd40, including Full.lean and Wikipedia/ABC.lean.
3. All six reductions use the shared abc hypothesis. The signed statement matches WantedExt. The bridge proves equivalences and handles zero entries explicitly.
   Positivity and a+b=c supply c>0 and reduce pairwise coprimality to gcd(a,b)=1. No vacuous premise, parallel local abc definition or WantedExt import.
4. Graph: new and both Place: lines fit the taxonomy. Existing abc node af_f9f166f5e4f13416abd0d54e remains untouched. No generated graph changes.
   Source paragraphs, adaptation notices and all three unique bibliography keys checked. Both shared entries match the contract and insertion points.
   The bridge locators match [Chan, Conjecture 5, p. 2](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf) and [Granville–Tucker, p. 1227](https://dms.umontreal.ca/~andrew/PDF/abc.pdf).

## Hygiene and scope
- Copyright, import policy, enforced quoted passages, health and public references including draft metadata exited 0. Health reported 50 unrelated WantedExt advisories.
- No local paths, internal tracking IDs or AI tool/model credits. Meta and google-deepmind occur only in copyright or source provenance. The draft discloses generic AI assistance.
- Receipt correction only — AbcConjecture.lean:96 is a 139-character citation URL despite the summary's length claim. Lean issued no warning.
- git diff --check passed, status clean, zero tracked .lake or .olean artifacts. Temporary build removed.
- Local review only. No GitHub interaction or full merge-group CI. The supplied CLA pass concerns the earlier head.
