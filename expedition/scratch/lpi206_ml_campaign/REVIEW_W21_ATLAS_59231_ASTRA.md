VERDICT: CHANGES_REQUESTED

Two source-credit fixes block approval under docs/contributing/sources.md:10-15 and working.md:65-69. Both affect generated pages.

1. ErdosPowerfulBlocksFromAbc.lean:52-54,253-262 and DRAFT_ATLAS_59231_REPLY.md:17 credit de Weger and van de Woestijne with the general bound for arbitrary r and N. The cited [935.lean:63-65](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/935.lean#L63-L65) gives only r = 2. [367.lean:206-209](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/367.lean#L206-L209) treats two consecutive factors. Limit the credit to those cases and label the general inequality as derived here.
2. ErdosFactorialWidthFromAbc.lean:165-175 omits the polynomial restriction and credits Luca directly with width divergence. [393.lean:171-174](https://github.com/google-deepmind/formal-conjectures/blob/052e41081fc7cd924311c33dbde51b56b2d6dd40/FormalConjectures/ErdosProblems/393.lean#L171-L174) credits Luca with conditional finiteness for fixed P in ℤ[x] of degree at least two. P(x) = x gives infinitely many solutions. State the restriction and distinguish the width corollary noted on erdosproblems.com from the endpoint proof here.

Non-blocking draft corrections

- DRAFT_ATLAS_59231_REPLY.md:5,15,53 should distinguish the product of parts (#367) from the part of a product (#935), require at least two distinct positive factors (#393), and acknowledge the adapted elementary proofs at ErdosFactorialWidthFromAbc.lean:121-147.
- Draft:30. build1.log covers all 16 direct KFull importers, including the new block module and existing KFull test. The other 14 are pre-existing production modules.
- Draft:31. The two public sections contain 14 theorem declarations (9 blocks, 5 width) plus 3 lemmas. Axioms.lean and b7.txt confirm 10 selected theorems (7 and 3) plus the four listed checks, all with standard axioms only.
- Draft:49,53. AbcGap.lean:16-20,35 uses habc.finite. The Erdős module docs explain equivalence. Restrict the SHA claim to adapted material.

Verified on 696b1189bef6..7bc72f6ffac3

- No proof gap or vacuity found by static inspection. KFull preserves the squareful API at threshold two. Blocks use Nat.ascFactorial. The signed target matches exactly, with zero WantedExt imports. The abc bridge handles signs, zeros, non-strict exceptions and gcd reduction.
- Checked the finite differences, radical exponents, Pell lift and width argument. The threshold depends on ℓ and ε. Divergence and per-fibre finiteness assume abc. Tests cover full exponents, shared primes, explicit N and the zero sentinel exactly at 0 and 1.
- Draft:9-13 has Graph first and four exact taxonomy matches. All four pinned source blobs match. cmp and SHA-256 agree with atlas-clean-59229 for AbcConjecture.lean and both bibliography files. All four draft hygiene counts are zero.
- Independently ran check_public_references.py with draft metadata, fragments.py check and check_quoted_passages.py --enforce against upstream/main. All passed. Build, axiom and preflight evidence came from saved logs. Preflight preceded the final docstring rewrap. No Lean execution, repository edits or push.
