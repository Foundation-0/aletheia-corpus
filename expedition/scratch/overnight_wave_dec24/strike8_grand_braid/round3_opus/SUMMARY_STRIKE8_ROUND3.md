# Strike 8 Round 3 summary
- PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/25 (OPEN, MERGEABLE when created). Commit `58a29a67057ae8bb419f6545eef1f094e65b2a1a`, branch `feat/grand-braid-tropical-gauge`, 22 new files, no existing file changed.
- Lean 4.37.1, no Mathlib: 327 theorems, 151 definitions, 1797 declarations (generated ones included), 14 library modules.
- From a clean export: `lake build` RC=0 with no warnings, `Audit.lean` RC=0 (standard 3 axioms only), `leanchecker --fresh` RC=0. No `sorry`, `native_decide` or custom axiom in the library.
- Planted `sorry`, `axiom`, `native_decide`: each rejected, both inside the audit and in throwaway copies. An honest control passed.
- Repo Python tests: 6 of 6 files pass locally. The Lean project itself has no CI workflow.
## Corrections found
- "5 x 32 and 6 x 4" (diamond) and "7 x 540 and 8 x 36" (domino) count ALL pairs, not the maximal spaces. The maximal ones are 16 + 4 = 20 and 324 + 36 = 360.
- The sharp threshold is an iff and holds for every k >= 2, as does the optimality of 2^k. The spec asked for k >= 3.
- The two-term ceiling 1/2 holds on every closed walk, not only on 3-cycles. The rearrangement criterion needs no length or sum hypothesis.
- k-2 is the exact maximum number of flips for every k >= 3, reached by positive stochastic matrices. The six quadratic flips are certified on the open interval (0, 1).
## Not formalized (the README states the main limits)
- Fixed-gap infimum formula, sharp threshold with missing edges, profile counts 426 and 1296, max-plus upper bound on flips.
- The area is an exact trapezoid sum over the knots, not a real integral. No logarithms, no categorical statement, nothing claimed above N1.
## Notes
- The commit uses the GitHub no-reply identity, because the machine's git config holds a personal email and the repo is public.
- The commit trailer and PR footer name the authoring tool, as the attribution setting requires. The README itself has no internal IDs.
## SHA-256 manifest (`SHA256SUMS` itself: a5faaaf694cfa3b91db7b03db4f34ba520cedb64d0bfa7f95a0a064124b74a38)
- `.gitignore` fde850d24186b6e99c8c0debd641fb3ab85198b109eb66f71a1fea02bd6ea1b3 ; `GrandBraid.lean` 357a677a858881ebbcc946b57ff085e5385a48fbc000e911a623aa32194b4c2d ; `GrandBraid/Audit.lean` 969571b44125c9755fc3b9369b2ba7a2e6b2bcf4c623ed07277eee9d4970632b
- `GrandBraid/Basic.lean` 439e6cc417c42cb9fca29d6d5a7fe2ddf797abe9dfb5f1de0631ad2e662e3238 ; `GrandBraid/ChiralityFlip.lean` a27ad20928d1bc6e5f5e58e88933520f041fe817e50dcdb05ecf905811574a2f ; `GrandBraid/ClassicalRank.lean` 403c744ed46ed640667d23dd226bda00f97b346f733194089da7610cd763d2b7
- `GrandBraid/CycleData.lean` 153a89a325515595b3cbb4bc3d3e98e5462f24142d82c9dc6567a35e5bfa7536 ; `GrandBraid/Dim.lean` 6b8b9ad7976b903d48fbeae434d22db34cece31687becd0f3bf4ab855304d5b0 ; `GrandBraid/Poly.lean` dd56dc0f5b284ad9a9cf6491d904a1725757948e64d0dbaca8ac6ac0972bbefe
- `GrandBraid/Preferences.lean` 6d730d9c918e306afb8cdc1658b005d52591ff48af2908dd17da1f9916acd3da ; `GrandBraid/Realize.lean` 037c0a608ca2c562abd94105438eeb6433ab821d030236f6085bf24b2294d55d ; `GrandBraid/SharedEdge.lean` ba532ecf8ec8b1c8c41598c6c1b024a6a949f53ea664f9c8192fd6fcc3370616
- `GrandBraid/SharpBound.lean` f4839e1fa7a7e3dccedef331127cc17adf6e993ecbf5b9c3bfd1bd4aac65c43f ; `GrandBraid/Strata.lean` 8a0efedaa9d30167dd6500fd5a6e3b2989c8d69f2f7c7f0cb01d032578e45b1c ; `GrandBraid/TropicalMix.lean` a2eca3bb87666030ebce052cdee2f92abe21255ce8c479017ca84aaef8fb2335
- `GrandBraid/Tropicalization.lean` 8fd102a4980baafeb57afa362e8134335f3ee2be70d6df06607adee2cbc44e1f ; `GrandBraid/Universality.lean` cffc57e387d603700ec8e85c5cca18eda256b76b852a1662ef2154cfceb19273 ; `README.md` 177405374c17ced95b60b8c4227ad9a93a7e27a6d858dff3c853a12a59225d4c
- `lake-manifest.json` 2792dee9a1f6a9ca66f9110c7370405a762b43ecef99c91e13a03e2a91cc4a46 ; `lakefile.lean` 4e9a77d334c24f697bb24c41fe0b98fbfbcdf4aead8d7f075cf9e56d604d5007 ; `lean-toolchain` 8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205
