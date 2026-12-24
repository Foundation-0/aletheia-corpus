# Simplex curl and mixed-kernel integrability (Lean 4)
- PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/21 (base `main`, MERGEABLE, independent of #19 and #20)
- Tracker note: https://github.com/Foundation-0/quotient-lp-bounds/issues/13#issuecomment-8015762998
- Commit: `b9d59110e4899f51a45283b4b3f4d88ba24e00bd`, branch `feat/simplex-curl-integrability-lean`, folder `studies/simplex_curl_integrability/`
- Lean 4.36.0, core only: 129 theorems, 585 declarations. `lake build` exit 0, `leanchecker --fresh SimplexCurl` exit 0 (clean clone, same file tree)
- Axiom audit exit 0: only `propext`, `Classical.choice`, `Quot.sound`. Planted `sorry`, axiom and `native_decide` each made it exit 1 (throwaway copies only)
- Proved: T1 (all five forms plus potential iff), T2, T3 (Kolmogorov, cubic expansion, exact compatibility), T4
- New here, no priority claimed (short literature search only): two-valued zero-curl classification, four-case blend theorem, preference-cycle obstruction
## Where the brief was wrong or incomplete
- Proportional degrees OR proportional kernels is not exhaustive: two more cases exist (`all_mixtures_reversible_iff`, witness `kernelRS_always_reversible`)
- `9/128` depends on the weights: `(55,39,39,55)` gives zero curl. The unrepairable witness is `mixture_no_weightedPotential`
- `K^2 v = -c v` needs projection to the tangent plane. Constant: `-(1/12) w^2`, so `c = 1/4` in the brief's form
- Skew curl does no work, so it does not cause growth in continuous time. Growth is per finite step: `12(2m - h m^2) < h w^2`
- Not formalized: real-variable calculus link, regular-graph wording, long-run cycling
## SHA-256
- README `90a4d12108bbba70b42ffe1c2cd193d353b62065081ff23ca689a8ffc17f4e55`; Audit `d7ce849e5374e2a8e0db72f1652093d95a44318ea2b12cbd2ac1bbd3e8a53bd9`
- Mixture `e46d1e97b9e1100aa64541b9609287dbaa4f03ce4e57570cd5b19b240dc935f1`; RowScaled `423f384292574b58679e9ab9ffd18c68555b0ead05791680c2bfe5f832bc6c6d`
- Curl `0e1d1497b06e9638918308b8696ef4572a456da1192cb57cbbb1f6e78594e6bb`; Witnesses `96cebb38652a3327cec54d13bfd43d2cfde8ad1e42dc3fa064de578221e45f2e`
- `sha256sum` list of README, Audit, SimplexCurl.lean and modules, hashed: `8518a2872e778f1299e988023d917d52637ba6603e7637a1b3c40a1620aa7ed7`
