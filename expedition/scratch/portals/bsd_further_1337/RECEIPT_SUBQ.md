# SUBQ receipt — bsd-further excavation finish

- Warmed build: 9581/9803 modules built (log tail), 9590 `.olean`s present; no lake build/update/cache get run this session. Focused `SmallPolynomial` is already green: 2418 jobs, 4.5s.
- Checkout HEAD 7dea51c0 (main); shared-costs ffdb469a; nano/Terra base c6d510e4 is not in this clone.
- Architecture: WeakBSD.lean = modularity → C09 continuation → Join.arithmetic → rank_lower; one intentional comparator sorry (ComparatorChallenges/BSD.lean:57); zero axioms; checks/Proof.lean enforces propext/Classical.choice/Quot.sound.
- Witt.Chains (268 lines): Ainf p = W p (Cp p) length theory; Layer/Kills/Gen, Chain.cut (Schreier), Link subquotient isomorphisms, Chain.unique (filtration-independent length).
- #288 ∩ Witt.Chains: genuine exact-operator interface only. Exact: Chain.unique makes a jet-filtration wall well-defined and Chain.kills gives the valuation bound. Unproved: that the #288 jet filtration is a Layer (uniseriality, exact kills/lower, tight annihilator). Do NOT claim rank wall = chain length; no smuggling.
- #284 ∩ Witt.Chains: none. #285: none. #286: none (v₂(Q'/Q) is its own Q, not the BSD quotient). #287: no bsd-further caller found.
- Terra bridges: 1) L'/L scale invariance + c_r scaling = exact FPS algebra; smoothed explicit-formula error (RH) = unproved. 2) 4 det G = q(e1+e2)q(e1-e2) − (q(e1)−q(e2))² and det(MᵀGM) = det M² det G = exact; isogeny/BSD quotient, Sha finiteness, Cassels–Tate = unproved. 3) 4p−a² = 3p−b ≥ 3, −p ≤ b ≤ 3p−3, (1−pY)(1−(a²−2p)Y+p²Y²) factorization = exact; Sym² adapter, Hasse input, Hodge key vs Behrend = unproved.
- PR #4 overlap: `git diff --stat origin/main...origin/shared-costs` empty for SmallPolynomial, Triangle, WeakBSD, AtlasEuler, Witt/Chains. Textual check at fixed refs only.
- Top 1: Issue #1 `C15/SmallPolynomial.lean` private `mass` (lines 32–62): forward greedy via divergent w, finite P-supported T with sum > L², subset-sum stopping in [B,B+1]. Signature and `exists_many` unchanged. Warmed compile <1 min + checks/Proof.lean replay.
- Top 2: Issue #2 `TensorRate/Triangle.lean`: add private `behrend_log : 1 < n → ∃ s ⊆ range n, ThreeAPFree s ∧ 0 < s.card ∧ log n − 4√(log n) ≤ log s.card`; rewire lines 83–98. `Triple.tri`/`pull` signatures unchanged. Warmed compile seconds–1 min + `#print axioms Triple.tri`.
- Both PRs: zero conflict with #4, no new axioms, no smuggled analytic hypothesis.
