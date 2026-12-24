# SOP-27 why-peel: `1337isnot1337/solved-conjectures`, 14–16 December 2026 wave

**Date:** 2026-12-16. Triggered by the auto-peel hook on `portal_1337_dec16_wave`.
**Verifier:** `verify_sop27_1337_wave.py`, 12/12 exact checks, standard library only, no code shared with `verify_1337_dec16_wave.py`.
**Certificate:** `SOP27_1337_WAVE_CERT.json`, `CERT_SHA256 21c00e078741e6bacbb259aafa34ae85560bd121d93ed1d86c87e1433f6fce73`. Output and certificate are byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`. `aletheia audit-check` PASS (leaks 0, bare asserts 0, PYCACHE 0).
**Exploration (outside the certificate):** `explore/cerny7.py` (sha256 prefix `2349130cf0a82fc8`) and `explore/cerny7_rank.log` (`ef5e1eeb910038d5`), the n = 7 exhaustive run, 497 s.

## Headline

1. **The Černý-class lower bound is now a theorem for every n.** The path + end-merge automaton has reset threshold exactly n(n+1)/2 − 2. The proof uses a closed-form distance function Φ(S) = |S| − 2 + Σ_{x∈S} x.
2. **An upper bound for a subclass, for every n.** Take any connected graph of transpositions together with an idempotent that merges u into an adjacent vertex w. Its reset threshold is exactly n − 2 + σ(u), where σ(u) = Σ_x d(x,u) is the transmission of u. So it is at most n(n+1)/2 − 2, with equality only for a path merged at an end. This is the first general-n case of the conjectured class maximum.
3. **n = 7 is settled for every rank-6 letter.** There are 649,369 labelled minimal families in 210 orbits, and every rank-6 singular letter was tried modulo automorphisms. The maximum is 26 = n(n+1)/2 − 2, against (n−1)² = 36. Every automaton synchronises, and all 18 extremal pairs live on the path family.
4. **Trifference.** The pair-LP wall is a one-line consequence of Krawtchouk orthogonality: the scaled uniform distribution makes every Delsarte inequality slack and the averaged box constraint tight. That is why the row lemma moves constants and never the rate.

## Why #1: trifference fourth moment, constant 9 → 10/3 and 5 → 219/50, rate fixed at 3/2

**L0, the observation.** The upstream bound (1) has the shape (√α + √β_n)² A² (2+2t)^n with β_n = ((1+3t)/(2+2t))^n. Upstream has α = 4. The sharpened row lemma gives α = 2 + 4ρ with ρ = (1−t)/(1+t). Since (1+3t)/(2+2t) < 1 for t < 1, β_n → 0, so the constant tends to α. At t = 1/2 that is ρ = 1/3 and α = 10/3. The signed-triple constant in (4) goes from 5 to 219/50. The factor (2+2t)^n does not move.

**L1, where the constant lives.** α is 2(1 + row), where row = max_x Σ_{y≠x} ρ^{d(x,y)}. Upstream bounded ρ^d ≤ 2^{−d} and then used the box inequality Σ_{y≠x} 2^{−d(x,y)} ≤ 1, so row ≤ 1, α = 4 and (1+√4)² = 9. Check A3: at t = 1/3 we have ρ = 1/2 and recover exactly 9, so the upstream constant is the ρ = 1/2 endpoint of the new family.

**L2, why the row lemma is sharp at 2ρ.** Every distance is at least 1, so ρ^d = 2^{−d}(2ρ)^d ≤ 2ρ · 2^{−d} when 2ρ ≤ 1. The box inequality then gives row ≤ 2ρ. Equality needs all the mass at distance 1. In a trifferent code that means two neighbours differing from x in the same coordinate, one with each of the other two symbols. Check A4 runs every trifferent code with n ≤ 3 (4,840 codes with at least two words) at ρ ∈ {1/2, 1/3, 1/5, 1/7}. The maximum is exactly 2ρ every time. So no further constant can come from the row term alone. The remaining interval [55/18, 10/3] for the best constant is about the other terms.

**L3, why the rate does not move.** The row term enters (1) as a multiplier of the same (2+2t)^n that carries the main term. That factor comes from the per-projection rank: over F₂ the matrix J − I for q = 3 has Smith form diag(1, 1, 2) (check A5), so rank 2, and the k-fold tensor power has rank 2^k. Summed with the weights t^{|v|} this is the exponential. The rank bound is attained by a matching (Mergen-type), so a row improvement, which is an improvement inside one projection, can only rescale.

**L4, the exact algebraic obstruction for every pair-distance LP.** Set M = 1 + (3^n − 1)/(2^n − 1) and A_i = (M−1) C(n,i) 2^i / (3^n − 1) for i ≥ 1, with A_0 = 1.
* Krawtchouk orthogonality gives Σ_i C(n,i) 2^i K_k(i) = 3^n [k = 0] (check A2, n ≤ 12). So the Delsarte sums are K_k(0)(1 − (M−1)/(3^n−1)) ≥ 0 for every k. Every Delsarte inequality is slack because M ≤ 3^n.
* The averaged box constraint Σ_{i≥1} A_i 2^{−i} equals (M−1)(2^n−1)/(3^n−1) = 1. It is tight.
* Check A1 confirms this in exact rationals for n = 1..16, together with M > (3/2)^n.

So the box constraint, the averaged form of the row lemma at ρ = 1/2, is the only active inequality. It is a linear functional of the pair-distance distribution, and it is matched exactly by a scaled copy of the uniform distribution, which knows nothing about triples. Trifference is a three-point condition, and a pair LP sees only what a random code of density 2^{−n} would show it. The rate (3^n−1)/(2^n−1) ~ (3/2)^n is therefore the rate of the box argument itself. Any pair-LP, Delsarte with the gfq-codes machinery included, can only lower the constant. The wave measured LP/(3/2)^n falling from 1.29 to 1.14 between n = 14 and n = 24, consistent with this.

**L5, what an exponential gain would need, and the three walls already found.** It needs information about triples, or averaging across projections, that no pair functional carries. The three cheap routes to triple information each hit an exact wall:
1. **Pair LP:** blocked at rate 3/2 by L4.
2. **Sixth moment through a Sidon step:** this needs the B₃ property. The maximum length-3 code {000, 011, 102, 121, 212, 220} has a triple-sum collision, and there are 360 collisions over all length-3 codes (wave certificate, not re-derived here).
3. **Transfer to q ≥ 4:** a rainbow-detecting pairing modulo m needs group order m^q / gcd(q−1, m). With m(4) = 4 that is 256 at q = 4, and with m(5) = 7 it is 16,807 at q = 5 (check A5 re-derives the Smith form diag(1, …, 1, q−1) of J − I over ℤ for q = 3..9).

The open direction is a triple-distribution SDP or an averaging over projections that beats the rank 2^k on average. I have not tested either.

## Why #2: connected swaps, (n−1)² → n(n+1)/2 − 2

Fix states Q = {0, …, n−1}. Letters act on the right, and a word w resets S when |S·w| = 1.

**L0, the observation.** The class is a minimal connected family of transposition and 3-cycle letters plus one singular letter. Its maximum reset threshold is 4, 8, 13, 19, 26 for n = 3..7:
* n ≤ 5: every singular letter (check C6, re-derived independently of the wave verifier);
* n = 6: every rank-5 letter (C6);
* n = 7: every rank-6 letter (exploration log above).

Each value equals n(n+1)/2 − 2. The gap to Černý's bound is exactly (n−1)² − (n(n+1)/2 − 2) = (n−2)(n−3)/2, and the ratio is 1/2 + (3n−5)/(2(n−1)²) → 1/2 (check C4).

**L1, the mechanism: a swap letter moves one token.** Read the image S as a set of tokens. A transposition (a b) changes S only when exactly one of a, b is occupied, and then one token hops across one edge. A 3-cycle (a b c) changes S only when one or two of a, b, c are occupied, and then exactly one element leaves and one enters, inside one hyperedge. So every permutation letter in this class moves at most one token by one step. In the Černý automaton C_n the permutation letter is an n-cycle, which moves all |S| tokens at once but rigidly. Each phase there must wait a full revolution, costing n letters per merge, so the total is about n². Here a merge costs only the distance the next token has to travel.

**L2, the exact potential for the path.** Let s_j = (j j+1) for 0 ≤ j ≤ n−2, and let c(0) = 1, c(x) = x otherwise.

> **Theorem A.** For nonempty S ⊆ Q let Φ(S) = 0 if |S| = 1 and Φ(S) = |S| − 2 + Σ_{x∈S} x otherwise. The shortest word resetting S has length exactly Φ(S). In particular the reset threshold is Φ(Q) = n(n+1)/2 − 2 for every n ≥ 2.

*Proof.* Φ ≥ 1 off singletons, since two distinct non-negative integers sum to at least 1.

*Lower bound.* Each letter lowers Φ by at most 1:
* s_j either fixes S or shifts one element by ±1.
* c fixes S unless 0 ∈ S. If 1 ∉ S it moves 0 to 1, raising Φ by 1. If 1 ∈ S it deletes 0. That leaves the sum unchanged and lowers |S| by one, so Φ drops by exactly 1 (from 1 to 0 when |S| = 2).

Hence every resetting word has length ≥ Φ(S).

*Upper bound.* From any non-singleton S, some letter lowers Φ by exactly 1:
* if 0, 1 ∈ S, apply c;
* else, if p₁ = min S > 0, apply s_{p₁−1}, which moves the lowest token left into an empty cell;
* else 0 ∈ S and 1 ∉ S, so the second token p₂ ≥ 2 has p₂ − 1 empty, and s_{p₂−1} moves it left.

Induction on Φ finishes. ∎

Starting from Q, the greedy word is exactly c · ∏_{r=1}^{n−2} (s₀ s_r s_{r−1} ⋯ s₁ c), whose length is 1 + Σ_{r=1}^{n−2}(r+2) = n(n+1)/2 − 2. The checks:
* C1: BFS distance equals Φ on every subset, n = 3..14.
* C2: the local lemma on every subset and letter.
* C3: the explicit word resets, n = 3..60.

**L3, why the factor is exactly 2.** In Φ(Q) the merges contribute n − 2 and token travel contributes Σ_x x = n(n−1)/2. Each token must travel to the merge site, and on a path the average distance is n/2, not n. The quadratic term halves because the routing cost of the r-th round is r + 2 letters (r + 1 hops plus c) instead of Černý's n per round, or the 2r + 1 used in the upstream proof's worst case.

**L4, the general potential and a proved subclass.** Replace x by graph distance to the merge source.

> **Theorem B.** Let G be a connected graph on Q, with letters the transpositions along its edges plus c: u ↦ w for an edge uw (identity elsewhere). Then the reset threshold is exactly n − 2 + σ(u), where σ(u) = Σ_x d_G(x,u).

*Proof.*

*Lower bound.* Use Ψ(S) = |S| − 2 + Σ_{x∈S} d(x,u), with Ψ = 0 on singletons. Each transposition changes the distance sum by at most 1. c either hops u → w, which is +1, or deletes u, which has distance 0, so Ψ drops by 1.

*Upper bound.* Take a BFS spanning tree T rooted at u with w a child of u. Distances to u are unchanged in T. Removing uw from T leaves components T_u ∋ u and T_w ∋ w. From Q the run stays in three state types, and each letter lowers Ψ by exactly 1:
* (a) u, w ∈ S: apply c.
* (b) u ∉ S, w ∈ S:
  * if S meets T_u, move its element nearest u one step toward u; the cell it enters is empty by minimality;
  * otherwise apply (u w), which moves w's token to u.
* (c) u ∈ S, w ∉ S, and every other token is in T_w: move the token nearest w one step toward w, which is also one step toward u.

Each move returns to (a), (b) or (c), and Ψ falls to 0 after Ψ(Q) letters. ∎

*Maximisation.* σ(u) ≤ 0 + 1 + ⋯ + (n−1), with equality iff every BFS layer from u is a single vertex, that is, G is a path and u is an end. So within this subclass the maximum is n(n+1)/2 − 2, attained only by path + end-merge. Check C5 confirms that the tree potential is a lower bound on every subset for every labelled tree with n ≤ 6, and that the path end is the unique maximiser of σ. Check C7 confirms the exact formula on every labelled tree with n ≤ 6 (12,960 automata) and every labelled connected graph with n ≤ 5 (8,280 automata). An exploratory run also confirmed it on all 201,684 tree automata with n = 7.

**L5, what remains for the full conjecture.** Theorem B covers transposition trees with an idempotent merge along an edge. Three gaps remain open for general n:
1. Rank-(n−1) letters that are not adjacent idempotents. These can be a non-adjacent merge, or a merge composed with a permutation. Example: (0, 1, 3, 2, 4, 2, 6) is extremal at n = 7. It swaps 2 and 3 and merges 5 into 2.
2. 3-cycle letters. Theorem B extends verbatim when hyperedges are read as cliques, but only for idempotent merges along a hyperedge.
3. Letters of rank ≤ n − 2. These merge several pairs at once, and at n = 6 they never reach the top four threshold values.

The natural statement to attack is that rt ≤ n − 2 + max_u σ(u) in the whole class. That would follow from an amortised potential charging each non-idempotent letter's extra permutation cost against a matching transmission saving. I have not proved it. The n ≤ 7 data is consistent with it.

## LPI-95 five-lens neighbour excavation

* **U-1, generalise.**
  * Theorem B holds for any connected transposition graph, not only minimal families, and for clique-hyperedge 3-cycles with an idempotent merge inside a hyperedge.
  * Allowing a 4-cycle (the research-branch HANDOFF class) gives 14 > 13 at n = 5, so the constant ½ in n²/2 is a property of single-token letters. Letters that move more tokens break it.
  * Trifference: the row lemma lifts to q-hash as (q−1)ρ. The Fourier embedding does not.
* **U-2, specialise.**
  * On trees, σ(u) is the Wiener-index contribution of u, so the threshold is n − 2 plus a classical graph invariant.
  * Stars give the minimum, n − 2 + (n − 1) = 2n − 3, when merging the centre into a leaf. Paths give the maximum.
  * Trifference: linear codes were not examined.
* **U-3, dual.**
  * Černý: Φ is the exact dual certificate, a 1-Lipschitz potential. The reset threshold is a shortest-path problem on 2^Q, and Φ is its exact distance function for the path. So the lower bound is LP duality with an integral optimum, the role that quotient-LP potentials were meant to play.
  * Trifference: the pair-LP wall (L4) is the dual of the row lemma's limit. The uniform distribution is the primal witness that no pair certificate passes rate 3/2.
* **U-4, higher moment or higher rank.**
  * Trifference: the B₃ collision blocks a Sidon sixth moment.
  * Černý: the analogue is rank ≤ n − 2 letters, which act like higher moments. They merge several tokens at once and, at n ≤ 7, never help.
* **U-5, transfer.**
  * The row constant carries to (5) and (6), giving 219/50.
  * Theorem B transfers to any setting where letters are single-token moves on a metric. One example is token sliding on graphs with a sink, where the threshold becomes n − 2 + transmission.

## Law-4 tags

* **N1, candidate:**
  * Theorem A, the exact distance function for path + end-merge for every n.
  * Theorem B, the transmission formula and the proved subclass maximum.
  * The n = 7 rank-6 exhaustive maximum of 26.
  * L4, the closed-form explanation of the pair-LP wall. The wall itself was already in the wave as N0.

  No external literature search on synchronising automata was run for this peel. Results on permutation groups plus one idempotent, such as Rystsov-type bounds, are plausible prior art for the *shape* of these statements. A search is required before any public claim.
* **N0:** the row-lemma algebra and constants (from the wave), the Smith form, Krawtchouk orthogonality.
* **N2:** none claimed.

## Limits

* Theorems A and B are proved in writing above. The verifier checks instances: n ≤ 14 for A, and trees n ≤ 6 and graphs n ≤ 5 for B.
* The class maximum n(n+1)/2 − 2 is established as follows:
  * every singular letter for n ≤ 5;
  * every rank-(n−1) letter for n = 6 (certificate) and n = 7 (exploration log, not in the certificate);
  * every n for the adjacent-idempotent subclass of Theorem B.
* The trifference statements L1–L3 are proofs about the structure of the upstream argument, not new bounds. L4 is exact for every n by the orthogonality identity. A1 checks it for n ≤ 16.
