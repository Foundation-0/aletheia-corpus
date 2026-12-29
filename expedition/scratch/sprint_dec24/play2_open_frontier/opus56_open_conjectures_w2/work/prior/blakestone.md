# Full answer to cycle-Wilf equivalence Question 7.1: nontrivial equivalence and infinite family via prefix singleton cycles

December 22, 2026. Primary new paper Sergi Elizalde, Jeremy Quail, and Puck Rombach, *Cycle-avoidance in permutations*, arXiv:2612.29990v1, https://arxiv.org/html/2612.29990v1, submitted December21. Their §7 Question 7.1 explicitly asks whether two single cycle-patterns can be cycle-Wilf equivalent without being related by the trivial symmetries inverse and reverse-complement. They report none among sizes ≤5. **Answer yes**, first examples at size6 (minimal according to the authors' reported search through size 5), with infinite family. Independent cold mathematical audit passed. This is a complete answer to the stated question, not a different Wilf-equivalence notion.

## General lifting theorem

For a cyclic pattern α of length k≥2 (one disjoint cycle), and integer r≥1, define
\[
\Sigma_r(\alpha)=(1)(2)\cdots(r)\,(\alpha+r),
\]
where α+r is the cyclic permutation on labels r+1,…,r+k obtained by adding r to every value. Let \widehat c_j(α) count single-cycle permutations on [j] avoiding α in the paper's cycle-containment sense. If \widehat c_j(α)=\widehat c_j(β) for all j≥1 for cyclic α,β of same length, then Σ_r(α) and Σ_r(β) are cycle-Wilf equivalent for every r≥1. In fact the equivalence holds refined by the exact support set partition of the ambient permutation.

**Proof.** Fix any n≥0 and any set partition P of [n], the supports of disjoint cycles of the ambient permutation. Each block C carries an arbitrary cyclic ordering, independently. A restriction of a permutation to a subset means delete all other entries from cycle notation, followed by rank standardization (primary Definition 2.1).

For given block C, let u_C be the r-th smallest of the minimum values of all blocks of P other than C, if there are at least r such blocks; otherwise no constraint on C. If u_C exists, define S_C={x∈C:x>u_C}. Then a pattern occurrence of Σ_r(α) with its nontrivial cycle coming from C exists exactly when the restricted cyclic permutation on S_C contains α. Indeed the r singleton entries of this pattern come from r distinct blocks different from C (cycle restriction never splits a cycle), and all must be smaller than every selected α value. If such entries exist, at least r other block minima are below every selected α value, hence u_C below all chosen α values. Conversely if chosen α values all in S_C, choose singleton entries equal to the r smallest other-block minima; all are distinct and smaller than selected α values. Their order is irrelevant because they become singleton cycles. Thus Σ_r avoidance is exactly the independent per-block requirement that restriction to S_C avoid α whenever u_C exists.

For |C|=m and |S_C|=s≥1, each cyclic permutation on S_C has exactly (m−1)!/(s−1)! lifts to a cyclic permutation on C. To see this, start the cyclic notation at a fixed element of S_C; the remaining s−1 S_C entries must occur in prescribed order. Choose their positions among m−1 and freely order the m−s other entries, giving binom(m−1,s−1)(m−s)! lifts. If s=0 or no threshold, every one of the (m−1)! cycles on C is allowed (if k≥2 the empty restriction trivially avoids α). Thus for a fixed support partition P the number of avoiding permutations is product, over C, of either (m−1)! unrestricted or
\[
\frac{(m-1)!}{(s-1)!}\,\widehat c_s(\alpha)
\quad(s\ge1).
\]
All threshold/subset sizes depend only on P, not on cyclic orders. Replacing α by β with equal single-cycle avoidance counts preserves every factor and hence the product. Summing over P proves theorem for all n, including empty permutation. It also gives exact support partition refinement and thus all statistics of cycle lengths/count.

## Explicit nontrivial pair, and why no trivial symmetry relates it

Choose cyclic patterns in 5 symbols
\[
\alpha=(1,2,3,5,4)=23514,\qquad
\beta=(1,2,5,4,3)=25134
\]
(one-line notation after equals sign). The second is the reverse-complement of the first (conjugate by rank-reversal x↦6−x); this operation preserves cycle containment and bijects cyclic avoiders of all sizes, as in the primary Lemma 4.2. Thus lifting theorem with r=1 gives
\[
\sigma=(1)(2,3,4,6,5)=134625,\qquad
\tau=(1)(2,3,6,5,4)=136245
\]
cycle-Wilf equivalent for every n.

They are not identical, nor inverses: α^{-1} in one-line notation is 41253, not β. Inverse fixes the position of every singleton cycle; both σ and τ have exactly one singleton at 1. Reverse-complement sends it to 6, so neither global reverse-complement nor inverse followed by reverse-complement maps σ to τ. These four operations exhaust the trivial symmetry group (commute, both involutions), as in primary Question7.1. This answers YES.

For each r≥1 the analogous prefix singleton patterns Σ_r(α),Σ_r(β) are equivalent by the same proof and nontrivially so: inverses differ on cyclic block, and global rank reversal sends prefix singleton set {1,…,r} to suffix {6,…,r+5} (more generally last r labels), not the same set. This yields infinitely many nontrivial single-pattern equivalences, not merely a special coincidence in finite enumerations.

## Independent computational regression and asymptotic observation

Before constructing proof I exhaustively enumerated ambient permutations n=7,8,9 and all 6-subsets via direct cycle restriction. For the explicit pair, **containing** counts were 37 at n=7, 885 at n=8 and 17652 at n=9 (avoidance = n! minus these); all equal as predicted. This is a regression only; theorem is exact all n.

Additional direct observation for their §7 possible asymptotic growth question: every pattern with ≥2 cycles is avoided by every single-cycle permutation, hence (n−1)!≤cav_n≤n!; single-cycle pattern α of length ≥3 has at least Bell_n avoiders (assign each block a monotone cyclic order opposite to α if needed), and at most C^n Bell_n for a fixed C_α, since fixing smallest cycle entry first forces the remaining linear order to classically avoid α's tail pattern and Marcus–Tardos then bounds count exponentially per block. Length2 cyclic pattern has only identity avoiders. Thus all nontrivial cyclic patterns share Bell scale to exponential accuracy; multi-cycle patterns share factorial scale to polynomial accuracy. This is supplementary, no claim of exact asymptotic rate for general α; focus publication on full Question7.1 answer.

## Prior gate and audit

Primary paper is Dec21, v1 as of Dec22, explicit question at lines 940–943, exact definitions and symmetry group earlier. Search Dec22 for title + cycle-Wilf equivalence and Question7.1 turned up no subsequent solution. Related set-partition Wilf-equivalence literature (Jelínek–Mansour, Bloom–Saracino) uses set partition containment and does not directly give this cyclic-pattern lifting with prescribed nontrivial cyclic orientation. Credit primary authors' trivial symmetry lemma and species framework; novelty provisional pending independent/external review. No external submissions or researcher contact. Independent proof and primary-source audit passed.
