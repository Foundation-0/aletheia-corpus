# SOP-27 Why-Peel | LPI-302B | Erdős #642 and #616

Tests as in LPI-297: **T1** prototype or bug split, **T2** change of basis or representation, **T3** dual, quotient or inversion, **T4** explicit certificate, or else an open boundary. Numbers marked (v) are checked in `verify_lpi302b_collisions.py`.

## Peel A. #642: why is f(n) not O(n)?

f(n) is the most edges in an n-vertex graph where every cycle has more vertices than chords.

1. **Why did O(n) look right?** A cycle on ℓ vertices is allowed fewer than 2ℓ induced edges. If every vertex set had to satisfy that, f(n) < 2n would follow. The condition only covers sets that carry a spanning cycle.
2. **Why does that difference matter?** A graph can have high average degree while every set covered by few paths stays sparse. The dense sets are then ones that no single cycle can span.
3. **How is that arranged?** Two invariants are kept:
   * Local sparsity: a set W of size at most a spans at most (1+σ)|W|−1 edges. This handles short cycles.
   * Path-cover sparsity: a set covered by p disjoint paths spans at most (1+τ)|W|+Cp edges. A cycle has p=1, so with τ≤3/4 and ℓ>4C it spans fewer than 2ℓ edges (v).
4. **How does density grow?** Step k raises every B-side degree from k−1 to k while |A| ≤ |B|/R. Random matchings preserve local sparsity, and attachment points are kept far apart so a path cannot collect many new edges cheaply. With R=2, density is at least 2k/3 (v).
5. **Why is the growth so slow?** Each step needs sizes from a higher level of a fast-growing hierarchy (`fastGrow`, base 2^(x²), each level iterating the last). Inverting it gives inverse-Ackermann growth.

**Extremal obstruction:** unbalanced bipartite graphs, B-degree k and |A| ≤ |B|/R, whose dense sets have no small path cover.

**What is known.** Wang (arXiv:2612.28629, abstract) states f(n)=Θ(𝒜(n)/log 𝒜(n))·n, with 𝒜 the inverse Ackermann function. The Lean theorem proves only f(n)≠O(n). It does not prove a rate, n log n, or n log log n; Wang's upper bound rules both of those out. I read the abstract and the Lean, not Wang's full proof.

| Test | Verdict on "linear density is the barrier" |
|---|---|
| T1 | **False bedrock.** f(n)=6,9,11 at n=4,5,6 (v) and the 3n−7 construction look linear only because the growth is invisible at any practical n |
| T2 | Survives: replacing cycles by path covers is what makes the induction work |
| T3 | The dual question, whether large constant minimum degree forces ℓ chords, fails as well (stated as Corollary 1.3 in `shubhamphal`; not built here) |
| T4 | **Certified:** f(n)≠O(n), Lean kernel, standard axioms. **Open:** the constant in Wang's Θ, and a Lean proof of either side of the rate |

## Peel B. #616: why 10⁻²⁸ → 10⁻⁸ → 10⁻⁵, and never 3/16?

Write z=r+2−5t for a supposed counterexample with τ>t. The minimum-pair argument gives z=3s+Δ with s≥1, so z≥3.

1. **Why is there any gain below 1/5?** If z is tiny against t, near-extremal structure is forced: three t-sets X,Y,Z such that every edge meets their union K in almost 2t points. That contradicts the local condition.
2. **What fixes ε?** Total error, as a multiple of z, must stay below t. So ε is one over the accumulated error constant.
3. **Why did 10⁻²⁸ become 10⁻⁸?** Davis replaced a lossy finite lemma by errors linear in z.
4. **Why did 10⁻⁸ become 10⁻⁵?** Two separate savings:
   * *Smaller comparison error, about 42×.* Davis represents a set by a distribution over edges and compares averages, giving η=80500z. Javilop represents it by the intersection of two actual edges, giving η=1902z. The ratio is 40250/951 (v).
   * *Cheaper endgame, about 14×.* Davis's split lemma needs t/4 > 170η. Javilop uses exchanges of size t/2 and a propagation lemma needing only 94053z+3 ≤ t.
   * Together the usable scales are 54,740,003 and 94,054, a ratio near 582 (v). The advertised 1000× includes rounding: Davis's displayed inequalities already allow about 1.83·10⁻⁸, and Javilop's about 1.06·10⁻⁵.
5. **Why does none of this approach 3/16?** 3/16 needs ε=1/3 (v), where z=t/3 is no longer small. "Almost" loses its meaning there and the three-set structure need not exist. The methods exclude a neighbourhood of 1/5 and say nothing about the optimum.

| Test | Verdict on "1/(5+ε) is the barrier" |
|---|---|
| T1 | **False bedrock.** ε moved by 10²³ with the same outline. Only 16/500001 of the gap [3/16, 1/5] is closed (v) |
| T2 | Survives: the LP form still has feasible points at r=5t, so few-edge counting stops at 1/5 |
| T3 | LP duality adds nothing. Exclusion needs whole-family structure |
| T4 | **Kernel-checked:** the endgame given K, and 3r≥16t given dense traces. **Written proof, checked here by hand:** existence of K. **Open:** the optimum between 3/16 and 1/(5+10⁻⁵) |

**Actual boundary:** produce a set K with 3·min|E∩K|−|K| ≥ 3t+2 without assuming z is small. Javilop's Theorem 2 then gives exactly 3/16. Its hypothesis is the missing step.

## Five-lens neighbour excavation

The lens names are my own choice; I found no fixed list in the LPI-30x files.

| Unlock | Lens | Next step | Falsifier |
|---|---|---|---|
| **U-1** | Certificate | Formalize Sections 4–8 of Javilop and discharge the `K` hypothesis of `nearCore`. All steps are finite counting plus one rounding lemma | A step that fails in Lean |
| **U-2** | Scale | Re-optimize Javilop's constants. The binding inequality is 11·8550+4 ≤ 100000, and 8550 is mostly 4η | An optimum still near 10⁻⁵ |
| **U-3** | Structure | Seek dense traces when 9s<10t, the range #188 leaves open. #188 already gives 3/16 when 9s≥10t | A local family there with no such K |
| **U-4** | Representation | Add "intersection of two actual edges" variables to our 5- and 6-edge LPs at r=5t | The LP stays feasible |
| **U-5** | Neighbour | Retire the O(n) form of #642. Formalize Wang's rate, or test path-cover sparsity on other cycle-with-chords problems | The rate is formalized upstream first |

U-1 is the best first move: it settles the only unformalized part of a result that beats ours.

## Bottom line

| Claim | Status |
|---|---|
| f(n)=O(n) in #642 | Refuted, kernel-checked |
| #642 rate up to a constant | Claimed by Wang, not checked here |
| ε=10⁻⁵ as a meaningful constant in #616 | False bedrock (T1) |
| #616 coefficient at most 1/(5+10⁻⁵) | Written proof, no gap found; endgame in Lean |
| #616 optimum | Open |
