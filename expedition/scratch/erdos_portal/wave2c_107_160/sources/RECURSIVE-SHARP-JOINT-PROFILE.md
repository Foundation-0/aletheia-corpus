# Erdős–Szekeres conjecture: a sharp joint profile under convex substitution

14 December 2026. Exact preservation of the joint cap–cup–polygon bound under a multi-block geometric substitution. This proves the exact Erdős–Szekeres threshold on the resulting recursive class, not on arbitrary planar point sets. Direct written self-audit only; no independent review, formal verification, or priority claim.

## The preserved property

Say that an ordered point set has the sharp joint profile if, whenever 2≤a,u≤k≤a+u−2 and it contains no a-cap, no u-cup and no k points in convex position, its size is at most
```
sum of binomial(k−2,j) for k−a ≤ j ≤ u−2.
```
Lengths here count vertices. The same property includes every subset if asserted hereditarily. This is the threshold in [Baek–Balko, Theorem 8](https://doi.org/10.4230/LIPIcs.SoCG.2025.13), where it is established for their decomposable sets. We restrict the displayed profile to its relevant parameter range. Outside that range use the classical cap–cup theorem, rather than interpreting an empty binomial interval as a size bound.

Use the ordered-cluster setup of [the exact transfer](PROOF.md), with the representatives in convex position. Assign each cluster its outward hull side, upper or lower. For the two end clusters choose either side supporting the representative polygon there. Require that **whenever a block is repeated in a mixed triple, that triple has the cap sign for an upper block and the cup sign for a lower block**. This sign condition is feasible for every convex quotient: compress the local configurations near the slopes of strictly supporting lines at their centers, as in the companion proof. It survives restriction to any subset: the representatives retain their convex order type, and each retained block can use its old side when it becomes an endpoint.

**Theorem.** If the blocks have the sharp joint profile, so does the compatible convex substitution. Hence repeated compatible convex substitutions starting with hereditary profile blocks preserve the hereditary sharp profile. Setting a=u=k gives the conjectured threshold in this recursive class. The theorem does not say every set admits such a decomposition.

## A numerical lemma with the classical cutoff

Fix N≥1 and an integer b between 1 and N. Put ρ=N−b and w_j=binomial(N,j). Define G_b(0)=0; for s≥1 and s≤N+1 put
```
G_b(s) = binomial(s+b−1,b)                if s≤ρ,
G_b(s) = sum of w_j for ρ≤j≤s−1          if s≥ρ+1.
```
The increments g_j=G_b(j)−G_b(j−1), for j=1,…,N+1, have a convenient structure. For j≤ρ+1 they equal binomial(j+b−2,b−1); the endpoint j=ρ+1 follows from Pascal’s identity at the join and includes ρ=0. For j≥ρ+2 they equal w_(j−1). Thus the increment sequence is unimodal: its initial portion increases, it does not drop across the join because the first binomial increment is binomial(N,b−1), and the remaining binomial sequence is unimodal. It also satisfies g_j≤g_(N+2−j) for j≤(N+2)/2. When both indices are in the initial portion this follows by monotonicity, when both are in the binomial portion by binomial symmetry, and in the mixed case by
```
binomial(j+b−2,j−1) ≤ binomial(N,j−1).
```

It follows that:

- G_b(s+t)≥G_b(s)+G_b(t) for s,t≥0, s+t≤N+1. Sliding-window sums of a fixed length in a unimodal sequence are unimodal, because each consecutive change compares an entering term to a leaving term; it is nonnegative before the window straddles a peak, nonpositive after, and changes from nonnegative to nonpositive while straddling. Thus a minimum lies at an end. The first window is no larger than the last by the paired mirror inequalities (cancel any overlap first). In particular the window starting after s has mass at least the first t terms.
- For a partition into at least two positive summands of total S≤N+1, the sum of the corresponding G_b values is at most G_b(S−1)+1. Merge the summands until there are two, using the first assertion. Then, for x<S−x, increasing x by one changes G_b(x)+G_b(S−x) by g_(x+1)−g_(S−x). This is nonpositive up to the midpoint, since x+1≤S−x≤N+2−(x+1), and unimodality with the mirror inequality gives g_j≤g_l whenever j≤l≤N+2−j. The maximum occurs at x=1 or x=S−1 and G_b(1)=1.

These two inequalities account for small blocks where the polygon constraint is inactive; discarding those blocks or replacing their bound by zero would not be valid.

## Applying the lemma

Assume the full point set avoids an a-cap, a u-cup and a convex k-gon for relevant parameters. The one-block case is the input property. If a=2 or u=2, any two points are forbidden, and the asserted bound is immediate, so assume a,u≥3. Let N=k−2, b=a−2, c=u−2, L=N−b and σ=N−c. The target band of binomial coefficients is [L,c]; it is nonempty since b+c≥N.

For an upper block let s be its longest cap. It contributes a size bound of G_c(s). If s≥σ+1, use its sharp joint profile at absent cap size s+1, absent cup size u and polygon size k; reflecting its binomial interval gives the lower-trimmed sum in G_c. Here k≤(s+1)+u−2 is precisely s≥σ+1. If s≤σ, use the classical cap–cup bound binomial(s+c−1,c). The same reasoning, reflecting cap and cup, gives G_b(s) for a lower block whose longest cup has s vertices.

Let T be the sum of the upper block lengths and B the sum of the lower block lengths. Let e be the number of the two extreme blocks assigned upper. Taking every block’s full outward chain, the companion gluing criterion supplies a convex set of size T+B. Its upper and lower hull chains have sizes respectively T+(2−e) and B+e, because the two extreme points are shared. Thus
```
T+B≤N+1,     T+(2−e)≤b+1,     B+e≤c+1.
```
If all blocks of a side are absent use its bound G(0)=0. Superadditivity bounds the total upper and lower masses by G_c(T) and G_b(B). When both endpoint blocks are on one side, that side has at least two positive summands, so the second numerical inequality is also available. We verify the final band bound in cases.

1. **Both large:** T≥σ+1 and B≥L+1. Reflecting the upper estimate gives the sum over [N−T+1,c]; the lower bound uses [L,B−1]. Both intervals are inside the target band because T≤b+1 and B≤c+1. They are disjoint because T+B≤N+1.
2. **Both small:** T≤σ and B≤L. Their masses are at most binomial(N−1,c) and binomial(N−1,b). If L<c, these are bounded by the two different endpoint coefficients w_c and w_L. If L=c, their sum equals w_L by Pascal’s identity, since b+c=N. Zero totals only improve the estimate.
3. **Upper large and lower small:** T≥σ+1 and B≤L; the reverse case is symmetric by reflecting the plane. If T≤b, the upper interval [N−T+1,c] misses at least w_L, which pays for the lower mass binomial(N−1,b) or less. Otherwise T=b+1, forcing e=2. The upper side has at least two blocks, so its mass is at most G_c(b)+1. If b>σ, this uses the band with its first term w_L removed, plus one. If B>0 then L≥1, and binomial(N−1,b)≤w_L−1 by Pascal; if B=0 nothing further is needed and w_L≥1. If b=σ, the band consists of one coefficient w_L. Here G_c(b)=binomial(N−1,c)=binomial(N−1,b−1). Since e=2, B≤c−1. If B>0 its mass is at most binomial(N−2,b), and binomial(N−2,b)≤binomial(N−1,b)−1; the latter follows from b≥1 and c≥2. If B=0, binomial(N−1,b)≥1 still pays for the added one. Again the total fits w_L.

This proves the desired band bound. The endpoint count is essential when a small side represents an extra block whose classical contribution is not a tail coefficient. At each node of a recursive construction the same proof applies, and for any subset it applies on its induced smaller quotient and retained subblocks. No count or finite-order computation is used.

## Attribution and limits

The exact local profile and classical cap–cup estimates are prior work of Baek–Balko and Erdős–Szekeres; the band notation here is just their binomial interval. The preceding repository work handles binary homogeneous cuts. The new closure statement treats a convex quotient with arbitrary many blocks, uses the classical cutoff for small local chain lengths, and permits iterating whole compatible templates rather than merely translating one global threshold. No priority claim or independent review. [Hu–Shao–Shen’s December revision](https://arxiv.org/abs/2611.29344v4) improves the unrestricted asymptotic upper bound while leaving the exact conjecture open, as does this structural result.
