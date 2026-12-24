# Lower tail and separated triples · #2573

The model is uniform over completed n=Nk step square-lattice self-avoiding walks (SAWs) from the origin. N≥1. Mark times N through kN at stride N. The maximum number of marked vertices on any one line is M. Let c_n count walks, μ=lim c_n^(1/n), p=P(M≤t). Logs here are natural. The files below are in [the pinned Asides tree](https://github.com/1337isnot1337/solved-conjectures/tree/46e23f648c7490c3a3cc8195a608437a1a4421e0/lean/Conjectures/Asides), with the common Xkcd2529 prefix suppressed. See also [finite distributions and perfect events](WALK_SERIES.md) and [unconditional upper limits, switches and fibers](WALK_LIMITS.md).

## N0 · What the two lower-tail commits establish

* **4c80f6268**. Diameter uses coordinate lines. Detour and Exposure use ≥k/t marked columns under M≤t, for t>0. Delete at most ten choices within two columns of the start or tip. Following a highest site horizontally and, when forced, chasing higher columns gives flat, stair and wrap alternatives. Splice, Insert, Tower, Run, Offsets and Recover implement the three edits, both directions and two orientations. A straight run of N(t+1)+1 vertices forces t+1 marks even if it starts at time zero. Counting one fewer vertex fails at that boundary. The detour adds m=2(N(t+1)+2) steps. Write c=c_m. Many bounds the number of reverse choices using twelve tags and at most two new long columns per step. With (a)₊=max(0,a) and s a nonnegative integer,
  `p (k−10t)₊^s ≤ (24tc)^s s!`.
  At s=0 this means p≤1. The single-edit estimate for k>0 is p≤34tc/k. The case t=0 is trivial for positive k. Binomial and Tail with B=max(0,⌊k/(5t)⌋−3), t≥1, give p binom(B,s)≤(6c)^s and p≤2(1+1/(12c))^(−B)≤2 exp(−B/(24c)). The truncation matters at small k. The bound on the mean is (t+1)(1−p). Growth supplies the subadditive logarithmic limit. Directed words and nonbacktracking give 2≤μ≤3.
* **4e3c27832**. Log strengthens the vanishing lower tail to p≤2 exp(−k^d) eventually at fixed N, t=⌊b log k⌋, b,d>0 and **d+2Nb log μ<1**. In particular liminf E M/log k≥1/(2N log μ). Divergence for fixed spacing does not contradict convergence to two at fixed k≥2. Spaced, Subsample, Residues, Gaps, Slow, Sizes and Conditional isolate two separate assumptions for stronger rates below. The umbrella file imports the results. Neither optional hypothesis is needed for the stretched lower tail.

## N1 · Finite optimization of the raw inequality

For t>0 and k>10t let X=(k−10t)/(24tc). The best raw upper bound is **s!/X^s with s=⌊X⌋**, including s=0. Successive ratios are (s+1)/X. There is a tie with s−1 when X is integral. At N=1, k=10⁸, t=2, c₁₀=44100, X=4999999/105840, s=47. The rational value is below 10^−18. The displayed binomial bound exceeds 2/3^19 since B<19·12c and e<3. The exact fraction, neighbor-order checks and 164 tests of the binomial tilt are in the certificate. This optimization alone does not change the leading log threshold.

## N1 · Recover entropy on the ascending side of the detour

**Claim, paper proof.** At fixed N≥1, b,d>0, t=⌊b log k⌋ and **d+Nb log μ<1**, eventually
`P(M≤t) ≤ exp(−k^d)`.
Consequently liminf E M/log k≥**1/(N log μ)**. This is a sufficient range. There is no matching optimality claim or endpoint assertion.

### Many ascending paths in a fixed strip

Use bridges with post-start height strictly positive and at most the final height. The [Kesten normalization, Lemma 2.2 of Duminil-Copin and Hammond](https://arxiv.org/pdf/1205.0401#page=7) gives total critical mass one for irreducible bridges. In particular, for each η>0 a **finite** alphabet of such bridges has
`Σ μ^(−length) exp(η height)>1`.
For completeness, the mass ≤1 follows by concatenation and the bridge bound B_n≤μ^n, since a finite alphabet of larger mass would give exponential total weight in an interval of linear length. Strict inequality below one for the full mass would imply finite total critical bridge weight by unique decomposition. Cutting a strict half-space walk at successive alternating last extrema gives bridge pieces after vertical reflections, with strictly decreasing positive heights. The list reconstructs the walk by undoing the reflections. At critical weight, summing over such lists costs at most ∏_{h≥1}(1+weight of bridges of height h), finite under that supposition. Cutting an arbitrary walk at its first minimum and adding one step to the weak suffix gives two strict halves, allowing an empty prefix, with total length increased by one. Finite half-space weight would imply finite walk weight, contradicting c_n≥μ^n. This also explains why a one-sided mass inequality alone would be insufficient.

Concatenate m₀ alphabet letters. They are uniquely readable by cutting at every admissible bridge joint. There are only O(m₀³) triples of total length l, height a and final abscissa x, whereas total tilted mass grows exponentially. For some fixed m₀ and one triple there are M₀ paths with
`M₀ μ^(−l) exp(ηa) ≥ 1`.
Concatenate a choice with an independently chosen horizontally reflected path of the same triple. Each pair returns to abscissa zero with height 2a in a fixed strip [−W,W], W≥1. Successive bridges only meet at their joints. Stack J such pairs and append one upward step, making both extreme levels unique. With r=N(t+1), take J least positive with H=2aJ+1≥r+1. Then the length L, number F of distinct choices and entropy satisfy

    L=2lJ+1,    F=M₀^(2J),    log F ≥ (L−1) log μ − η(H−1).

All constants of the alphabet and W are fixed before k tends to infinity. L/H is bounded. The final vertical step also guarantees a free horizontal landing at the top.

### A clear strip at a positive density of columns

The visited columns form an interval. Divide it from its minimum into complete consecutive blocks of width B′=4W+6 and one possible remainder. Exclude blocks containing either endpoint column. At least A=max(0,⌊k/(tB′)⌋−2) blocks remain on any low walk. Use the first A and deterministic tie breaking throughout. Each has 4W+2 central columns and two margin columns at each end.

Take a highest site over the central columns. It is internal in time and has a horizontal edge, since up is impossible. For a horizontal edge within the center, orient it with ≥2W further central columns behind its first endpoint. Both endpoints are at their column tops. This gives the flat edit. If only an outward edge is used, call the last central and two margin columns 0,1,2 in that outward direction. If column 1 has no higher site, the same flat edit works. Otherwise its top v must have an outward edge at height v, since above and inward are unavailable. Column 2 therefore has top T≥v. For T=v use that edge as flat, with column 1 now the first column. For T>v its top must have a downward edge since above and inward are unavailable. If T=v+1 the edge from column 1 followed by that upward step gives the stair. For T≥v+2 use the last vertical edge in column 2 as a wrap.

Translate and possibly reflect so the replacement data have the following form. Columns −2W through 0 have tops ≤0. Column 1 has top ≤0 except in the stair case where its top is 1. For the stair the new origin is the first margin at height v. For the wrap the new zero level is T−2 with the last central column still 0.

|Kind|Old segment, up to reversal|Approach to (0,1)|Exit|
|---|---|---|---|
|Flat|(0,0),(1,0)|one step up|descend to (1,0)|
|Stair|(0,0),(1,0),(1,1)|one step up|descend to (1,1)|
|Wrap|(2,1),(2,2)|via (1,1)|descend to (1,2), then right|

From (0,1) move W steps left to (−W,1), follow a chosen ascending path, and go W steps right to (0,H+1). In the stair case take one more step up. Step right into column 1 and use the exit shown. The bridge stays in [−2W,0] and touches its two horizontal connectors only at the joints. All new interiors are clear of the original walk and other edits. Direct subtraction gives the same extra length
`Δ=L+H+2W+2`
in all three cases. The straight side includes at least H consecutive vertices, enough to mark the block as edited.

### Counting and inversion

For any s≤A choose s blocks and one of F paths independently in each. The column interval and its partition are unchanged. Identify edited blocks by a consecutive vertical run of r+1 vertices. No original low path contains one, including at the initial phase. An untouched block cannot acquire such a run because edits replace segments entirely inside their own blocks. Within each detected block record one column for the normalized origin, the direction, kind and chronological orientation, at most 12B′ tags. The top of the straight column is at H+1 above the normalized zero, or H+2 for a stair. It recovers the zero level. The table then gives both endpoints occurring uniquely on the SAW, so the entire inserted subpath, including the choice of ascending path, is recoverable. Reversing these disjoint slices gives the original walk and chosen blocks without encoding the vertical offsets.

Divide the resulting injection bound by c_n and use c_{n+sΔ}≤c_n c_Δ^s. For each s,
`p binom(A,s) F^s ≤ (12B′ c_Δ)^s`.
After division and summation,

    p ≤ (A+1) (1+F/(12B′ c_Δ))^(−A).

By connective-constant convergence and L=O(H),
`log(c_Δ/F) ≤ (log μ+η)H + o(H)`.
Here H=Nb log k+O(1), A has order k/log k. Choose η>0 and ρ with Nb(log μ+η)<ρ<1−d. Eventually the ratio inside the parentheses after the 1 is at least k^(−ρ). Then A log(1+k^(−ρ)) dominates k^d+log(A+1), proving the claim. Apply the mean bound and take b up to the strict threshold. No value of μ was approximated. The verifier checks 831 reflected pairs and 720 normalized splices, including the wrap, direction, reversal, tags, length and phase controls. A further 343 combinations on one test path use three neighboring blocks, each unedited or edited in one of six ways. Detection uses runs of four vertices, and decoding recovers the original path and all three choices. This tests the geometric decoder alone. It does not check the infinite argument by enumeration.

## N0 · Conditional input boundaries

Let E_a(n)=exp(a√log n). CountInput(C) requires log c_n−n log μ≤E_C(n) eventually. SpreadInput(c) requires P(diameter in max norm > n/E_c(n))≤exp(−√n) eventually. Here C,c>0. These are motivated by [Lu v2, Theorem A](https://arxiv.org/pdf/2612.12470v2#page=3). This audit treats them as assumptions, with no review of that proof. For α the common pattern frequency constant, upstream takes a=c/32, h=⌊n^(1/8)⌋, width w=10h³, D=E_{5a}(n), B=1003/α²+3. Triples at consecutive gaps ≥w have collinearity probability at most B/D eventually. Subsampling and residues give

    E_a(n)/(4N) ≤ E M ≤ 2+(4+2B)k/E_a(n)

eventually uniformly over n=Nk, k≥2. Thus E M→2 along log k=o(√log n). No independence of mark times follows.

## N1 · An exact moment dual and faster conditional rate

For m marks separated by w let X be their maximum occupancy. If p bounds each triple probability, then E binom(X,3)≤T=p binom(m,3) by counting all collinear triples. For m≥2 the **exact** maximum E X over integer laws on 2,…,m with only this constraint, T≥0, is

    min( m,  min_{2≤i<m} [ i + (T−binom(i,3))/binom(i,2) ] ).

The inner envelope at m=2 is omitted. Discrete slopes of binom(x,3) are binom(x,2), increasing. Hence the chord at i,i+1 gives a lower support on all integer arguments. Rearranging gives the displayed dual constraint. A mixture of the two neighboring budgets bracketing T attains equality, or take m deterministically when T is large enough. At m=5,T=2 choose probabilities 2/3 and 1/3 on 3 and 4, giving **10/3**. The verifier checks 924 primal/dual cases. Attainment is for the relaxed moment problem. It may fail for actual walk laws.

For a simple bound use (X−2)₊³≤6 binom(X,3) and convexity, giving E X≤2+m p^(1/3), valid also for m=0,1. Divide the k marks into s=⌈w/N⌉ residue classes modulo s. This spaces marks by at least w steps and the global score is at most the sum of the class maxima. Thus
`E M≤2s+k p^(1/3)≤2+2kw/n+k p^(1/3)`.

Take γ=c/√2, u=√log n and

    h=⌊√n exp(−2γu)⌋,    D=exp(γu−4γ²)/4,
    q=⌈(Dh)²⌉,           w=10q.

Eventually q≥20, 2h≤q, 1≤D≤h and w/n=O(exp(−2γu)). Also log(4h)≥u²/2−2γu and √(u²/2−2γu)≥(u−4γ)/√2 for u≥4γ. Consequently 4D≤E_c(4h). SpreadInput at 4h bounds the tightness failure for diameter h/D. Both isolated pattern failures are ≤exp(−√(4h)) eventually by exponential frequency at q. The excess through n is ≤E_C(n) eventually, including the finitely many small lengths by monotonicity of E_C. Since √(4h) dominates 3E_C(n)+log D, the isolated-window estimate of Spaced gives p≤(1003/α²+3)/D. This step uses the existing constant, independently of the switch improvement. Combining,

    E M ≤ 2 + O(k/E_{c/(3√2)}(n)).

The lower bound improves separately to (1−o(1))E_c(n)/N since on the good diameter event the k marks occupy ≤1+n/E_c(n) columns. Both bounds are uniform in the factorization. With k≥2, k=o(E_{c/(3√2)}(n)) suffices for convergence to two. The cubic exponent is justified by the moment relaxation. No global rate optimality is claimed.
