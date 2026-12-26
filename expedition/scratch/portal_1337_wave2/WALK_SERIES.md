# Marble sets and perfect-line counts

I read all 64 final files touched by `f99b94f2e`, `793b330b8` and `02e72cd8e` at [research 48396a21](https://github.com/1337isnot1337/solved-conjectures/tree/48396a21d54077804aa0abbefeee9b02b36e828e/lean/Conjectures/Asides). The union has 6,737 lines including 470 proposed transfer rows. File names below omit `lean/Conjectures/Asides/Xkcd2529` and `.lean`. This is static analysis. [Issue 2573](https://github.com/1337isnot1337/solved-conjectures/issues/2573) records the author's verification. The local verifier covers finite arithmetic. The general derivations below are paper arguments with no local kernel replay.

## N0 · Finite law

For spacing \(N>0\), each completed self-avoiding walk of length \(Nk\) from zero has weight \(1/c_{Nk}\), where \(c_n\) counts walks of length \(n\). Mark times \(N,2N,\ldots,kN\). The code stores time in reverse. `Walk.marks_index` therefore starts at list index zero. `Lines.score_spec` finds the largest line occupancy \(M\) by integer area tests, using a vertical line for repeated endpoints. The empty set scores zero, a singleton one, and any two or more marks score at least two. At formal \(N=0,k>0\), marks collapse to the single origin and the positive-spacing conclusions do not apply.

`Transfer.transfer_eq` extends by \(N\) legal steps and discards paths with \(M>h\) after each block. Monotonicity makes this exact. With \(C_h=\#\{M\le h\}\) and \(C_{-1}=0\), the mass at \(m\) is \((C_m-C_{m-1})/c_{Nk}\) and the mean is \(k-\sum_{h<k}C_h/c_{Nk}\). `Grouped.histogram` retains each set's walk multiplicity. Equally weighting distinct sets changes the measure.

At \(N=k=4\), `Join, Split, Four, Coords, Radix, Compute, Masks, Collision, Aligned, Totals, Illustration` split at step eight, reverse one leg and test four four-step pieces. There are 100 pieces, \(10^4\) choices per leg and at most \(10^8\) quadruples. Base 17 codes cover \([-8,8]^2\). Equality tests take inputs below \(2^{13}\) in 14-bit fields. Modulo 16,383 counts the low bits since there are 10,000 fields. Base \(10^9\) separates the seven totals. Four independent 25-row groups contribute equally.

* Of 17,245,332 walks, 5,573,860 have \(M\ge3\). Scores 2, 3 and 4 have counts 11,671,472, 5,333,360 and 240,500. The mean is \(1119584/479037\).
* The exclusive triples 123, 124, 134 and 234 have counts 1,784,000, 922,528, 921,336 and 1,705,496. Reversal exchanges the marked terminal time with the unmarked start, so symmetry of those counts would be an erroneous control.
* The pictured path scores three with marks 1, 3 and 4 on \(y=3x-4\). At \((N,k)=(1,3)\), the mean is \(7/3\) with 24 of 36 walks scoring two.

`Slots, Choices, Remake, Fiber, Grouped, Grouping` use guarded 16- or 18-vertex paths enclosing sites \((2,1),(2,2)\). For \(N=1\) reorder the long pattern. For \(N>1\) change short-pattern offset 2 or 13. If both are marked, \(N\mid11\) forces \(N=11\), and offsets 8–10 work. At least \(18r\) occurrences give \(2^r\) walks with the same set. Thus the number of sets is bounded by \((N+1)^{2k}\) and by \(c_n2^{-r}+\#\{\mathrm{scan}<b\}\) for \(18r\le b,n=Nk\). For the pattern-frequency constants \(\alpha,c\), take \(d=\min(c,\alpha\log2/18)/2\). Eventually the set count is at most \(c_n e^{-dn}\), and multiplying by \(e^{dn/4}\) still leaves a bound \((\mu e^{-d/2})^n\). This does not give an algorithm to sum the multiplicities at that cost.

## N0 · Perfect and nearly perfect

Write \(H_N(k)=\#\{M=k\}\), \(U_{N,j}(k)=\#\{M\ge k-j\}\), \(P_N(k)=H_N(k)/c_{Nk}\). At a marked cut \(M\) is subadditive, so the deficit is superadditive. Both \(H_N\) and \(Z_k(t)=\sum_w e^{-t(k-M(w))}\) are submultiplicative for \(t\ge0\). `Deficit, Tilt, Near` squeeze \(U_{N,j}\) between \(H_N\) and \(e^{tj}Z_k(t)\) and use \(Z_m(t)\to H_N(m)\) for **fixed** block length \(m\). For fixed \(N\), every \(j=o(k)\) has the same count root limit \(R_N=\inf_{m\ge1}H_N(m)^{1/m}\). The corresponding probability root tends to \(R_N/\mu^N<1\).

`BridgeCost, Classes, Train, Price, Perfect` use vertical bridges, with post-start heights strictly positive and at most the final height. With \(B_N\) such bridges and \(B_{N,v}\) grouped by endpoint, the source obtains for \(k\ge2\)
\[
c_N\le B_N e^{12\sqrt N},\qquad
H_N(k)\ge B_N\sum_v B_{N,v}^{k-1}\ge B_N^k/(N+1)^{2(k-2)}.
\]
Thus \(P_N(k)\ge e^{-12k\sqrt N}/(N+1)^{2(k-2)}\) and \(\mathbb E M-2\ge(k-2)P_N(k)\). The resulting bounds are \(-\log P_N(k)/(Nk)\le16/\sqrt N\) uniformly and \(0\le N\log\mu-\log R_N\le16\sqrt N\). In particular \(R_N^{1/N}\to\mu\).

## N0 · Exact series through spacing four

\(H_N(0)=1, H_N(1)=c_N\). For \(k\ge2\), `ShortSteps, Straight, Formulas` force equal increments between marks for spacings 1 and 2. The initial multiplicities by branching factor 1 or 2 are \((12,0)\) and \((36,64)\). Hence \(H_1(k)=12\), \(H_2(k)=36+16\cdot2^k\), \(R_1=1,R_2=2\).

For \(N=3,4\) the following entries are the numerator and denominator lists of a single unoriented direction's series in increasing degree, indexed by \(n=k-2\). Multiply by the orbit size and sum at each spacing. See `Data, A3, B3, C4, D4, E4, Rational, Series, Coefficients`.

|Class|Direction|Orbit|Rows|Numerator|Denominator|
|---|---|---:|---:|---|---|
|A3|(1,0)|2|28|114,42|1,−2,−1|
|B3|(2,1)|4|7|138|1,−3|
|C4|(2,0)|2|88|774,−218,16|1,−6,1|
|D4|(1,1)|2|339|1152,−1944,612,328,−68,−112,56|1,−10,16,−2,−11,8,−2|
|E4|(3,1)|4|8|516|1,−4|

* `Tiles, Ink, Resolvent, Eliminate, EdgeCases, Pairs` multiply disjoint vertex footprints by union and send intersections to zero. With \(W_i=z\,\mathrm{mark}_i\) and edge interiors \(E_{ij}\), \(F_i=W_i(e_i+\sum_jE_{ij}F_j)\). Eliminating the leftmost rank adds its mark times two exit series, preserving both temporal orders. Taking cardinalities before multiplying would lose collisions.
* `Ranks, Placed, Normalize, Extreme` bound rank jumps by three. A jump of three occupies both skipped sites. At \(k\) marks, rank span fits within \([0,6(k-1)]\) after translation. Subtracting placements omitting rank zero counts each aligned walk once. Uniqueness of direction requires \(k\ge2\).
* `Grammar, Motor, Labelling, Band, Cover` use eight states and six letters. The code \(76+10x+9y\) after sign and coordinate normalization is collision-safe on local pieces and their possible future translates. Local coordinates are in \([-4,4]\) and a nontrivial alias would require a decrease of at least nine. State masks pass all bits at index 128 or above. `Polys, Shadow, Checker, TransferRows, Success` test polynomial recursions, failing on a missing successor. Induction decreases \(2n+\mathrm{pending}\), including zero-cost transitions from jump and back. A cutoff \(6n+3\) suffices to certify coefficient \(n\).
* Homogeneous C4 and D4 recurrences start at indices **3 and 7**. Starting them at 2 and 6 would miss numerator coefficients 16 and 56. The respective seeds are \((774,4426,25798)\) and \((1152,9576,77940,628816,5072876,40919592,330070628)\). A3 starts with 114 and 270. B3 and E4 are \(138\cdot3^n\) and \(516\cdot4^n\).
* `Compare, Dominant, RateFour` give \(552\cdot3^n\le H_3(n+2)\le780\cdot3^n\) and \(R_3=3\). The D4 sequence grows at least sevenfold each step. A geometric functional with leading coefficient 1 and earlier coefficients bounded by 3 lies between half and twice its leading term. Hence \(R_4\) is the unique root at least 8 of \(x^6-10x^5+16x^4-2x^3-11x^2+8x-2\), strictly between \(8066306486245609470/10^{18}\) and \(8066306486245609471/10^{18}\). Also \(H_4(5)=1690452\).

## N1 · Explicit finite sharpening relative to the branch

**Group endpoints by ray.** Let \(B_{N,r}\) count bridges ending on the primitive ray \(r\) and let \(D_N\) be the number of such nonempty groups. After any first bridge, take all \(k-1\) further bridges independently from one ray. Strict lower heights preserve simplicity at every join. Successive increments are positive multiples of the ray, so all marks align. The cut times recover each piece and the second piece recovers the ray. Power means now give
\[
H_N(k)\ge B_N\sum_r B_{N,r}^{k-1}\ge B_N^k/D_N^{k-2}\qquad(k\ge2).
\]
The endpoint support is exactly
\[
S_N=\{(x,1):|x|=N-1\}\cup
\{(x,y):y\ge2,\ |x|+y\le N,\ N-|x|-y\text{ even}\}.
\]
At height one the walk must go horizontally without reversing after the first step. For height at least two, step up, move \((N-|x|-y)/2\) horizontally opposite the target abscissa (either way for zero), step up, go horizontally to \(x\), and climb to \(y\). The reverse inclusion follows by parity and distance. Thus \(D_N=|\{v/\gcd(|v_1|,v_2):v\in S_N\}|\). The coordinates \((x,y)=(i+j-N,i-j)\), \(0\le j<i\le N\), give \(D_N\le N(N+1)/2\).

**Price the two unfoldings jointly.** Let \(B_{N,h}^{\rm ht}\) count bridges of height \(h\), and let \(p_h\) count ordered pairs \((A,B)\) of finite subsets of positive integers with \(B\ne\varnothing\) and total sum \(h\). The two sets may overlap. Then
\[
c_{N-1}\le\sum_{h=1}^N p_h B_{N,h}^{\rm ht}.
\]
Cut at the first chronological minimum height. Reverse and recenter the prefix to obtain a strict half-space walk or the empty path. Prepend an upward step to the recentered weak suffix. Both are now strict after their starts, of total length \(N\). Unfold each by `Unfold.unfold_half`, recording the two distinct-part span sets (empty for a zero-step prefix). Concatenate the bridges. The final height is the total span. Given the ordered sets and the bridge, the **last** visit to height \(\sum A\) locates the joint because the second bridge stays strictly above it thereafter. Cut there, rewind each half with its own length, strip the extra upward step, reverse the first half and reassemble at the origin. This supplies the injection without an extra factor for a guessed cut.

For \(q=e^{-t}\) with \(t>0\), write \(F(q)=\prod_{i\ge1}(1+q^i)\). The generating function of \(p_h\) is \(F(F-1)\). Increasing the largest member of \(B\) injects level \(h\) into \(h+1\), so \(p_h q^h/(1-q)\le F^2\). The decreasing integrand and \(\log(1+x)\le x-x^2/4\) on \([0,1]\) give
\[
t\log F\le\int_0^\infty\log(1+e^{-s})\,ds\le1-1/8=7/8.
\]
The difference in the scalar inequality has derivative \(x(1-x)/(2(1+x))\). Consequently \(p_h\le(1-e^{-t})e^{th+7/(4t)}\). With \(t=\sqrt{7/(4N)}\) and \(N\ge16\), \(3(1-e^{-t})\le3t\le1\) by \(63\le4N\). Using \(c_N\le3c_{N-1}\) for \(N\ge2\) gives
\[
c_N\le B_N e^{\sqrt{7N}}.
\]
For \(1\le N\le15\), an upward step followed by any word in north and east gives \(B_N\ge2^{N-1}\), whereas \(c_N\le4\cdot3^{N-1}\). Thus \(\log(c_N/B_N)\le2+(N-1)/2\le\sqrt{7N}\). The squared inequality reduces to \(N^2-22N+9\le0\), convex with endpoint values \(-12,-96\).

**Combine.** For \(N\ge4\), \(D_N\le5N^2/8\). With \(y=\sqrt N\), the tangent inequality \(e^{y/3}\ge e(y/3)\) gives \(e^{4y/3}\ge(65/24)^4N^2/81>5N^2/8\) by the degree-four exponential sum at one. For \(N=1,2,3\), use \(e^{4y/3}\ge1+4y/3+8N/9\). This suffices for 1 and 2. For 3 add the cubic term \(32Ny/81\) and use \(y\ge1\). Since \(7<64/9\), for every \(N\ge1,k\ge2\)
\[
P_N(k)\ge e^{-k\sqrt{7N}}D_N^{2-k},
\qquad 0\le\frac{-\log P_N(k)}{Nk}\le\frac{\sqrt7+4/3}{\sqrt N}<\frac4{\sqrt N}.
\]
Here \(P_N(k)\) uses \(c_{Nk}\le c_N^k\). The same comparison gives \(N\log\mu-\log R_N\le\sqrt{7N}+\log D_N\). The bound concerns the rare perfect event, distinct from the lower tail of the maximum.

**Asymptotic corollary and prior art.** The same argument gives \(p_h\le e^{\sqrt{7h}}\) by choosing \(t\) for \(h\). Restrict the bridge sum to \(h\le aN\), with \(0<a<1\). The omitted part contributes at most \(c_N e^{\sqrt{7N}-c_aN}\) eventually by `Subballistic.sub_ballistic`, since the endpoint alone witnesses that speed. Multiply by three and absorb the remainder into \(c_N/2\) to get \(c_N\le6B_N e^{\sqrt{7aN}}\) eventually. Letting \(a\downarrow0\) gives \(\log(c_N/B_N)=o(\sqrt N)\) and hence uniform cost \(o(1/\sqrt N)\).

The underlying Hammersley–Welsh unfolding and partition argument is N0, as in [Wallner §5.2, equation 5.17](https://www.dmg.tuwien.ac.at/drmota/Thesis_Wallner.pdf#page=80). [Hutchcroft, Theorems 1.2–1.3](https://arxiv.org/pdf/1708.09460#page=2) discusses sub-ballisticity and the walk-count excess. [Lu v2, Theorem A, equations 1.2–1.3](https://arxiv.org/pdf/2612.12470v2#page=3) states stronger asymptotic controls for both walk and bridge counts. Those estimates are unnecessary for this derivation. N1 refers to the explicit finite improvement over the branch and its marble application. No claim of optimal constants, new global bridge asymptotics or independent review of Lu's proof.

## N1 · A finite-state extension for every fixed spacing and fixed miss budget

**Claim.** For every fixed \(N\ge1\) and fixed integer \(j\ge0\), \(\sum_{k\ge0}U_{N,j}(k)z^k\) is rational over \(\mathbb Q\). This includes perfect counts. It implies algebraicity of \(R_N\). This is a paper construction. The finite checks on small spacings do not execute the general automaton.

1. For \(k\ge2j+2\), a qualifying line is unique. Two such lines would share at least \(k-2j\ge2\) marked points. This cutoff matters. Three noncollinear marks with \(j=1\) give three qualifying lines. Handle the finite prefix by direct counting.
2. Set \(L=N(j+1)\). Consecutive on-line marks in time differ by at most \(L\) lattice steps. Thus the primitive direction \(v\), signed by requiring its first nonzero coordinate positive, is one of finitely many with \(0<\|v\|_1\le L\). Translate the spatially least on-line mark to zero and index possible on-line marks by ranks \(r\) at \(rv\). Read ranks left to right with first and last occupied. No run of \(L\) blanks can separate occupied ranks, since an edge of the path through chronological on-line marks must cross that gap.
3. An occupied rank stores the predecessor and successor rank offsets in \([-L,L]\setminus\{0\}\), or the appropriate source or sink flag. Also store its **incoming** lattice path relative to its site, as an ordered sequence of unit steps. Its length is \((a+1)N\) for \(0\le a\le j\). For the source this starts at the translated walk origin. Otherwise it starts at the named predecessor. At a sink also store a terminal path of length \(bN\) with \(0\le b\le j\). Every scheduled mark internal to an incoming piece and every positive scheduled mark on the terminal piece must be off the chosen line. The original start is unmarked and may lie on the line. Count misses \(a\) and \(b\), rejecting totals above \(j\). Weight each occupied letter by \(z^{1+a+b}\) with \(b=0\) away from the sink. Blanks have weight one.
4. Require simplicity within each piece. Attribute every vertex in chronological order to its incoming piece except that it omits its initial vertex unless it is the source piece. Attribute the terminal path excluding its first vertex to the sink as well. Reject repeats within a letter and intersections between letters. These tests detect exactly vertex repetitions because the omitted joint is already represented once. All vertices attributed to a rank are within distance \(L\) of it. The last \(2L\) rank positions therefore suffice for collisions.
5. Require reciprocal offsets within the word, exactly one source and sink and connectedness. To test connectedness store the partition of occupied ranks in the most recent \(L\) positions induced by paths through all processed ranks, ignoring orientation. Join components when a new edge to an earlier rank is seen, then forget the rank falling out. Reject a component that loses its final representative, since it cannot reach any future rank and the word ends occupied. At end require one component and no dangling references. These tests force a single directed path. All counters can be bounded, including a count of marks capped at \(2j+2\) to enforce the cutoff.
6. Reading the unique directed path and translating the stored start back to zero inverts the construction. Retaining ordered pieces distinguishes equal footprints. All tests are finite-state for fixed \(N,j,v\). Let \(T(z)\) sum letter weights on transitions of a deterministic recognizer with rejections omitted. Consecutive blanks are bounded, so \(T(0)\) is nilpotent on useful states. The accepting series is \(u^\top(I-T(z))^{-1}f\) for initial and accepting vectors \(u,f\). Sum over directions and restore the finite prefix. For \(j=0\), positivity and \(1\le H_N(k)\le4^{Nk}\) give a finite nonzero radius, equal to \(1/R_N\) by the root limit. A rational function over \(\mathbb Q\) has only algebraic poles.

Finite strip transfer matrices are established N0 machinery, including [Batchelor–Yung (1994)](https://doi.org/10.1088/0305-4470/27/12/014) and the different trapped-endpoint model of [Pantone, Klotz and Sullivan, §3](https://arxiv.org/pdf/2407.18205#page=6). The local extension uses a uniquely determined line and bounded gaps in the sampled marks. No practical state count, explicit recurrence beyond spacing four, rationality for growing miss budgets or priority beyond this repository is claimed.
