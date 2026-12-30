# Exact upper bounds for self-avoiding walks

30 December 2026

## Results

I obtain three strict improvements over the strongest rigorous upper bounds I located. The comparisons use the full published precision I could confirm, including an exact algebraic comparison on Kagome. The numerical inequalities below are proved by the accompanying finite certificates and the arguments in this report. Priority is a separate literature question.

| Lattice | Certified upper, reduced | Exact decimal | Best previous upper located | Status |
|---|---:|---:|---:|---|
| Simple cubic | 946853293/200000000 | **4.734266465** | [Pönitz–Tittmann](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r21/pdf/) 4.7387 | N1 |
| Triangular | 846994047/200000000 | **4.234970235** | [Alm](https://doi.org/10.1088/0305-4470/38/10/001) 4.251419 | N1 |
| Kagome | 16033823/6250000 | **2.56541168** | [Guttmann–Parviainen–Rechnitzer](https://arxiv.org/pdf/cond-mat/0410241) with [Duminil-Copin–Smirnov](https://arxiv.org/pdf/1007.0575), \(g(h)\) | N1 |
| Square | 26785876447/10000000000 | 2.6785876447 | [Tomar](https://hexagonmath.org/pdf/2611.00474v2) 105432502045487/39656386815908 | N0 |
| Honeycomb, automaton test | 748243567/400000000 | 1.8706089175 | \(h=\sqrt{2+\sqrt2}\), exact | N0 |

Here \(g(h)=(h+\sqrt{h^2+4h})/2\). Exact differences on cubic and triangular are 0.004433535 and 0.016448765. Since \(2.5674465<g(h)<2.5674466\), the improvement on Kagome exceeds 0.00203482. Square improves the historical 2.679192495 by 0.0006048503, but trails both [Couronné](https://arxiv.org/pdf/2211.16146) and Tomar. No new lower record is claimed. The exact honeycomb value also gives the strict rational bracket in §6.

For clarity I use N0 for no improvement, N1 for a checked strict improvement over the best located benchmark, and reserve N2 for an externally confirmed result. No N2 claim is made. [The survey](PRIOR_ART_SAW_CONNECTIVE.md) separates published bounds, postings and estimates. In particular, [Clisby–Liang–Slade §7.2](https://personal.math.ubc.ca/~slade/se.pdf) explicitly correct the old cubic claim of 4.7114. The search is bounded by the accessible literature on the date above.

## 1. Basic growth and matrix arguments

Write \(c_n\) for the number of \(n\)-step walks from a fixed vertex with all \(n+1\) sites distinct. All five lattices are vertex transitive. Cutting at step \(n\) gives \(c_{n+m}\le c_nc_m\). For any fixed \(s>0\), writing \(n=as+b\), \(0\le b<s\), gives \(c_n\le c_s^a\max_{j<s}c_j\). Taking roots proves existence of \(\mu=\inf_{s>0}c_s^{1/s}\). Consequently the series \(\sum c_n x^n\) has radius \(1/\mu\), and convergence at positive \(x\) gives \(\mu\le1/x\).

### The positive-vector certificate

For a finite nonnegative matrix \(A\), if \(v_i>0\) and \(q A v\le p v\) componentwise, induction gives \(A^r v\le (p/q)^r v\). Thus
\[
 A^r{\bf1}\le (p/q)^r v/\min v,\qquad
 \|A^r\|_\infty\le(\max v/\min v)(p/q)^r .
\]
Applying the norm bound to an eigenvector proves \(\rho(A)\le p/q\). It already bounds every weighted path sum from a single state. This works for zero rows, transient states and reducible matrices. No eigenvalue estimate or assumption about convergence of a power method enters the proof.

### Alm's overlap argument

Fix \(0\le n<m\), \(s=m-n\), and an orbit representative for each rooted directed \(n\)-step SAW, allowing the root to move under a lattice symmetry. Let \(C_N(u)\) count \(N\)-step SAWs beginning with the **fixed representative** of \(u\). Let \(G_{uv}\) count its extensions to length \(m\) whose last \(n\) steps belong to orbit \(v\). A symmetry between representatives bijects extensions and preserves their suffix orbits. Consequently the matrix counts all actual choices from one prefix, without dividing by any suffix stabilizer.

Given a walk of length \(N+s\) starting with \(u\), retain the prefix through step \(m\) and the tail from step \(s\) through \(N+s\). The overlapping \(n\)-step walk is fixed once the prefix is specified. The tail has at most \(C_N(v)\) choices by symmetry. Ignoring additional collisions between the nonoverlapping parts can only increase this count. The two parts determine the walk, so for \(N\ge n\),
\[
 C_{N+s}\le G C_N,\qquad C_{n+rs}\le G^r{\bf1}.
\]
Multiplying by the finite multiplicities of prefix orbits at the chosen root and taking roots gives \(\mu^s\le\rho(G)\) by the finite matrix spectral radius formula (also immediate from Jordan form). In particular \(q^sGv\le p^s v\) suffices for \(\mu\le p/q\). This proves the overlap result used for comparison. A stride greater than one tests length-\(m\) windows at selected starts. Testing **all** such windows is at least as restrictive. I used single-step transfers below.

## 2. The three direct automata

Use the signed coordinate unit steps of \(\mathbb Z^2,\mathbb Z^3\). For the triangular lattice take the six cyclically ordered steps
\[
 (1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)
\]
in axes meeting at 60 degrees. The verifier packs positions as \(x+128y+128^2z\), with the last coordinate zero in the plane. Coordinate magnitudes for stored positions, differences of positions on a path, and one-step tests are at most 33 since the enforced capacity is at most 32. Balanced base-128 digits distinguish them exactly.

The state is a simple path written **backwards** from the current tip, in a local coordinate frame. Its sites \(P_0=0,P_1,\ldots,P_l\) are all known to have been visited. Consecutive remembered sites are lattice neighbors. They may have occurred far apart in time. The empty word stores the tip alone. The following rule defines an upper-bounding automaton.

1. List **every** direction \(d\) in the fixed order given in §7. Skip exactly the directions whose endpoint lies among the \(P_i\).
2. For each remaining direction the policy specifies a subsequence of indices starting with 0. Check that every index exists, that successive selected vertices are adjacent, and that the new path has fewer than \(k\) edges. Prepend \(d\) to these vertices, recenter at \(d\), and canonicalize its direction word.
3. Add one transition to the resulting state. Parallel moves retain their full multiplicity. Discover new states in breadth-first order, reading one policy instruction for every eligible move, even if its destination is already known.

The second step may discard parts of the old path while retaining a site beyond a chord. The new chord only records adjacency. It creates no new forbidden site. Induction proves the visited-site invariant for every genuine SAW, so each next SAW step is represented. For a fully specified lift, start with the identity frame and choose the first minimizing symmetry in fixed order whenever there is a tie. Remember this change of coordinates for interpreting the next physical step. The list of **move choices**, including parallel choices, then reconstructs the original walk. This proves \(c_n\le (A^n{\bf1})_{\varnothing}\). The proof does not impose a bridge or half-plane condition on local windows. It also permits spurious walks which encounter sites forgotten long ago.

### Symmetry and further reduction

For square and triangular the maps of direction indices are \(i\mapsto j\pm i\bmod D\), where \(D=4,6\), giving the full dihedral actions. For cubic the group consists of \(3!\,2^3=48\) signed axis permutations. The canonical word is the lexicographic minimum. On any nonempty word one may restrict to elements sending its first symbol to 0. These groups preserve the step set and coincidence of sites. Each frame has a bijection between physical moves and local moves, so the row sum with multiplicities is exact for the chosen rule in that frame. Stabilizers need no extra factor. In particular the policy is applied **after** choosing a canonical frame, even when a symmetric path admits several minimizing frames.

For one further exact reduction, identify states having the same sorted multiset of target IDs. In the weighted case retain the contact count with each target. For any two states in one class the multiplicity into every class is identical by summation. This defines a quotient with identical path sums by induction from the all-ones vector. Taking the minimum of the certificate weights in each class preserves the inequality by considering the minimizing row. The verifier counts these classes and checks **all** original rows. This is a sufficient merging rule. There is no claim of globally minimal DFA size.

| System | Capacity \(k\) | Reachable states | Row classes | Moves | Moves using chords |
|---|---:|---:|---:|---:|---:|
| Square | 20 | 1,972,673 | 1,635,004 | 4,400,023 | 1,364,808 |
| Cubic | 14 | 759,774 | 677,244 | 3,122,796 | 1,478,185 |
| Triangular | 14 | 1,176,560 | 975,696 | 4,023,877 | 2,184,700 |
| Honeycomb and Kagome spine, shared | 28 | 553,991 | 433,787 | 913,739 | 0 |

### How I chose the policies

I used integer search with ideas from Pönitz–Tittmann and Couronné. For each move in a candidate history, try subsequences starting at the old tip, using at most two jumps across nonconsecutive adjacent sites. Permit length \(j\) of the new path when \(j+\operatorname{dist}(\text{new tip},\text{last site})\le k\). Try continuing each subsequence until the next ordinary edge fails this budget or the history ends. The quantity in the test cannot decrease as a path is extended. Close the resulting family under candidate transitions. During normalized positive integer power iterations, periodically select a child of minimum current weight separately per move. Scale the largest new entry to \(10^{13}\), rounding up with floor one. I used 74, 45 and 50 passes for square, cubic and triangular. Retain the reachable part under the selected choices. Only the subsequence validity tests and the final inequalities are needed in verification. Neither the distance heuristic nor the quality of the optimization is an assumption.

## 3. The honeycomb transfer

In the same triangular coordinates delete the sites \(x-y\equiv2\bmod 3\). Color 0 has directions 0, 2, 4 and color 1 has 1, 3, 5. The remaining graph is the honeycomb lattice. Root the tip at color 0. A move changes color. Recentring at the new tip and sending the backward edge to direction 0 uses an odd rotation, possibly with reflection. It maps the new outgoing directions to 0, 2, 4 and exchanges the two color roles. This explains the use of the six-direction tables despite degree three. The two eligible transformations of a given first direction give the canonical word. Translations preserving color and these reorientations also show vertex and edge transitivity. The line graph is therefore vertex transitive.

For a move \(d\) absent from the stored path, count the other neighbors of \(d\) in the stored path, excluding the old tip. Call the count \(c\in\{0,1,2\}\). Append the step and keep the longest recent path whose length plus the distance back to its oldest vertex is at most 28. The verifier computes distances by breadth-first search from 0. The distance from \(d\) to \(P_i\) is the table entry for \(d-P_i\), since \(x\mapsto d-x\) interchanges the colors and preserves adjacency. The old tip alone is always eligible. Keeping a contiguous suffix preserves the visited-site invariant. Contacts are counted **before** shortening. A true contact between nonconsecutive spine vertices is charged at most once, when its later vertex is reached.

The unweighted matrix gives the honeycomb sanity bound. The same moves with weights in §4 give a separate positive-vector inequality. Counts of moves with \(c=0,1,2\) are respectively 677,603, 205,116 and 31,020.

## 4. Kagome via conflicting detours

Kagome is the line graph of honeycomb. A rooted Kagome SAW is a sequence of distinct honeycomb edges \(e_0,\ldots,e_n\) with successive edges incident. For \(n>0\), write down the shared vertex of each successive pair and coalesce equal consecutive entries into runs. The resulting \(u_0,\ldots,u_m\) form a honeycomb SAW. In fact a run has length one or two by degree three. Two separate runs at one vertex would require at least four distinct incident edges. The single edge at the change of runs joins the two successive vertices. This proof allows either orientation of the initial edge.

Fix \(0<x<1\) and weight each Kagome step by \(x\). At an internal spine vertex one can go directly from the incoming to the outgoing edge, or use the third edge as a detour. The sum of their weights is \(y=x+x^2\). Two nonconsecutive adjacent **internal** spine vertices necessarily share their third edge. They cannot both take their detours. Such contact pairs form a matching, since each internal vertex has just one free edge. For each pair the two-vertex factor is reduced from \(y^2\) to at most \(x^2+2x^3\), a ratio
\[
 a=\frac{1+2x}{(1+x)^2}\quad (0<a<1).
\]
For an \(m\)-edge spine with \(m\ge1\), let \(C\) count these internal contacts. After ignoring all additional restrictions the internal weight is bounded by \(y^{m-1}a^C\). Endpoint choices cost only a uniform constant. There are two choices for the initial shared vertex at the fixed initial edge, at most two ways to reach the first spine edge, and at most four ways to finish at the last vertex. Their weights are at most one. A single run (\(m=0\)) contributes a finite polynomial. These data determine every original sequence, so the bound counts all walks.

Let \(D\) be the sum of the transfer contact counts along a genuine spine. Contacts involving either endpoint contribute at most four in total. Every other detected pair is included in \(C\), hence \(D\le C+4\) and \(a^C\le a^{-4}a^D\). This constant handles endpoints even if the last step would be trapped. It suffices to sum \(y^m Z_m\), where \(Z_m=\sum_{\omega}a^{D(\omega)}\) over rooted honeycomb SAWs of length \(m\).

### The moment inequality

Take \(r=12\). Hölder's inequality for finite sums gives
\[
 Z_m^r\le c_m(\mathbb H)^{r-1}\sum_\omega a^{rD(\omega)}.
\]
Use \(B=10^{13}\), \(b=3741207282189\), and give a transfer with \(c=0,1,2\) integer weight \(B,b,\lceil b^2/B\rceil=1399663192831\), respectively. Write \(M\) for this integer matrix. At \(x=q/p\), with \(p/q=2.56541168\), the verifier checks
\[
 B[p(p+2q)]^r\le b(p+q)^{2r}.
\]
Thus each move weight divided by \(B\) dominates \(a^{rc}\). The sum on the right in Hölder is bounded by \(((M/B)^m{\bf1})_{\varnothing}\) by the same injective lifting as above. For the supplied vector \(w\) the verifier establishes
\[
 Q M w\le P B w,\qquad P=18253858122229,\quad Q=10^{13}.
\]
Let \(H=18477590650226\), \(J=10^{13}\). Using \(h<H/J\) from §§5–6 gives
\[
 \limsup_m (y^m Z_m)^{r/m}\le y^r h^{r-1}P/Q < 1,
\]
where the final, strict test is
\[
 [q(p+q)]^r H^{r-1}P < p^{2r} J^{r-1} Q.
\]
The root test proves convergence of the Kagome walk series at \(x\). This proves the stated upper bound. The normalized weighted matrix acts on **honeycomb spines**. The Kagome growth per physical step follows from the generating function and the moment inequality. Losing the distinction between these two lengths would invalidate the argument.

## 5. The exact honeycomb input

For completeness, here is a derivation following the [parafermionic argument of Duminil-Copin and Smirnov](https://arxiv.org/pdf/1007.0575). Only the upper direction is needed in §4. The trigonometric identities here are symbolic. All numerical checks use integers.

Orient the unit-edge honeycomb so the midpoint \(a=0\) of a horizontal edge is on the left boundary of a rectangle. The vertical sides are at \(0,3T/2\), \(T\) a positive integer. The top and bottom are at \(\pm(L+1/2)\sqrt3/2\) for positive integral \(L\). These cuts meet edges at their midpoints. A column between successive vertical cuts has two types of vertices, at horizontal offsets \(1/2,1\) from its left cut, called B and A respectively. They are connected within a column by sloping edges. The horizontal edges join adjacent columns.

Use paths between mid-edges through distinct interior vertices, with length equal to the number of vertices traversed. The initial half-edge points into the domain. Mid-edges cannot repeat, and the empty path is allowed at \(a\). Put \(z=1/h=1/(2\cos(\pi/8))\), \(\sigma=5/8\), and define
\[
 F(e)=\sum_{\gamma:a\to e} z^{|\gamma|}\exp(-i\sigma W_\gamma),
\]
where \(W\) is the total signed turn. For each interior vertex \(v\) and its incident midpoints \(p,q,r\) in counterclockwise order one has
\[
 (p-v)F(p)+(q-v)F(q)+(r-v)F(r)=0.
\]
To check this, write \(j=e^{2\pi i/3}\), \(\lambda=e^{-5\pi i/24}\). Group paths touching just one incident midpoint with their two extensions through \(v\). Those extensions account exactly for paths touching two incident midpoints, by deleting the last vertex. After a cyclic relabeling and factoring the common weight the three terms sum to \(1+z(j\bar\lambda+\bar j\lambda)=0\), since the two turns are \(\mp\pi/3\). A path touching all three midpoints consists of a stem entering by \(p\) and an almost closed simple loop at \(v\), ending at \(q\) or \(r\). Pair the two orientations. The stem lies outside the loop because it comes from the boundary without crossing it. Closing the polygon gives total turn \(\pm2\pi\). Replacing its closing turn by the entry turn changes this to \(\pm4\pi/3\) measured from the stem direction. In order \(q,r\) the signs are minus, plus. The pair therefore has factor \(j\bar\lambda^4+\bar j\lambda^4=0\). This exhausts the terms.

Sum over vertices. Contributions at interior midpoints cancel. Divide by the half-edge length and take real parts. The trivial path at \(a\) contributes \(-1\). Every other boundary path contributes \(z^{|\gamma|}\cos((1-\sigma)\theta)\), where \(\theta\) is the turn from the incoming horizontal direction to its exit direction with \(|\theta|\le\pi\). Indeed, close the path from its exit back to \(a\) along the rectangle boundary. The resulting simple polygon has total signed turn \(2\pi\) or \(-2\pi\). For example, close counterclockwise, with the interior on the left of the closing arc. From a right exit the arc and its two joins turn through \(2\pi\), from a top exit through \(2\pi-\theta\), and from a bottom exit through \(2\pi-\theta\) with negative \(\theta\). For left exits the two possibilities give the path turn \(\pm\pi\). This also follows directly by adding the right angles at the corners. The exit directions on the top are \(\pi/3,2\pi/3\), with their negatives on the bottom. All coefficients are positive. In particular a right crossing has coefficient 1, and a nontrivial left return has coefficient \(c=\cos(3\pi/8)>0\).

Let \(B_T,A_T\) be the total weights at \(z\) of right crossings and nontrivial left returns in the infinite-height strip, starting at \(a\). Increasing the height and using positivity gives \(B_T+c A_T\le1\).

**Upper direction.** Fix \(0<t<z\). A crossing of \(T\) columns uses at least \(T\) vertices. Its total weight at \(t\) is at most \((t/z)^T\). Here and below crossings can be translated vertically to fix the starting boundary midpoint, and reflected for the opposite orientation.

Index individual vertical **layers** in order of increasing real coordinate, giving B and A in column \(j\) the indices \(2j\) and \(2j+1\). Each step changes layer by one. A piece starting in its minimum layer and ending in its maximum layer, of inclusive layer width \(s\), gives a crossing. If it starts at A, prepend the B on the upward sloping edge to its left. This vertex is in a strictly smaller layer than any in the piece. If it ends at B, append the A on the upward sloping edge to its right, again in a strictly new layer. Add the two horizontal boundary half-edges. The number of columns crossed is at least \(s/2\). For a fixed start and \(s\), the padding is determined by the endpoint types, and deleting it recovers the piece. Thus the total weight with \(t\) per original vertex is at most \(C_t (t/z)^{s/2}\) with a fixed finite \(C_t\), allowing up to two extra vertices. Reflection gives the same estimate for pieces going left.

Split any rooted vertex SAW at its first vertex in the minimum layer. Reverse the first part so both arms start at the split point, which is included twice. In either arm cut after the **last** vertex in its maximum layer. This initial piece runs between extreme layers. If any vertices remain, the next starts the remainder in its maximum layer, since steps change layer by one. Repeat with left and right exchanged. The inclusive widths strictly decrease because the old extreme layer is absent from the remainder. Between pieces one may overcount by allowing all three choices of the connecting step. The two arms with their relative positions determine the walk. For counting translations one can fix a representative of each of the two types of split vertex, then translate the old root back to the prescribed root. The extra factor \(t\) for counting the split vertex twice is constant. The total weight of all walks is therefore bounded by a finite constant times
\[
 \left(\prod_{s\ge1}\left(1+3 C_t(t/z)^{s/2}\right)\right)^2 <\infty.
\]
Counting vertices instead of steps changes the whole series by one factor \(t\). This proves \(\mu(\mathbb H)\le1/z\).

**Lower direction.** Suppose \(\mu(\mathbb H)<1/z\). Then the unrestricted mid-edge series at \(z\) converges since there are at most \(4c_{m-1}\) paths with \(m\ge1\) vertices from \(a\). The top and bottom terms tend to zero with increasing height, giving \(1=B_T+c A_T\). Also \(\sum_T B_T<\infty\) since the right endpoints are on different cuts. Each return counted in \(A_{T+1}-A_T\) visits the new column. It must reach an A there, since entering at B leaves only the sloping edges for continuation. Cut at the first such A, adding its outward half-edge to both pieces and reversing the second. They give two crossings of width \(T+1\) with this vertex counted twice. Translate the second start vertically to \(a\). The two crossings determine the original by aligning their right endpoints. Thus
\[
 A_{T+1}-A_T\le z^{-1} B_{T+1}^2,\qquad
 B_T\le B_{T+1}+(c/z) B_{T+1}^2 .
\]
Here \(B_T\ge B_{T+1}>0\), so \(1/B_{T+1}-1/B_T\le c/z\). The resulting harmonic lower bound contradicts summability. This completes the proof of \(h\).

## 6. Rational sanity and comparison tests

For positive \(p,q\) on the branch \(u=p^2-2q^2>0\), the sign of \(u^2-2q^4\) determines which side of \(h\) contains \(p/q\). Testing the branch prevents a spurious success below the other positive polynomial root. The verifier checks all five upper values against \(h\) and checks
\[
 \frac{18477590650225}{10^{13}}<h<\frac{18477590650226}{10^{13}} .
\]
The respective signed residuals are \(-7683871330623762124563347691631812109375\) and \(2768632388386474885965911753378226357776\). To compare with \(g(h)\), use that \(z^2/(z+1)\) is strictly increasing for positive \(z\). With the lower bracket endpoint \(H_-/J\), the verifier checks \(p^2J<H_-q(p+q)\) for the Kagome bound. At \(z=25674465/10^7\) the corresponding right minus left difference is 78995540046250000000. At \(25674466/10^7\) using \(H/J\) it is \(-249717506706840000000\). These tests justify the decimal comparison without approximating a radical.

## 7. Independent verification

The verifier requires Python 3 and its standard library. It reads no search graph, state table, eigenvalue file or external SAW counts. The short known counts in the code are regression tests. In particular direct edge walks on Kagome and a second enumeration by runs both produce
\(1,4,12,32,88,240,652,1744,4616,12208\)
through length 9. The main inequalities still require the full reconstructions.

* The JSON in **certificates/bounds.json** specifies the lattice keys, capacities, dimensions, move counts, unreduced positive integer \(p,q\) and the exact honeycomb and moment parameters. The two spine systems share a graph. Their vectors are separate.
* Each **.v** file is a sequence of unsigned little-endian 6-byte weights without a header. Entry zero belongs to the empty word. Every other entry follows first discovery in the queue. Zero is rejected. The verifier checks file length, strict positivity, graph dimensions and every row inequality. Decimal output uses integer ceiling for uppers and floor for lowers.
* Each **.keep** file gives site-selection instructions in queue order and within a row in step order, only for admissible steps. A nonzero byte \(a\) keeps \(P_0,\ldots,P_{a-1}\). A zero byte is followed by \(\lceil k/8\rceil\) unsigned little-endian bytes whose set bits give the indices. Bit zero is mandatory. Every gap must be a legal chord. Unused data or missing choices fail. No instruction can remove a legal outgoing move.
* Square step order is east, north, west, south. Cubic order is \(+x,-x,+y,-y,+z,-z\). Triangular order is the displayed list in §2. Honeycomb uses its even-indexed directions with the deterministic distance rule of §3.
* The verifier uses exact bytes for direction words, so Python dictionary hash collisions cannot equate distinct keys. The 53,069,645 bytes of certificates contain no transition destinations. The policy only proposes which existing vertices to forget. Correctness is independent of how those proposals were generated.

The following minima are for the unreduced integer inequalities in the files. For the direct matrices and unweighted honeycomb the residual is \(p v_i-q(Av)_i\). For Kagome it is \(PBw_i-Q(Mw)_i\).

| Check | Minimum residual |
|---|---:|
| Square | 6145429900 |
| Cubic | 4734266465000 |
| Triangular | 234970235000 |
| Honeycomb | 237270335000 |
| Kagome spine | 11105900350000000000000 |

This is 5,016,989 checked weighted rows in total, counting the two checks of the common graph. All are strict. For each finite matrix the maximum actual row ratio is then strictly below the tested threshold. The results table gives conservative non-strict upper bounds.

### Reproduction and R4 parity

Run in the deliverable directory. I used Python 3.14.8 on Linux x86-64, CPU only. The three fresh processes ran sequentially. Wall times are monotonic clock differences in milliseconds and peak RSS is the Linux child-process measurement in KiB.

~~~sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B verify_saw_bounds.py
python3 -I -O -B verify_saw_bounds.py
python3 -I -B -W error verify_saw_bounds.py
python3 -I -B -W error mutate_saw_bounds.py
~~~

| Flags | Wall ms | Peak RSS KiB | Exit | Stderr bytes |
|---|---:|---:|---:|---:|
| -I -B | 60,605 | 561,436 | 0 | 0 |
| -I -O -B | 73,880 | 561,304 | 0 | 0 |
| -I -B -W error | 76,456 | 559,644 | 0 | 0 |

All three standard outputs compared byte-for-byte equal to **verification.txt**. Their common SHA-256 is
**cf70fe24bc822d3e08d991082faac0f02a7d00671da67c14862a09943184563e**.

The arithmetic audit parses both programs and rejects true division, bare assertions, inexact numeric literals and unchecked exponents. The verifier also rejects noninteger JSON numbers. The mutation runner uses actual certificate weights, input changes and in-memory variants of the verifier. It requires a specified validation failure and treats unrelated exceptions as errors. It tests selected bad rows by replaying from the start through rejection, without rewriting the delivered files. Tests on individual positive entries use substantial perturbations because a one-unit edit can legitimately preserve a slack inequality. The audit ran in 5,252 ms with peak RSS 129,064 KiB, exit 0 and empty stderr.

| Fault class | Rejected |
|---|---:|
| Arithmetic and import audit samples | 8 |
| JSON and parameter faults | 31 |
| Positive single-entry perturbations | 45 |
| Nonpositive entries | 20 |
| Site masks, prefixes and chords | 16 |
| Radical tests | 7 |
| Verifier source edits, including steps, symmetries and avoidance | 22 |
| Moment and shared-graph faults | 7 |
| Tightened matrix thresholds | 5 |
| **Total** | **161 of 161** |

There were zero survivors. Negative controls complement the mathematical proof and exhaustive row checks. They give no guarantee against every possible programming error. The manifest covers both programs, all certificates, the review, this report and the two captured outputs.
