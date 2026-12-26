## Q7 · What the second message costs

### A graph answer for every single-error packing

Fix a binary length-$n$ primary code $C$ with minimum distance at least three. Each primary message $c$ has $M$ equiprobable tags, each choosing a distinct position $i$ to flip. Decode exactly when the received word is in the transmitted set. Measure detection for one further *uniform* bit flip and uniform primary messages, before using any semantic constraints. This is the natural one-line version of SP §5. Different noise models give different frontiers.

Form a graph on $(c,i)$, with an edge when $c+e_i$ and $c'+e_j$ differ in one place. All these words are distinct by sphere packing. There are no internal edges at one center. The cross edges occur exactly when the centers differ on a triple $D$, with $i,j$ two distinct members of $D$. Indeed the two chosen flips must remove two of at least three disagreements. For vertex sets $S$ selecting exactly $M$ tags per center put
$$
Z(\mathbf u,t)=\sum_{S\subseteq V}t^{|E(S)|}\prod_{(c,i)\in S}u_c,\qquad
D_{\max}(M)=1-\frac{2\operatorname{ord}_t[\prod_c u_c^M]Z}{n|C|M}.
$$
Here the order is the smallest exponent after coefficient extraction. Each edge counts two silent directed flips. The polynomial lists all designs with nonnegative multiplicities, so this finite, possibly exponential formula is an attainable exact tradeoff for $\log_2 M$ tag bits. For the worst transmitted word replace twice the edge count divided by $|C|M$ by the maximum induced degree, minimized over the same sets. For a **common** position menu $A$, the edge count simplifies to
$$
\sum_{\{c,c'\}:d(c,c')=3}2\binom{|A\cap\operatorname{supp}(c+c')|}{2}.
$$
Thus any code of distance at least four admits all $n$ tags with detection one. The distinction is contact of the radius-one balls, not unused volume alone. For example $\{0000,0111\}$ and $\{0000,1111\}$ have equal unused volume but six versus zero silent edges with all four tags. The oracle exhausts the per-center menus on these examples and a four-center length-five code.

For a **block** of $l$ independent primary words, one misread bit in the entire block can always be detected with $n^{l-1}$ tags. Choose position sequences whose sum is zero modulo $n$, solving for the final digit. Any admissible one-bit change of a transmitted word must change its position label by the triple rule. The check catches that change. The upper bound $n^l$ gives asymptotic capacity $\log_2 n$ per primary word at perfect single-flip detection. No reliability claim for a positive fraction of corrupted lines follows.

### The vow has a second, optional error detector

RAW 2340–2437 supplies the parity sets, alphabet, radix and poem. Under E57 let $H_i$ be the three incidence bits of column $i$ in the displayed order. They are the seven distinct nonzero elements of $\mathbb F_2^3$. The three check columns span and the kernel has 16 words, distinguished by their first four letters. Sending $c+e_i$ gives syndrome $H_i$. Another flip $j$ gives zero exactly if $j=i$. Otherwise $H_i+H_j=H_k$ for a unique $k\notin\{i,j\}$. As $j$ varies over the other six positions so does $k$. Correction now changes the primary by $e_i+e_j+e_k$. This proves both $112/784=1/7$ and the corruption of both messages in the other cases. Addition here is binary vector addition. The base-seven digits are a separate labeling. A common $M$-position menu gives $1-(M-1)/7$.

The extracted primary is `IDOOURSLEAR`, with spacing and punctuation supplied by the story. The one-based positions `24424675367` give zero-based `13313564256`, hence $422106915$ in decimal, or `YOURS.` in the posted alphabet. There are $N=28^6$ possible six-character words, with $7^{10}<N<7^{11}$. If six characters are required, reject numerical values at least $N$ as well. This extra test is a proposed decoder, not evidence of what the recipient used.

For place value $f=7^i$, write $N\bmod 7f=af+b$ with $0\le b<f$. Only the final incomplete block of length $7f$ can leak across the cutoff. Of its $f$ digit lines, $b$ contain $a+1$ accepted digits and $f-b$ contain $a$. Thus the number of extra rejected substitutions in this place is
$$
L_i=b(a+1)(6-a)+(f-b)a(7-a).
$$
Each alternative digit has exactly one physical flip. For a uniform word the fraction caught becomes
$$
\frac{11N+\sum_i L_i}{77N}=\frac{2185}{9856}.
$$
For the actual poem, changing the most significant digit rejects five more possibilities and changing the next rejects two more. All others stay in range. This gives **18/77**, verified by the 77 individual flips.

**Optimal remapping at the same payload.** Choose any common set of $M$ tag strings in $[q]^l$, with a channel having one immediate rejection and one flip to every other digit per place, as above for $q=7$. Write $M=tq^{l-1}+r$, $0\le r<q^{l-1}$. Each coordinate direction partitions the words into $q^{l-1}$ cliques. A line of size $s$ costs $\binom{s}{2}$ silent edges. Moving one point from size $a$ to size $b\le a-2$ decreases the sum. Therefore the minimum in each direction occurs at sizes $t,t+1$. Take $t$ entire classes of coordinate sum modulo $q$ and any $r$ points from the next class. Every line meets each class once, so all minima hold simultaneously. Hence
$$
D^*(M)=1-\frac{2\left(q^{l-1}\binom t2+rt\right)}{qM}.
$$
For $M=N,q=7,l=11$, this is **$12641/14336$**. Enumerating classes, then free digits in lexicographic order, supplies an encoder and its inverse. This improves the range check while retaining every six-character payload. It assumes the same tag set for every primary sequence. If the set can depend on primary contents, apply the induced-edge optimization to the product graph instead.

### Singing Lear · What is forced and what is modeled

RAW 2320–2332 says a **symbol** records the parities of L and I and the fourth symbol on each line is determined. Neither the complete lyrics nor a truth table survives in the capture. AS §E already identifies the single-parity tensor cube. The following is exact under **bitwise even line parity**, an assumption stronger than mere recoverability. Each plane of bits gives a binary $[64,27,8]$ code. The full pair model has 27 independent two-bit symbols, hence 54 information bits. Nothing here reconstructs a recording or proves which particular array appeared.

Let $U=\ker(\mathbf1^T:\mathbb F_2^4\to\mathbb F_2)$ and $C=U^{\otimes3}$. The 27 tensors of $e_i+e_3$ for $i<3$ in each factor restrict to a basis on the inner $3^3$ box. Every line sum vanishes. Conversely the inner box forces every symbol, in increasing number of coordinates equal to 3, so the parity kernel is exactly $C$. The dual is
$$
C^\perp=(\langle\mathbf1\rangle\otimes V\otimes V)
 +(V\otimes\langle\mathbf1\rangle\otimes V)
 +(V\otimes V\otimes\langle\mathbf1\rangle),\quad V=\mathbb F_2^4.
$$
These are precisely the line checks. Their rank is 37 by dimension, giving eleven dependencies among 48 rows. Slice along one axis. A nonzero word needs at least two nonzero slices, each a smaller parity product. Equality forces exactly two identical slices. Induction from distance two proves distance eight with exactly $\binom42^3=216$ minimum supports, the $2\times2\times2$ boxes. For two bits under symbol distance the same argument gives three possible constant nonzero corner labels per minimum support.

**Permutation group.** Two distinct sites differing in $h$ coordinates occur together in $3^{3-h}$ minimum supports, because each common coordinate has three partner choices. Thus every permutation automorphism preserves Hamming adjacency on $[4]^3$. The maximal cliques are axis lines, since neighbors differing from a point in different coordinates are not adjacent to one another. After the origin is sent to the origin, permute its three lines and the three nonorigin sites on each. This exhausts the stabilizer. Indeed distances to the origin give support size, and distances to each single-axis site distinguish a matching nonzero coordinate, a different nonzero coordinate and zero by changes $-1,0,+1$. The stated operations are realized by independent alphabet permutations and axis permutations. Hence the full coordinate group is $S_4^3\rtimes S_3$ of order 82,944, also the coordinate group of the dual.

**Full enumerator.** Write $W_C(x,y)=\sum_i A_i x^{64-i}y^i$. Here are all nonzero coefficients up to the middle. Reflect by $A_{64-i}=A_i$ because the all-ones array belongs to the code.

| $i$ | 0 | 8 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_i$ | 1 | 216 | 1728 | 6912 | 24732 | 97536 | 395712 | 1128960 | 3706344 | 7755264 | 16818048 | 22468608 | 29409606 |

For a reproducible coefficient proof, let $P=U^{\otimes2}$, of size 512. Four slices must XOR to zero. Pair them by common sum $z$. Thus
$$
W_C(1,t)=\sum_{z\in P}\left(\sum_{a\in P}t^{|a|+|a+z|}\right)^2
=\frac1{512}\sum_{\chi\in\widehat P}\left(\sum_{a\in P}\chi(a)t^{|a|}\right)^4.
$$
The second identity averages the sign of the slice sum over characters, cancelling every nonzero sum by pairing characters. The oracle evaluates both expressions, using base $2^{28}$ for the second so no final coefficient can carry. Each coefficient is at most $2^{27}$. The same orthogonality over $C$ gives the classical [MacWilliams identity](https://encyclopediaofmath.org/wiki/MacWilliams_identities)
$$
W_{C^\perp}(x,y)=2^{-27}W_C(x+y,x-y).
$$
Indeed average $(-1)^{c\cdot v}$ over $c\in C$, then sum over $v$ coordinate by coordinate. The oracle prints the entire dual coefficient list and inverts the transform. The first terms are $1+48t^4+192t^6+2304t^8$, so the line checks are all minimum dual words.

**Exact syndrome decoding.** Label each site by its three incident lines, a weight-three column $H_i$ of the 48-row check matrix. XOR these labels for the error set. Reject unreachable syndromes. To decode all weights start $P_0(0)=1$ with all other entries zero, and update
$$
P_{i+1}(s)=P_i(s)+tP_i(s\oplus H_i).
$$
This splits on inclusion of site $i$. The first nonzero coefficient counts all minimum-weight explanations. Trace the two terms back to list them. This exact algorithm can be exponential, with $2^{37}$ reachable syndromes. Through weight three all $1+64+2016+41664=43745$ syndromes are distinct by distance.

For weight four a different explanation of equal or smaller weight must be disjoint, also weight four, and together the two sets form a minimum box. A four-set spanning all three coordinate pairs determines one box. In each box $70-6=64$ such sets remain after taking out the faces. Each complementary pair is a doubleton, giving $216\cdot64/2=6912$ syndromes. A face fixes two pairs and the remaining direction. The four parallel faces over the same pairs are alternatives, giving $3\cdot6^2=108$ syndromes of multiplicity four. All other $621120$ weight-four errors have unique minimum explanations. This classifies the **entire first ambiguous shell**.

**Bursts in lexicographic order $16i+4j+k$.** A known erasure set is correctable iff its columns are independent. Two potential unknown error supports are distinguishable for arbitrary bit values on them iff their union carries no nonzero word, since a word on the union can be split across the supports. The shortest nonzero span in a row is two. In a plane it is six, and in the cube 22. To see the induction, the first occupied slice must be copied site by site somewhere in later slices by parity. Its final occupied site therefore has a later copy at least one slice length away. Add the slice length to the smaller minimum span. Adjacent corner boxes attain each bound. Thus all bursts of span at most 21 are detected or correctable as known erasures.

Two unknown bursts of span at most five cannot cover a word. No plane can be covered by just one of them. Therefore both must meet every occupied plane, at least two planes. Each straddles the same plane boundary, touching at most the final row of one and first row of the other. A single row per plane is impossible. At span six two parallel faces already collide. **Unknown burst correction stops at five.** This depends on ordering. Among 32 deterministic uniform coordinate shuffles, 23 corrected every known span 22 and all 32 corrected every unknown span six, by direct rank enumeration. The null changes order only. It makes no claim about the film's physical ordering.

**Lear tag frontier.** Under one deliberate bit flip there are exactly 64 tags, six bits, and every additional one-bit error is noticed. If tags may be *any nonempty mask of weight at most three*, all 43,744 are uniquely decoded. The odd masks number $O=64+\binom{64}3=41728$. The maximum uniform detection fraction at menu size $M$ is
$$D(M)=1-\frac{2(M-O)_+}{M},\qquad 1\le M\le43744.$$
No two different primary balls have adjacent points since $8-3-3=2$. Inside each ball every even vertex has degree 64, every odd one at most 64. Selecting $a$ even vertices and omitting $b$ odd ones leaves at least $64(a-b)$ edges, also at least zero. Since $a-b=M-O$, the bound is attained by odd masks first, then arbitrary even masks. This explains why retaining many tags need not damage detection until the odd layer is exhausted. It is a binary Hamming statement, independent of a performance's choice of words.
