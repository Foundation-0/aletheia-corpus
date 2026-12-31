# ASTRA120 | Exact lifts of matrix products and one-sided canons

**The rank-47 ⟨4,4,4⟩ point fails already modulo 4.** Its 2,117-dimensional tangent image misses the carry. The same happens at ⟨4,4,5⟩ rank 63 and ⟨5,5,5⟩ rank 96. The other **17 of 20** points admit exact ternary signings over the integers. This decides all moduli $2^j$ for these points. It gives no lower bound against different decompositions of those ranks.

**The first strongly one-sided binary motif occurs in $A_4$ at order 12.** Every one of its 21,504 right-only motif / partner pairs lifts freely modulo 4. At order 24 the situation changes. An explicit obstruction in $A_4\times C_2$ persists through arbitrary odd-order kernels. Over $\mathbb F_3$ the first strongly one-sided motif occurs at order 6 for field coefficients and at order 12 for subsets.

## 1. Scope and exact conventions

Paths below start in the sibling `../t0_raw/`. I used the parent harvest receipt as a map, inventoried the files and inspected all 16 manuscript texts. The four named papers receive the proof audit below. “Blinded” here means independent calculations without relying on claimed replay results. The statements and authorship were visible. I make no formal-proof, publication-priority or independent authorship certification.

In `fastmatrixmultiplication/schemes`, the 1,556 JSON files have no true Z2 flag. All 1,355 Mathematica files contain negative coefficients, all 44 expression files have a minus on a variable after space removal, and all 123 numeric text schemes contain negatives. The 226 Maple files are signed tensor files. The loader conventions are at `src/schemes/scheme.py` lines 215–240, 242–282, 318–359. Neither `factorizations_r.npz` nor a signed Z or ZT file becomes a native binary record just because reduction is possible. No further Z2 records were found. For example, the AlphaTensor ZT directory entry for the 4-cube uses 49 terms. The support-preserving CP-SAT formulation in `lift_schemes.py` and `src/lifting/ternary_solver.py` allows only signs at nonzeros. The free test below also allows a zero to become 2.

The binary input is `known/alpha_tensor/factorizations_f2.npz` under that scheme root, SHA-256 `70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da`. The verifier requires exactly the 20 sorted triples with $2\le m\le n\le k\le5$. It reads NPY v1 headers, little-endian signed 64-bit arrays and, for the 16 rectangular entries, the three C-order integer payloads in object-array opcode streams. No pickle is executed. The verifier checks dimensions and binary alphabets.

### Fixed target and gauge choices

Let $a=mn,b=nk,c=km$. In trace order, the only ones of $M$ occur at $(in+j,jk+h,hm+i)$ for zero-based $i,j,h$. The ambient size is $abc=(mnk)^2$. Reshaping to $m^2,n^2,k^2$ groups the two indices of each size together. For the canonical binary representatives form $E=\sum_r u_r\otimes v_r\otimes w_r-M$ over the integers. The verifier requires every entry even before taking $C=E/2\bmod 2$. This is the relative carry, with obstruction its class in the cokernel.

Writing each factor as its representative plus twice a correction gives the necessary and sufficient condition
$$
L(x,y,z)=\sum_r(x_r\otimes v_r\otimes w_r+u_r\otimes y_r\otimes w_r+u_r\otimes v_r\otimes z_r)=C
\quad(\mathbb F_2).
$$
Every mixed correction vanishes modulo 4. Changing representatives adds an image vector. For a specified lift modulo $2^j$, replace $E/2$ by the new residual divided by $2^j$ and use the same $L$. Failure of one higher branch alone would not rule out other branches. Here the positive certificates work simultaneously at every level.

The sign matrix $S$ retains only the $s$ columns at ones. A solution flips the indicated ones to $-1$. Free and sign solution dimensions when consistent are $R(a+b+c)-r$ and $s-r_s$, respectively. Per-term rescalings with sign product 1 give $2R$ independent gauge directions in either kernel since all factors are nonzero. Quotienting by them subtracts $2R$ from either dimension.

For clarity I also tested narrower meanings of diagonal equivalence. $G$ has one sign variable per coordinate of each entire leg, giving $M_{xyz}(g_x+h_y+l_z)$, and $P$ one sign per term, giving the span of the binary summands. Neither system alone works in any row. Their concatenation works exactly for **222 and 225**. The kernel of $G$ consists of $g_{ij}=a_i+b_j,h_{jh}=b_j+c_h,l_{hi}=c_h+a_i$ by subtracting equations at a fixed reference index. The parameters have one common constant redundancy. Thus $r_G=a+b+c-m-n-k+1$. Allowing a diagonal target sign as well as free or support signs cannot improve feasibility since its columns already lie in both images.

### Complete census

The tag concatenates $m,n,k$. Columns give rank of the decomposition, carry weight, derivative rank and cokernel dimension, support size and restricted rank, then ranks of $G,P,[G\ P]$. **Z** means a support signing was multiplied out and verified entrywise over $\mathbb Z$. **fail** means even the free system is inconsistent modulo 4, hence also modulo 8 and over the integers. Every row passed modulo 2.

|Tag|R|wt C|r|defect|s|r_s|r_G|r_P|combined|result|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 222 | 7 | 24 | 61 | 3 | 42 | 25 | 7 | 7 | 13 | Z |
| 223 | 11 | 27 | 127 | 17 | 59 | 33 | 10 | 11 | 20 | Z |
| 224 | 14 | 84 | 218 | 38 | 105 | 70 | 13 | 14 | 26 | Z |
| 225 | 18 | 76 | 333 | 67 | 117 | 72 | 16 | 18 | 33 | Z |
| 233 | 15 | 79 | 266 | 58 | 107 | 72 | 14 | 15 | 28 | Z |
| 234 | 20 | 94 | 441 | 135 | 138 | 90 | 18 | 20 | 37 | Z |
| 235 | 25 | 132 | 671 | 229 | 178 | 119 | 22 | 25 | 46 | Z |
| 244 | 26 | 181 | 747 | 277 | 209 | 150 | 23 | 26 | 48 | Z |
| 245 | 33 | 226 | 1116 | 484 | 266 | 187 | 28 | 33 | 60 | Z |
| 255 | 40 | 325 | 1669 | 831 | 346 | 257 | 34 | 40 | 73 | Z |
| 333 | 23 | 129 | 532 | 197 | 167 | 112 | 19 | 23 | 41 | Z |
| 334 | 29 | 136 | 853 | 443 | 211 | 141 | 24 | 29 | 52 | Z |
| 335 | 36 | 285 | 1281 | 744 | 317 | 235 | 29 | 36 | 64 | Z |
| 344 | 38 | 244 | 1385 | 919 | 304 | 216 | 30 | 38 | 67 | Z |
| 345 | 47 | 328 | 2048 | 1552 | 396 | 288 | 36 | 47 | 82 | Z |
| 355 | 58 | 520 | 2996 | 2629 | 544 | 411 | 43 | 58 | 100 | Z |
| 444 | 47 | 396 | 2117 | 1979 | 450 | 347 | 37 | 47 | 83 | fail |
| 445 | 63 | 477 | 3269 | 3131 | 571 | 425 | 44 | 63 | 106 | fail |
| 455 | 76 | 674 | 4674 | 5326 | 721 | 546 | 52 | 76 | 127 | Z |
| 555 | 96 | 980 | 6836 | 8789 | 962 | 743 | 61 | 96 | 156 | fail |

### Three minimal dual certificates

For each support $I$ in Appendix A, take $D_q=1_{q\in I}$ with $q=(xb+y)c+z$. To obtain the requested grouped shape write $x=in+j, y=j'k+h,z=h'm+i'$ and place this bit at $(im+i',jn+j',hk+h')$. Thus no square-leg assumption is needed.

**One-line contradiction for each failed row:** $0=(\bigoplus_{q\in I}L_q)X=\bigoplus_{q\in I}C_q=1$.

The verifier checks both XORs directly and checks the respective restricted row ranks **271, 319, 540** on supports of **272, 320, 541** entries. Thus each restricted left kernel has dimension one, generated by the all-ones dependency. No proper subset is a detector. This is inclusion-minimality (a circuit). I have no global Hamming-minimum claim. Discovery used elimination with sparse rows favored, retaining a dependent row of wrong parity and its independent predecessors. Replay checks the frozen supports and also finds fresh dependencies by a fixed pivot order. For positive rows `solve` sets free variables to zero with highest-bit pivots and `add(terms,xs,-2)` reconstructs the integer witness.

## 2. Dyadic cancellations

I parsed all ten sparse records in `fmm-oblique-records/schemes_classic_le16`, checked coordinate uniqueness, bounds, reduced coefficients, term counts and products of leg denominators. Seven have odd prime denominator factors and are outside the pure dyadic census. All three dyadic files have integral first two legs. Their output convention uses $ik+h$ in place of $hm+i$. Decimal metadata are read as strings.

For a nonzero vector let its valuation be the minimum among its nonzero coefficients. Strip that power of two from each factor, leaving primitive integer factors. For each term let $v$ be the sum of the three valuations, the exact valuation of its outer product. Write $E=-\min v$ and $S_j$ for the sum of the primitive outer products with $v=j-E$. Thus $2^ET=\sum_j2^jS_j$. The reported denominator is exactly $2^E$, minimal for clearing the terms individually. The total tensor itself is integral.

|shape|R|$2^E$|term counts from $v=-E$ through 0|odd incidences in $S_0$|distinct cells hit|$v_2(S_0)$|
|---|---:|---:|---|---:|---:|---:|
|9×11×11|702|256|48,40,252,12,0,0,0,113,237|58,752|3,594|4|
|9×11×15|949|64|600,0,0,0,0,26,323|2,771,192|213,064|6|
|11×11×16|1224|8|104,310,449,361|1,046,784|284,320|1|

These are actual nonempty mod-2 dependencies. Every cell receives an even number of odd contributions. For signed integral carries set $H_0=0$ and $H_{j+1}=(H_j+S_j)/2$ for $0\le j<E$. The two lists below give the support sizes over the integers and after reduction modulo 2, in order $H_1,\ldots,H_E$.

|shape|nonzero|odd|
|---|---|---|
|9×11×11|76132,231013,63233,6297,6297,6297,6297,14518|0,0,0,0,0,0,462,12667|
|9×11×15|4839,4839,4839,4839,4839,10943|0,0,0,0,0,10605|
|11×11×16|280008,150170,30217|176864,113172,27204|

The checks are $H_j+S_j\equiv0\pmod2$ at each division and **$H_E+S_E=M$ over the integers**. The latter proves the full cleared identity by telescoping. In particular the 11×11×16 leading relation has nonzero first carry, exactly canceled modulo 2 by its next layer. These are carries for the given scaled identity. There is no reduction homomorphism from $\mathbb Z[1/2]$ to $\mathbb F_2$ preserving 1.

For speed, each output vector is packed as $\sum_z a_z2^{wz}$. With $B=2^E+\sum_r2^{j_r}\prod_{f\text{ in }r}\|f_{\rm primitive}\|_\infty$, $w=\operatorname{bitlength}(B)+2$ leaves a signed guard bit. All intermediate coordinate magnitudes are bounded by $B$. Adding $2^{w-1}$ in every lane before inspecting low bits prevents borrows. The high bits after biasing by $2^{w-1}$ and by $2^{w-1}-1$ distinguish negative, zero and positive. After checking evenness in every lane, a whole-integer right shift is exact by linearity. Uniqueness follows by reduction modulo $2^w$ one coordinate at a time.

## 3. One-sided group rings

Write $J=\sum_{g\in G}g$ and $\epsilon$ for coefficient sum. A weak example is a pair $AB=J, BA\ne J$. A strong example additionally rules out **every** $X$ with $XA=J$. In tables, right means $AB=J$ is solvable with $A$ fixed. For permutation groups use lexicographic order of image tuples on $0,\ldots,d-1$, composing the right permutation first. A mask $u$ denotes the subset of set-bit indices. A cyclic factor of size $m$ appended to a group of order $n$ uses index $i+nj$.

### Quotient and lifting theorem

Let $\pi:G\to Q$ be onto, kernel size $h$, $\pi_*$ sum coefficients in each fiber, $\iota$ copy coefficients to every element of a fiber, and $s$ choose one representative per fiber and extend linearly. Over any commutative coefficient ring,
$$
X\iota(Y)=\iota(\pi_*X\,Y),\quad
\iota(Y)X=\iota(Y\pi_*X),\quad
\pi_*J_G=hJ_Q.
$$
Indeed the coefficient at $g$ in the first product sums $X_x Y_{\pi(x)^{-1}\pi(g)}$, which groups by $\pi(x)$. The other identity follows by the same argument on the right.

**Fixed-pair transport.** Suppose $AB=J_Q$ over $\mathbb F_p$. Then $(\iota A,sB)$ is a canon, and $\iota A$ has a left partner exactly when $A$ does, since $\pi_*$ is onto and $\iota$ injective. If $p\nmid h$, for every $j\ge1$ this pair lifts freely to $J_G$ over $\mathbb Z/p^j$ iff the original pair lifts to $J_Q$. In one direction apply $\iota,s$ to a lift. In the other project a lifted pair $U,V$ and take $(h^{-1}\pi_*U,\pi_*V)$, which has the correct reductions and product. This is a statement about prescribed reductions of both operands. It applies also to compatible towers. An integer obstruction follows from any failed finite level.

The free first correction to a canonical pair satisfies
$$
XB+AY=(J-AB)/p\pmod p.
$$
As in the tensor case the mixed term disappears. Under this transport a dual detector $D$ pulls back to $\iota D$. Pairing with any correction factors through $\pi_*$ and gives zero, while pairing with the carried residual multiplies its old value by $h$. For sign-only lifts at 2 restrict corrections to the two original supports. A literal $0,1$ lift is unique. Dense $\pm1$ entries all reduce to ones and cannot encode subset zeros. In the regular matrix representation the same group-ring tests apply to convolution matrices because the representation is faithful.

### Exhaustive search through order 24

If $G$ has a normal subgroup $N$ of odd order with 2-group quotient, the two solvability conditions both equal $\pi_*A\ne0$. Necessity follows by projection. In the quotient the augmentation ideal $I$ is nilpotent by induction using a central involution $z$. The kernel of quotienting by $z$ is generated by $1+z$ and squares to zero. For nonzero $a$ take the last nonzero $aI^k$. Every element therein is fixed by right translation, so a nonzero one is $J$. Invert for the left argument and use the fiber identities to lift. The same proof over $\mathbb F_p$ uses a central element of order $p$, $(1-z)^p=0$, normalization of a nonzero scalar, and a kernel of order prime to $p$ for the projection criterion.

The verifier constructs **all** groups of orders through 24 up to isomorphism, including abelian intermediates. Completeness follows by solvability. Prime powers use the center. For orders 6, 10, 14, 15, 18, 20, 21, 22 a Sylow subgroup for the largest prime is normal by the Sylow counts. At 12 and 24 there are one or four Sylow 3-subgroups. In the latter case conjugation gives a nontrivial image in the solvable $S_4$ (use $1<V_4<A_4<S_4$), with smaller kernel. This covers all remaining composite orders. A nontrivial solvable group has a cyclic quotient of prime order $p$.

Given its kernel $K$ and coset generator $t$, enumerate automorphisms $\phi$ of $K$ and $h\in K$ with $\phi(h)=h,\ \phi^p=\operatorname{Inn}(h)$, then multiply $xt^i yt^j=x\phi^i(y)h^{\lfloor(i+j)/p\rfloor}t^{(i+j)\bmod p}$. The conditions make conjugation and wraparound consistent. Equivalently quotient $K\rtimes_\phi\mathbb Z$ by the central relation $t^ph^{-1}$. Isomorphism testing extends partial bijections by every possible image of the next generator, closing under products. Order and centralizer signatures only prune. Retained tables are checked for associativity.

|order|nonabelian types|weak possible|normal odd Hall|strong possible|
|---:|---:|---:|---:|---:|
|6|1|1|1|0|
|8|2|1|2|0|
|10|1|1|1|0|
|12|3|3|2|1|
|14|1|1|1|0|
|16|9|9|9|0|
|18|3|3|3|0|
|20|3|3|3|0|
|21|1|1|1|0|
|22|1|1|1|0|
|24|12|12|9|3|
|total|37|36|33|4|

For a nonnormal cyclic subgroup $H$, choose two elements in a common $Hx$ and distinct $xH$-type cosets. Extend them to one representative of each $xH$. The transversal times $H$ tiles exactly, while the reverse has a repeated element and so misses another. Otherwise the verifier solves the joint linear problem for every candidate motif until a witness or exhaustion. Reducing paired columns $(Ag,gA)$ detects whether the reverse is forced to equal $J$ on the first equation's solution set. The minimum weak example is $S_3$ with masks 3 and 13, an exact integer right tiling.

For the 33 normal cases the formula accounts for every motif. With $n=|G|$, $q$ its 2-part, $2^n-2^{n-q}$ pave both ways and $2^{n-q}-1$ nonzero motifs pave neither. The four other types are identified by explicit isomorphism. For each, membership of $J$ in the spans of $Ag$ and $gA$ gives the following exhaustive counts. At order 24 the program marks every nonzero mask in each two-sided translation orbit $xAy$ after one pair of span tests. Both properties are invariant by absorbing group units into the partner and using $xJ=Jy=J$. At order 12 every mask is tested separately.

|group|tested representatives|neither|right only|left only|both|
|---|---:|---:|---:|---:|---:|
|$A_4$|4095|783|96|96|3120|
|$A_4\times C_2$|61127|798975|87552|87552|15803136|
|$\mathrm{SL}_2(3)$|59803|794943|103296|103296|15775680|
|$S_4$|31761|430335|382464|382464|15581952|

### Sharp first obstruction for strong binary pairs

For $A_4$ enumerate all partners of each right-only motif by successive XOR doubling of its translate list. Of **21,504** pairs, **576** are literal tilings (exactly the pairs with $|A||B|=12$, since counts are positive odd). All 21,504 pass the free mod-4 image test. The support-preserving results are finer.

|mod-4 signs|mod-8 signs|integer signs|pairs|
|---|---|---|---:|
|no|no|no|1728|
|yes|no|no|7488|
|yes|yes|yes|12288|

Here “signs” means exactly $\pm1$ on the supports, including at precision 8. Free odd units modulo 8 are a larger set. The verifier checks mod 4 by linear algebra, then tries sign assignments modulo simultaneous negation on representatives under $(A,B)\mapsto(xAh,h^{-1}By)$. Such translations preserve all three tests. The orbits are disjoint and cover the computed pair list. The $A_4$ product at masks 29 and 105 is 3 at indices 0 and 3, 1 elsewhere. Mask 462 annihilates all allowed sign columns and sees exactly one of those two positions. Mask 3584 gives $AV=0$ with $\epsilon V=1$ over $\mathbb F_2$, excluding every left partner.

**At order 24** use $G=A_4\times C_2$ with masks
$$
(A,B,V,D)=(11705415,6825229,16518656,368946).
$$
The integer convolution in index order is
```
3 7 5 3 5 5 5 3 5 5 5 3   5 3 5 7 3 3 3 5 5 5 5 5
```
Modulo 2, $AV=0$ and $JV=J$, precluding a left partner. For $D$ supported at $1,4,5,8,13,15,16,18$, the verifier checks
$$
\langle D,gB\rangle=\langle D,Ag\rangle=0\quad(g\in G),\qquad
\langle D,(AB-J)/2\rangle=1\pmod2 .
$$
Thus order 24 is the **least possible for a strongly one-sided pair obstructed under free lifting modulo 4**. This conclusion combines exhaustive exclusions with a positive obstruction. The transport theorem gives infinitely many more such pairs in groups surjecting onto this one with odd kernel. The verifier also checks the transported certificates for cyclic kernels of orders 3 and 5. These results and the transport argument were derived here. I have not established historical priority.

### Odd primes

For every odd prime $p$, use $D_{2p}=\langle r,s\mid r^p=s^2=1,srs=r^{-1}\rangle$. Let $t=1-r$, $A=t(1-s)$, $B=2^{-1}t^{p-2}(1+s)$. Since $st^{p-2}= -r^{-(p-2)}t^{p-2}s$, we get
$$
AB=2^{-1}t^{p-1}(1+r^{-(p-2)})(1+s)=J.
$$
Indeed $t^{p-1}=\sum_{i=0}^{p-1}r^i$ in this field. Yet $A(1+s)=0$ and $J(1+s)=2J$. This proves strong one-sidedness. The identity is checked for all odd primes through 31.

At $p=3$, $S_3$ is smallest since lower orders are abelian. Direct enumeration of all $729^2$ coefficient pairs gives 6,318 ordered solutions, 654 right-paving motifs and 18 right-only motifs. Take $A=(0,0,1,2,1,2)$, $B=(0,0,0,0,1,1)$, $V=(0,0,0,1,0,1)$. Then $AB=J$, $AV=0$ and $\epsilon V=2$. None of the 18 is a subset. For a **subset** example take $S_3\times C_2$, use the first $A_i$ copies of element $i$ and both copies of each element in $B$. The fiber formula gives $J$, and the inflated $V$ still excludes every left partner. Below 12 the remaining nonabelian possibilities have orders 8 and 10. If $3\nmid |G|$, a right paving forces $\epsilon A\ne0$ so $(\epsilon A)^{-1}J$ is a left partner. Thus 12 is sharp for strong subset motifs. The weak $S_3$ tiling works also mod 3, as its reverse misses a cell.

## 4. Proof audit

Line ranges are physical, one-based LF lines of the harvested `budnitz_pdfs/*.txt` (`cat -n`, including page breaks). Some displayed powers and binomials were split in extraction. The findings below concern mathematical assertions. Bibliographic priority, historical computations and claims about authorship or compiler logs are separate from proving the results. The four complete Lean/replay packages are absent from this snapshot.

### 4.1. `no-binary-proper-lifting-has-algebraic-degree-two.txt` — sound

* **Definitions and invariants, 14–23, 31–113.** Grouping the unique multilinear normal form by positive separation gives $B_d$. At least one is nonzero. The minimum $e$ of their $(1+X)$-valuations is at most $k-2$. For the minimizing separations $D$, $P=\sum_{d\in D}(X^{k-1+d}+X^{k-1-d})$ has a unique leading term. Each pair is a monomial times $(X^d+1)^2$, so $2\le r=v_{1+X}(P)\le2k-2$.
* **Lemma 4, 142–213.** In $R=\mathbb F_2[t]/t^n$, $t=1+X$, inversion takes $t$ to $X^{-1}t$, preserving each ideal. Constant coefficient of $u(X)w(X^{-1})$ computes the dot product. In the squared Walsh sum substitute $y=x+u$. The constant cancels and the inner character sum equals $2^n$ precisely on the radical of the polar form, zero elsewhere.
* **Theorem 1, 124–134 and 245–347.** For powers of two $n\ge\max(2k-1,1+e+r,2r)$ use $v=t^{n-1-e}\ne0$. The reindexing $j=i+r'$ of each slot $r'$ gives ordinary multiplication by the coefficient polynomial. Thus $vB_d$ is zero or $t^{n-1}=\sum X^i$, the latter exactly for $d\in D$. Cancellation of $t$ at lines 300–301 occurs in the polynomial domain before reduction. The polar operator multiplies by $X^{1-k}P$, with distinct positive and negative shifts. Its kernel is $t^{n-r}R$, dimension $r$.
* **Vanishing and conclusion, 350–423.** Both $vA\bar u$ and $u\bar u$ vanish on that kernel, by valuations $2n-1-e-r$ and $2n-2r$ respectively. Multiplication by a shift still leaves zero. This kills the linear and quadratic parts separately. Thus $W^2=2^{n+r}$, impossible for a nonzero component of a permutation. Corollary 2 follows also on the infinite line by periodic repetition.
* **Bounds and edges, 135–140, 425–432.** The coarse $4k$ threshold follows from the degree bounds. At $k=2,n=4$ the absolute value is 8. Repetition propagates collisions to all multiples, without claiming the same Walsh formula there. For $P_0$ the least power of two at least $k$, $4P_0<8k$ and $4P_0\mid P_0^2$ strictly for $k\ge5$. At $k=9$ these lengths are 64 and 256. Lines 24–29 and 445–449 describe predecessors, including a removed announcement. None is needed in this proof.
* **Finite replay.** The verifier checks the mask, radical rank and direct character sums at the first qualifying power for every quadratic rule through four slots. The counts at $(k,n)=(2,4),(3,8),(4,8),(4,16)$ are 8, 112, 1,760, 256, including both constants.

**Sharp nonlinear degree.** The known Patt rule $f(a,b,c,d)=b+(1+a)c(1+d)$ has cubic coefficient 1. Center the output on $b$. It flips exactly in context $0\star10$. A triggered center rules out simultaneous triggers at offsets $-2,-1,1,2$ by conflicting required bits. Its own context therefore survives. Equivalently the verifier composes the local rule twice on all 128 seven-bit windows and always gets the original central bit. This proves an involution on every ring, including windows with identified positions. Shifting to the paper's output convention preserves bijectivity. A cubic on three bits has odd truth-table weight since the full monomial coefficient is the XOR of all values. A permutation on the three-ring would require balanced output bits, an impossibility. Fewer slots cannot support degree three. Thus the smallest possible nonlinear degree is three and its smallest diameter is four. See [Haugland and Omland, Question 2.3 and the following paragraph](https://arxiv.org/pdf/2411.00721#page=7) for attribution.

### 4.2. `one-sided-mod-two-canons.txt` — sound, with a reproducibility qualification

* **Lines 25–45, 50–75.** The dihedral law, anti-involution and Proposition 4 follow by inversion and the last nonzero ideal-power proof in §3. It covers $a=0$ too.
* **Lines 77–135.** The subgroup of odd-order rotations is normal. Lemma 5 follows from the fiber identities. Theorem 1 and Corollary 2 follow by the 2-group criterion and surjectivity of projection. A kernel of dimension $2n-2^{a+1}$ gives exactly the stated count. In $D_{24}$ it is $2^{24}-2^{16}=16,711,680$ paving motifs. Existence on each side permits different partners.
* **Lines 137–163.** The permutation map is outsourced at 142–144, so the indices alone do not specify a multiplication table. Lexicographic even permutations as in §3 recover the displayed witness. Masks $(29,56,7)$ give $AB=J$ over the integers, $AV=0$ modulo 2 and $JV=J$ modulo 2. This independently proves Theorem 3. The complete $A_4$ counts agree.
* **Lines 165–169, 172–227.** For orders 4,6,8,10,12 the direct dihedral counts on either side are 15,48,255,768,3840. Adding the $A_4$ domain gives $15+63+255+1023+4095+4095=9546$ nonzero masks tested as claimed. The Lean counts and axiom inventory are unavailable for replay. No mathematical gap remains in the witness.

### 4.3. `binary-correlation.txt` — main theorem and numerical checks confirmed

* **Lines 9–25.** The inequality is a cross-product statement, meaningful even when the odds ratio is undefined. A rank-four restriction suffices for an $S_8$ minor because no nonloop contraction can preserve rank, and deletion in a simple representation introduces no loops. Fundamental circuits determine binary coordinates once a basis is fixed. The displayed columns agree with [Huh, Schröter and Wang, pp. 3–4](https://arxiv.org/pdf/1806.02675#page=4).
* **Lines 26–39.** Both products have the same weight homogeneity. The positive-axis quadratic criterion is correct also when the leading or constant term vanishes. Enumeration by independent subsets and basis-incidence bitsets verifies all 76,944 triples on the 128 supersets of $S_8$, including 48 negative linear coefficients. At $(8,15,1)$ the affine masses have constant/slope pairs $(8,4),(8,8),(4,4),(4,8)$ and give $32(x-1)^2$. Thus $9/8$ is sharp.
* **Independent proof bypassing the cited minor theorem.** Any ordered triple of distinct nonzero vectors is carried by $\mathrm{GL}_4(2)$ to $(1,2,3)$ if dependent, $(1,2,4)$ otherwise. In the dependent case the third is the sum of the first two. In the independent case extend to a basis. For each representative all $2^{12}$ subsets of the other vectors are tested. Basis masks are restricted by excluding every basis containing a deleted column. This covers all simple rank-four cases, with lower-rank sets contributing zero. For each of the four classes, the bases containing the varying element give the slope and the others give the constant. The test is $A,C\ge0$ and $(B\ge0\text{ or }B^2\le4AC)$ for $Ax^2+Bx+C$.
* **Lines 46–51.** In the [rank-five construction, §5](https://arxiv.org/pdf/1806.02675) use $(1,2,4,8,16,30,29,27,23,31)$ and ordered pair $(31,16)$. The masses $(32,16,56,32)$ give $8/7$. The note omits the identity of the two extra columns. Testing all 210 unordered extensions, plus the original and 21 single extensions, removes that ambiguity. With $u$ columns the counts are $\binom u2(u-2)$ and $2(u-2)(u-3)$ at the distinguished pair for the second test. For one chosen double extension the sums are 11,415 and 3,316. For the full search they are 149,355 and 40,936. Every quadratic passed for $8/7$. Fixed weights $1/2$ and 2 use denominator clearing. For [Larson's matrix on page 4](https://arxiv.org/pdf/2607.02208#page=4), append to $I_9$ the cyclic shifts of the column supported at $0,1,3,6$. There are 14,848 bases and all 2,448 one-variable tests pass.
* **Lines 52–57.** These checks establish the scoped results only. I did not authenticate the supplementary Lean run, the historical software claims or the literature-wide status of the unrestricted conjecture.

### 4.4. `thresholds-for-a-modular-intersection-bound.txt` — sound

* **Lines 11–39.** The quantifier is universal in $k,L$ at each positive $n$, with **at most** $t$ size residues. A one-residue counterexample can therefore refute the two-residue assertion. The empty family needs no rank argument.
* **Lines 41–61.** Greedy blocks stop before size $k$ since otherwise the maintained intersection would violate the hypothesis. Maximality forces every later first set to intersect the final intersection in an allowed residue. Lucas gives $\binom{s+q-1-r}{q-1}\equiv1_{s\equiv r\bmod q}\pmod p$ by testing the low digits for all $p-1$. Vandermonde expands it in $\binom{s}{j}$, evaluating degree-$j$ elementary symmetric polynomials. Summing over forbidden residues gives a triangular evaluation matrix with unit diagonal. Thus the number of blocks is at most the restriction rank. Lines 66–82 follow because a particular $j$-set belongs to a random maximal chain with probability $1/\binom nj$ and a chain contains at most $k-1$ family members.
* **Lines 84–100.** The needed inclusion-rank estimate has the independent proof below. At $n=2q-3$, $q-1$ is central. Below this size the indicated uniform layer strictly exceeds $\binom n{q-1}$, including $n=1$ where the proposed bound is zero. At $q=2$ the smaller range is empty.
* **Lines 102–127.** For $q=4$ the two low bits are $e_1,e_2$. Every two-point set is an affine line. If parity is fixed, substitute for the last coordinate and multilinearize. The dimension bound is $\sum_{j=0}^3\binom{n-1}j=\binom n3+n\le\binom n3+\binom n2$. Otherwise $P=e_2+be_1+c$ vanishes. In a relation among $P,x_iP$ the cubic coefficients give $a_i+a_j+a_h=0$ for distinct indices. For $n\ge4$ a pair disjoint from two chosen indices forces their coefficients equal, then all are zero. The quadratic part kills the coefficient on $P$. Removing $n+1$ dimensions proves the bound. At 3 the chain estimate suffices, while at 1 and 2 all singletons give the stated failures.
* **Lines 128–132.** A missing residue has a nonzero indicator for $n\ge3$ because all four weights 0 through 3 occur. Removing one dimension suffices. At smaller positive sizes the stated sum dominates the central coefficient. The exact thresholds are therefore $2q-3$ for one residue, and 3 and 1 for two and three residues modulo four. Replay covers 112 mod-four restriction or chain tests through $n=10$ and Lucas and counterexample checks for $q=2,3,4,5,7,8,9$.

**Self-contained rank argument for lines 85–90.** Call $A=\{a_1<\dots<a_l\}\subseteq[ n ]$ ballot if $a_i\ge2i$. On the $j$-slice the incidence functions $1_{A\subseteq S}$ for ballot $A$ with $|A|\le\min(j,n-j)$ are a basis over every field. Induct on $n$ with the empty slice-size case $j=0$ immediate. First take $1\le j\le n/2$. Split columns by $n\in A$ and rows by $n\in S$. Columns without $n$ restricted to rows without $n$ give the induction basis on the $j$-slice of $[n-1]$ (if $2j=n$, ballot size $j$ there is impossible). Columns with $n$ vanish on those rows and on the other rows give exactly the induction basis for $j-1$ after deleting $n$. For $j>n/2$ take complements. The transformed incidence function expands as $\prod_{i\in A}(1-x_i)$ with leading coefficient $(-1)^{|A|}$, triangular because all subsets of a ballot set are ballot. This proves the assertion.

For $j\le q-1\le n/2$ the same invertible coefficient matrix changes the basis of homogeneous squarefree monomials $x_S$ to the sums $\sum_{S\supseteq A,|S|=j}x_S$ indexed by ballot $A$ of size at most $j$. At a Boolean vector of weight $w$ containing $A$ this sum is $\binom{w-|A|}{j-|A|}$, zero off that containment set. For fixed weight residue modulo $q$, Lucas makes the scalar constant wherever containment holds, since $j-|A|<q$. Thus across all these degrees only the ballot incidence functions through size $q-1$ are needed. By the basis count at $j=q-1$ there are exactly $\binom n{q-1}$ of them.

## 5. Reproduction and limits

Run in the audit directory with Python 3.11 or newer and the adjacent harvested snapshot. Only standard-library modules are used. The code uses explicit exceptions, integer bitsets and exact divisibility. Decimal JSON metadata never enter arithmetic. The verification digest covers the full computed transcript before the PASS line. The separate stdout hash below also includes that line. Computation certifies finite statements and witnesses. Universal results rely on the proofs above, including the finite-window proof of the cubic identity.

```bash
export PYTHONDONTWRITEBYTECODE=1
python -I -B verify_fmm_witt_budnitz.py
python -I -O -B verify_fmm_witt_budnitz.py
python -I -B -W error verify_fmm_witt_budnitz.py
```

Python 3.14.8 wall times, in command order, were **26285, 64641, 48707 ms**. All three exited successfully, matched byte for byte and produced 0 bytes stderr. Workspace PYCACHE=0. Stdout SHA-256 is `6f0325be84c1e6fc22e802ebdaa57f4e1f283eca1d42c32a81b63a6f1e49d151`. The files in `replay/` retain the captured outputs.

## Appendix A. Sparse dual tensors

Each block lists exactly the zero-based flat coordinates assigned 1, in ascending order. Every unlisted entry is zero. The verifier's `CERT` dictionary stores the same tensors as integers $\sum_{q\in I}2^q$.

### 444 

```
25 29 39 133 260 341 357 358 359 361 391 423 427 436 447 493
517 521 536 665 669 678 685 720 724 725 726 744 745 746 748 912
919 959 981 997 1001 1005 1028 1048 1076 1079 1175 1176 1188 1215 1237 1249
1253 1257 1271 1348 1380 1396 1685 1688 1701 1702 1705 1709 1750 1751 1772 1778
1786 1790 1791 1825 1829 1837 1844 1847 1857 1861 1869 1877 1880 1881 1882 1894
1905 1913 1920 1921 1933 1937 1942 1943 1949 1959 1960 1961 1963 1966 1967 1970
1978 1979 1982 2005 2020 2021 2022 2025 2029 2039 2069 2073 2077 2085 2086 2089
2104 2138 2184 2214 2222 2278 2281 2283 2289 2293 2301 2303 2310 2360 2376 2379
2392 2395 2397 2424 2427 2520 2525 2585 2696 2699 2713 2715 2734 2798 2811 2820
2850 2854 2904 2907 2913 2954 2967 2970 2972 2974 2975 2982 2991 3007 3029 3032
3045 3046 3049 3054 3067 3081 3085 3093 3101 3109 3111 3117 3124 3126 3133 3157
3162 3163 3172 3197 3239 3247 3284 3287 3297 3299 3301 3302 3304 3305 3307 3317
3325 3393 3396 3401 3430 3446 3453 3456 3460 3472 3473 3476 3505 3511 3556 3588
3606 3609 3610 3611 3617 3626 3652 3677 3713 3716 3725 3732 3733 3735 3749 3750
3751 3752 3755 3757 3758 3764 3795 3796 3799 3812 3814 3816 3819 3822 3873 3876
3887 3904 3907 3911 3919 3924 3926 3927 3931 3934 3940 3955 3963 3966 3968 3969
3971 3979 3983 3995 4004 4007 4008 4009 4011 4014 4052 4055 4061 4072 4075 4078
```

### 445 

```
1 14 17 45 49 56 57 71 85 89 91 116 119 121 123 129
201 203 221 251 259 273 275 276 285 289 299 374 382 398 424 425
426 444 445 449 484 485 486 488 496 498 503 509 511 524 525 529
531 536 537 543 551 571 591 596 597 601 603 624 625 629 688 696
699 721 725 736 737 773 776 777 808 812 816 823 824 832 836 844
848 858 891 924 928 965 966 968 972 984 988 1001 1003 1009 1014 1024
1028 1051 1056 1057 1076 1077 1096 1097 1121 1124 1127 1129 1136 1185 1186 1196
1199 1216 1231 1248 1284 1287 1296 1312 1316 1332 1357 1369 1383 1392 1511 1517
1525 1528 1529 1531 1536 1537 1543 1545 1549 1576 1577 1585 1589 1656 1657 1664
1668 1762 1765 1766 1772 1774 1796 1798 1825 1829 1857 1864 1868 1877 1897 2025
2026 2031 2046 2048 2049 2080 2085 2086 2096 2098 2125 2128 2129 2131 2136 2137
2164 2168 2176 2197 2328 2337 2377 2385 2409 2413 2417 2425 2429 2437 2445 2449
2524 2525 2527 2528 2529 2569 2573 2575 2585 2589 2596 2625 2629 2657 2677 2697
2725 2729 2797 2800 2820 2848 2912 2913 2917 2932 2933 2976 2992 2993 3028 3031
3036 3128 3131 3136 3137 3156 3176 3177 3244 3245 3264 3268 3285 3289 3318 3366
3451 3459 3474 3475 3498 3646 3745 3986 4007 4008 4016 4030 4034 4164 4168 4264
4268 4285 4289 4330 4338 4385 4389 4418 4744 4828 4829 4868 4889 4928 4929 5024
5027 5031 5048 5059 5072 5073 5075 5080 5096 5097 5128 5249 5250 5251 5261 5273
5290 5291 5298 5299 5329 5330 5331 5364 5368 5385 5424 5427 5491 5496 5499 6048
6050 6051 6080 6087 6090 6096 6098 6099 6152 6156 6328 6330 6331 6364 6385 6389
```

### 555 

```
25 30 34 36 39 45 49 55 57 61 64 66 86 89 91 94
100 111 114 120 124 198 284 287 294 344 405 409 425 432 439 442
480 481 482 487 490 495 504 519 532 558 562 564 805 821 923 1071
1294 1319 1349 1366 1446 1534 1541 1544 1549 1557 1566 1571 1573 1584 1594 1657
1686 1689 1746 1747 1749 1754 1757 1844 1905 1911 1914 1917 1920 1931 1933 1936
1938 1942 1966 1969 1983 1995 1998 1999 2055 2070 2165 2172 2174 2189 2210 2219
2275 2280 2292 2294 2295 2302 2311 2314 2319 2320 2324 2341 2345 2349 2361 2364
2370 2374 2379 2394 2415 2420 2439 2446 2471 2475 2500 2502 2504 2552 2558 2581
2592 2617 2620 2624 2627 2629 2675 2687 2692 2699 2749 2770 2775 2792 2809 2856
2911 2912 2934 2945 2966 2971 2986 2989 2996 3036 3039 3041 3042 3052 3069 3070
3073 3074 3084 3086 3089 3095 3099 3100 3150 3151 3225 3226 3233 3274 3327 3411
3451 3501 3502 3510 3526 3530 3531 3532 3560 3709 3869 3923 3946 3948 3981 3983
3994 4456 4470 4571 4650 4667 4670 4696 4698 4725 4731 4744 4917 5183 5266 5271
5284 5291 5314 5316 5416 5419 5669 5701 5801 6032 6061 6064 6121 6122 6124 6151
6166 6167 6169 6170 6173 6226 6291 6294 6330 6355 6484 6502 6510 6532 6534 6564
6577 6606 6609 6626 6627 6628 6635 6652 6655 6656 6658 6669 6680 6725 6728 6730
6732 6735 6742 6745 6747 6780 6784 6810 6832 6844 6880 6921 6951 6957 6968 6993
6998 7147 7222 7401 7404 7476 7484 7550 7556 7607 7608 7680 7778 7794 7798 7805
7830 7855 7859 7878 7903 7906 7908 7909 7914 7933 7936 7939 7984 8163 8167 8172
8232 8238 8307 8382 8395 8407 8423 8457 8462 8467 8480 8484 8525 8527 8542 8547
8555 8609 8657 8659 8683 8686 8689 8707 8716 8717 8722 8725 8727 8752 8770 8774
8812 8925 8926 8947 8981 9022 9041 9128 9153 9173 9197 9198 9223 9248 9275 9277
9278 9291 9292 9297 9298 9431 9433 9481 9483 9571 9596 9638 9730 9791 9958 9959
10148 10149 10183 10206 10221 10273 10383 10733 10808 10898 10899 10923 10931 10948 10956 10971
10981 10983 11283 11293 11358 11373 11433 11448 11508 11518 11533 11543 11618 11623 11920 11935
11995 12050 12073 12081 12106 12153 12159 12189 12284 12285 12288 12289 12313 12323 12348 12359
12373 12374 12423 12448 12525 12534 12549 12600 12602 12608 12609 12624 12627 12677 12687 12754
12764 12772 12784 12786 12789 12876 12877 12878 12887 12905 12906 12908 12929 12932 12935 12937
12947 12978 13151 13209 13226 13227 13274 13324 13359 13400 13451 13474 13509 13526 13533 13538
13543 13547 13563 13731 13831 13834 13934 13948 13949 14024 14025 14042 14049 14072 14076 14097
14108 14150 14167 14172 14437 14442 14446 14497 14557 14559 14573 14649 14669 14694 14709 14719
14731 14732 14733 14744 14749 14784 14797 14820 14824 14849 14874 14909 14919 14924 14945 14947
14959 14969 14974 15005 15042 15060 15064 15067 15073 15079 15120 15124 15190 15410 15412 15414
15420 15445 15449 15474 15542 15547 15570 15572 15576 15597 15599 15600 15602
```
