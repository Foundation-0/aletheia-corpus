# Rapid Volley 2 — Hessenberg lattices and the post-tiling drop

## 1. Conclusions and conventions

Let \(R\ge1,\ m\ge2,\ d=R+1,\ q=m^R,\ n=mq+1,\ N=n^R\). Write \(C_b=\mathbb Z/b\mathbb Z\), \([h]=\{0,\ldots,h-1\}\), and \(|a|_b=\min_{z\in\mathbb Z}|a-bz|\). All lattice combinations below are **row** combinations. The following are mathematical proofs. The formalization interfaces and verification scope are given separately.

* The specified matrix has determinant \(N\), row minimum \(q\) in the sup norm, and cyclic quotient \(C_N\). Axis 0 has period \(N\), and axis \(j\) for \(1\le j\le R\) has period \(n^{R+1-j}\). Each exceeds \(q\). The exponent obstruction is exact. For integer \(b\), \(bM^{-1}\) is integral iff \(N\mid b\).
* For signed interval weights, \(D_q(C_N)=R+2\) for all these parameters.
* **For every \(R\ge2\) and \(m\ge2\), \(\mu(n,R,R+1)\le q-1\), hence \(D_q(C_n^R)=R+1\).** At \(R=1\), \(\mu(m^2+1,1,2)=m\). No primality or factorization condition is needed. The key is a bound on two-coordinate window counts that forces all ratios of coordinates of a hypothetical packing to have centered size at most \(q\).
* The cubic witness is stable in the closed trace sense. Its maximum absolute trace on the interval is **1**. A finite rational test handles arbitrary polynomial trace, including contacts and endpoint roots.

For clarity, \(D_t(G)\) is the least length forcing, for every sequence \(g_i\) in \(G\), an integer relation \(\sum z_i g_i=0\) with \(z\ne0\) and \(|z_i|<t\). Equivalently the digit map on \([t]^k\) fails to be injective. Subtract two equal images in one direction, and use positive and negative parts of a relation in the other. Let \(\mu(b,R,k)\) be the maximum, over maps \(A:\mathbb Z^k\to C_b^R\), of the least sup norm of a nonzero integral vector in the kernel. The upper bound below applies directly to both kernels and cyclic multiples.

**Why the two formulations agree in dimension \(R+1\).** For any modulus \(b\ge2\), lift an \(R\times(R+1)\) matrix to the integers. It has a nonzero rational null vector. Clear denominators and divide by the gcd of the coordinates to get an integer null vector \(c\) with gcd 1. Its reduction generates a subgroup of order \(b\) in the kernel, so considering just this subgroup can only increase the minimum. Conversely, for any \(c\) with \(\gcd(c_0,\ldots,c_R,b)=1\), an integer unimodular change of coordinates takes an integer lift to \((h,0,\ldots,0)\), with \(h\) the gcd of its coordinates. This follows by successive two-coordinate Bézout operations. Since \(h\) is a unit modulo \(b\), composing the change of coordinates with projection away from the first coordinate gives a map with kernel exactly \(\langle c\rangle\) in the original coordinates. The norm is measured there throughout. Nonzero residue vectors lift to centered representatives, and a nonzero vector reducing to zero has norm at least \(b\). Hence
\[
 \mu(b,R,R+1)=\max_{\gcd(c_0,\dots,c_R,b)=1}\ \min_{1\le t<b}\ \max_{0\le i\le R}|tc_i|_b .
\]
The direct subgroup proof in §2 avoids this reduction in the main upper bound.

## 2. All ranks — a counting proof on the torus

### 2.1. Packing and the dimension bound

A family of centers in \(C_n^k\) is separated if distinct labels differ by centered distance at least \(q\) in at least one coordinate. Equivalently no translate of \([q]^k\) contains two labels. Indeed two residues fit a common interval of \(q\) consecutive residues iff their centered difference is at most \(q-1\). This also describes disjoint translates of \([q]^k\) based at the centers.

**Slice bound.** For \(0\le k\le R+1\), a separated family has size at most \(m^k\) for \(k\le R\), and at most \(n\) for \(k=R+1\).

At \(k=0\) at most one label fits. Given the bound \(m^{k-1}\) in dimension \(k-1\), restrict one coordinate to a cyclic window \(W_y=y+[q]\) and forget it. The remaining labels are separated in dimension \(k-1\). Summing over \(y\in C_n\), a family of size \(B\) satisfies
\[
 qB\le n m^{k-1}=q m^k+m^{k-1}.
\]
For \(1\le k\le R\), \(m^{k-1}<q\) gives \(B\le m^k\) by integrality. For \(k=R+1\), the preceding bound is \(m^R=q\), so \(B\le n\). In particular, any two specified coordinates each restricted to a window in dimension \(d\) leave at most \(p=m^{R-1}=q/m\) labels.

Suppose now that a subgroup \(K\le C_n^d\) of size at least \(n\) is separated. This covers the kernel of any homomorphism \(C_n^d\to C_n^R\) by counting equal-size fibers. For the cyclic version, the \(n\) multiples of a proposed generator must be distinct or a nonzero multiplier already gives zero. Thus in either case \(|K|=n\). For a kernel, any short nonzero residue vector lifts coordinatewise to a short nonzero integer relation since \(q<n\).

### 2.2. Equality forces every coordinate projection to be bijective

Fix a coordinate \(i\). Every \(W_y\) contains at most \(q\) values there counting multiplicity. Their total over the \(n\) windows is \(nq\), hence each count is \(q\). Writing \(h(y)\) for the multiplicity of residue \(y\), sliding by one gives \(h(y+q)=h(y)\). Since \(mq=n-1\), iterating \(m\) times gives \(h(y-1)=h(y)\). The sum is \(n\), so each multiplicity is one. This argument works even for an arbitrary separated set of size \(n\).

For a subgroup, let \(u^{(i)}\) be the unique point with coordinate \(i\) equal to 1. The point with that coordinate equal to \(x\) is \(x u^{(i)}\). In particular every other coordinate \(j\) is \(a x\) for the unit \(a=u^{(i)}_j\), since its projection is also bijective. We will need no division in \(C_n\).

### 2.3. The decisive two-coordinate inequality

Fix \(i\ne j\) and \(a=u^{(i)}_j\). Restrict coordinate \(j\) to \([q]\) and let
\[
 S=\{x\in C_n: ax\in[q]\},\qquad F(y)=|S\cap W_y| .
\]
Then \(|S|=q,\ 0\le F(y)\le p\) by the two-coordinate slice bound, and the **total deficit** is
\[
 \sum_y(p-F(y))=np-q^2=(mq+1)p-q^2=p.
\]
For every \(y\in S\) with \(y+q\notin S\), sliding the window gives \(F(y+1)=F(y)-1\), so at least one unit of deficit occurs at \(y+1\). These positions are distinct. Consequently
\[
 \#\{y\in S:y+q\notin S\}\le p.
\]
Under \(x=ay\) this count is exactly \(\#\{x\in[q]:x+qa\notin[q]\}\). For any shift \(b\) it equals \(\min(q,|b|_n)\) with \(b\) in place of \(qa\). To see this, for the representative \(0\le r<n\) the overlap has size \((q-r)_++(q-(n-r))_+\), with at most one positive term since \(2q<n\). As \(p<q\), we obtain
\[
 |qa|_n\le p,\qquad
 \boxed{|a|_n=|-mqa|_n\le m|qa|_n\le mp=q.}
\]
The order of restriction matters here. We restrict the \(a x\) coordinate, then slide the \(x\) coordinate. This gives the stated bound without an inverse. It holds for **every** ordered pair. The diagonal coordinate is 1 and satisfies the same final bound.

### 2.4. Forced powers and the contradiction

Every point of \(K\) with some coordinate \(\pm1\) has all coordinates of centered size at most \(q\) by §2.3 and negation. It is nonzero, so separation from zero forces some coordinate \(\pm q\). Multiplying by \(m\) produces a point with a coordinate \(\mp1\).

Start at \(u=u^{(0)}\). By induction, for each \(r=0,\ldots,R\), some coordinate of \(m^r u\) equals \(\pm1\). For \(r=0\) this supplies 1, and for \(1\le r\le R\), multiplying that equality by \(m^{d-r}\) and using \(m^d\equiv-1\) supplies a coordinate of \(u\) equal to \(\pm m^{d-r}\). Thus the \(d\) distinct centered magnitudes \(1,m,\ldots,m^R\) all occur, distinct since \(2q<n\). They exhaust the \(d\) slots. Up to signs and permutation, \(u=(1,m,\ldots,m^R)\).

Let \(R\ge2\) and \(J=q-m+1\), so \(0<J<q\). For \(1\le r\le R\),
\[
 Jm^r\equiv -m^{r-1}(m^2-m+1)\pmod n.
\]
For \(1\le r\le R-1\), the magnitude of this representative is bounded by \(m^{R-2}(m^2-m+1)=q-(m-1)m^{R-2}\le J\). For \(r=R\), add \(n\) to the displayed representative to obtain \(q-m^{R-1}+1\in[1,J]\). The zeroth power gives \(J\) itself. Hence \(Ju\ne0\) has centered sup norm exactly \(J<q\). This contradicts separation. This calculation bounds a **forced** generator, and does not assert \(\mu\le J\).

This completes the all-parameter drop. For the weighted constant the \(R\) standard basis elements give the other inequality \(D_q(C_n^R)>R\). For rank one, \((1,m)\) works at \(n=m^2+1\) since \(1\le |j|_n<m\) implies \(m\le |mj|_n\) (both \(m|j|_n\) and \(n-m|j|_n\) are at least \(m\)). The kernel of \((x,y)\mapsto y-mx\) realizes this subgroup. Conversely \((m+1)^2>n\) forces a collision at side \(m+1\), giving equality.

**Specializations.** For \(R=2\), the two-window capacity and total deficit both equal \(m\). The forced triple has short multiple \((m^2-m+1,-(m^2-m+1),m^2-m+1)\) up to signs and permutation. For \(m=2,\ R\ge2\), another proof for cyclic multiples is that a coordinate hits \(\pm q\) for at most one \(j\in\{1,\ldots,q\}\). A hit forces a unit, and the two preimages are negatives. Since \(R+1<2^R=q\), some multiplier misses in all coordinates. For \(m=2\) and even \(R\) the multiplier \(n/3\) also gives the upper bound \(n/3\) for cyclic multiples. More generally, that formulation gives \(\mu(n,R,d)\le(n/b)\mu(b,R,d)\) for \(1<b\mid n\) by restricting to multipliers divisible by \(n/b\).

## 3. Hessenberg lattice, exact periods and exponent

Use \(0\le i,j\le R\) and write \(r_i\) for row \(i\) of
\[
 M_{ij}=\begin{cases}
 1&j=i+1,\\
 (-1)^{i-j}m^{R-(i-j)}& j\le i,\\
 0&j>i+1.
 \end{cases}
 \qquad \Lambda=\sum_{i=0}^R\mathbb Z r_i.
\]
Write \(e_i\) for the coordinate rows and omit \(e_{R+1}\) (equivalently set it to zero).

### 3.1. Bidiagonal cancellation and determinant

Let \(E\) have row zero \(e_0\), remaining rows \(e_{i-1}+m e_i\). Consecutive signed powers cancel for \(j<i\), giving
\[
 r_0=q e_0+e_1,\qquad r_{i-1}+m r_i=n e_i+m e_{i+1}\quad(1\le i\le R).
\]
Thus \(\det E=m^R,\ \det(EM)=q n^R\), proving \(\det M=N\). For a proof without a general determinant product theorem, perform those row replacements **from bottom to top**. By multilinearity and duplicate-row vanishing each step scales the determinant by \(m\). More generally the leading \(k\times k\) block, \(1\le k\le d\), has determinant
\[
 D_k=m^{R+1-k}n^{k-1}
\]
by the identical \(k-1\) steps. In particular \(\operatorname{adj}(M)_{00}=D_R=m n^{R-1}\) since the trailing block is identical to the leading one. The diagonal parameter stays fixed in every truncation.

For an even smaller determinant interface one may expand along the last column of the leading block. It has entries 1 and \(q\) in its final two slots. In the minor multiplying 1, multiply the retained last row by \(m\). On the remaining columns \(0,\ldots,k-2\) this gives exactly the negative of the last row of the leading block of size \(k-1\), by the same cancellation as above. The cofactor multiplying 1 carries a minus sign. Hence \(mD_k=(mq+1)D_{k-1}\) for \(k\ge2\), \(D_1=q\). This is the same bidiagonal cancellation in a Laplace recursion.

### 3.2. Exact minimum

Let \(v=cM\), \(c_{-1}=0\). The **column** identities, obtained directly from \(m M_{ij}+M_{i,j+1}\) for \(j<R\), are
\[
 m v_j+v_{j+1}=m c_{j-1}+n c_j\quad(0\le j<R),\qquad v_R=c_{R-1}+q c_R.
\]
The right multiplier has columns \(m e_j^{\mathsf T}+e_{j+1}^{\mathsf T}\) for \(j<R\) and last column \(e_R^{\mathsf T}\). This specifies the orientation independently of the row reduction.

Suppose \(|v_j|<q\) throughout. Starting with \(c_{-1}=0\), induction gives
\[
 n|c_j|\le (m+1)(q-1)+m=mq+q-1<2n
\]
for \(j<R\), hence \(|c_j|\le1\). Also \(q|c_R|\le q-1+1=q\). If \(c\ne0\) choose the last nonzero index \(k\), negating \(c,v\) if necessary so \(c_k=1\). The last active column gives \(v_k=q+c_{k-1}\). For \(k=0\) this is impossible. Otherwise \(c_{k-1}=-1\) and
\[
 v_{k-1}=c_{k-2}-q-m^{R-1}\le1-q-m^{R-1}\le -q .
\]
This includes \(k=1\) and \(R=1\). Consequently no nonzero coefficient vector yields a short vector. Row zero attains \(q\), proving \(\lambda_1^{(\infty)}(\Lambda)=q\).

### 3.3. Cofactor, explicit quotient map and axes

For \(\operatorname{adj}(M)_{0R}\), delete **row \(R\) and column 0**. The surviving matrix has entries \(M_{i,j+1}\), hence is lower triangular with unit diagonal. The signed cofactor is \((-1)^R\).

Use the integer column
\[
 g_0=1,\qquad g_j=(-1)^j m^{R+1-j} n^{j-1}\quad(1\le j\le R).
\]
Then \(qg_0+g_1=0\), \(ng_i+mg_{i+1}=0\) for \(1\le i<R\), and \(ng_R=(-1)^R mN\). By §3.1 and induction, \(r_i g=0\) for \(i<R\) and \(r_R g=(-1)^R N\). In particular \(g=(-1)^R\operatorname{adj}(M)_{*,R}\).

The homomorphism \(x\mapsto xg\bmod N\) hits 1 and annihilates every row. Here is a constructive proof of the reverse containment of kernels. For any \(x\), eliminate coordinates \(j=R,\ldots,1\) by subtracting the current \(j\)-th coordinate times \(r_{j-1}\), which has a 1 there and vanishes to its right. This preserves the integer dot product with \(g\) and leaves exactly \((xg)e_0\). Doing this to \(r_R\) proves \(Ne_0\in\Lambda\). Therefore
\[
 x\in\Lambda\ \Longleftrightarrow\ N\mid xg,\qquad
 \mathbb Z^d/\Lambda\simeq C_N,\qquad [t]\longmapsto[t e_0]\ \text{is the inverse}.
\]
No Smith normal form, group cardinality formula, or assumption about primitive vectors is needed.

The order of \(e_0\) is \(N\). For \(1\le j\le R\), \(m\) is a unit modulo \(n\), so \(N\mid b g_j\) iff \(n^{R+1-j}\mid b\). Thus the smallest positive axis period over all axes is \(n>q\). In particular no \(\pm q e_j\) lies in the lattice. Its packing fraction is \(q^d/N=((n-1)/n)^R\). This rules out inferring an axis contact from this density alone.

For any integer \(b\), \(bM^{-1}\) is integral iff all \(b e_j\in\Lambda\), equivalently \(N\mid b\). The particular entry
\[
 (nM^{-1})_{0R}=\frac{(-1)^R}{n^{R-1}}
\]
witnesses failure for \(R\ge2\). For \(R=1\) the matrix \(nM^{-1}\) is integral. Equivalently the quotient has exponent \(N\), whereas every quotient of \(C_n^d\) is killed by \(n\). This excludes this lattice from the torus for \(R\ge2\). Section 2 separately excludes every possible torus packing by a subgroup of the required order.

### 3.4. Signed interval peak

The \(d=R+1\) entries of \(g\) modulo \(N\) have no nonzero signed relation of sup norm \(<q\) by §§3.2–3.3. Conversely
\[
 q^{R+2}=(m^{R+2})^R>(m^{R+1}+1)^R=N,
\]
as \((m-1)m^{R+1}>1\). For any \(R+2\) elements two distinct digit vectors therefore have the same sum. This proves \(D_q(C_N)=R+2\). The peak for the cyclic group alone also follows by ordinary radix-\(q\) digits since \(q^{R+1}=(n-1)^R\le N\). The lattice proof additionally identifies an explicit witness with the specified determinant, minimum, and axis periods.

## 4. Rational stability certificate

Use \(H_s=\left(\begin{smallmatrix}1&0\\s&1\end{smallmatrix}\right)\) and
\[
 A=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
 B=\begin{pmatrix}-2&1\\-1&0\end{pmatrix},\quad
 C=\begin{pmatrix}-1&2\\0&-1\end{pmatrix}.
\]
All three constant matrices have determinant one. Multiplying \(H_s A H_{-s} B H_s C\) gives trace \(T=1-5s+6s^2-2s^3\). On putting \(x=s-1\), this is \(x(1-2x^2)\). Both factors have absolute value at most 1 on \([-1,1]\), and the endpoints attain absolute value 1. The value \(\sqrt6/9\) is the absolute trace at the two stationary points and underestimates the global maximum. Substitution \(s=2t\) gives the cubic Bernstein coefficients \(1,-7/3,7/3,-1\) on \(0\le t\le1\). Indeed \(b_0=T(0), b_1=b_0+2T'(0)/3, b_3=T(2), b_2=b_3-2T'(2)/3\). Hence the single-interval cubic Bernstein coefficient condition fails.

In the shifted variable, signed remainder chains with positive rescalings are
\[
\begin{array}{c|rrrr|c|c}
 &P&P'&S_2&S_3&V(-1)&V(1)\\ \hline
 2-T&2-x+2x^3&6x^2-1&x-3&-53&1&1\\
 2+T&2+x-2x^3&1-6x^2&-x-3&53&2&2
\end{array}
\]
The first negative remainder is multiplied by \(3/2\) in each row. Both chains give zero interior roots and positive endpoint values.

**General rational test.** For a product of \(d\) affine shears and constant unimodular matrices, the trace has degree at most \(d\). For rational coefficients and rational endpoints \(a<b\), apply the following to each \(P=2\pm T\).

1. Accept the zero polynomial. Otherwise divide out all factors \(s-a\) and \(b-s\), obtaining \(Q\). These factors are positive inside the interval. Require \(Q(a)>0\) and \(Q(b)>0\), since negative signs just inside either endpoint imply failure. For \(a=b\) instead test the original value alone.
2. Compute the squarefree product \(U\) of the factors of \(Q\) of **odd multiplicity**, up to a nonzero scalar. Constants return 1. For nonconstant \(Q\), set \(G=\gcd(Q,Q')\), \(F=Q/G\), \(V=\operatorname{odd}(G)\) recursively, \(H=\gcd(F,V)\). Return \(U=(F/H)(V/H)\). For a factor of multiplicity \(e>0\), \(F\) contains it once and \(G\) contains it \(e-1\) times. Cancelling the common factors twice gives precisely parity \(e\bmod2\). The degree decreases in the recursion.
3. Accept a constant \(U\). Otherwise start with \(U,U'\), append the negative remainder of the preceding two until constant, and count variations after deleting zeros at each endpoint. Accept iff \(V_{\rm chain}(a)-V_{\rm chain}(b)=0\). Adjacent members have no common zero by the Euclidean algorithm. At an internal chain member's zero the neighbors have opposite signs, leaving variations unchanged. At a simple zero of \(U\) the derivative is nonzero, and variations decrease by one from left to right. The last member is a nonzero constant. This proves the count including the case of vanishing intermediate members at the endpoints.
4. A nonzero real polynomial changes sign precisely at real roots of odd multiplicity. With positive endpoint signs, an interior odd root forces a negative open interval, and absence of such roots ensures nonnegativity by continuity. Even-multiplicity contacts are allowed. This proves the decision rule.

Here stability means the closed trace test \(|T|\le2\), without any assertion of bounded powers at a nontrivial Jordan block of trace \(\pm2\). For a short integer certificate of the witness, put \(s=a/b,\ 0\le a\le2b,\ b>0\), \(z=a-b\). Then \(-b\le z\le b\), \(-b^2\le b^2-2z^2\le b^2\), and \(|z(b^2-2z^2)|\le b^3\). The same inequalities hold over the reals by the displayed factorization.

## 5. Audit of the proposed routes

The preceding falsification memo was a timeout marker. Its log contains script edits, so the numerical statements here use fresh runs of the surviving structural and rank-two scripts plus independent checks in `work/verify_windows.py`. No result depends on an assumed successful prior stage.

* **Rigidity is false already in dimension three.** At \(m=3,\ R=2\), consider the row lattice of
  \[
  H=\begin{pmatrix}1&1&9\\0&2&158\\0&0&392\end{pmatrix}.
  \]
  The determinant is \(784=28^2\). Modulo 2 its image has dimension one, so its quotient surjects onto \(C_2^2\) and cannot be cyclic. This rules out even ambient unimodular equivalence. A lattice vector \((x,y,z)\) has \(x\equiv y\bmod2\) and \(z\equiv79y-70x\bmod392\). For \(x=0,\ldots,8\) the minima of \(|79y-70x|_{392}\) over \(-8\le y\le8\) of matching parity, excluding \((0,0)\), are respectively \(76,9,12,21,30,37,28,19,10\). Each entry needs at most nine substitutions. Negation covers \(x<0\), and the remaining axis has period 392. The first row attains 9. Thus the minimum is exactly \(q=9\). The third axis period also shows why this is no counterexample to §2. In higher dimension no rigidity assertion is needed or deduced. General ambient changes of basis need not preserve the sup norm.
* **Determinant versus minimum.** For a primitive triple the lifted lattice has index \(n^2\) identically. A bound from below by \(n^2-f\) for \(f\ge0\) gives no information. A bounded coefficient search in an arbitrary basis also needs a certified coefficient bound.
* **CRT expression.** Put \(a=m+1,\ b=m^2-m+1,\ u=\mu(a,2,3),\ v=\mu(b,2,3)\). The proposed \(bu+av-uv\) dominates both divisor bounds \(bu,av\), regardless of coprimality. It is at least \(a+b-1=m^2+1\), since the expression is nondecreasing on \(1\le u\le a,\ 1\le v\le b\). For \(m\ge3\), the individual bounds are also too large. One has \(u\ge2\) using \((1,2,0)\) and \(v\ge m\) using \((1,m,t)\) with \((m-1)t\equiv m\bmod b\). Indeed \(m j\) lies in \([m,b-m]\) for \(1\le j\le m-2\), and \(m-1\) is invertible modulo \(b\), so the third coordinate can take the value \(m\) at that multiplier. Thus \(bu\ge2b>m^2,\ av\ge am>m^2\). The congruence \(m+1\equiv3\bmod b\) in the fallback strategy already fails at \(m=3\).
* **Optimal-generator restriction.** For \(m=3,\ n=28\), exhaustive signed and permuted triples give \(\mu=8\). With a unit normalized to 1 and \(0\le a\le b\le14\), the only optimal pairs are \((3,10),(6,9)\). Neither admits the claimed assignment of \(\pm3\bmod4\) and \(\pm9\bmod7\) in either order. This refutes the version with metric symmetries and unit normalization. Unrestricted ambient unimodular changes are a different operation. The contradiction in §2 assumes minimum **at least** \(q\), never optimality below \(q\).
* **Arithmetic repairs.** At \((R,m)=(2,3)\) the true \(\operatorname{adj}_{00}\) is 84, instead of 10. In general \(\gcd(m^{R+1}+1,m^R+1)=\gcd(m-1,2)\) by subtraction and reduction modulo \(m-1\). Use the corner cofactor in §3.3. The recurrence in §3.2 needs a right multiplier as stated there. The zero-sum bounds use lengths \(R+1\) and \(R+2\). The full rank-two table from the surviving script at \(m=2,\ldots,15\) was \(3,8,14,23,32,47,61,78,97,117,139,166,189,219\). It plays no role in the proof.

## 6. Lean handoff

The companion source **`work/WindowBounds.lean`** uses only `Init`. The checked arithmetic and counting results are genuine theorems. In particular the following signature needs only a modular inverse and the pair capacity in addition to the numerical parameter conditions. Here `bit t x` is the indicator of \(x<t\), `hits n q a x = bit q (a*x%n)`, `win q S y` sums \(S(y+i)\) for \(i<q\), and `Near n q a` means \(\exists z:\mathbb Z,\ |a-nz|\le q\). Use \(p=m^{R-1}\). The code below gives the **type** of the proved result.

```lean
∀ {n q p m a b : Nat},
  n = m*q+1 → m*p=q → p < q → 2*q < n →
  a*b%n = 1 → (∀ y, y < n → win q (hits n q a) y ≤ p) →
  Near n q (a : Int)
```

The theorem is `WindowBounds.normalizedRatio`. It proves the shift and mass identities, the reindexing of exits, the exact overlap formula, and the final signed-representative inequality. Other proved lemmas include `sliceStep`, `coeffStep` and `cubicBox`. The latter bounds the numerator of the shifted cubic on rational input.

### 6.1. Type-checked target definitions

These are the actual target predicates from the helper. They are **specifications**, pending full formalization. Vectors and matrices are read only within their stated lengths. This avoids dependent transports and handles the empty determinant. The intended top theorem types are `∀ R m : Nat, 1 ≤ R → 2 ≤ m → latticeGoals R m` and `∀ R m : Nat, 1 ≤ R → 2 ≤ m → torusGoals R m`. For `exactD`, monotonicity follows by padding a shorter witness relation by zero, or by taking the initial segment of a longer sequence.

```lean
namespace WindowBounds

abbrev Vec := Nat → Int
abbrev Mat := Nat → Vec

def sumZ : Nat → Vec → Int
  | 0, _ => 0
  | k+1, f => sumZ k f + f k

def dot (d : Nat) (x y : Vec) : Int := sumZ d (fun i => x i * y i)
def rowMul (d : Nat) (c : Vec) (A : Mat) : Vec :=
  fun j => sumZ d (fun i => c i * A i j)
def span (d : Nat) (A : Mat) (x : Vec) : Prop :=
  ∃ c : Vec, ∀ j, j < d → rowMul d c A j = x j
def axial (i : Nat) (b : Int) : Vec := fun j => if j = i then b else 0
def small (d q : Nat) (x : Vec) : Prop := ∀ i, i < d → (x i).natAbs < q
def nz (d : Nat) (x : Vec) : Prop := ∃ i, i < d ∧ x i ≠ 0

def skip (i j : Nat) : Nat := if j < i then j else j+1
def cut (A : Mat) (i j : Nat) : Mat := fun u v => A (skip i u) (skip j v)
def det : Nat → Mat → Int
  | 0, _ => 1
  | k+1, A => sumZ (k+1) (fun i =>
      (-1 : Int)^(i+k) * A i k * det k (cut A i k))

def M (R m : Nat) : Mat := fun i j =>
  if j = i+1 then 1 else if j ≤ i then
    (-1 : Int)^(i-j) * (m : Int)^(R-(i-j)) else 0
def g (R m : Nat) : Vec := fun j =>
  if j = 0 then 1 else
    (-1 : Int)^j * (m : Int)^(R+1-j) * ((m : Int)^(R+1)+1)^(j-1)

def relation (b h k q : Nat) (A : Mat) : Prop :=
  ∃ x : Vec, nz k x ∧ small k q x ∧
    ∀ i, i < h → (b : Int) ∣ dot k (A i) x
def forces (b h k q : Nat) : Prop := ∀ A : Mat, relation b h k q A
def exactD (b h q k : Nat) : Prop :=
  forces b h k q ∧ ¬ forces b h (k-1) q

def packed (d n q B : Nat) (P : Mat) : Prop :=
  ∀ u v, u < B → v < B → u ≠ v →
    ∃ i, i < d ∧ ¬ Near n (q-1) (P u i - P v i)
def modSmall (d n q : Nat) (v : Vec) : Prop :=
  ∀ i, i < d → Near n (q-1) (v i)
def cyclicDrop (d n q : Nat) : Prop :=
  ∀ c : Vec, ∃ t : Nat, 0 < t ∧ t < n ∧
    modSmall d n q (fun i => (t : Int) * c i)

def latticeGoals (R m : Nat) : Prop :=
  let d := R+1
  let q := m^R
  let n := m^(R+1)+1
  let N := n^R
  let A := M R m
  (∀ k, 1 ≤ k → k ≤ d → det k A = ((m : Int)^(d-k) * (n : Int)^(k-1))) ∧
  det R (cut A R 0) = 1 ∧
  (∀ c, small d q (rowMul d c A) → ¬ nz d c) ∧
  (small d (q+1) (A 0) ∧ A 0 0 = (q : Int)) ∧
  (∀ x, span d A x ↔ (N : Int) ∣ dot d x (g R m)) ∧
  (∀ i, i < d → ∀ b, span d A (axial i b) ↔
    ((n : Int)^(if i = 0 then R else d-i)) ∣ b) ∧
  (∀ b, (∀ i, i < d → span d A (axial i b)) ↔ (N : Int) ∣ b) ∧
  exactD N 1 q (R+2)

def torusGoals (R m : Nat) : Prop :=
  let d := R+1
  let q := m^R
  let n := m^(R+1)+1
  (∀ k B P, k ≤ R → packed k n q B P → B ≤ m^k) ∧
  (∀ B P, packed d n q B P → B ≤ n) ∧
  (R = 1 → forces n R d (q+1) ∧ ¬ forces n R d q) ∧
  (2 ≤ R → cyclicDrop d n q ∧ exactD n R q d)

end WindowBounds
```

### 6.2. Intermediate lemma contracts and proof order

The following specifications use the definitions above, \(d=R+1,\ n=mq+1,\ q=m^R,\ p=m^{R-1},\ A=M(R,m)\). Index bounds always apply to integers in \([d]\). They allow independent modules to meet at elementary integer statements.

1. **Entry and determinant lemmas.** For \(0<i\le R\) and \(j<d\), prove `A (i-1) j + (m : Int)*A i j = (if j=i then (n : Int) else if j=i+1 then (m : Int) else 0)`. Use the Laplace definition at \(k+1\) and prove `(m : Int) * det (k+1) A = (n : Int) * det k A` for \(1\le k\le R\). For that recursion the two retained signed terms are \(qD_k\) and minus the determinant with row \(k\) replacing row \(k-1\). Last-row scaling alone suffices by induction on the column expansion, since deleting the last row factors its entry out and deleting any earlier row leaves the scaled row last. Handle the corner minor by induction on unit lower triangular matrices.
2. **Minimum.** Set `v := rowMul d c A` and `prev j := if j=0 then 0 else c (j-1)`. Prove `(m : Int)*v j + v (j+1) = (m : Int)*prev j + (n : Int)*c j` for \(j<R\) by summing the entry identity. For \(k\le R\) with `∀ i, k < i → i < d → c i = 0`, prove `v k = prev k + (q : Int)*c k` and for \(k>0\) also `v (k-1) = prev (k-1) + (q : Int)*c (k-1) - (m : Int)^(R-1)*c k`. Use `coeffStep` and the last column. Select the largest nonzero index by descending induction, or induct downwards proving that any nonzero last coefficient is impossible. The final sign split uses \(m^{R-1}\ge1\).
3. **Elimination.** Prove `dot d (A i) (g R m) = if i=R then (-1 : Int)^R * (N : Int) else 0` for \(i<d\). For every \(x\) prove `span d A (fun j => x j - axial 0 (dot d x (g R m)) j)` by eliminating from right to left. Apply this to row \(R\) to derive the \(N e_0\) relation. The dot-product kernel and \(g_0=1\) express both injectivity on cosets and surjectivity. The scalar divisibility predicate in the goal is the entry-free version of integrality of the scaled inverse.
4. **Counting.** Use label counts instead of constructing smaller finite types. For a list of distinct fixed indices \(I\) with starts \(y_i\), count those labels with all \((P(u,i)-y_i)\bmod n<q\) for \(i\in I\). Call this count \(B(I,y)\). For \(j\notin I\) prove \(\sum_{s<n}B(I\cup\{j\},y[j:=s])=qB(I,y)\) by swapping sums. A single point belongs to exactly \(q\) windows, by translation of \([q]\). At full depth separation gives count at most 1. If \(k=d-|I|\le R\), the conclusion is \(B(I,y)\le m^k\) by `sliceStep` with \(c=m^{k-1}\) in the successor case. For the empty list in dimension \(d\), cancel \(q>0\) from \(q B\le n q\).
5. **Projection.** For \(B=n\), each of the \(n\) one-coordinate counts is at most \(q\) and their sum equals \(nq\). Thus each is exactly \(q\). Apply `winSlide` to the periodic multiplicity function \(h\), obtaining \(h(y+q)=h(y)\). Iterating \(m\) times and then using period \(n\) proves \(h(y)=h(y+1)\). Set `atX u i x := u < n ∧ P u i % (n : Int) = (x : Int)` for natural indices and residues. The resulting goal is `∀ i, i < d → ∀ x, x < n → ∃ u, atX u i x ∧ ∀ v, atX v i x → v = u`.
6. **Normalized bound.** For each distinct \(i,j\), take \(a\in[n]\) to be coordinate \(j\) of the unique point with coordinate \(i=1\), and \(b\) with the roles interchanged. Since the two parameterizations of the subgroup are inverse, \(ab\bmod n=1\). The count in windows \(i\in W_y,\ j\in W_0\) is exactly `win q (hits n q a) y`. The previous bound at \(k=d-2\) supplies the hypothesis of `normalizedRatio`. This step connects the two-coordinate estimate to the torus proof.
7. **Orbit and short multiple.** For \(u\) normalized at coordinate 0, prove `∀ r, r ≤ R → ∃ i, i < d ∧ ∃ s : Int, s.natAbs = 1 ∧ (n : Int) ∣ ((m : Int)^r * u i - s)` by §2.4. Saturated coordinates have representative \(\pm q\) because every coordinate has a representative of size \(\le q\) and a nonzero point cannot have all sizes \(<q\). It follows that each magnitude \(m^i\) occurs. Count distinct slots to get `∀ j, j < d → ∃ k, k ≤ R ∧ ∃ s : Int, s.natAbs = 1 ∧ (n : Int) ∣ (u j - s * (m : Int)^k)`. For \(R\ge2\) prove `∀ k, k ≤ R → Near n (q-m) ((↑(q-m+1) : Int) * (m : Int)^k)` by the three explicit cases \(k=0,\ 1\le k<R,\ k=R\). In the middle case subtract \(n m^{k-1}\), and in the last subtract \(n(m^{R-1}-1)\).
8. **Kernel bridge.** Count residues in the domain by radix-\(n\) encodings, partition by the \(n^R\) possible images, and translate any largest fiber by one member into the kernel. Thus its size is at least \(n\). If there is no signed relation, all distinct kernel points are separated by the lift in §2.1. The counting lemma gives size exactly \(n\). For the cyclic predicate use all multiples as labels and treat a repeated point as an immediate short multiple. No structure theorem for subgroups of finite abelian groups is needed.
9. **Trace.** The integer identity for the witness is \(b^3-5ab^2+6a^2b-2a^3=\text{shiftedNum}(a,b)\). With the proved bound it implies the trace inequalities for every rational \(s=a/b\) in the interval. The scaled Bernstein tuple is \((3,-7,7,-3)\). For the signed chains, \(e=\pm1\), \(P=2-e(x-2x^3),\ D=e(6x^2-1),\ L=ex-3,\ K=-53e\) satisfy \(3P=xD-2L,\ D=(6x+18e)L-K\). These are integer polynomial identities. The general Sturm equivalence in §4 is a mathematical argument. A formal real-root theorem would also need the ordered-field and root-counting infrastructure or a separate rational certificate semantics.

## 7. Verification record and scope

* `work/WindowBounds.lean` compiled with Lean 4.36.0 and warnings as errors. Both requested kernel replays passed on the named module, including fresh replay. All 21 theorems were audited individually. The union of dependencies reported was `propext`, `Classical.choice`, `Quot.sound`. The file imports only `Init`. The full lattice and torus conjunctions are type-checked propositions. The proof of those conjunctions and of the general Sturm rule is on paper in this memo. Full end-to-end Lean verification of those conclusions remains for formalization.
* `work/verify_windows.py` uses exact integers and fractions. The three runs had empty standard error, identical 260-byte standard output, and SHA-256 `213340f01adab82aa5fa5492ecf5a7a252ba8b0585a32977214d175dfed4412d`.
* The independent verifier computes determinants by minors, checks adjugate identities, bounds every inverse column by its absolute sum, and exhausts the resulting coefficient cube. It checks \(R=1,\ldots,5\) and \(m=2,\ldots,25\), 120 pairs including all 96 drop parameters in the requested grid. It tests the slice recursion, forced powers and explicit multiple. It also sweeps all 7,366 units for the 42 parameter pairs in this grid with \(n\le1100\), including 178 satisfying the two-coordinate capacity. Those are checks of the pair lemma. The only direct searches for \(\mu\) in this independent verifier are \((n,d)=(9,3),(28,3),(65,3),(17,4)\), giving \(3,8,14,7\). The proof for unbounded parameters is §2.
* The same verifier checks the noncyclic counterexample, the failed optimal-generator congruences, and the explicit cubic, Bernstein and signed remainder identities at 201 distinct rational arguments. These polynomial identities have degree at most three, so agreement at four distinct points already suffices for identity. The global bound uses the factorization in §4.

For reproduction inside `work/` with the specified toolchain selected and a temporary output directory, use

```sh
export LEAN_PATH="$(mktemp -d)"
lean -DwarningAsError=true -o "$LEAN_PATH/WindowBounds.olean" WindowBounds.lean
leanchecker -v WindowBounds
leanchecker -v --fresh WindowBounds
python3 -I -B verify_windows.py
python3 -I -O -B verify_windows.py
python3 -I -B -W error verify_windows.py
```

The stage produced the memo and the two helper sources. No staging repository edits, commits or remote actions were made.
