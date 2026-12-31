# Exact obstructions for Weyl–Heisenberg SICs, unbiased bases and tight frames

## 1. Executive verdict

| Tag | Question | Result |
|---|---|---|
| N0 | Welch at $N=d^2$ | The squared coherence floor is $1/(d+1)$, hence $1/7$ and $1/13$ for $d=6,12$. |
| N0 | Weyl–Heisenberg (WH) SIC existence | Exact witnesses in dimensions $2,3,4,6$ pass $3,8,15,35$ nonidentity tests. The dimension-three calculation works with a formal unit phase. |
| N0 | Zauner multiplicities | With the phase fixed below they are $(3,2,1)$ in dimension six and $(5,4,3)$ in dimension twelve. All dimensions from 2 through 15 are checked. |
| N1 | Cyclotomic WH rays | Impossible in dimensions four and six, even without a symmetry hypothesis. The six-dimensional proof uses a rational elimination of rank 201 with rank 134 in degrees at most 16. |
| N1 | Degree 24 | An explicitly scaled six-dimensional vector has fourth coordinate of degree 24. Its minimal polynomial is $P(T^3)$ in Section 4 below. |
| N0 | Tao matrix | $HH^*=6I$, Haagerup set $\mu_3$, dephased defect zero, isolated. A finite classification gives one Butson equivalence class. |
| N1 | Tao compatibility | Modulo 11 there are 90 dephased candidates and zero orthogonal pairs. This excludes even two orthogonal common unbiased rays defined over $\mathbb Q(\zeta_{12})$. |
| N0 | Tensor triple | Three explicit MUBs in dimension six admit no additional common unbiased vector over $\mathbb C$. |
| N2 | Proposed sharp complex fourth moment | The stated constant misses a factor of two. The real constant is correct. |
| N2 | Signs change coherence | Every absolute Gram entry survives rephasing. Duplicated and signed bases have identical absolute moments of every order. |
| N1 | Moment separation and its limit | An exact variance identity quantifies the defect. Two six-ray qubit frames have moments $(18,14,12)$ and different squared coherences $9/10,25/26$. |

Here a SIC is a symmetric informationally complete set of rays and MUBs are mutually unbiased bases.

**Reading the tags.** N0 marks established results and ordinary deductions. N1 marks a proof, example or finite certificate produced here, without a claim of historical priority. N2 identifies a false assertion, including a false sharpness or equality claim. The tags on sections apply to the results in those sections unless a more specific tag is given.

**Scope.** A ray over a field has a nonzero representative with coordinates in that field. All coordinates use the specified WH representation. Arbitrary changes of basis can change this property. We distinguish ray fields, coordinates of particular representatives, fields of displacement phases and fields of normalized vectors. The finite calculations certify the displayed instances and polynomial implications. The arguments passing from general mathematical objects to those calculations are given in the text. The verifier checks finite arithmetic. The mathematical arguments have not been formalized in a proof assistant.

The MUB results below are local to the indicated configurations. For context, [Cárdenes Wuttig and Tindall, 2026](https://arxiv.org/abs/2611.06917) report a global nonexistence result for four bases in dimension six. No part of their classification or interval computation enters our certificates. Likewise $144=12^2=24\cdot6$ alone supplies no spectral tiling or implication from a Butson matrix to a SIC.

## 2. Operators and multiplicities [N0]

Write $\zeta_m=\exp(2\pi i/m)$, $\omega=\zeta_3$, $\xi=\zeta_d$, $z=\zeta_{2d}$, $\tau=-z=z^{d+1}$. Use zero-based indices, $Xe_j=e_{j+1}$, $Ze_j=\xi^j e_j$ and
$$
 D_{p,q}=\tau^{pq}X^p Z^q,\qquad
 D_{p,q}D_{r,s}=\tau^{qr-ps}D_{p+r,q+s}.
$$
The latter follows by commuting $Z^q$ past $X^r$. Also $D_{p,q}^*=D_{-p,-q}$. Integer labels keep the signs when $d$ is even. One representative per label modulo $d$ gives an orthogonal operator basis because only a scalar displacement has nonzero trace. The program implements these monomial matrices by their action. It builds $\Phi_m$ by monic division of $T^m-1$ by the polynomials of proper divisors. Computations use rational polynomial remainders, with $z^*=z^{-1}$. When a larger cyclotomic field is used the smaller generator is its indicated power.

For any nonzero $v$, check
$$
 (d+1)|v^*D_{p,q}v|^2=(v^*v)^2,\qquad (p,q)\ne(0,0)\pmod d.
$$
The multiplication rule turns these $d^2-1$ checks into every off-diagonal Gram check. With $P=vv^*/(v^*v)$, summing $D P D^*$ over $q$ kills off-diagonals, then summing over $p$ gives $dI$. The projectors divided by $d$ form a POVM. Their Hilbert–Schmidt Gram has eigenvalues $d$ once and $d/(d+1)$ otherwise, proving informational completeness.

### The phase convention

The label matrix and its implementing matrix are different objects. Put
$$
 F=\begin{pmatrix}0&-1\\1&-1\end{pmatrix}\in{\rm SL}(2,\mathbb Z/2d\mathbb Z),
 \qquad B_{jk}=\tau^{j^2}\xi^{jk}.
$$
Here $F^3=I$, $BB^*=dI$ by the character sum, and $BD_{p,q}=D_{-q,p-q}B$ by substituting the indices. In particular $BX=ZB$ and $BZ=\tau X^{-1}Z^{-1}B$. Since $B^3$ commutes with $X,Z$, it is a scalar $\lambda I$ (commuting with $Z$ forces diagonality and $X$ forces equality). Computing the first column suffices. Then $|\lambda|^2=d^3$.

Take $m=\lfloor d/3\rfloor$. Choose $(a,b,c)$ from the following table and put $L=a+b\omega+c\omega^2$.

| $d\bmod3$ | $(a,b,c)$ | $L$ |
|---|---|---|
| 0 | $(m+1,m,m-1)$ | $1-\omega^2$ |
| 1 | $(m+1,m,m)$ | $1$ |
| 2 | $(m+1,m+1,m)$ | $1+\omega$ |

For every $2\le d\le15$, the certificate computes $(\operatorname{tr}B)^3=\lambda L^3$ exactly. In the last two cases $L^3=1,-1$ respectively. Thus $U=L B/\operatorname{tr}B$ is unitary, $U^3=I$, $\operatorname{tr}U=L$. Multiplicities at $1,\omega,\omega^2$ are uniquely determined by their sum $d$ and this trace, since the only rational relation is generated by $1+\omega+\omega^2=0$. This proves the ordered law throughout the requested range. Multiplying $U$ by $\omega$ cycles the labels.

| $d$ | multiplicities | $d$ | multiplicities |
|---:|---|---:|---|
| 2 | 1,1,0 | 9 | 4,3,2 |
| 3 | 2,1,0 | 10 | 4,3,3 |
| 4 | 2,1,1 | 11 | 4,4,3 |
| 5 | 2,2,1 | **12** | **5,4,3** |
| **6** | **3,2,1** | 13 | 5,4,4 |
| 7 | 3,2,2 | 14 | 5,5,4 |
| 8 | 3,3,2 | 15 | 6,5,4 |

There is also a dimension-independent check on the unordered law. The trace of conjugation by $U$ on matrices is $|\operatorname{tr}U|^2$. In the displacement basis its fixed labels satisfy $p=-q,\ 3q=0\bmod d$. All contribute $+1$, since for even $3\mid d$ the fixed coordinates are even and for odd $d$ labels are periodic. There are $\gcd(3,d)$ fixed labels. This trace is half the sum of the three squared multiplicity differences. In increasing order the two successive gaps $u,v$ therefore satisfy $u^2+uv+v^2=1$ or $3$, forcing one unit gap or two unit gaps, respectively. The sum fixes the multiset above. Multiplicity alone supplies no cyclotomic obstruction.

## 3. Small fiducials and a parity obstruction

### Witnesses [N0]

* **Dimension two.** Use $v=(1,(1-i)(\sqrt3-1)/2)$, with $\sqrt3=\zeta_{12}+\zeta_{12}^{-1}$. Its three Pauli expectations after normalization are $(1,-1,1)/\sqrt3$. The orbit is tetrahedral and $Bv\parallel v$.
* **Dimension three.** Use $v(t)=(0,1,-t)$, $t\bar t=1$. With zero shift and a nontrivial clock the overlap is $-1$. With nonzero shift only one term survives and has modulus one. The squared norm is 2. The verifier checks coefficients in the Laurent variable $t$ using $\bar t=t^{-1}$. At $t=1$ the ray is rational and fixed by $B$. For the whole family $\operatorname{diag}(1,\omega^2,\omega^2)$ fixes each ray, implementing the shear $\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$ conjugate to $F\bmod3$ by $\left(\begin{smallmatrix}1&2\\0&1\end{smallmatrix}\right)$. This is a family of WH orbits with order-three symmetry. **N2** A single order-three orbit cannot itself be a continuous family.
* **Dimension four.** Put $z=\zeta_8,\ x=\sqrt{2+\sqrt5}$ and $v=(x+z,z+1,x-z,z-1)$. All 15 equations reduce to zero modulo $z^4+1,\ x^4-4x^2-1$. The translated vector $D_{3,1}v$ is an eigenvector of $B$. Since $x^2-2=\sqrt5$ and $2-\sqrt5<0$, $2+\sqrt5$ cannot be a square in $\mathbb Q(\sqrt5)$. Thus the displayed quartic is minimal. The coordinate ratio $(v_0+v_2)/(v_1-v_3)$ is $x$.

### Every dimension-four WH ray [N1]

A cyclotomic representative would give a normalized projector with cyclotomic entries. Complex conjugation commutes with every cyclotomic automorphism, so conjugating the coordinates preserves normalized probabilities, positivity and all rational squared overlaps, with any changed displacement phases interpreted accordingly. In particular every real element of a cyclotomic field is totally real.

Let $p_j=|v_j|^2/\|v\|^2$, $E=p_0+p_2$, $O=p_1+p_3$. The $Z^2$ equation gives $\{E,O\}=\{(1\pm1/\sqrt5)/2\}$. Let $C,D$ be twice the real parts of $\bar v_0v_2,\bar v_1v_3$ divided by $\|v\|^2$. The $X^2,X^2Z^2$ equations give $C+D,C-D\in\{\pm1/\sqrt5\}$. Exactly one of $C,D$ is nonzero, with magnitude $1/\sqrt5$. The corresponding parity mass must be the larger, since $|C|\le E,\ |D|\le O$ and $(1-1/\sqrt5)/2<1/\sqrt5$. An automorphism reversing $\sqrt5$ exchanges the masses while preserving which correlation is zero and the other's magnitude. This violates the same inequalities. The automorphism exists by restriction from the cyclotomic Galois group since $E-O$ generates the quadratic field. No symmetry assumption was used.

## 4. A dimension-six SIC and a degree-24 coordinate

Existence is N0, as in [Grassl’s algebraic construction](https://arxiv.org/abs/quant-ph/0406175). The following explicit coordinate certificate is N1. Index a vector by $(j\bmod2,j\bmod3)$. The six-dimensional shift is the product of the two shifts, and the clock is $Z_2\otimes Z_3^2$, as $3+4\equiv1\bmod6$. Thus all Pauli and qutrit displacement products occur up to phases.

Set $r=\sqrt3,\ s=\sqrt{21}/7,\ a=(1+s)/2,\ b=1-a$ and
$$
 \delta=\sqrt{(7s-3)/14},\qquad c=(a+\delta)/2,\qquad e=(a-\delta)/2.
$$
Here $ab=ce=1/7$, and $a,b,c,e$ are positive. Choose any cube roots
$$
 x^3=t=\frac{e(2b-a+i r\delta)}{2c^2},\qquad
 y^3=u=-\frac{b(2b+(1+i r)\delta)}{c^2}.
$$
Let $h=(r-1)(1+i)/2,\ n=(1,h)^t,\ m=(-\bar h,1)^t$, where the superscript denotes transpose. In order of the qutrit coordinate $0,1,2$, the three qubit columns are
$$
 \boxed{\quad y m,\quad (-1+i)n,\quad (-1+i)x n.\quad}
$$
Thus the standard coordinate $v_3=y$. The orthogonal spinors have equal norm. The identities $t\bar t=(e/c)^3,\ u\bar u=(2b/c)^3$ give the column probabilities $b,c,e$. For a cube root $w^3=f$ with $|w|^2=k$, set $\bar w=w^2\bar f/k^2$. This explains the involution in `six`. The reduction is in the tower with base $\Phi_{12}$, then the quadratic equations for $s,\delta$, then the two monic cubics. Inverses use $1/c=7e,\ 1/b=7a$. All 35 remainders of $7|v^*D_{p,q}v|^2-(v^*v)^2$ vanish. Monic reduction proves these identities under every compatible evaluation, even if a later polynomial factors over the preceding algebra.

As a symmetry check, $C=I-i(\sigma_x+\sigma_y+\sigma_z)$ acts on $n,m$ by $1-ir,1+ir$, respectively. Since $(1-ir)\omega=1+ir$, $(C/2)\otimes\operatorname{diag}(1,\omega,\omega)$ stabilizes the ray and cubes to a scalar. The qubit action cycles $X,Y,Z$ by Pauli multiplication. Its label matrix is $\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ modulo two. The qutrit action is the shear of coefficient 2. In the CRT coordinates $F$ acts by $F\bmod2$ and $\left(\begin{smallmatrix}0&1\\2&2\end{smallmatrix}\right)\bmod3$. The indicated local actions are conjugate to these by the swap modulo two and $\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)\bmod3$, respectively. This is a Zauner-type label symmetry. The obstruction in Section 5 requires no stabilizer.

### Minimal polynomial [N1]

The answer for this precise scaling is $P(T^3)$, where
$$
 P(W)=W^8-26W^7+316W^6-488W^5+7504W^4+
 3904W^3+20224W^2+13312W+4096.
$$
First, $s$ has degree two. The conjugate of $\delta^2$ under $s\mapsto-s$ is negative, proving the second quadratic step is genuine over $\mathbb Q(s)$. The real field $\mathbb Q(s,\delta)$ acquires another factor two on adjoining $i\sqrt3$. Thus $u$ lies in an octic field. Its basis $s^j\delta^k(i\sqrt3)^\ell$, $0\le j,k,\ell\le1$, is also independent in the program's formal tower by monicity and the independence of $1,i\sqrt3$ in the base. Consequently a dependence test on powers of $u$ in this representation is faithful. The first relation occurs at exponent eight, with coefficients of $P$ in ascending order.

It remains to exclude a cube in $\mathbb Q(u)$. If $T^3-u$ were reducible, it would have a root $w$ there. Its degree would be eight since $w^3=u$. It is an algebraic integer, so its monic minimal polynomial $f$ has integer coefficients. The eight conjugate cubes are distinct, so
$$
 P(T^3)=f(T)f(\omega T)f(\omega^2T).
$$
Reduce modulo 79 sending $\omega$ to 23. Here $P(9)=0,\ P'(9)=33,\ 9^{26}=55$ in the residue field. Thus $T^3-9$ is irreducible (a cube would have 26th power one) and occurs exactly once on the left. On the right its multiplicity is divisible by three since scaling the variable by 23 preserves it. This contradiction proves degree 24. The degree of a single coordinate depends on scaling and by itself would not imply a field obstruction for rays.

## 5. Schmidt rigidity without a Zauner hypothesis [N1]

**Theorem.** Every WH SIC fiducial in the specified dimension-six representation has exactly one qutrit displacement eigenbasis in which its two qutrit Schmidt vectors have disjoint supports, among the four bases corresponding to the four lines of $\mathbb F_3^2$. The probabilities there are $b,c,e$ from Section 4, up to order. In particular no such ray is cyclotomic.

### 5.1 From the WH equations to four phases

Use a unit representative $\psi$. Let $D_v$ now denote a qutrit displacement. Put
$$
 R=21\operatorname{Tr}_{\rm qubit}(|\psi\rangle\langle\psi|),\qquad
 p_v=\operatorname{tr}(D_vR),\qquad
 (r_v)_j=21\langle\psi|\sigma_j\otimes D_v|\psi\rangle ,
$$
where the partial trace removes the qubit and $j=x,y,z$. The vector dot product below is bilinear, with $r_{-v}=\bar r_v$. Each component of $r_v$ has modulus $\sqrt{63}$ even at $v=0$. Write $r_0=\sqrt{189}\,\nu$. Every component of the real unit vector $\nu$ is $\pm1/\sqrt3$. The qubit reduction has eigenvalues $a=(1+s)/2,\ b=(1-s)/2$, so $R$ has spectrum $21a,21b,0$. For $v\ne0,\ |p_v|=\sqrt{63}$. Orthogonality of the operator basis gives
$$
 R=7I+\sqrt7\sum_{v\ne0} z_v D_v,\quad
 z_{-v}=z_v^{-1},\quad |z_v|=1.
$$
Use the four independent formal phases with labels $(1,0),(0,1),(1,1),(1,2)$, denoting the corresponding lines by $L_i$, each including zero. A necessary cubic equation is
$$
 f=\operatorname{tr}R^3-21^3+3\cdot63\cdot21=0
$$
by the eigenvalues and $21^2ab=63$.

Eliminate the qubit coordinates by setting
$$
 Q_{vw}=2\operatorname{tr}(D_v R D_w R)-p_vp_w=r_v\cdot r_w,\qquad
 T_v=2\operatorname{tr}(D_v R^2)-21p_v=r_v\cdot r_0.
$$
Indeed, put the qutrit amplitudes of the two qubit components into the columns of a matrix $A$ scaled by $\sqrt{21}$, so $AA^*=R$. For $M_v=A^*D_vA$, $p_v=\operatorname{tr}M_v$ and $(r_v)_j=\operatorname{tr}(\sigma_j^t M_v)$. Expand in the trace-orthogonal basis $I,\sigma_j^t$ to obtain $2\operatorname{tr}(M_vM_w)=p_vp_w+r_v\cdot r_w$. Taking $w=0$ proves the other formula.

### 5.2 Pair equations

Define real symmetric matrices
$$
 B_i=\sum_{v\in L_i}r_v r_{-v}^{t}-189I_3,\qquad
 h_i=\nu^t B_i\nu=\frac{\sum_{v\in L_i}T_vT_{-v}}{189}-189.
$$
Every diagonal entry of $B_i$ is zero since $3\cdot63=189$. For any two real symmetric zero-diagonal matrices of size three one has
$$
 2\operatorname{tr}(B_iB_j)-12(B_i\nu)\cdot(B_j\nu)+9h_i h_j=0.
$$
Conjugate both matrices by the signs of $\nu$ to reduce to the all-positive direction. On the three elementary symmetric edge matrices, a pair of edges with equality indicator $k$ has trace product $2k$, vector dot product $(1+k)/3$ and both longitudinal values $2/3$. Substitution gives zero and bilinearity finishes the proof.

The exact polynomials used below are $f_{ij}=2A_{ij}-12C_{ij}+9h_ih_j$, with both sums below taken over $v\in L_i,w\in L_j$.
$$
\begin{aligned}
 A_{ij}&=\sum Q_{vw}Q_{-v,-w}-3\cdot189^2,\\
 C_{ij}&=\frac1{189}\sum T_v Q_{-v,-w}T_w-189(h_i+h_j)-189^2 .
\end{aligned}
$$
These follow by expanding the trace and dot product, using $\operatorname{tr}B_i=0$. Thus the off-diagonal pair equations are necessary even if the fiducial has no postulated symmetry.

### 5.3 Reproducible rational elimination

The following details specify the whole matrix, including the choice of multipliers. They also explain why the symmetry reduction preserves logical implication.

1. For a product of qutrit displacements the trace vanishes unless the labels sum to zero. Otherwise it is $3\omega^{\sum_{i<j}\det(v_i,v_j)}$ by the multiplication convention. In the expansion of $\operatorname{tr} R^3$ reversed words pair with identical phase monomials and opposite trace exponents. For $\operatorname{tr}(D_vR^2)$ and $\operatorname{tr}(D_vRD_wR)$ interchange the two $R$ labels and use cyclicity. Hence the real parts $3,-3/2$ suffice for the **coefficients**, without taking real parts of the variables.
2. For $m\in\mathbb Z^4$ use the Laurent basis $E_m=(\sqrt7)^{|m|_1\bmod2}z^m$. Multiplication incurs a factor 7 precisely for two odd degrees. All coefficients are rational. The nonzero trace condition gives $\sum_i m_i v_i=0\bmod3$ for each monomial of $f,h_i,f_{ij}$ where $v_i$ are the four representatives. Use only this lattice for multipliers too.
3. The 48 elements of ${\rm GL}(2,3)$ permute the four directions with signs, acting by signed permutations of exponents. The real trace coefficients are invariant since the determinant is $\pm1$. The code checks the action on $f$, all $h_i$ and the diagonal and mixed equations. In particular the whole equation set is stable. It follows that averaging any multiplied equation over the group still gives a necessary equation. This averages polynomials, with **no** assumption that the phases themselves are fixed.
4. Use as columns the orbit averages of $E_m$ of degree at most 18, indexed by the lexicographically largest exponent in each orbit. A projected row is obtained by adding all coefficients in each orbit, since each monomial averages to the same orbit average. There are 227 columns, 151 of degree at most 16. For each type of equation take the lexicographic maximum in every multiplier orbit under its indicated stabilizer. Indices in the next table start at zero.

| Equation | Terms | Maximum degree | Stabilizer | Multiplier degrees | Rows |
|---|---:|---:|---|---|---:|
| $f$ | 17 | 3 | whole group | $\le15$ | 122 |
| $f_{00}$ | 101 | 8 | line 0 | $\le10$ | 103 |
| $f_{01}$ | 157 | 8 | unordered pair 0,1 | $\le8$ | 59 |
| $f_{01}$ | 157 | 8 | single specified multiplier | $m=(0,0,6,3)$ | 1 |

The last row specifies a single degree-nine multiplier. It was chosen to reconstruct the reported ranks. The prior notes do not specify their matrix. We also check the unrestricted multiplier list through total degree 18 as an independent comparison of ranks.

5. Pivot first on the maximum $(|m|_1,m)$, normalize the pivot to one and subtract its multiples over $\mathbb Q$. The 285 rows give 201 pivots, 67 above degree 16. Hence the intersection of their span with degree at most 16 has dimension **134**. This is a row-space dimension, with no interpretation as a count of solutions. Replacing the last two rows of the table by all 139 mixed multipliers of degree at most 10 gives 364 rows and ranks $206,139$. The following five reductions are checked **before** adding these extra rows.

| Target | Subtracted constant | Remainder |
|---|---:|---:|
| $\prod_i(378-h_i)$ | 0 | 0 |
| $\sum_i h_i$ | 756 | 0 |
| $\sum_i h_i^2$ | 190512 | 0 |
| $\sum_i h_i^3$ | 60011280 | 0 |
| $\sum_i h_i^4$ | 21171979584 | 0 |

Each target is invariant. For power sums the projection of $4h_0^j$ is the desired sum by transitivity. Zero remainder expresses the invariant target minus its constant as a linear combination of averaged necessary equations. No step divides by an unknown expression in the phases.

### 5.4 Interpreting the certificate

The product forces at least one $h_i=378$. Removing this entry from the first two sums leaves three entries with mean 126 and zero variance, hence exactly $\{378,126,126,126\}$. The last two sums give additional checks.

Measure the qutrit in the eigenbasis of a nontrivial member of $L_i$. Let $b_j$ be the real Pauli vector of the unnormalized conditional qubit state for outcome $j$, including the same factor 21. These are pure conditional states or zero. Fourier orthogonality on the line gives
$$
 B_i+189I=3\sum_j b_j b_j^t.
$$
The left side has trace 567 and longitudinal component $h_i+189$. At 378 the total transverse squared length is zero, forcing every $b_j$ parallel to $\nu$ or zero. In the qubit Schmidt basis this means the two components have product zero for every outcome, since the transverse Pauli components are twice the real and imaginary parts of their cross product. Conversely disjoint support forces this equality.

The two nonempty disjoint supports among three coordinates include a singleton. An outcome of mass $a$ would give a qutrit clock expectation of magnitude at least $a-b=s>1/\sqrt7$ by the reverse triangle inequality. Therefore the singleton has mass $b$, and the other two masses $c',e'$ sum to $a$. Relabeling and multiplying the expectation by a phase gives
$$
 1/7=|b+\omega c'+\omega^2 e'|^2=(b-a/2)^2+3(c'-e')^2/4.
$$
Hence $(c'-e')^2=(\sqrt{21}-3)/14$. This gives exactly the probabilities stated and completes the rigidity proof.

For a cyclotomic ray all three probabilities would be real cyclotomic numbers, because the qutrit spectral projectors are sums of powers of $D_v$ with coefficients in $\mathbb Q(\omega)$. Yet the real difference $D=c'-e'$ satisfies
$$
 (14D^2+3)^2=21,\qquad 49D^4+21D^2-3=0.
$$
It generates a degree-four extension by the negative conjugate argument of Section 4. An embedding reversing $\sqrt{21}$ sends its square to a negative number. This contradicts total reality. The contradiction applies to the entire WH problem, including every Zauner eigenspace.

### What class fields contribute [N0]

The two real quadratic fields arising here are $\mathbb Q(\sqrt5)$ and $\mathbb Q(\sqrt{21})$, from the square-free parts of $(d-3)(d+1)$. Both have ordinary class number one. Since 5 and 21 are square-free and congruent to 1 modulo 4, they are the respective field discriminants. Indeed an integral ideal $I$ in a real quadratic field of discriminant $\Delta$ has lattice covolume $\sqrt\Delta\,N(I)$ under the two embeddings, by the discriminant determinant and index. The diamond $|x|+|y|\le R$ of area $2R^2>4\sqrt\Delta N(I)$ contains a nonzero lattice point, since two points of its half-sized copy coincide modulo the lattice by area. Its norm is bounded by $R^2/4$. Letting $R$ decrease to the threshold and using discreteness gives $(\alpha)I^{-1}$ of norm at most $\sqrt\Delta/2$ in the inverse class. For 5 only norm one occurs. For 21 norm two is impossible since $T^2-T-5$ of $(1+\sqrt{21})/2$ has no root modulo two. This proves the assertion for all classes.

Thus the ordinary Hilbert class fields add nothing by the Hilbert class field theorem. The elementary obstructions above concern abelian extensions over $\mathbb Q$. They need no identification of a SIC field with a ray class field over a quadratic base. For related distinctions see [Appleby, Yadsan-Appleby and Zauner](https://arxiv.org/abs/1209.1813) and [Kopp](https://gskopp.com/wp-content/uploads/2020/11/sicpovmstark_kopp.pdf).

## 6. The Tao matrix and unbiased bases

### 6.1 Existence, classification and isolation [N0]

A Butson matrix here is unnormalized. Its entries have modulus one and it obeys $HH^*=6I$. **N2** A unitary matrix with those unscaled entries would have row norm squared six. Write $H_{jk}=\omega^{E_{jk}}$, with
$$
 E=\begin{pmatrix}
0&0&0&0&0&0\\
0&0&1&1&2&2\\
0&1&0&2&2&1\\
0&1&2&0&1&2\\
0&2&2&1&0&1\\
0&2&1&2&1&0
\end{pmatrix}.
$$
Every distinct row difference has two occurrences each of $0,1,2$ modulo three. This proves orthogonality and also gives the full Haagerup set
$$
 \{H_{aj}H_{bk}\bar H_{ak}\bar H_{bj}\}=\mu_3
$$
by differencing the entries of a row difference. The program checks the complex products in $\mathbb Q[T]/(T^2+T+1)$.

Dephase by multiplying rows and columns by powers of $\omega$ until the first row and column are all ones. Every remaining exponent row must begin with 0 followed by a permutation of $0,1,1,2,2$, since a rational linear relation on $1,\omega,\omega^2$ has equal coefficients. Of the 30 possible rows, choose five in increasing order, retaining after each choice only later rows with balanced differences. The recursion exhausts all row sets once. There are 12 sets, exactly the sets from the 120 permutations of the last five columns of $E$. This gives $12\cdot120=1440$ ordered dephased matrices and one equivalence class.

For complex Hadamard deformations use $H_{jk}\exp(iR_{jk})$ with $R$ real and zero on the first row and column. For each $a<b$ differentiation gives
$$
 \sum_j \omega^{E_{aj}-E_{bj}}(R_{aj}-R_{bj})=0 .
$$
Separate in the real basis $1,\omega$ using $\omega^2=-1-\omega$. The resulting integer matrix has 30 rows, 25 columns and rational rank 25. Hence its real kernel has dimension zero. Selecting 25 independent scalar equations and applying the inverse function theorem isolates the dephased point even among arbitrary complex Hadamards. In particular no nonconstant continuous family passes locally through it. This conclusion concerns phase and permutation equivalence.

### 6.2 A field obstruction for the Tao pair [N1]

Take the coordinate basis and the columns of $H/\sqrt6$. A common unbiased ray over $K=\mathbb Q(\zeta_{12})$ has a representative $v$ with $v_0=1$ satisfying
$$
 v_j\bar v_j=1,\qquad
 \left|\sum_j v_j\omega^{-E_{jk}}\right|^2=6\quad(0\le k<6).
$$
Indeed dephasing divides by a nonzero coordinate and the norm squared becomes six. Two such rays are orthogonal precisely when $\sum v_j\bar w_j=0$.

**Denominators.** Work in $A=\mathbb Z[\sqrt3,i]$, with fraction field $K$, and reduce by $\pi=1-2\sqrt3$. Since $(1-2\sqrt3)(1+2\sqrt3)=-11$, the quotient sets $\sqrt3=6\bmod11$ and is $\mathbb F_{11}[I]/(I^2+1)$, a field of 121 elements. In particular $\pi$ is prime. Complex conjugation preserves the ideal and induces the 11th-power map. For a fraction $a/b$ of norm one, $a\bar a=b\bar b$. Cancel common powers of $\pi$ first, a finite process by absolute field norm. If either remaining numerator or denominator is divisible by $\pi$, primality and conjugation force both to be, a contradiction. Thus every entry reduces as a unit and the displayed equations reduce legitimately.

Let $g=3+5I$. Its first twelve powers are distinct of norm one and $g^{12}=1$. The norm equation is $x^{12}=1$, so this gives every possible entry. Choosing the sign of the image of $i$ sends $\zeta_{12}=(\sqrt3+i)/2$ to $g$, hence $\omega$ to $g^4$. The search fixes exponent zero at position zero and enumerates all $12^5=248832$ choices for the remaining five entries. Exactly **90** pass all six column norms. For unordered distinct candidates the norm distribution of $\sum v_j\bar w_j$ is

| Residue | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 0 | 360 | 180 | 360 | 0 | 720 | 1125 | 720 | 360 | 180 | 0 |

There are $4005=\binom{90}{2}$ pairs. A collision under reduction cannot hide an orthogonal pair since a candidate has self-inner-product $6\ne0\bmod11$. Thus the Tao pair admits no two orthogonal common unbiased rays over $K$, and in particular no third basis over $K$ or $\mathbb Q(\zeta_6)=\mathbb Q(\omega)$. The field conclusion also applies to every classified Butson pair by monomial transformations over $\mathbb Q(\omega)$. The number 90 counts residue solutions only. This proof makes no lifting assumption or exclusion of arbitrary complex pairs.

### 6.3 An explicit triple and its absolute obstruction [N0]

Let $A_0,A_1,A_2$ be the coordinate basis and the two qubit bases represented by $(1,\pm1)^t,(1,\pm i)^t$. Let $B_0$ be the qutrit coordinate basis and let $B_{a+1}$ consist of
$$
 (\omega^{a j^2+bj})_{j=0}^2,\qquad b=0,1,2,\quad a=0,1,2 .
$$
All columns denote rays with unit normalization understood. In each qutrit basis orthogonality follows from the linear character sum. Between different quadratic coefficients the squared character sum is 3, since substituting $j=k+h$ in the double sum leaves only $h=0$ after summing over $k$. The three bases $A_j\otimes B_j,\ j=0,1,2$, are mutually unbiased by multiplication of squared inner products. Multiply each non-coordinate tensor column by $(1-i)\sqrt3/6$ to obtain actual unit vectors in $K$. The verifier tests all Gram conditions within and between bases.

Field conventions matter. In $\mathbb Q(\omega)$, the norm of $x+y\omega$ is $x^2-xy+y^2$. For integer $x,y$ this is odd unless both are even. After clearing denominators every nonzero norm has even 2-adic valuation. Consequently a normalized MUB pair of matrices over this smaller field is impossible in dimension six, since a transition entry would have norm $1/6$. Unnormalized Butson representatives do exist there.

For completeness here is a proof of the no-vector conclusion for this triple, a case of the [product-basis theorem of McNulty and Weigert](https://arxiv.org/abs/1203.6887). Suppose a unit vector is unbiased to all three product bases.

1. Summing its probabilities over the qutrit gives a uniform marginal in three Pauli bases. Hence the qubit reduction is $I/2$. The qutrit reduction is $(I-|w\rangle\langle w|)/2$ for some unit $w$, by Schmidt decomposition. Uniformity of its three marginals makes $w$ unbiased to $B_0,B_1,B_2$.
2. The traceless diagonal Hermitian spaces for all four qutrit bases have dimension two each and are mutually orthogonal under the trace pairing by unbiasedness. They fill dimension eight. Thus $|w\rangle\langle w|-I/3$ lies in the fourth space. The rank-one projector is diagonal there, so $w$ is one vector of $B_3$.
3. Call the remaining two vectors $u,v$. The original state can be written $(\alpha\otimes u+\beta\otimes v)/\sqrt2$ with $\alpha,\beta$ orthonormal because the two Schmidt weights are equal. On conditioning on any of the first three qutrit bases the qubit states have equal component magnitudes in this same $\alpha,\beta$ basis. Their three relative phases have modulus one and sum to zero by $\langle u,v\rangle=0$. They therefore form an equilateral triple spanning the same equatorial plane in Bloch space for each qutrit basis.
4. For each matched qubit measurement all three conditional probabilities of its first outcome must be $1/2$. Its Pauli axis must be perpendicular to that plane. The three orthogonal Pauli axes cannot all be perpendicular to one plane.

This excludes a fourth basis and even a single additional unbiased vector over $\mathbb C$. More generally the same dimension count for traceless diagonals gives $k(d-1)\le d^2-1$, hence $k\le d+1$, for any $k$ MUBs.

## 7. Welch power and projective moments

### 7.1 Bounds and equality [N0, with the incorrect sharpness claim N2]

For $N\ge d\ge2$ unit vectors let $P_j=u_ju_j^*$, $G=(\langle u_i,u_j\rangle)$, $x_{ij}=\operatorname{tr}(P_iP_j)$, $\mu^2=\max_{i\ne j}x_{ij}$ and $\Phi_t=\sum_{i,j} x_{ij}^t$. All sums use ordered pairs. For the frame operator $S=\sum P_j$,
$$
 \Phi_1=\operatorname{tr}G^2=\operatorname{tr}S^2=N^2/d+\|S-(N/d)I\|_{\rm HS}^2 .
$$
Thus equality means tightness. Subtract $N$ and divide by $N(N-1)$ to get $\mu^2\ge (N-d)/(d(N-1))$, with equality precisely for an equiangular tight frame. At $N=d^2$ the resulting values for $d=2,3,4,5,6,12$ are $1/3,1/4,1/5,1/6,1/7,1/13$.

For either scalar field set $M_t=N^{-1}\sum P_j^{\otimes t}$ and $H_t=\mathbb E P^{\otimes t}$ for the invariant uniform unit vector. A projective $t$-design means $M_t=H_t$. Tracing out factors automatically gives all lower moments. By rotation or unitary invariance $\operatorname{tr}(P_j^{\otimes t}H_t)$ is constant, equal to $\operatorname{tr}H_t^2=\mathbb E |u_1|^{2t}=c_t$ for a uniform unit vector with first coordinate $u_1$. Expansion of the square gives
$$
 \boxed{\ \Phi_t-N^2c_t=N^2\|M_t-H_t\|_{\rm HS}^2.\ }
$$
This proves both implications of each equality condition, including $t=3$.

To evaluate $c_t$, take a real standard Gaussian in $D=d$ or $2d$ real coordinates. Its direction is uniform and independent of radius by polar integration. The first scalar coordinate accounts for $k=1$ or 2 real coordinates, respectively. The $2t$-th radial moment in $m$ coordinates is $m(m+2)\cdots(m+2t-2)$, by integration by parts on $r^{m-1}\exp(-r^2/2)$. Dividing the $k$-coordinate radial moment by the $D$-coordinate moment gives

| Field | $c_1$ | $c_2$ | $c_3$ |
|---|---|---|---|
| Complex | $1/d$ | $2/[d(d+1)]$ | $6/[d(d+1)(d+2)]$ |
| Real | $1/d$ | $3/[d(d+2)]$ | $15/[d(d+2)(d+4)]$ |

These are the invariant design bounds. Attainment depends on cardinality. The proposed complex bound with numerator 1 is a valid weaker inequality and its claimed equality is impossible. Already for the qubit SIC the true value is $16/3$, twice the proposed $8/3$. The qubit complete MUB attains the complex third bound, while the four real lines below attain the real third bound.

For $k$ MUBs, direct counting yields $\Phi_t=kd+k(k-1)d^{2-t}$. In particular $k=d+1$ gives complex second equality. For a SIC the analogous formula is $d^2+d^2(d^2-1)/(d+1)^t$. The converse at $N=d^2$ follows from the next identity, so the equivalence there is specifically complex.

### 7.2 Finite defect and maximum coherence [N1, exact certificate]

Assume tightness. Put $L=N(N-1)$, $A=(N-d)/(d(N-1))$, $M=\mu^2$, and let $V=\sum_{i\ne j}(x_{ij}-A)^2$. Thus the off-diagonal interference variance is $V/L$. Since $\sum_{i\ne j}x_{ij}=LA$,
$$
\begin{aligned}
 \Delta_2&=\Phi_2-N^2c_2=V+N+LA^2-N^2c_2,\\
 \Delta_2^{\mathbb C}
 &=V+\frac{N^2(d-1)(d^2-N)}{d^2(d+1)(N-1)},\\
 LA(M-A)&=V+\sum_{i\ne j}x_{ij}(M-x_{ij}).
\end{aligned}
$$
The first and third equations follow by expanding the squares and the second by collecting the constant terms. In particular $M=A$ iff $V=0$. When $A>0$,
$$
 A+\frac{V}{LA}\le M\le A+\sqrt{\frac{L-1}{L}V}.
$$
The left equality holds exactly when all off-diagonal values are zero or $M$. For the right side, remove one maximum. The other deviations sum to $-(M-A)$, so Cauchy–Schwarz gives $V\ge (M-A)^2+(M-A)^2/(L-1)$, with equality exactly when those remaining deviations are constant. For $A=0$, tightness forces orthogonality. At $N=d^2$ the complex offset vanishes. A complex 2-design is tight by partial trace, so its zero defect forces equiangularity there. Conversely a SIC gives zero defect. For larger $N$ the negative offset accounts for the possibility of a 2-design with several distances.

### 7.3 Computed moments and counterexamples

All rows use the complex defect except those marked R. Real examples may also be viewed over $\mathbb C$ with the corresponding change of offset. The MUB rows use all the columns of the indicated bases.

| Frame | $d,N$ | $\Phi_1$ | $\Phi_2$ | $\Phi_3$ | $\mu^2$ | $V$ | $\Delta_2$ |
|---|---|---:|---:|---:|---:|---:|---:|
| Duplicated basis | 2,4 | 8 | 8 | 8 | 1 | 8/3 | 8/3 |
| Signed basis | 2,4 | 8 | 8 | 8 | 1 | 8/3 | 8/3 |
| Triangle R | 2,3 | 9/2 | 27/8 | 99/32 | 1/4 | 0 | 0 |
| Four lines R | 2,4 | 8 | 6 | 5 | 1/2 | 2/3 | 0 |
| SIC | 2,4 | 8 | 16/3 | 40/9 | 1/3 | 0 | 0 |
| SIC | 3,9 | 27 | 27/2 | 81/8 | 1/4 | 0 | 0 |
| SIC | 4,16 | 64 | 128/5 | 448/25 | 1/5 | 0 | 0 |
| SIC | 6,36 | 216 | 432/7 | 1944/49 | 1/7 | 0 | 0 |
| Three MUBs | 2,6 | 18 | 12 | 9 | 1/2 | 6/5 | 0 |
| Four MUBs | 3,12 | 48 | 24 | 16 | 1/3 | 24/11 | 0 |
| Three MUBs | 6,18 | 54 | 24 | 19 | 1/6 | 30/17 | 60/7 |
| Six rays I | 2,6 | 18 | 14 | 12 | 9/10 | 16/5 | 2 |
| Six rays II | 2,6 | 18 | 14 | 12 | 25/26 | 16/5 | 2 |

**N2.** Multiplication of individual vectors by phases conjugates $G$ by a diagonal unitary, so even the labeled squared overlaps are unchanged. In the two basis examples $(e_1,e_1,e_2,e_2)$ and $(e_1,-e_1,e_2,-e_2)$, squared Euclidean distances within each repeated pair change from 0 to 4. Projective distances do not change. A valid minimal qubit comparison is the duplicated basis against the tetrahedral SIC. With $N=2$ a tight qubit frame is a basis. With $N=3$ its three unordered squared overlaps have all pairwise sums $1/2$ by tightness and hence all equal $1/4$. Thus $N=4$ is first for different coherence at fixed tight power in dimension two.

The triangle uses $(2,0),(-1,\pm\sqrt3)$ normalized to unit length, and the four real lines use the coordinate basis and $(1,\pm1)$ normalized.

**N1.** For the last two rows take the six rays $(1,\pm z)^t/\sqrt2$ for $z=1,i,(a+bi)/c$, with $(a,b,c)=(3,4,5)$ or $(5,12,13)$. These are unions of three orthonormal bases. For each pair of bases the ordered cross terms consist of four each of $(1\pm q)/2$, with $q=\operatorname{Re}(\bar z z')$. Summing their first three powers depends only on $\sum q^2=0^2+(a/c)^2+(b/c)^2=1$ and the number of pairs. The largest value is $(1+b/c)/2<1$, different in the two cases. Thus even three potentials together leave the worst interference undetermined for distinct rays.

## 8. Reproducibility [N1]

The standalone file is `verify_local11d_welch_sic_butson.py`. The cloud filename below labels the identical source. It imports only `Fraction`, uses exact integers and rational coefficients, and raises `RuntimeError` explicitly on failed checks. There are no assertions, exponentiation operators, `pow` calls, floating-point or complex literals. The algorithms construct all input matrices, orbit columns and elimination rows internally. The SIC moment rows use the verified displacement scores and the group multiplication law. Other frame rows use direct Gram products.

The verifier is deterministic and requires no input files or network. The accompanying `RECEIPT.md` records the three isolated runs. The five Laurent reductions, the noncube test and the modular pair search are finite proof certificates. The general identities and the interpretations of those certificates rely on the arguments above.

### `verify_cloud11_welch_sic_butson_obstructions.py`

```python
"""Exact certificates for WH SICs, the Tao matrix, MUBs and frame moments."""

from fractions import Fraction as F


def check(cond, label):
    if not cond:
        raise RuntimeError(label)


def power(a, n):
    v = 1
    for _ in range(n):
        v = v * a
    return v


def bar(x):
    return x.conjugate()


# Sparse normal forms for iterated monic extensions. Each algebra is local.
def algebra():
    rules = []
    stars = []
    cache = {}

    class A:
        def __init__(self, t):
            self.t = t

        def __eq__(self, y):
            return self.t == lift(y).t

        def __neg__(self):
            return A({k: -v for k, v in self.t.items()})

        def __add__(self, y):
            d = self.t.copy()
            for k, v in lift(y).t.items():
                d[k] = d.get(k, 0) + v
                if not d[k]:
                    del d[k]
            return A(d)

        __radd__ = __add__

        def __sub__(self, y):
            return self + -y

        def __rsub__(self, y):
            return -self + y

        def __mul__(self, y):
            d = {}
            for i, a in self.t.items():
                for j, b in lift(y).t.items():
                    for k, c in normal(tuple(sorted(i + j))).items():
                        d[k] = d.get(k, 0) + a * b * c
            return A({k: v for k, v in d.items() if v})

        __rmul__ = __mul__

        def __truediv__(self, n):
            return self * F(1, n)

        def conjugate(self):
            r = lift(0)
            for m, v in self.t.items():
                for i in m:
                    v = v * stars[i]
                r = r + v
            return r

    def lift(x):
        if isinstance(x, A):
            return x
        return A({(): x} if x else {})

    def normal(m):
        if m not in cache:
            for i in set(m):
                n, f = rules[i]
                if m.count(i) >= n:
                    j = m.index(i)
                    cache[m] = (A({m[:j] + m[j + n :]: 1}) * f).t
                    break
            else:
                cache[m] = {m: 1}
        return cache[m]

    def root(n, f, star=lambda x: x):
        i = len(rules)
        x = A({(i,): 1})
        rules.append((n, None))
        rules[i] = (n, lift(f(x) if callable(f) else f))
        stars.append(star(x))
        return x

    return root, lift


def divide(a, b):
    q = [0] * (len(a) - len(b) + 1)
    a = a[:]
    for j in reversed(range(len(q))):
        q[j] = a[j + len(b) - 1]
        for i, v in enumerate(b):
            a[i + j] -= q[j] * v
    check(not any(a), "monic division")
    return q


def cyclo(n):
    phi = {}
    for k in range(1, n + 1):
        if n % k:
            continue
        p = [-1] + [0] * (k - 1) + [1]
        for j, factor in phi.items():
            if k % j == 0:
                p = divide(p, factor)
        phi[k] = p
    root, lift = algebra()
    z = root(
        len(p) - 1,
        lambda x: -sum(v * power(x, i) for i, v in enumerate(p[:-1]) if v),
        lambda x: power(x, n - 1),
    )
    check(
        power(z, n) == 1 and all(power(z, k) != 1 for k in range(1, n) if n % k == 0),
        "root order",
    )
    return z, root, lift


def inner(u, v):
    return sum(bar(a) * b for a, b in zip(u, v))


def disp(v, p, q, z):
    d = len(v)
    return [
        power(z, ((d + 1) * p * q + 2 * q * (j - p)) % (2 * d)) * v[(j - p) % d]
        for j in range(d)
    ]


def score(u, v):
    return inner(u, v) * inner(v, u)


def sic(v, z):
    d = len(v)
    norm = inner(v, v)
    check(norm != 0, "zero vector")
    for p in range(d):
        for q in range(d):
            if p or q:
                w = disp(v, p, q, z)
                check(score(v, w) * (d + 1) == norm * norm, ("SIC", d, p, q))
    print("SIC", d, "nonidentity", d * d - 1, "squared", F(1, d + 1))


def zu(v, z):
    d = len(v)
    return [
        sum(
            power(z, ((d + 1) * j * j + 2 * j * k) % (2 * d)) * a
            for k, a in enumerate(v)
        )
        for j in range(d)
    ]


def parallel(v, w):
    k = next(j for j, x in enumerate(v) if x != 0)
    return w[k] != 0 and all(x * w[k] == y * v[k] for x, y in zip(v, w))


def zauner():
    for d in range(2, 16):
        z, _, _ = cyclo(2 * d)
        roots = [power(z, k) for k in range(2 * d)]
        B = [
            [roots[((d + 1) * j * j + 2 * j * k) % (2 * d)] for k in range(d)]
            for j in range(d)
        ]
        for k in range(d):
            check(
                sum(roots[(2 * k * j) % (2 * d)] for j in range(d)) == d * int(k == 0),
                "character sum",
            )
        trB = sum(B[j][j] for j in range(d))
        col = [row[0] for row in B]
        for _ in range(2):
            col = [sum(a * b for a, b in zip(row, col)) for row in B]
        lam = col[0]
        check(
            lam * bar(lam) == d * d * d and all(x == 0 for x in col[1:]), "scalar cube"
        )
        for p in range(d):
            for q in range(d):
                for j in range(d):
                    # Source column j, target row r is the translated row h.
                    for h in range(d):
                        k = (p + j) % d
                        r = (h - q) % d
                        left = (d + 1) * (p * q + r * r) + 2 * (q * j + r * k)
                        right = (d + 1) * (-q * (p - q) + h * h) + 2 * (
                            (p - q) * h + h * j
                        )
                        check((left - right) % (2 * d) == 0, "covariance")
        m = d // 3
        triple = [(m + 1, m, m - 1), (m + 1, m, m), (m + 1, m + 1, m)][d % 3]
        x, y, w = triple
        J = trB * trB * trB
        if d % 3:
            check(J == lam * (1 if d % 3 == 1 else -1), "trace cube")
        else:
            om = roots[2 * d // 3]
            check(J == lam * power(x + y * om + w * bar(om), 3), "orientation")
        check(
            x + y + w == d
            and x * x + y * y + w * w - x * y - y * w - w * x
            == (3 if d % 3 == 0 else 1),
            "multiplicities",
        )
        print("Zauner", d, x, y, w)


def small():
    z, _, l = cyclo(12)
    r = z + bar(z)
    i = z * z * z
    check(r * r == 3 and i * i == -1, "qubit radicals")
    v = [l(1), (1 - i) * (r - 1) / 2]
    sic(v, i)
    check(parallel(v, zu(v, i)), "two symmetry")
    z, _, l = cyclo(6)
    v = [l(0), l(1), l(-1)]
    sic(v, z)
    check(parallel(v, zu(v, z)), "three symmetry")
    om = z * z
    S = [1, om * om, om * om]
    for j in range(3):
        check(S[(j + 1) % 3] == S[j] * om * om * power(om, j), "Hesse shear")
    # (coefficient, exponent of a unit phase), conjugation reverses exponent.
    t = [(l(0), 0), (l(1), 0), (l(-1), 1)]
    for p in range(3):
        for q in range(3):
            w = disp([a for a, k in t], p, q, z)
            g = {}
            for j, (a, k) in enumerate(t):
                for m, (b, h) in enumerate(t):
                    key = t[j - p][1] - k - t[m - p][1] + h
                    g[key] = g.get(key, 0) + bar(a) * w[j] * b * bar(w[m])
            check(
                g[0] == (1 if p or q else 4) and all(g[k] == 0 for k in g if k),
                "Laurent Hesse",
            )
    print("Hesse Laurent family verified")
    z, root, l = cyclo(8)
    x = root(4, lambda x: 4 * x * x + 1)
    v = [x + z, z + 1, x - z, z - 1]
    sic(v, z)
    v = disp(v, 3, 1, z)
    check(parallel(v, zu(v, z)), "four symmetry")
    check(power(x * x - 2, 2) == 5, "four quartic")


def dependence(t):
    """First linear dependency of the powers from 0 through 8."""
    pivots = {}
    f = t * 0 + 1
    for j in range(9):
        v = f.t.copy()
        w = [0] * 9
        w[j] = 1
        while v:
            k = max(v)
            if k not in pivots:
                pivots[k] = (v, w)
                break
            r, b = pivots[k]
            q = F(v[k], r[k])
            for m, a in r.items():
                v[m] = v.get(m, 0) - q * a
                if not v[m]:
                    del v[m]
            w = [x - q * y for x, y in zip(w, b)]
        else:
            return w
        f = f * t


def six():
    z, root, l = cyclo(12)
    i = z * z * z
    r = z + bar(z)
    s = root(2, F(3, 7))
    a = (1 + s) / 2
    b = 1 - a
    delta = root(2, s / 2 - F(3, 14))
    c = (a + delta) / 2
    e = a - c
    check(
        (b - a / 2) * (b - a / 2) + 3 * delta * delta / 4 == F(1, 7),
        "Schmidt probabilities",
    )
    check(c * e == F(1, 7) and a * b == F(1, 7), "probs")
    t = e * (2 * b - a + i * r * delta) * 49 * e * e / 2
    u = -b * (2 * b + (1 + i * r) * delta) * 49 * e * e
    check(
        t * bar(t) == power(e * e * 7, 3) and u * bar(u) == power(14 * b * e, 3),
        "cubes",
    )
    x = root(3, t, lambda x: x * x * bar(t) * power(7 * c * c, 2))
    y = root(3, u, lambda y: y * y * bar(u) * power(7 * a * c / 2, 2))
    check(x * bar(x) == 7 * e * e and y * bar(y) == 14 * b * e, "norm")
    h = (r - 1) * (1 + i) / 2
    n = [l(1), h]
    m = [-bar(h), l(1)]
    v = [
        (-1 - i) * y * m[j % 2] / 2
        if j % 3 == 0
        else (1 if j % 3 == 1 else x) * n[j % 2]
        for j in range(6)
    ]
    v = [(-1 + i) * f for f in v]
    check(v[3] == y and y * y * y == u, "degree coordinate")
    sic(v, z)

    # The qubit factor cyclically permutes the three Pauli matrices.
    def cycle(v):
        a, b = v
        return [(1 - i) * a + (-1 - i) * b, (1 - i) * a + (1 + i) * b]

    om = power(z, 4)
    check(
        cycle(n) == [(1 - i * r) * v for v in n]
        and cycle(m) == [(1 + i * r) * v for v in m]
        and (1 - i * r) * om == 1 + i * r,
        "six symmetry",
    )
    f = dependence(u)
    check(f == [4096, 13312, 20224, 3904, 7504, -488, 316, -26, 1], "octic")
    check(
        all(79 % j for j in range(2, 9)) and power(23, 3) % 79 == 1, "prime and unity"
    )
    check(
        sum(v * power(9, j) for j, v in enumerate(f)) % 79 == 0
        and sum(j * v * power(9, j - 1) for j, v in enumerate(f) if j) % 79 == 33
        and power(9, 26) % 79 == 55,
        "noncube",
    )
    check(
        7 * delta * delta * 2 == 7 * s - 3 and power(14 * delta * delta + 3, 2) == 21,
        "difference quartic",
    )
    print("coordinate degree 24, simple noncube 9 mod 79")


dirs = [(1, 0), (0, 1), (1, 1), (1, 2)]


def act(a, b, c, d, u):
    x, y = u
    p = ((a * x + b * y) % 3, (c * x + d * y) % 3)
    if p in dirs:
        return dirs.index(p) + 1
    return -dirs.index(tuple(-v % 3 for v in p)) - 1


group = [
    [act(a, b, c, d, u) for u in dirs]
    for a in range(3)
    for b in range(3)
    for c in range(3)
    for d in range(3)
    if (a * d - b * c) % 3
]


def ok(m):
    return all(sum(x * v[i] for x, v in zip(m, dirs)) % 3 == 0 for i in (0, 1))


def mons(n, r=4):
    if r == 0:
        yield ()
        return
    for j in range(-n, n + 1):
        for l in mons(n - abs(j), r - 1):
            yield (j,) + l


def tr(m, g):
    return tuple(m[abs(i) - 1] if i > 0 else -m[-i - 1] for i in g)


def deg(m):
    return sum(map(abs, m))


def reps(n, G):
    V = {m for m in mons(n) if ok(m)}
    L = []
    while V:
        m = V.pop()
        S = {tr(m, g) for g in G}
        L.append(max(S))
        V -= S
    return sorted(L, key=lambda x: (deg(x), x))


O = (0,) * 4


class P(dict):
    """Laurent terms carry an implicit sqrt(7) exactly in odd degree."""

    def __add__(s, t):
        p = P(s)
        for m, v in pol(t).items():
            p[m] = p.get(m, 0) + v
            if not p[m]:
                del p[m]
        return p

    __radd__ = __add__

    def __neg__(s):
        return P({m: -v for m, v in s.items()})

    def __sub__(s, t):
        return s + -t

    def __rsub__(s, t):
        return t + -s

    def __mul__(s, t):
        p = P()
        for (a, b, c, d), v in s.items():
            for (i, j, k, l), w in pol(t).items():
                m = a + i, b + j, c + k, d + l
                p[m] = p.get(m, 0) + v * w * (
                    7 if (a + b + c + d) % 2 and (i + j + k + l) % 2 else 1
                )
        return P({m: v for m, v in p.items() if v})

    __rmul__ = __mul__

    def __truediv__(s, t):
        return s * F(1, t)


def pol(t):
    return t if isinstance(t, P) else P({O: t})


def neg(u):
    return tuple(-x % 3 for x in u)


def add(u, v):
    return tuple((x + y) % 3 for x, y in zip(u, v))


def trace(*vs):
    """Real part of the trace of a product of qutrit displacements."""
    x = y = h = 0
    for a, b in vs:
        h += x * b - y * a
        x += a
        y += b
    if x % 3 or y % 3:
        return 0
    return 3 if h % 3 == 0 else F(-3, 2)


z0 = (0, 0)
V = [z0] + dirs + list(map(neg, dirs))
R = {z0: pol(7)}
for j, v in enumerate(dirs):
    for k in (1, -1):
        R[v if k == 1 else neg(v)] = P({tuple(k * int(i == j) for i in range(4)): 1})


def eqs():
    """Build the determinant, four longitudinal moments, and pair equations."""
    det = (
        sum(
            R[a] * R[b] * R[c] * trace(a, b, c)
            for a in V
            for b in V
            for c in V
            if add(a, b) == neg(c)
        )
        - 21 * 21 * 21
        + 3 * 63 * 21
    )
    p = {a: 3 * R[neg(a)] for a in V}
    T = {
        a: 2
        * sum(R[b] * R[c] * trace(a, b, c) for b in V for c in V if add(a, b) == neg(c))
        - 21 * p[a]
        for a in V
    }
    Q = {
        (a, b): 2
        * sum(
            R[c] * R[d] * trace(a, c, b, d)
            for c in V
            for d in V
            if add(a, b) == neg(add(c, d))
        )
        - p[a] * p[b]
        for a in V
        for b in V
    }
    L = [[z0, v, neg(v)] for v in dirs]
    h = [sum(T[a] * T[neg(a)] for a in l) / 189 - 189 for l in L]

    def pair(i, j):
        t = sum(Q[a, b] * Q[neg(a), neg(b)] for a in L[i] for b in L[j]) - 3 * 189 * 189
        r = (
            sum(T[a] * Q[neg(a), neg(b)] * T[b] for a in L[i] for b in L[j]) / 189
            - 189 * (h[i] + h[j])
            - 189 * 189
        )
        return 2 * t - 12 * r + 9 * h[i] * h[j]

    return det, h, pair


def schmidt():
    """Reynolds projection and rational echelon reduction, high degree first."""
    # Polarized identity for symmetric zero-diagonal matrices.
    for j in range(3):
        for k in range(3):
            check(
                2 * (2 * int(j == k)) - 4 * (1 + int(j == k)) + 4 == 0, "polarization"
            )
    det, h, pair = eqs()
    pairs = {(i, j): pair(i, j) for i in range(4) for j in range(4)}
    diag = pairs[0, 0]
    cross = pairs[0, 1]
    check([len(a) for a in (det, h[0], diag, cross)] == [17, 21, 101, 157], "supports")
    check(len(group) == 48, "GL2")
    for g in group:

        def move(f, g=g):
            return {tr(m, g): v for m, v in f.items()}

        check(
            move(det) == det
            and all(move(h[abs(j) - 1]) == h[i] for i, j in enumerate(g)),
            "orbit action",
        )
        i, j = [next(k for k, x in enumerate(g) if abs(x) == a) for a in (1, 2)]
        check(move(diag) == pairs[i, i] and move(cross) == pairs[i, j], "pair orbits")
    columns = reps(18, group)
    check(len(columns) == 227 and sum(deg(x) <= 16 for x in columns) == 151, "columns")
    rep = {tr(m, g): m for m in columns for g in group}

    def row(f):
        p = {}
        for m, v in f.items():
            a = rep[m]
            p[a] = p.get(a, 0) + v
        return {m: v for m, v in p.items() if v}

    B = {}

    def elim(p, insert=False):
        while p:
            a = max(p, key=lambda m: (deg(m), m))
            if a not in B:
                if insert:
                    B[a] = {m: F(v, p[a]) for m, v in p.items()}
                return p
            p = P(p) - P(B[a]) * p[a]
        return p

    def insert(f, m):
        elim(row(f * P({m: 1})), True)

    row_counts = []
    for f, G, n in [
        (det, group, 15),
        (diag, [g for g in group if abs(g[0]) == 1], 10),
        (cross, [g for g in group if set(map(abs, g[:2])) == {1, 2}], 8),
    ]:
        multipliers = reps(n, G)
        row_counts.append(len(multipliers))
        for m in multipliers:
            insert(f, m)
    check(row_counts == [122, 103, 59] and len(reps(10, G)) == 139, "row counts")
    extra = (0, 0, 6, 3)
    insert(cross, extra)

    def ranks():
        return len(B), sum(deg(m) <= 16 for m in B)

    check(ranks() == (201, 134), "Schmidt ranks")
    ff = pol(1)
    for a in h:
        ff = ff * (378 - a)
    check(not elim(row(ff)), "product")
    y = pol(1)
    moments = []
    for i in range(1, 5):
        y = y * h[0]
        val = power(378, i) + 3 * power(126, i)
        check(not elim(row(4 * y - val)), ("moment", i))
        moments.append(val)
    print("Schmidt rank", ranks(), "product zero, moments", *moments)
    for m in reps(10, G):
        if deg(m) > 8 and m != extra:
            insert(cross, m)
    check(ranks() == (206, 139), "full rank")
    print("Schmidt full rank", ranks())


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [x / v[i] for x in v]
                break
            v = [a - v[i] * b for a, b in zip(v, basis[i])]
    return len(basis)


def all_butson(E):
    def perm(items):
        if not items:
            yield ()
        for j, x in enumerate(items):
            for t in perm(items[:j] + items[j + 1 :]):
                yield (x,) + t

    rows = sorted({(0,) + x for x in perm((0, 1, 1, 2, 2))})

    def choose(pool, k):
        if k == 0:
            yield ()
            return
        for j, a in enumerate(pool):

            def orth(b, a=a):
                s = [(x - y) % 3 for x, y in zip(a, b)]
                return s.count(0) == s.count(1) == 2

            for t in choose([b for b in pool[j + 1 :] if orth(b)], k - 1):
                yield (a,) + t

    solutions = set(choose(rows, 5))
    orbit = {
        tuple(sorted(tuple(a[j] for j in (0,) + p) for a in E[1:]))
        for p in perm((1, 2, 3, 4, 5))
    }
    check(
        len(rows) == 30 and len(solutions) == 12 and solutions == orbit,
        "dephased classification",
    )
    print("BH dephased row sets 12, ordered 1440, classes 1")


def auxiliaries():
    # Label conjugacies, with CRT coordinate q_3=2q.
    def mm(A, B, p):
        return tuple(
            tuple(sum(A[i][k] * B[k][j] for k in range(2)) % p for j in range(2))
            for i in range(2)
        )

    for p, U, S, C in [
        (3, ((0, 2), (1, 2)), ((1, 0), (1, 1)), ((1, 2), (0, 1))),
        (3, ((0, 1), (2, 2)), ((1, 0), (2, 1)), ((1, 1), (0, 1))),
        (2, ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((0, 1), (1, 0))),
    ]:
        check(
            mm(U, C, p) == mm(C, S, p)
            and (C[0][0] * C[1][1] - C[0][1] * C[1][0]) % p == 1,
            "symplectic similarity",
        )
    for d in range(2, 16):
        A = ((0, -1), (1, -1))
        check(mm(A, mm(A, A, 2 * d), 2 * d) == ((1, 0), (0, 1)), "order three")
        if d == 6:
            labels = {
                ((p % 2, q % 2), (p % 3, 2 * q % 3)) for p in range(6) for q in range(6)
            }
            check(len(labels) == 36, "CRT")
            for q in range(6):
                for j in range(6):
                    check(
                        (q * j - 3 * (q % 2) * (j % 2) - 2 * (2 * q % 3) * (j % 3)) % 6
                        == 0,
                        "CRT phases",
                    )
    check(
        all(D < 4 * k * k for D, k in [(5, 2), (21, 3)])
        and all((x * x - x - 5) % 2 for x in (0, 1)),
        "ordinary class bounds",
    )
    # Norm descent over the Eisenstein field.
    check(
        all((a * a - a * b + b * b) % 2 for a, b in [(1, 0), (0, 1), (1, 1)]),
        "inert two",
    )
    # Signs are scaled by sqrt(5) in the d=4 obstruction.
    for s in (-1, 1):
        for t in (-1, 1):
            C, D = (s + t) // 2, (s - t) // 2
            check(
                C * D == 0 and C * C + D * D == 1 and 5 < 3 * 3,
                "four small parity mass",
            )
    # Non-square and sign tests for the two real quartics.
    check(2 * 2 < 5 < 3 * 3 and 4 * 4 < 21 < 5 * 5 and 21 > 3 * 3, "quadratic signs")


def tao():
    E = [
        list(map(int, s))
        for s in ("000000", "001122", "010221", "012012", "022101", "021210")
    ]
    all_butson(E)
    W = range(6)
    om, _, _ = cyclo(3)
    H = [[power(om, j) for j in r] for r in E]
    lines = []
    haag = set()
    for a in W:
        for b in W:
            check(inner(H[a], H[b]) == 6 * int(a == b), "Butson")
            diff = [(x - y) % 3 for x, y in zip(E[a], E[b])]
            haag.update((x - y) % 3 for x in diff for y in diff)
            if a < b:
                for coord in (0, 1):
                    lines.append(
                        [
                            (int(i == a) - int(i == b))
                            * (int(diff[j] == coord) - int(diff[j] == 2))
                            for i in range(1, 6)
                            for j in range(1, 6)
                        ]
                    )
    check(haag == {0, 1, 2} and rank(lines) == 25, "defect")
    print("Tao HH*=6I, Haagerup exponents 0 1 2, tangent rank 25, defect 0")

    check(all((j * j + 1) % 11 for j in range(11)), "residue field")

    # F_121 = F_11[i]. Encode the twelve norm-one elements as powers.
    def mul(z, w):
        a, b = z
        c, d = w
        return ((a * c - b * d) % 11, (a * d + b * c) % 11)

    def norm(z):
        return (z[0] * z[0] + z[1] * z[1]) % 11

    roots = [(1, 0)]
    for j in range(12):
        roots.append(mul(roots[-1], (3, 5)))
    check(
        roots.pop() == (1, 0)
        and len(set(roots)) == 12
        and all(norm(z) == 1 for z in roots),
        "norm subgroup",
    )

    def total(v):
        return tuple(sum(roots[k % 12][j] for k in v) % 11 for j in range(2))

    check(total([0, 4, 8]) == (0, 0), "residue cube")
    check(
        all((a * a % 11) != 10 for a in range(11)) and 5 * 5 % 11 == 3,
        "split real prime",
    )
    cand = []
    for j in range(power(12, 5)):
        v = [0]
        for _ in range(5):
            v.append(j % 12)
            j //= 12
        if norm(total(v)) == 6 and all(
            norm(total([v[k] - 4 * E[k][l] for k in W])) == 6 for l in range(1, 6)
        ):
            cand.append(v)
    hist = [0] * 11
    for i, v in enumerate(cand):
        for w in cand[:i]:
            hist[norm(total([a - b for a, b in zip(v, w)]))] += 1
    check(hist == [0, 360, 180, 360, 0, 720, 1125, 720, 360, 180, 0], "pair histogram")
    check(len(cand) == 90 and hist[0] == 0 and sum(hist) == 4005, "Tao reduction")
    print("Tao mod 11 candidates", len(cand), "pair norms", *hist)


def moments(name, d, n, x, real=False):
    check(len(x) == n * (n - 1) and min(x) >= 0 and max(x) <= 1, "off diagonal")
    L = len(x)
    A = F(n - d, d * (n - 1))
    M = max(x)
    phi = [n + sum(power(a, j) for a in x) for j in (1, 2, 3)]
    limits = [
        F(n * n, d),
        F(2 * n * n, d * (d + 1)),
        F(6 * n * n, d * (d + 1) * (d + 2)),
    ]
    if real:
        limits = [
            limits[0],
            F(3 * n * n, d * (d + 2)),
            F(15 * n * n, d * (d + 2) * (d + 4)),
        ]
    defect = phi[1] - limits[1]
    V = sum((a - A) * (a - A) for a in x)
    check(
        phi[0] == limits[0] and all(a >= b for a, b in zip(phi, limits)),
        "design bounds",
    )
    if not real:
        check(
            defect - V == F(n * n * (d - 1) * (d * d - n), d * d * (d + 1) * (n - 1)),
            "complex offset",
        )
    check(defect == V + n + L * A * A - limits[1], "defect")
    check(
        V + sum(a * (M - a) for a in x) == L * A * (M - A)
        and L * (M - A) * (M - A) <= (L - 1) * V,
        "variance",
    )
    check((M == A) == (V == 0), "Welch equality")
    print(name, d, n, *phi, M, V, defect)


def frame(name, vs, real=False):
    d = len(vs[0])
    x = []
    norms = [inner(u, u) for u in vs]
    for j, u in enumerate(vs):
        for k, v in enumerate(vs):
            if j != k:
                y = score(u, v)
                if not isinstance(y, (int, F)):
                    check(all(m == () for m in y.t), "rational score")
                    y = y.t.get((), 0)

                def scalar(t):
                    if isinstance(t, (int, F)):
                        return t
                    check(all(m == () for m in t.t), "rational norm")
                    return t.t.get((), 0)

                x.append(F(y, scalar(norms[j]) * scalar(norms[k])))
    moments(name, d, len(vs), x, real)
    return x


def frames():
    z, _, l = cyclo(12)
    i = power(z, 3)
    om = power(z, 4)
    r = z + bar(z)

    def std(d):
        return [[l(int(k == j)) for k in range(d)] for j in range(d)]

    qubit = [std(2)] + [[[l(1), sg * t] for sg in (1, -1)] for t in [l(1), i]]
    qutrit = [std(3)] + [
        [[power(om, (a * j * j + b * j) % 3) for j in range(3)] for b in range(3)]
        for a in range(3)
    ]
    tensor = [
        [[x * y for x in u for y in v] for u in A for v in B]
        for A, B in zip(qubit, qutrit)
    ]
    print("frame d N Phi1 Phi2 Phi3 mu_squared V defect")
    for bases in (qubit, qutrit, tensor):
        d = len(bases[0])
        for j, B in enumerate(bases):
            for k, C in enumerate(bases):
                for a, u in enumerate(B):
                    for b, v in enumerate(C):
                        check(
                            score(u, v)
                            == (int(a == b) if j == k else F(1, d))
                            * inner(u, u)
                            * inner(v, v),
                            "MUB",
                        )
        frame("MUB", [v for basis in bases for v in basis])
        if d == 6:
            for B, s in zip(bases, [l(1), (1 - i) * r / 6, (1 - i) * r / 6]):
                check(all(inner(u, u) * s * bar(s) == 1 for u in B), "normalization")
    for B in qutrit[:3]:
        for u in qutrit[3]:
            for v in qutrit[3]:
                if u == v:
                    continue
                ratios = [inner(w, u) * inner(v, w) for w in B]
                check(
                    sum(ratios) == 0
                    and all(
                        x * bar(x) == ratios[0] * bar(ratios[0]) != 0 for x in ratios
                    ),
                    "equator",
                )
    for d in (2, 3, 4, 6):
        n = d * d
        moments("SIC", d, n, [F(1, d + 1)] * (n * (n - 1)))
    for d in range(2, 16):
        check(F(d * d - d, d * (d * d - 1)) == F(1, d + 1), "Welch")
    e, f = std(2)
    du = [e, e, f, f]
    si = [e, [-x for x in e], f, [-x for x in f]]
    check(frame("duplicate", du) == frame("signed", si), "phase invariant")
    check(inner(du[0], du[1]) == 1 and inner(si[0], si[1]) == -1, "signed Gram")
    frame("triangle", [[l(2), l(0)], [l(-1), r], [l(-1), -r]], True)
    frame("four-lines", [e, f, [1, 1], [1, -1]], True)
    examples = []
    for a, b, c in [(3, 4, 5), (5, 12, 13)]:
        vs = [[l(1), sg * t] for t in [l(1), i, (a + b * i) / c] for sg in (1, -1)]
        x = frame("six-rays", vs)
        check(max(x) == F(b + c, 2 * c) < 1, "distinct")
        examples.append([sum(power(t, j) for t in x) for j in (1, 2, 3)])
    check(examples[0] == examples[1], "three moments")


def main():
    auxiliaries()
    zauner()
    small()
    six()
    schmidt()
    tao()
    frames()
    print("PASS")


if __name__ == "__main__":
    main()
```
