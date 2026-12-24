# Rank and affine obstructions for the Erdős box problem

[Research thread #1472](https://github.com/1337isnot1337/solved-conjectures/issues/1472) · [Sources and scope](sources.md) · [Author checks](REVIEW.md) · [Finite examples](verify.py)

**Lean status.** Written proofs, no Lean formalization. The finite checks are by the author. There has been no independent review.

What prevents a sharp three-dimensional construction from giving the conjectured exponent in four dimensions? The finite-difference lines extend to every odd extension degree. A rank obstruction appears when two arrays are paired.

* **Four parts.** For four sets of size $q^{d+1}$, write each vertex as a label from a set of size $q^d$ and one free field coordinate. Add the four field coordinates to a table of the four labels and set the sum equal to zero. For $d\ge6$, every box-free table must have rank at least $d+1$ after centering across **each** split into two pairs. In particular no pairing of two arbitrary seven-dimensional arrays with arbitrary pair offsets yields the exponent $31/8$ in this way. [Rank theorem](paired.md) · [Dimension seven](seven.md) · [Explicit boxes](witness.py)
* **Finite-difference lines.** A power permutation with the line property of [Menezes, Theorem 2.1](https://arxiv.org/pdf/2609.22381v2#page=2) exists in degree $d\ge2$ exactly for $q$ even and $d$ odd. For $q>2$ the same criterion applies to arbitrary permutations if one requires the property in every direction. [Precise hypotheses and proof](skew.md)
* **Three parts.** The classification below gives the structure used in the four-part proof. The rank obstruction does not assume in advance that the arrays have this structure.

The unrestricted four-dimensional exponent in [Erdős #1158](https://www.erdosproblems.com/1158) stays open. The [published construction](https://arxiv.org/abs/2611.17378v1) uses $d=4$ and gives $19/5$. Even the paired construction with $d=5$, which would give $23/6$, remains undecided here.

## The three-part construction

[Menezes, Construction 3.1 and §4.2, Question 3](https://arxiv.org/pdf/2609.22381v2#page=3) gives a sharp three-dimensional box construction in characteristic two and asks about an analogue in odd characteristic. We rule out **all** odd-characteristic constructions of the same affine form, allowing an arbitrary coefficient array and arbitrary scalar offsets. In even characteristic we [classify exactly which coefficient arrays admit an offset](classification.md). They all come from addition and a quadratic permutation over the prime field. The proof gives an explicit working offset for every such array.

The three-part obstruction leaves open other ways to build box-free sets over odd fields.

## Statement

Let $k$ be a field of order $q$, let $V=k^d$ with $d\ge3$ and write $n=q^d$. Let $R,C$ be sets of size $n$. Use the parts $V\times k$, $R\times k$ and $C\times k$. For arbitrary maps
```math
 A:R\times C\to V^*,\qquad E:R\times C\to k
```
form the triples $((w,\omega),(r,\eta),(c,\zeta))$ satisfying
```math
 A(r,c)(w)+\omega = E(r,c)+\eta+\zeta. \tag{1}
```
Here $`V^*`$ is the space of linear functionals on $V$. A box consists of two distinct vertices in each part and all eight of their triples. When $d=3$ each part has $q^4$ vertices and (1) always gives $q^{11}$ triples. In (1) the first vector acts linearly. We impose no regularity, polynomial degree, symmetry or separation into one-variable functions on $A$ or $E$.

**Theorem.** If (1) contains no box then $q$ is even. In that case there are bijections $u:R\to V$, $v:C\to V$ and $`\tau:V\to V^*`$ such that
```math
 A(r,c)=\tau(u(r)+v(c)).
```
For $d=3$ existence in every even characteristic is due to [Menezes](https://arxiv.org/abs/2609.22381v2). The [classification theorem](classification.md) determines the possible permutations in that dimension.

The main constraint is a reflection identity. In a two-by-two array with one diagonal constant, the other two entries have that constant as their midpoint. In odd characteristic this forces a large set of commuting permutations. Such permutations make a row difference repeat too many times for the offsets to distinguish the columns.

## What a single rectangle forces

Take distinct rows $r_0,r_1$ and distinct columns $c_0,c_1$. For any array $B$ write $B_{ij}=B(r_i,c_j)$ and $\Delta B=B_{00}-B_{01}-B_{10}+B_{11}$. Let $L$ be the linear span of the differences $A_{ij}-A_{00}$.

**Rectangle test.** There is a box over these rows and columns if and only if $\dim L\lt d$ and the equation
```math
 (\Delta A)(w)=\Delta E \tag{2}
```
has a solution in $V$.

Indeed, in a box, subtract the two layers in (1). The two first vectors have nonzero difference, since fixing all other inputs determines $\omega$. Their difference annihilates $L$, and either vector solves (2). Conversely, take a solution $w$ and a nonzero $h$ annihilating $L$. The scalar array $A_{ij}(w)-E_{ij}$ has alternating sum zero, so it is $\eta_i+\zeta_j$ for suitable scalars. Take the first vertices $(w,0)$ and $(w+h,-A_{00}(h))$. All eight triples satisfy (1).

In a box-free array, whenever the four coefficients lie in an affine plane or smaller space, (2) must be inconsistent. A nonzero linear functional is onto, so
```math
 \dim L\le 2\quad\Longrightarrow\quad
 \Delta A=0,\quad \Delta E\ne0. \tag{3}
```
We will use only (3).

* For any two distinct rows $r,s$ and any prescribed difference $a$, there are at most $q$ columns $c$ with $A(r,c)-A(s,c)=a$. Indeed, any two such columns give a parallelogram of coefficients, hence $\dim L\le2$. The differences $E(r,c)-E(s,c)$ must be pairwise distinct. The same argument works with rows and columns exchanged.
* Each column is injective. If two rows agree in one column, adding any other column gives at most three distinct coefficients. By (3) their row difference is again zero. This would put the same difference in $n>q$ columns. Likewise each row is injective. Since there are exactly $n$ coefficient symbols, $A$ is a Latin square.
* In a rectangle with $A_{00}=A_{11}=a$ and $A_{10}=b$, there are again at most three distinct coefficients. Thus $A_{01}=2a-b$.

## Permutations of the symbol positions

For each $`a\in V^*`$ let $M_a:R\to C$ take a row to the column containing $a$. Identify $C$ with $R$ using $M_0$, so that $M_0$ is the identity. Composition acts from right to left. For every $r$ the map $a\mapsto M_a(r)$ is a bijection. The last rectangle rule says
```math
 M_a M_b^{-1} M_a=M_{2a-b}. \tag{4}
```
For $a\ne b$, use the rows $r,M_b^{-1}M_a(r)$ and the respective columns containing $a$. They are distinct on both sides. For $a=b$ the identity is automatic. In particular $M_{-b}=M_b^{-1}$ and
```math
 M_a M_b M_a=M_{2a+b}. \tag{5}
```
Write $G$ for the permutation group generated by all the $M_a$. Its action is transitive.

## Odd characteristic is impossible

Assume $q$ is odd. First, for every integer $j$,
```math
 M_{ja}=M_a^j .
```
This follows from (5) by steps of two starting at $0,1$, then by inversion. In particular $M_{a/2}$ is a power of $M_a$, since the inverse of two belongs to the prime field.

**Central commutators.** Write $X=M_a$, $Y=M_b$, $U=M_c$. Applying (5) in the two possible orders gives
```math
 X Y U Y X=Y X U X Y=M_{2a+2b+c}.
```
Put $P=XY$ and $Q=YX$. Taking $U=1$ gives $PQ=QP$. The equality $PUQ=QUP$ now shows that $Q^{-1}P$ commutes with $U$. As $c$ is arbitrary, $[X,Y]=X^{-1}Y^{-1}XY$ belongs to the center $Z$ of $G$. The quotient $G/Z$ is therefore abelian. The center is nontrivial since either some generator commutator is nontrivial or $G$ itself is abelian and nontrivial.

Fix $b$ and put
```math
 K_b=\{a\in V^*:M_aM_b=M_bM_a\}.
```
The map $a\mapsto[M_a,M_b]$ is an additive-group homomorphism into $Z$ written multiplicatively. In fact $[XY,U]=[X,U][Y,U]$ when the commutators are central. Apply this to $M_{a+c}=M_{a/2}M_cM_{a/2}$ and use $M_{a/2}^2=M_a$. Hence
```math
 |K_b|\ge n/|Z|. \tag{6}
```

**A second bound from a central orbit.** Fix a row $r$ and write
```math
 B=\{a\in V^*:M_a(r)\in Zr\}.
```
No nonidentity central element fixes $r$, since it would then fix every row by transitivity. Thus $|B|=|Z|>1$. For $a,b\in B$ choose $z_a,z_b\in Z$ with $M_a(r)=z_a(r)$ and $M_b(r)=z_b(r)$. Then
```math
 M_aM_b(r)=z_bz_a(r)=z_az_b(r)=M_bM_a(r).
```
The central commutator fixes $r$ and is therefore the identity. We have $B\subseteq K_b$ for each $b\in B$. Choose a nonzero such $b$. By (6),
```math
 |K_b|\ge\max(|Z|,n/|Z|)\ge\sqrt n>q .
```

**Too many equal differences.** Use the distinct rows $r$ and $s=M_b(r)$. For $a\in K_b$, the power $M_{-b/2}$ commutes with $M_a$, so
```math
 M_{a-b}=M_{-b/2}M_aM_{-b/2}=M_aM_b^{-1}.
```
In column $M_a(r)$ the coefficients of rows $r,s$ are therefore $a,a-b$. These are $|K_b|$ different columns with the same row difference $b$. This contradicts the bound of $q$ from (3).

## Even characteristic forces addition

If $q$ is even then $M_a^2=1$ and $M_aM_bM_a=M_b$ by (5). The generators are commuting involutions. A transitive abelian permutation group acts freely, by the same point-stabilizer argument as above. Thus $|G|=n$ and the $n$ generators already exhaust $G$.

This elementary abelian group is isomorphic to the additive group of $V$. Identify each row with the group element moving a fixed base row to it, and retain the column identification via $M_0$. Under these identifications the permutation $M_a$ acts by addition of a vector $t_a$. The map $a\mapsto t_a$ is a bijection. A row $x$ and column $y$ contain the symbol whose vector is $y-x=y+x$. Taking the inverse of $a\mapsto t_a$ gives $\tau$ and proves the theorem.
