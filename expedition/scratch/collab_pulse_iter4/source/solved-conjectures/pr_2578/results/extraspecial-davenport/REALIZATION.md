# A converse for ternary subset sums

This is a second route to the disproof. It explains why a polynomial obstruction can give **actual lists** in high rank. It uses [Volkmann’s degree theorem](https://arxiv.org/pdf/2611.31324v1#page=2) as a preprint input and does not use the [equation file](equations.txt). The [explicit example](PROOF.md) gives a numerical threshold independently of the degree theorem.

## The realization theorem

Let $`F=\mathbf F_3`$, let $`U`$ be a finite dimensional vector space over $`F`$, and let $`A\subseteq U\setminus\{0\}`$. The following are equivalent.

1. For some integer $`k\ge0`$ there are $`2k+3`$ columns $`(\ell_i,q_i)\in U\oplus F^k`$ such that every nonempty selection with $`\sum q_i=0`$ has $`\sum\ell_i\in A`$.
2. There is no polynomial on $`U`$ of total degree at most two taking value one at zero and zero throughout $`A`$.

Andreas Volkmann independently proved this equivalence in [his December manuscripts](https://doi.org/10.5281/zenodo.25151812). Section 5 of the rank-166 version expresses condition 2 using weights with total $`-1`$ and vanishing first and second moments. These weights are the negatives of the coefficients $`\lambda_a`$ below.

The first condition, once true, holds for every larger $`k`$. Append two columns with a new quotient coordinate one, all other entries zero, and pad the old columns by zero.

**Necessity.** Given the columns and such a polynomial $`p`$, on the Boolean cube the function

```math
p\left(\sum_i x_i\ell_i\right)
\prod_{j=1}^k\left(1-\left(\sum_i x_i q_{ij}\right)^2\right)
```

is one exactly at the origin. Its degree is at most $`2k+2`$. Multilinear reduction cannot increase degree, while the unique multilinear representative of the origin indicator is $`\prod_i(1-x_i)`$, of degree $`2k+3`$. This proves necessity.

We now assume condition 2. We first prove how to operate on **individual solutions**, then show these operations suffice.

## Isolating two solutions

Use Boolean variables and homogeneous linear equations over $`F`$. A solution has sign $`(-1)^{\sum x_i}`$ and label $`\sum x_i\ell_i`$. We leave the origin untouched. Start with three variables, no equations, and all labels zero. We maintain the following property.

> For any two nonzero solutions of opposite sign there is a linear form that equals one on exactly these two solutions among all solutions.

Initially, if the two triples differ in one bit, the common pair of bits is 10, 01 or 11 because neither triple is zero. On that pair of coordinates $`a,b`$ use $`a-b`$, $`b-a`$ or $`-a-b`$, respectively. If they differ in all three bits, after permuting the coordinates the pair is 100 and 011. Use $`x_1-x_2-x_3`$. This exhausts opposite parities.

Choose such a pair $`u,v`$ and an isolating form $`f`$. Adjoin two Boolean variables $`y,z`$ and the equation $`y+z=f`$. Every unchosen solution extends uniquely by 00 or 11. The chosen two each have extensions 10 and 01, both reversing the sign. Set $`w=y-z`$. This is zero off the four children and takes the values $`1,-1`$ on each pair of siblings.

**Preservation of isolation.** For two unchosen solutions, keep the old form. For an unchosen solution $`r`$ and a child of $`u`$ of opposite sign to $`r`$, the old solutions $`r,v`$ have opposite sign. Take an old form $`g`$ isolating $`r,v`$. Since $`g(u)\ne1`$, exactly one choice of $`\alpha\in\{1,-1\}`$ makes $`g+\alpha w`$ one at the prescribed child of $`u`$. It then misses the sibling and both children of $`v`$, and among the unsplit solutions still hits just $`r`$.

For two children of opposite sign, one comes from each parent. If their $`w`$ values agree, use $`w`$ or $`-w`$. Otherwise choose an old coordinate on which $`u,v`$ differ and take $`g`$ to be its negative. It never takes the value one, and $`g(u),g(v)`$ are 0 and $`-1`$ in some order. Their sum is $`2`$ in $`F`$. Choose a nonzero $`\alpha`$ so that $`g+\alpha w`$ hits the prescribed child of $`u`$. The two prescribed values still sum to 2, so it hits the prescribed child of $`v`$ as well, missing both siblings. This proves the property at the next step.

Give the new columns labels $`d,-d`$ for any $`d\in U`$. All unsplit labels stay fixed. Thus **any** two occurrences of opposite sign, even at identical labels, admit the following replacement, with signs shown separately from labels.

```math
(+,a),(-,b)
\quad\longmapsto\quad
(-,a+d),(-,a-d),(+,b+d),(+,b-d).
```

Each step adds one equation and two variables. After $`k`$ steps, the matrix of equations supplies the $`q_i`$ in condition 1. It remains to arrange the labels.

## The changes in signed counts

Work in $`W=\mathop{\mathrm{span}} A`$. Condition 2 holds there, since a polynomial on $`W`$ extends along a linear retraction. Write $`[a]`$ for a basis element of the group algebra $`F[W]`$, with $`[a][b]=[a+b]`$ and $`1=[0]`$. Let $`J`$ be the augmentation ideal, the elements whose coefficients sum to zero.

Claim that $`J^3`$ consists exactly of the formal sums $`\sum_a c_a[a]`$ annihilating every polynomial of degree at most two, meaning $`\sum_a c_a p(a)=0`$ for all such $`p`$. Indeed $`J`$ is spanned by $`[a]-1`$ and a product of three of these acts by three finite differences. Conversely if $`e_1,\ldots,e_n`$ is a basis of $`W`$, put $`X_i=[e_i]-1`$. They generate the algebra with $`X_i^3=0`$. The resulting truncated polynomial ring maps onto the group algebra and both have dimension $`3^n`$. The quotient by $`J^3`$ therefore has dimension equal to the number of monomials of degree at most two. Those monomials are linearly independent as functions on $`W`$ by interpolation in each coordinate. This proves the claim.

The change in the signed sum of nonzero solutions under a split is

```math
D(a,b,d)=([b]-[a])\big(1+[d]+[-d]\big)
        =([b]-[a])([d]-1)^2.
```

These changes span $`J^3`$. To see this, use

```math
2([u]-1)([v]-1)=([u]-1)^2+([v]-1)^2-[2v]([u-v]-1)^2.
```

Multiplication by $`[w]-1`$ expresses twice an arbitrary triple product as a linear combination of the displayed changes, since $`[2v]([w]-1)=[2v+w]-[2v]`$. Any linear combination can be written as a finite sum of changes, by repetition or swapping $`a,b`$.

By condition 2, evaluation at zero on the space of quadratics lies in the span of evaluations at $`A`$. Otherwise a linear functional separating it from that span would supply a polynomial as excluded in condition 2. Hence for some $`\lambda_a\in F`$,

```math
[0]-\sum_{a\in A}\lambda_a[a]\ \in J^3.
```

Applying this identity to constants and linear forms gives $`\sum\lambda_a=1`$ and $`\sum\lambda_a a=0`$. In particular $`A`$ is nonempty and its affine span is all of $`W`$.

## Removing unwanted occurrences

The signed sum over the seven initial nonzero solutions is $`-[0]`$. We can perform any prescribed sequence of changes. Here are the details that let us pass from formal sums to actual occurrences.

* Call two occurrences of opposite sign at the same label a pair. Splitting a pair at zero with $`d=0`$ produces two pairs at zero. There are three pairs available initially. Keep one in reserve.
* From a spare pair at zero a split with direction $`a`$ produces pairs at $`a`$ and $`-a`$. Thus for each prescribed change we can first supply both required occurrences using separate spare pairs. All these preparations preserve the signed sum.
* Perform the changes summing to $`[0]-\sum\lambda_a[a]`$. The signed sum is now supported on $`A`$ modulo three. At each label outside $`A`$ the difference between the numbers of positive and negative occurrences is an integer multiple of three.

To correct an excess of three of one sign at a bad label, split one excess occurrence together with an occurrence of the opposite sign at a fixed allowed label, using $`d=0`$. The bad occurrence becomes two of the opposite sign, reducing the excess by three. The other two new occurrences are allowed. Before correcting the excesses we may arrange as many helpers as necessary. Indeed we can create a single pair at an allowed label from a spare zero pair, then double that allowed pair at will. The one extra pair at the negative label and the reserve pair at zero are balanced even if forbidden. They require no further helpers.

All remaining bad occurrences can now be grouped into pairs. A pair at $`x`$ splits into pairs at $`b,c`$ whenever $`x=(b+c)/2`$. Every point in $`W`$ can be reached from $`A`$ in finitely many midpoint steps. In fact, translate the midpoint closure by the negative of a member of $`A`$. It contains zero and is closed under negation, since $`1/2=-1`$ in $`F`$. It is then closed under addition as well. Hence the closure is the affine span, which is $`W`$. Reading a finite midpoint expression backwards replaces any unwanted pair by pairs at allowed labels. The origin solution has never been used. This completes the proof of sufficiency.

## Application to the conjecture

Take the 80 nonzero vectors of $`P=F^4`$ as types and use $`U=\ker\tau\oplus F`$ from the [transfer](PROOF.md). Let $`A`$ consist of all allowed labels there. We show condition 2 by [Volkmann, Theorem 2](https://arxiv.org/pdf/2611.31324v1#page=2), which gives minimum degree 11 for a universal multiplicity weight on $`E_2`$.

Suppose a polynomial $`p`$ as in the excluded alternative existed. For an arbitrary indexed list in $`E_2`$, aggregate its multiplicities modulo three by nonzero spatial vector to get $`b\in F^{80}`$ and sum all additive heights to get $`h`$. Both are linear in group-element multiplicities. Let $`\pi:F^{80}\to\ker\tau`$ be a linear retraction. Then

```math
p(\pi b,h)\prod_{j=1}^4\big(1-(\tau b)_j^2\big)
```

has degree at most ten and takes value one at zero. It vanishes whenever the entire nonempty list has no product-one ordering. Indeed, a nonzero spatial sum kills the product. For spatial sum zero we have $`\pi b=b`$. If $`(b,h)`$ were not allowed, order the indicated representatives of each nonzero type to give height zero with total additive height $`h`$. To obtain an order of the original terms, choose those representatives from the original occurrences and append all unused occurrences of each type in triples, followed by any terms of spatial type zero. Each triple has zero spatial sum and zero internal correction, and hence contributes no correction with any other block. All original heights were already included in $`h`$. This gives an identity order, a contradiction. Thus the label is allowed and $`p`$ vanishes.

We have produced the universal weight ruled out by Volkmann. Consequently condition 2 holds, so the realization theorem supplies the columns for some $`k`$ and for every larger $`k`$. For $`k\ge4`$ the transfer gives $`r=k+76`$ and product-one-free length $`2r+11`$. In particular the all-rank formula is false. The two extensions and upper bound in [the explicit proof](PROOF.md) give the same eventual conclusion in higher symplectic ranks.

The earlier degree theorem by itself concerned a single polynomial working on all multiplicity vectors. The construction here turns the failure of quadratic separation into a list of actual indexed terms. The numerical instance in [PROOF.md](PROOF.md) uses fewer types and is verified directly from its equations.
