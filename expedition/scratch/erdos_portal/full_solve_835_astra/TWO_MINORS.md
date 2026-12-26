# Colourings by ratios of two arbitrary maximal minors

Suppose a full colouring with \(k>2\) is given by
\[
 c(S)=[\det A_S:\det B_S]
\]
over a field \(F\), where \(A,B\) are \(k\)-by-\(2k\) matrices and no
coordinate pair is simultaneously zero. Allow arbitrary labelling of the
palette by \(k+1\) distinct projective points. The following restriction
does not presume \(k-1\) common rows as in [the pencil argument](PENCIL.md).

**Proposition.** There is a single invertible diagonal \(2k\)-by-\(2k\)
matrix \(J\) over \(F\) such that
\[
 AJA^T=BJB^T=0.
\]
In characteristic two the two row spaces must intersect nontrivially. In
particular, complementary row spaces are impossible over **every** field
of characteristic two. This includes the case of the entire projective
line over \(\mathbb F_k\), whenever the field exists for admissible \(k\).

## Complement identities

Choose a block whose colour is neither 0 nor infinity. Such a block exists
since there are at least three colours. Use it as the first \(k\) columns,
and normalize by invertible row operations to get
\(A=[I\mid X]\) and \(B=[I\mid Y]\), relabelling the entire palette by a
fixed nonzero scaling of the first projective coordinate. The centre colour
is now 1. Complement closure gives \(\det X=\det Y\ne0\). For equally
sized row and column index sets \(R,Z\) the colour after the corresponding
exchanges is \([\det X_{R,Z}:\det Y_{R,Z}]\), since ordering signs cancel.
The complementary block gives the same pair with \(X,Y\) replaced by
\(X^{-T},Y^{-T}\), by complementary minors. Indeed the complementary
minor of \(X\) equals \(\pm\det X\det(X^{-T})_{R,Z}\). This follows
by permuting the selected rows and columns to the front, using the Schur
complement if the trailing block is invertible, and then extending the
cleared polynomial identity from generic matrices to all invertible
matrices. The sign and determinant factors are the same for \(Y\).

Single exchanges give everywhere nonzero scalars \(h_{ij}\) with
\[
 (X^{-T})_{ij}=h_{ij}X_{ij},\qquad
 (Y^{-T})_{ij}=h_{ij}Y_{ij}.
\]
The ratio table \(r_{ij}=[X_{ij}:Y_{ij}]\) is Latin on the palette
with 1 removed, by the row and column cliques through the centre block.
Double exchanges on any rectangle, denoting its two rows and columns
locally by \(1,2\), give
\[
 (h_{11}h_{22}-h_{12}h_{21})
 (X_{11}X_{22}Y_{12}Y_{21}-X_{12}X_{21}Y_{11}Y_{22})=0.
 \tag{1}
\]

## Why the scalars have rank one

If the ratio table contains 0 or infinity, swap \(A,B\) if necessary so
that 0 occurs. Fix any two rows, called top and bottom. Let \(a,b\) be
the different columns containing 0 in the top and bottom rows respectively.
For columns \(a,t\), \(t\ne a\), the second factor of (1) is nonzero
unless the bottom entry of column \(t\) is infinity. Likewise for
\(b,t\), \(t\ne b\), it is nonzero unless the top entry in column \(t\)
is infinity. In particular \(a,b\) compare directly and the two exceptions
cannot coincide in any column. Thus the top-to-bottom quotient of the
\(h\)'s is constant across all columns.

Otherwise all \(r_{ij}\) are nonzero field elements. For two rows of
\(r\) that are not proportional, comparison (1) forces the corresponding
rows of \(h\) to be proportional. Indeed column pairs with different
top-to-bottom ratios in \(r\) compare directly, and equal ratios compare
via a column with a different ratio. If there is more than one
proportionality class of rows of \(r\), every two rows of \(h\) are
therefore proportional, using a row of a different class when necessary.

The last possibility, \(r_{ij}=\alpha_i\beta_j\) for all entries, is
impossible. Each row has the same \(k\)-element symbol set \(L\) omitting
1. The multiplicative stabilizer of \(L\) contains the \(k\) distinct
elements \(\alpha_i/\alpha_1\), and has at most \(k\) elements by its
free action on \(L\). Thus \(L\) is a coset of this subgroup \(G\), and
\(L^2\) is a disjoint coset from \(L\). A double exchange has colour
\(\alpha_i\alpha_\ell\beta_j\beta_m\) for distinct rows \(i,\ell\) and
distinct columns \(j,m\), by factoring the two row and column scalars
out of the minor. Both minors are nonzero since their simultaneous
vanishing is forbidden. This colour lies in \(L^2\), so it must be 1.
Varying \(m\ne j\) gives at least two distinct values since \(k>2\),
a contradiction.

## Common form

Write \(h_{ij}=d_i e_j\), and let \(D,E\) have the \(d_i,e_j\) as their
respective diagonal entries. Then \(X^{-T}=D X E\), \(Y^{-T}=D Y E\),
whence \(XEX^T=YEY^T=D^{-1}\). Taking \(J=\operatorname{diag}(-D^{-1},E)\)
and undoing the column permutation proves the proposition's first assertion.

In characteristic two one may extend scalars to obtain square roots of
the entries \(J_{ii}\). Each row space is its own orthogonal complement
under \(J\) by dimension and nonsingularity. Every vector \(u\) in either
space has \(\sum_i J_{ii}u_i^2=0\), hence
\(\sum_i\sqrt{J_{ii}}u_i=0\). The common \(J\)-orthogonal vector with
coordinates \(1/\sqrt{J_{ii}}\) therefore belongs to both spaces. The
stacked matrix is singular already over \(F\), since its determinant is
unchanged by field extension.

These deductions leave open pairs with a row-space intersection of
dimension 1 through \(k-2\) in characteristic two and give only a
necessary diagonal-form condition for disjoint row spaces in odd
characteristic or characteristic zero.
