# An obstruction to determinant formulas over any field

**Claim.** Take \(k>2\). There is no solution obtained by labelling the colours with distinct points of a projective line over a field and using
\[
 c(S)=[\det [H;f]_S:\det [H;g]_S].
\]
Here \(H\) has \(k-1\) rows and \(2k\) columns, \(f,g\) are additional rows, the semicolon denotes stacking rows, and subscripts select columns. No pair of coordinates can vanish simultaneously. This permits arbitrary point weights and arbitrary common rows. In particular it excludes taking \(k-1\) fixed parity checks and assigning to a block the projective direction of two further checks on the dependency among its columns.

The proof uses only the common palette, equality of colours on complements, and the Latin property of the one-exchange neighbourhoods. For #835 these follow from the star and top conditions as in the main report.

## Normalizing one block

Extend scalars to an infinite field if necessary, for instance by adjoining an indeterminate. By a change of the last two rows put all palette points in the affine line. Thus \(K=[H;g]\) has all \(k\)-column minors nonzero, and the colour value is the quotient of the two determinants. Write \(e\) for the last standard basis vector in dimension \(k\). Then
\[
 c(S)= f_S K_S^{-1}e.
\]
This is the last coordinate of the new row in the old row basis. Multiplying each ground column by an arbitrary nonzero scalar throughout preserves the quotient.

Fix a block \(B\), let \(C=B^c\), and set
\[
 a=c(B),\quad P=K_B^{-1}K_C,\quad u=K_B^{-1}e,\quad t=f_C-f_B P .
\]
Subtract \(f_B K_B^{-1}K\) from \(f\), shifting all values by \(-a\). In the column coordinates of \(B\) the linear system now has matrix \([I\mid P]\), right side \(u\), and output row \([0\mid t]\). For equally sized nonempty \(R\subseteq B,\ Z\subseteq C\), the rows \(R\) of the system solve for the new variables. Hence
\[
 c((B\setminus R)\cup Z)-a=t_Z(P_{R,Z})^{-1}u_R.
\]
All square minors of \(P\) are nonzero by the corresponding exchanges. Single exchanges imply all \(u_i,t_z\) are nonzero. With \(M=\operatorname{diag}(u)^{-1}P\operatorname{diag}(t)^{-1}\), the right side is
\(\mathbf1^T (M_{R,Z})^{-1}\mathbf1\).

In particular \(M_{iz}=1/(c(B-i+z)-a)\). Every row and column is a permutation of the same list of \(k\) distinct nonzero values. Their common sum \(s\) is nonzero by invertibility. All row and column sums of \(M^{-1}\) are \(1/s\). Taking the full exchange gives \(0=c(C)-a=k/s\) in the field.

## The complementary exchanges

Let \(D=M^{-1}\). Omitting row \(i\) and column \(z\) from \(M\) gives a submatrix whose inverse is
\[
 D_{\widehat z,\widehat i}-D_{\widehat z,i}D_{z,\widehat i}/D_{zi}.
\]
This follows by multiplying by the submatrix, and \(D_{zi}\ne0\) by cofactors. Equivalently take the full \(D\) and subtract \(D_{*,i}D_{z,*}/D_{zi}\), leaving a zero row and column. Summing all entries and using complement closure gives
\[
 \frac{1}{M_{iz}}
 =c(C-z+i)-a=\frac{k}{s}-\frac{1}{s^2D_{zi}}
 =-\frac{1}{s^2D_{zi}}.
\]
Consequently \(M^{-1}=-M^T/s^2\).

Scale the ground columns in \(B\) by \(u_i\) and those in \(C\) by \(1/(s t_z)\). In the new column coordinates \(P\) becomes \(M/s\), so the rescaled \(K\) has \(KK^T=0\) since \([I\mid M/s]\) has this property. Keep this one scaling globally.

## Two adjacent blocks contradict one another

Repeat the computation for **any** block in this fixed scaling, with the letters \(B,C,P,u,t,M,s\) now referring to that block. We have both \(PP^T=-I\) and \(M^{-1}=-M^T/s^2\). Substitution yields
\[
 M\operatorname{diag}(t)^2
 =s^{-2}\operatorname{diag}(u)^{-2} M.
\]
As every entry of \(M\) is nonzero, all \(u_i^2\) for the chosen block coincide. This holds for every block.

Now change just one column of \(B\), replacing \(i\) by \(z\). Solving for \(e\) in this new basis gives, for every retained position \(j\ne i\),
\[
 u'_j=u_j-P_{jz}u_i/P_{iz}=u_j(1-M_{jz}/M_{iz}).
\]
Both \((u'_j)^2\) and \(u_j^2\ne0\) are constant on these positions. Thus the \(k-1\) distinct values \(1-M_{jz}/M_{iz}\) have the same square. There are at most two such values over a field, also in characteristic two. This contradicts \(k\ge4\). Odd \(k>2\) is already excluded by the matching condition. This proves the claim.

## Scope

The same conclusion holds if three distinct projective members of a single pencil of alternating \(k\)-forms are nonzero decomposable forms (maximal-minor vectors). To see this, represent two independent members as exterior products with factor spaces \(U,V\) of dimension \(k\). Factor out a basis product of \(U\cap V\) and work in the quotient. A decomposable combination still gives a decomposable product in the quotient, since wedging any common vector with the combination gives zero, putting every common vector in its factor space. If the two residual products have degree \(r\ge2\) on disjoint \(r\)-spaces, contraction of a combination with \(r-1\) dual basis vectors from just one space recovers every basis vector of that space up to scale. The same holds for the other space. The contractions therefore span at least \(2r\) dimensions, impossible for a decomposable \(r\)-form. Hence \(r=1\), giving exactly the shared rows above.

A general colouring need not admit a determinant formula. The argument also does not treat a quotient of two unrelated maximal-minor vectors with only two decomposable pencil members.
