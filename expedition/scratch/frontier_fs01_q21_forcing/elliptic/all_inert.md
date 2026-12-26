# Extension to all inert congruence classes

This note supplements the two-shift derivation and its precision estimates. Assume a prime p≥5 and s≥3 with p≡−1 modulo s. Thus s≤p+1. Write b=1/2, q_j=j/s and ℓ=floor((s−1)/2). In this note only, F_j denotes the product Π_{i=1}^j(1+δ/(k+q_i)), with δ=mx/s. Use A,B as in the main proof. The result at these parameters is the same bound for Q₂Q₁ at trace zero, and hence the same lower bound for Q₁. No elliptic curve or curve trace is needed.

### Fractional coordinates

Use active indices 1≤j≤s−1, omitting j=s/2. They are called low if j≤ℓ and high otherwise. Distinct shifts among all 1≤j≤s−1 have unit differences. All b−q_j for active indices are units since 0<|2j−s|≤s−2<p. Define
$$
 e_j=
 \begin{cases}
 F_j−F_{j−1},&j≤ℓ,\\
 ((k+b)(F_j−F_{j−1})−δ F_ℓ)/(b−q_j),&j>s/2.
 \end{cases}
$$
These are integral against B even at unit x. Let E_j(x)=B[e_j]. For every ℓ≤h≤s−1 we have
$$
 (k+b)F_h=(k+b+(h−ℓ)δ)F_ℓ+\sum_{s/2<j≤h}(b−q_j)e_j.
$$
This follows by telescoping, including the missing even index via (k+b)(F_{s/2}−F_{s/2−1})=δ F_ℓ. For h≤ℓ, F_h=1+Σ_{j≤h}e_j. All e_j are proper fractions, and their reductions by monic linear polynomials are triangular. For low j one has (k+q_j)e_j=δ F_{j−1}. For high j one has
$$
 (k+q_j)e_j=δ\left(1+\frac{(j−1−ℓ)δ}{b−q_j}\right)F_ℓ
 +\frac{δ}{b−q_j}\sum_{s/2<i<j}(b−q_i)e_i .
$$
In either case the coefficient of e_j in a product g(k)e_j is g(−q_j), and a reduction to earlier indices requires a divided difference of g. The only quadratic explicit δ term is confined to low coordinates in the high-index reduction. The step to any earlier coordinate uses one more divided difference whenever iterated, with integral coefficients in δ. It also follows by taking residues, or by these triangular identities, that e_j is a linear combination of δ/(k+q_i) for active i≤j, with coefficients integral polynomials in δ, and coefficient matrix congruent to the identity modulo x. This last observation is useful both for the target transformation at px, where degree d in x has order ≥d, and the inverse at nonunit x.

### Digit transfer

The exact V formula is unchanged. Compute the transfer first for L_{q_j}(px) with L_q=B[δ/(k+q)]. Write t=1−q_j=q_{s−j}, d_j=pt−q_j. Then 0≤d_j<p since 1≤j≤s−1≤p, and h_{d_j}=floor(sd_j/p)=st−1 since 0<j≤p. Thus every exceptional denominator cancels to δ/(k+t) and
$$
 F_{h_{d_j}}δ/(k+t)=F_{st}−F_{st−1}.
$$
The digit d_j is low precisely when t<b. In fact t<b implies d_j< p/2. For t>b use d_j−(p−1)/2=(p+1)(t−b)>0. The resulting exceptional factor is e_{st} at a low digit, and after taking out p in R_{d_j} is δ F_ℓ+(b−t)e_{st} at a high digit. Ordinary digits d≤(p−1)/2 have h_d≤ℓ, and the others have h_d≥ℓ. The two prefix formulas cover all cases.

Consequently the pole coefficients have exactly the orders from the main two-shift proof, with the second-column condition now applying to every high column. Indeed a low-digit multiplier of an e_j is expanded through order one in x, with constant, linear, and higher coefficients of orders ≥0,1,2 before any outer factors. Dividing against k+q_j to reach earlier active indices gains one p for the first divided difference, and p² for the second and all subsequent ones, from the degree in k of the multiplier. Low reductions only add a linear δ each. High digits have an extra p outside. In the high prefix formula the only explicit δ is linear and reaches low columns. High columns come from multiplier evaluations, or a divided difference with its extra p. Hence any explicit term quadratic or higher in δ from the high reduction is paid for by the high digit and at least one divided difference. The transformation from L(px) to E(px) has identity constant matrix and degree d in x with coefficient in p^d. It preserves the high-column order. The leading M has entries U_{d_j}(−t) in columns st and zero elsewhere, as in the two-shift proof.

For the regular parts the finite harmonic calculations are unchanged, since h_d is arbitrary there and p does not divide s. All F_{h_d} have indices ≤s−1 and therefore unit shift differences. Likewise t is distinct modulo p from its earlier shifts for each exceptional term. This includes d_j=0 in the auxiliary formula, where the interpolation sum omits zero. Thus all estimates of the inverse moment operators hold.

### Endpoint when s=p+1

Use the auxiliary terminal sum Z_s(x)=B[F_s−F_{s−1}], which is not an active coordinate. Its key property Z_s(x)=O(x) does not require the shifts q_s and q_1 to be distinct modulo p. To prove it, transfer to px. In B'_{pk+d}F'_{s−1} the product over the extra upper indices through sd+s−1 has nonunits removed as F_{floor((sd+s−1)/p)}. The remaining multiplier is R_d with its final product over units extended through sd+s−1. The extra factor for the difference F'_s−F'_{s−1} is pδ/(pk+d+1). Nonexceptional digits are O(px) by termwise prefix integrality. At d=p−1 the lower prefix is F_{s−1}, and the extra factor is δ/(k+1), giving the terminal difference again. Its remaining multiplier has a factor p from the central coefficient and is a regular integral function pG(k,x). Split at k=−1. This produces pG(−1,x)Z_s(x)+O(px), since (k+1)(F_s−F_{s−1})=δ F_{s−1}. The bound follows inductively from unit x.

In all applications of the first moment reduction put Z(k)=(k+b)g(k+1), and split the expression B[Z(F_s−1)] into the part through F_{s−1} and the terminal part B[Z(F_s−F_{s−1})]. The latter is O(x) for integral g by evaluation at −1 and the terminal estimate. This suffices for every single reduction. For the only double reduction g(0)=0 by the same m=0 argument. Then write g(k+1)=(k+1)Q(k), obtaining exactly
$$
 B[Z(F_s−F_{s−1})]=δ B[(k+b)Q(k)F_{s−1}].
$$
After expansion through degree one in x this contributes δ B[(k+b)Q(k)] plus
$$
 δ\sum_{j=1}^{s−1}(b−q_j)Q(−q_j)L_{q_j}+O(x²).
$$
The half term vanishes. To justify the expansion, use the unit-difference partial fractions of F_{s−1} and split each multiplier at −q_j. The divided differences cost no denominator and carry a further factor δ. The regular polynomial (k+b)Q(k) has degree at most that of g. Thus the same inverse ledger applies, and no partial fraction at the colliding endpoint is needed.

### Composition

The reflection U_d(k)U_{p−1−d}(−k−1)=p(k+b)/(pk+d+b) gives M²=−pI. Its high columns have order one exactly, the complementary entries are units. The inverse therefore preserves integrality on right multiplication by any row with high columns in p. The block composition from the main proof applies verbatim with the quartic polynomial (z²+p³)(z²+p⁵). It annihilates the upper triangular block matrix since the first factor kills the upper diagonal block and the second kills the lower one. The full characteristic polynomial is not needed.
