# Extension of the fractional-shift reduction

This is a private supplement to the digits and precision calculations. It keeps the same A_k, B_k, h_d, F_j, δ=mx/s, R_d, and T. Take 3≤s≤p+1 with p≥5 prime to s. Write h=1/2, ℓ=floor((s−1)/2), q_j=j/s. Call j low if 1≤j≤ℓ and high if s/2<j≤s. The active indices run through j<s low or high, and s itself will be the terminal index. All h−q_j in these sets are units even at s=p+1. The active q_j are pairwise separated by units, but q_s may collide modulo p with q_1, so the terminal index merits separate treatment.

For low j set e_j=F_j−F_{j−1}. For high j set
\[
 e_j=\frac{(k+h)(F_j-F_{j-1})-δ F_ℓ}{h-q_j}.
\]
Put E_j=B[e_j]. All are integral for arbitrary x by shifted binomials. All e_j are proper rational functions of k. For even s the numerator k+h removes the half pole. The two identities
\[
 F_j=1+\sum_{i\le j}e_i \quad(j\le ℓ),\qquad
 (k+h)F_j=(k+h+(j-ℓ)δ)F_ℓ+\sum_{s/2<i\le j}(h-q_i)e_i \quad(j\ge ℓ)
\]
hold by telescoping. The j=s/2 term in the second identity contributes δF_ℓ when s is even. For low j multiplication by k uses (k+q_j)e_j=δ F_{j−1}. For high j it uses
\[
 (k+q_j)e_j=δ F_ℓ+\frac{δ}{h-q_j}
 \left((j-1-ℓ)δ F_ℓ+\sum_{s/2<i<j}(h-q_i)e_i\right).
\]
Thus reducing polynomial multiples of these proper fractions proceeds by evaluating at −q_j, then applying the identity to the divided difference. No polynomial degree increases, no digits are lost and each step to a lower index includes δ. In particular the regular parts agree with ordinary partial fraction division when done over the rational function field in x. At x divisible by p the active e_i are an integral triangular change of coordinates from simple poles δ/(k+q_i), congruent to the identity modulo x. For arbitrary y=px the same change uses the substitution δ→pδ, so all terms of x-degree b in the change of coordinates are in p^b. The terminal pole is never needed in this change.

The digit d≤(p−1)/2 has h_d≤ℓ and higher d have h_d≥ℓ. A high d has R_d=p(k+h)S_d. These statements hold at s=p+1 as well. The two displayed prefix identities therefore apply to exactly the required digits. In the V row, low digit terms have external p and coefficients of F_{h_d} independent of x. Every polynomial reduction on those coordinates charges one δ per decrease of degree in k. The high digit terms have external p². Their explicit x-dependent coefficients from the prefix are at most linear in x and occur on low columns and the constant alone. Any further divided difference gains one p from the analytic factor. Consequently the pole part has coefficient pH₀+p²xJ₀+O(p³x²) with the high columns of H₀,J₀ in p.

For the simple-pole row at q_a choose b by pb≡a mod s with 1≤b<s and d₀=pq_b−q_a. Then h_{d₀}=b−1, with d₀ above half exactly when b is high. The exceptional digit contributes R_{d₀}e_b for b low, and
\[
 p S_{d₀}\left(δ F_ℓ+(h-q_b)e_b\right)
\]
for b high. Nonexceptional digits start with pδ and the same prefixes as for V. The same divided-difference argument gives M+pxD₀+O(p²x²) with high columns of M,D₀ in p. The regular parts of the auxiliary rows retain p² after removing x and applying one inverse by the earlier ledger. This argument includes exceptional d₀=0. To transfer E_a(px) apply the active triangular change above. No leading constant changes and the high-column property persists.

In the moment identity avoid expanding F_s into simple poles. Use instead
\[
 (k+h)(F_s-1)=δ\left(\sum_{j=1}^{ℓ}F_{j-1}+(s-ℓ)F_ℓ\right)+\sum_{j\text{ low or high}}(h-q_j)e_j .
\]
The second sum includes j=s. The resulting regular reduction costs no denominators other than T inverse and no increase in k-degree. The zeroth order projection of B[f] is
\[
 \sum_{j\text{ low or high}} (q_j-h)(T^{-1}f)(1-q_j) E_j,
\]
plus terms with x and the same inverse bounds. At q_s=1 the coefficient from the V regular part at x=0 vanishes since g(0)=0 in the moment argument. The g(0) argument only uses m=0, for which all e_j vanish. The terminal column multiplied by one more x is harmless by the following estimate.

Indeed E_s(x)∈x Z_p for all positive x. To see this at scale px, put K=pk+d and use the defining high-index fraction
\[
 e_s(px)=\frac{pδ}{h-1}\left(\frac{K+h}{K+1} F'_{s-1}-F'_ℓ\right).
\]
All terms except the first one at d=p−1 contribute O(px) by integrality. At d=p−1 the extra prefix F'_{s-1} simply extends the product of factors (1+pmx/(psk+i)) through i=s(p−1)+s−1=sp−1, so the number of p-divisible factors is s−1. Thus B'_{pk+d}F'_{s−1}=B_k p(k+h)S^*_d F_{s−1} for an integral restricted series S^*_d. The remaining contribution to E_s(px) is
\[
 p B[\psi(k,x)((h-1)e_s+δF_ℓ)]
\]
with ψ integral, from the definition of e_s. Multiplication by k via the triangular identity above shows this is p(h−1)ψ(−1,x)E_s(x)+O(px). Induct on v_p(x).

The finite harmonic identities and precision ledger for regular parts still apply. In those identities only F_j with j<s needs partial fractions, and only differences of distinct active fractions must be units. Including the half pole temporarily before cancellation causes no loss since its differences from active fractions are units. The only additional requirement is p∤s.

## The matrix and its polynomial

There are 2ℓ active rows. In row a the entry at b is U_{d₀}(−q_b), and all other entries vanish. At b low this is a unit, at b high it has valuation one by the extracted p(k+h) and h−q_b a unit. Reflection gives the exact paired product p(h−q_b)/(h−q_a) with row s−a. In particular M²=−p I whenever p≡−1 mod s, without any bound on s beyond that congruence. For general allowed s let P(z)=det(I−zM) and take Q_j=P(p^j L). The product estimate is
\[
 v_p((Q_2 Q_1\Delta)_r)\ge3r-4ℓ\qquad(r\ge4ℓ).
\]
Here the operator means full convolution on Δ with Δ₀=0. For r>4ℓ one can replace r on the right by r+v_p(n) by reindexing.

To verify the estimate take d=2ℓ, e_r=E(np^{r−1}) for positive r, e₀=0 and y_r=Δ_r/p^r. Absorb n into H,J,D. Then
\[
 y_r=H e_r+p^r J e_r+O(p^{2r}),\qquad
 e_{r+1}=M e_r+p^r D e_r+O(p^{2r})
\]
including r=0 with integral remainder. All coefficient matrices pay one p in each high column. Write A_j=[z^j]adj(I−zM), A_{−1}=0. Then v_p(P_i)≥i−ℓ by principal minors. For any integral row R with the high-column property, v_p(R A_{i−1})≥i−ℓ for 1≤i≤d. In fact RM^{-1} is integral, M A_{i−1}=A_i−P_i I, and A_i consists of i-row minors, each using i distinct columns. Apply adj(I−ML) to the recurrence. At r≥d,
\[
 P(L)y_r=p^r\sum_{i=0}^d B_i e_{r-i}+O(p^{2r-3ℓ}),\qquad
 B_i=p^{-i}(P_i J+H A_{i-1}D).
\]
Each p^ℓ B_i is integral with the high-column property. Applying P(pL) to the error costs at most ℓ. In each main term the p^r factor changes the second filter to P(L). A further application of the adjugate to the state yields v_p(P(L)B_i e_{r-i})≥r−i−2ℓ. This proves the bound. When M satisfies a common quadratic M²−aM+pI=0, use P(z)=1−az+pz², A(z)=I+(M−aI)z, d=2, ℓ replaced by 1 in this argument. The only required matrix estimate is R(M−aI)=−pRM^{-1}.

The intercept 4ℓ for the full polynomial is sharp for each r>4ℓ at any prime where v_p(Δ_i)=3i at the center m=0,n=1 and the corresponding leading normalized polynomial on that center is a unit. In particular at inert primes the full P=(1+pz²)^ℓ gives unique dominating last lags at every quadratic application. The compressed common quadratic remains the more informative assertion there.
