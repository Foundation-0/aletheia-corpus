# Digit transfer at steps 3 and 4

Private derivation in progress. Let p≥5, p≡−1 modulo s, s=3 or 4. Use m≥0 and extend to signed m by polynomiality and continuity. Write x for the lower index, δ=mx/s, W(k)=binom(2k,k)/4^k, Q={1/s,...,s/s}. Define
$$
 A_k=(-4)^x(-1)^k\binom{x}k W(k)\binom{mx+sk}{sk},\quad B_k=(k-x) A_k/x,
 \qquad F_h(k)=\prod_{i=1}^h (1+δ/(k+i/s)).
$$
Use A[f], B[f] for sums against those weights. V=A[1]. Put L_q=B[δ/(k+q)], q∈Q. All B_k F_h are integral since B_k uses binom(x−1,k), and F_h merely shifts sk to sk+h. The L_q are integral by resolving F_h−F_{h−1} into simple poles when x∈pZ_p, but its diagonal may be a nonunit when x is a unit. See the correction below for the base case.

## Moment reduction

For T g=(k+1/2) g(k+1)−k g(k) one has
$$
 B[Tg]=−B[(k+1/2)(F_s−1)g(k+1)] + x B[g]+ x A[g].
$$
Indeed k²A_k/x=(k−1/2)B_{k−1}F_s(k−1). Also A[g]=g(0)V+x(A+B)[(g−g(0))/k]. The inverse of T sends the b-th falling factorial in k to the b-th falling factorial in k−1 divided by b+1/2. At degree b this loses at most e_b=floor(log_p(2b+1)) digits. Resolve F_h as
$$
 F_h=1+\sum_{q≤h/s} c_{hq} δ/(k+q),\qquad
 c_{hq}=\prod_{i≤h, i/s≠q}(1+δ/(i/s−q)).
$$
Thus at zeroth order in x,
$$
 B[f]=\sum_q(q−1/2)(T^{-1}f)(1−q)L_q+O(x)
$$
with the inverse's denominators understood. No half-index can occur here, and a second reduction on the regular part leaves that property unchanged since the leading pole in the exact formula also has factor q−1/2.

## Exact transfer formulas

For 0≤d<p, h_d=floor(sd/p), put
$$
 R_d=4^{(p−1)(x−k)} J(k,x−k)J(mx,sk)T_0(k)
  \prod_{a=1}^d (1−p x/(pk+a)) (pk+a−1/2)/(pk+a)
  \prod_{1≤i≤sd, p∤i}(1+pmx/(psk+i)).
$$
Here J(a,b)=binom(p(a+b),pa)/binom(a+b,a), T_0(k)=J(k,k). Then B'_{pk+d}=B_k R_d F_{h_d}. This follows by taking the binom(px−1,pk+d) ratio to binom(x−1,k) and separating factors divisible by p. Thus
$$
 V(px)−V(x)=(R_0(x,x)−1)V
 + x B\left[\frac{R_0(k,x)−R_0(x,x)}{k−x} +
   \sum_{d>0}\frac{p R_d}{pk+d−px} F_{h_d}\right].
$$
The first term is O(p³ x³) by Jacobsthal. For a=j/s with 1≤j<s one has
$$
 L_a(px)=B\left[ \sum_{d=0}^{p−1}\frac{pδ R_d}{pk+d+a} F_{h_d}\right].
$$
There is exactly one exceptional d_0 with d_0+a=p b, b=1−a, h_{d_0}=s b−1. Every factor containing k+1/2 in the denominator from F_{h_d} is canceled by a numerator p(k+1/2) in R_d. Thus for a≠1/2 the expressions have only the two elliptic poles u=1/s and v=1−u. At a=1 there is an exceptional digit p−1 with b=1 and a factor p in R_d. The E_1 edge term is separately treated below.

## Regular part of the V row

Write f for the expression inside B in the transfer for V after removing simple poles at −u,−v. Then f belongs to p³ in the integral power series algebra on x,k. Here are the degree ≤2 congruences supporting the assertion. Write w=(p−1)/2, H_i=Σ_{a=1}^i 1/a, W_d=W(d), P(z)=binom(z+w,w). Over F_p, P(d)=W_d, P'(d)=W_d(H_{w−d}−H_d) for d≤w and P'(d)=2 W_d/p for d>w. The latter follows by expanding the product for W at the single p-factor. The congruence
$$
  −(4^{p−1}−1)/p ≡ H_w\pmod p
$$
follows by summing binom(p,k)≡p(−1)^{k−1}/k modulo p². Consequently ∂_k R_d(0,0)/p≡P'(d), with the high d case coming directly from p(k+1/2).

The constant term f(0,0) vanishes modulo p³ by the argument using m=0 below and the vanishing of the linear terms. The linear terms divided by p² give the following expressions modulo p.
* The coefficient of k is
$$
 H_w^2/2 + \sum_{d=1}^{p−1} (P'(d)/d−P(d)/d²)=0.
$$
Indeed the sum is over the derivative of (P(z)−1)/z, minus the sum of 1/d² which vanishes. Summing a polynomial of degree <p−1 over F_p gives zero. The removed constant of the derivative is H_w²/2 because Σ_{a=1}^w a^{−2}=0 modulo p.
* The coefficient of x independent of m is
$$
 −H_w²/2+\sum_{d=1}^w W_d(−H_w−H_{d−1})/d=0 .
$$
Use Σ W_d/d=−H_w and Σ W_d H_{d−1}/d=H_w²/2 modulo p. To verify the latter, integrating (1−t)^w gives Σ (−1)^d binom(w,d)H_d/d=−Σ_{j≤w}1/j² by the usual harmonic integral, and Σ W_d/d²=−(H_w²+Σ_{j≤w}1/j²)/2 by the partial fraction expansion of w!/(z...(z+w)).
* The coefficient of mx is
$$
 B_s=\sum_{d=1}^{p−1} P(d)H_{sd\bmod p}/d
  + \sum_{d=1}^{p−1} (h_d/s)(P'(d)/d−P(d)/d²)=0.
$$
The second sum comes from the regular part of δ/(k+q) times R_d/(pk+d−px) by taking the first divided difference in k. To prove the identity, let K=Σ h_i/i and C=Σ P(i)/i, sums over nonzero field elements indexed by 1 to p−1. Then
$$
 \sum_{i≠d}h_i/(i−d)=K−s H_{sd\bmod p}+s H_d.
$$
Include i=0 with h_0=0. Substitute i=d+t modulo p and separate the carries at d+t and at (sd mod p)+(st mod p). Also
$$
 \sum_{d≠0,i}P(d)/(d(i−d))=P'(i)/i−P(i)/i²+C/i−1/i²,
$$
by partial fractions and polynomial interpolation over F_p. Combining the two identities gives B_s=Σ P(d)H_d/d+(1/s)Σ h_i/i²=0. In the last sum pair i with p−i, using h_{p−i}=s−1−h_i.

## Integral prefix coordinates and the E rows

Set u=1/s, v=1−u, h=1/2, and c=1 at step 3 or 1−mx at step 4. Replace the two active L variables by the sums E_i=B[e_i] for
$$
 e_u=δ/(k+u),\qquad e_v=c\,δ F_1/(k+v).
$$
In particular at step 4 this removes the half pole without sacrificing integrality at unit x. The exact identities are
$$
 F_1=1+e_u,\qquad
 (k+h)F_{s−1}=(k+h+(s−2)δ)F_1+(h−v)e_v .
$$
At step 4 also (k+h)F_2=(k+h+δ)F_1. These prove termwise integrality against B and allow all digits to be reduced without dividing by a nonunit. Multiplication by a regular function f is reduced via
$$
 f e_u=f(−u)e_u+δ f[−u,k],\qquad
 f e_v=f(−v)e_v+cδ f[−v,k]F_1,
$$
where brackets are first divided differences. The last F_1 is again 1+e_u. The regular remainder is the same as in the simple-pole basis, by uniqueness of the decomposition into a polynomial plus a proper rational fraction on each polynomial input over the field of rational functions in x. For p|x, the two coordinate systems are related by
$$
 E_u=L_u,\qquad E_v=c((1−δ/(v−u))L_v + (δ/(v−u))L_u)
$$
with integral inverse congruent to the identity modulo x.

For d>w write R_d=p(k+h) S_d. The factor p(k+h) occurs explicitly and S_d has coefficients in both variables of total degree j in p^j for j=0,1,2, with all higher terms in p². The same estimates hold for R_d at d≤w. The gamma coefficient ledger handles higher degrees. In particular the constant and linear approximation modulo p² is valid coefficientwise.

To compute the rows for L_a(px), a=u,v, let b∈{u,v} be the unique choice for which d_0=p b−a is an integer, so that b=1−a at inert primes. Use the exact formula above. The exceptional digit is as follows.
* For b=u, h_{d_0}=0, the term is R_{d_0} e_u. It contributes R_{d_0}(−u,x)e_u plus δ R_{d_0}[−u,k].
* For b=v, h_{d_0}=s−2, it is
$$
 p S_{d_0}(δ F_1+(h−v)e_v).
$$
Indeed at step 3 the product is p S_{d_0}(k+h) F_1 δ/(k+v), while at step 4 it is p S_{d_0}(k+h+δ) F_1 δ/(k+v). In both cases reduce using the formulas above. The e_v coefficient is p(h−v)S_{d_0}(−v,x).
* In either case, the regular part of the exceptional term modulo p² is pδ P'(d_0). The extra e_u term in the second case at that precision is pδ P'(d_0)e_u.
* The remaining digits have denominators pk+d+a that are units. Modulo p², only d≤w contribute, giving
$$
 pδ\sum_{d≤w,d≠d_0} W_d(1+\mathbf 1_{h_d=1} e_u)/(d−d_0).
$$
In particular the total regular part lies in p² x, since
$$
 P'(d_0)+\sum_{d≠d_0}P(d)/(d−d_0)=0\pmod p
$$
by summing the polynomial (P(z)−P(d_0))/(z−d_0) over the prime field. The estimate includes the digit d=0 when appropriate.

Thus before reducing B on regular parts, the two rows have leading matrix M with entry R_{d_0}(−b,0) at column b in row a. All other pole coefficients after removing M are in px, are linear in x modulo p² x², and at column v even the linear coefficient is in p². This follows directly from the displayed prefix formulas. In the rank-two high-digit product the factor (k+h+(s−2)δ)F_1 is at most linear in x before taking a divided difference. A coefficient of cδ of degree two originating from the reduction of e_v requires a first divided difference of S_d or of S_d/(pk+d+a), which has an extra p. To pass from L_a(px) to E_a(px), retain the u row and replace the v row by
$$
 c(px)\big((1−pδ/(v−u))\,\text{row}_v+(pδ/(v−u))\,\text{row}_u\big).
$$
The extra prefactors preserve the column v bound because the leading entries at v are divisible by p.

For the V row, the d=0 divided difference is regular, low digits d>0 contribute p R_d/(pk+d−px) times 1 or F_1, and high digits contribute p² S_d/(pk+d−px) times the listed formulas for (k+h)F_{h_d}. Hence the two pole coefficients in the bracket after removing the exterior x are
$$
 p H^{(0)}+ p² x J^{(0)}+O(p³x²),\qquad H^{(0)}_v,J^{(0)}_v\in p\mathbb Z_p .
$$
Indeed e_v is present only for d>w and has coefficient p²(h−v)S_d(−v,x)/(d−pv−px). At e_u the factor linear in δ at high digits has order p², and any contribution of degree ≥2 either gains another p from the analytic coefficient or uses the divided difference from e_v, which also gains p. Reduction of the regular functions is separate.

## Terminal coordinate and the regular reductions

If t=v_p(x)≥1, all L_q are integral termwise and L_1(x)∈p^t. To prove the latter, use the L_1(px) formula, taking d=p−1 as the exceptional digit with b=1. For nonexceptional digits pδ and the integrality of B_k F_{h_d} suffice. At the exceptional digit use R_{p−1}=p(k+h)S_{p−1}, and δ F_{s−1}/(k+1)=F_s−F_{s−1} to obtain p when x is a unit. For p|x, expand the last rational factor as a simple fraction at −1 plus terms with a factor δ. Its coefficient of δ/(k+1) is a unit, and on multiplying by (k+h)S split at −1 by a divided difference. This gives a multiple of p L_1(x) plus O(px). Induction proves the claim, including when the initial n contains powers of p.

For unit x the regular terms require no moment reduction, being already in p³ (V bracket) and p²x (E rows). For p|x the E regular terms in p²x need just one application of T inverse and the projection formula with O(x) residual. This supplies additional px D coefficients divisible by p in D, and an O(p²x²) error. The term at q=1 is harmless by the terminal estimate and there is no term at q=h. For V write f=f_0(k)+x f_1(k)+O(p³ x²), g=T^{-1} f_0. The first application gives
$$
 B[f_0]=\sum_q (q−h)c_{s q}g(1−q)L_q+x g(0)V
 + x B[g−(m/s)\sum_q\{(k+h)g(k+1)−(h−q)g(1−q)\}/(k+q)]
 +O(p³ x²)
$$
using c_{s q}=1+O(x), A[g]−g(0)V=x(A+B)[(g−g(0))/k]. The c_{s q} in the pole sum are retained through linear order. At m=0 all L vanish and the bracket f_0 is independent of m. Jacobsthal for V=(-1)^x binom(2x,x) applied at x=p^t with t→∞ forces g(0)=0, since V is then a unit. For this implication one can initially use any bounded inverse denominator loss and an O(x²) residual. Thus the terminal pole in the first sum vanishes as well. This also proves the deferred constant-term assertion f(0,0)∈p³ once the k-linear coefficient and higher terms after a single T inverse are known to lie in p³. Apply the leading projection to the combined regular coefficient of x (including f_1) with one more T inverse. It contributes only to E_u,E_v up to O(p³ x²), by the same terminal bound and half exclusion. The precision ledger for the inverses is supplied separately. Hence regular contributions to H,J are respectively in p²,p, and no other coordinates remain.

In total, writing E=(E_u,E_v)^t,
$$
 V(px)−V(x)=p x H E(x)+p² x² J E(x)+O(p³x³),\qquad
 E(px)=(M+pxD)E(x)+O(p² x²).
$$
Each displayed constant matrix has entries at column v divisible by p, including D. This derivation of the rows works unchanged at split primes by taking b=a.

## The characteristic equation

Let U_d(k)=R_d(k,0). For nonnegative integral k,
$$
 U_d(k)=W(pk+d)/W(k)=U_0(k)\prod_{i=0}^{d−1}(pk+i+h)/(pk+i+1).
$$
Also U_0(k)U_0(−k)=1, by the odd logarithm of the unit factorial product in J(k,k) and the exponential factor (equivalently reflect each complete p-block of units). Use U_0(−k−1)=1/U_0(k+1) and
$$
 U_0(k+1)/U_0(k)=\frac{k+1}{k+h}\prod_{i=0}^{p−1}\frac{pk+i+h}{pk+i+1}.
$$
The ratios at singular arguments are interpreted by clearing factors first. In the product U_d(k)U_{p−1−d}(−k−1), reflect the second finite product, obtaining factors (pk+i+h)/(pk+i) for d+1≤i≤p−1. Cancellation gives exactly
$$
 U_d(k)U_{p−1−d}(−k−1)=p\frac{k+h}{pk+d+h}.
$$
At k=−b and d=pb−a this is p(h−b)/(h−a). Thus at inert primes the two off-diagonal entries multiply to −p, proving M²=−p I with no elliptic input. At split primes M is diagonal with product p. To identify the trace at split primes use the low-index formal-group argument of the earlier CM ASD notes, section 3. It implies
$$
 b_{p^{r+2}}−a_p b_{p^{r+1}}+p b_{p^r}\in p^{r+2}\mathbb Z_p,\qquad b_{p^r}=W((p^r−1)/s)
$$
for the weights t/(1−t^s)^{1/2} at split primes. These coefficients are units, since the base-p digits are all (p−1)/s below p/2. Their successive ratios approach U_{(p−1)/s}(−u), the u diagonal entry. Divide by the first coefficient b_{p^r} and take the limit. That entry is a root of z²−a_p z+p, so the product identity forces the other root and M²−a_p M+p I=0.
