# Local precision for the two inverse moment operators

Research calculations in the notation of the neighboring digits note. Throughout p≥5, s=3 or 4. Set
\[
 \mu(0)=0,\quad \mu(j)=j\quad(1\le j\le4),\qquad
 \mu(j)=\lceil(2j+1)/3\rceil\quad(j\ge5).
\]
The sequence is nondecreasing with increments 0 or 1. A homogeneous term of degree j in (k,x) of each R_d has coefficient order at least μ(j). The same holds after dividing by pk+d−px for d≠0 or by pk+d+a when d+a is a unit.

## Unit products

Finite unit factors have order ≥j by their geometric expansions. Write
\[
 U(z)=\sum_{r\ge1}\frac{(-1)^{r-1}p^r H_r}r S_r(z),\qquad H_r=\sum_{t=1}^{p-1} t^{-r},\quad S_r(z)=\sum_{0\le i<z}i^r.
\]
The log of J(a,b) is U(a+b)−U(a)−U(b), by separating units from factorials. The polynomial S_r loses at most floor(log_p(r+1)) digits by expanding powers in falling factorials, whose sums divide by one plus their degree. Consequently the r-th summand has coefficient order
\[
 \ge r-v_p(r)-\lfloor\log_p(r+1)\rfloor+[p-1\nmid r].
\]
The series converges uniformly. The block product at −1−i equals the one at i by t↦p−t. Summing backwards shows U is odd. Its linear term cancels from log J. For r=2,3 the bound is ≥3. For r=4,5 the bound is ≥5 except at p=5, where it is ≥3,4 respectively, and the mixed terms in degree 5 buy an additional digit. For r=6,7 the bound is ≥6 except r=6,p=7, where degree 7 buys a digit by the same mixed-binomial argument. For r=8 the bound is ≥7. For r≥9,
\[
 r-2\lfloor\log_p(r+1)\rfloor\ge (2(r+1)+1)/3
\]
by checking r=9 and r=5^j−1 for j≥2. This proves the claimed bound for the log, which starts in degree three. Include the linear log of the 4-power. Exponentiation of q log terms of total degree j gives order at least (2j+q)/3−(q−1)/4 ≥(2j+1)/3. Degrees through 4 cost no factorial denominator and retain order j. Finite unit factors cannot decrease this estimate.

## Regular quotient

Let H_d=R_d/(pk+d−px) for d>0, and let f be the regular part of the V integrand after taking out xB. Its exact expression is
\[
 \frac{R_0(k,x)-R_0(x,x)}{k-x}
 +p\sum_{d>0}\left(H_d(k,x)
 +\delta\sum_{q\le h_d/s} c_{h_d,q}
 \frac{H_d(k,x)-H_d(-q,x)}{k+q}\right).
\]
Here c_{h,q} is the simple-pole coefficient of F_h in the digits note. The first summand contributes at least μ(a+b+1) to the coefficient of x^a k^b. The second contributes ≥1+μ(a+b). The divided difference on the right only occurs for a≥1 and contributes ≥1+μ(b+1). Thus
\[
 v_p([x^a k^b]f)\ge\mu(b+1+[a>0]).
\]
To see why terms with a≥2,b=0 do not cost a digit, the k-linear part of H_d makes a divided difference independent of q. Its multiplier satisfies ∑_q c_{h,q}=h identically, by the coefficient of 1/k at infinity in F_h. Higher powers of k in H_d contribute ≥3 in order. This shows f is zero mod p³ apart from the constant and linear terms, which are checked separately by finite harmonic identities. In particular the x-linear k² coefficient has order ≥4 even at 5.

## Two moment reductions

First change to falling factorials in k using integral Stirling coefficients, preserving the estimates indexed by degree b since μ is nondecreasing. Use
\[
 T\big((k-1)_{\underline b}\big)=(b+1/2) k_{\underline b}.
\]
The first inverse on this term loses v_p(2b+1) digits. In the regular remainder from B[Tg], subtracting polynomial values at the simple poles shows k-degree at most b. The remaining coefficients are integral multiples of x times those of g. Thus the second inverse loses at most e_b=floor(log_p(2b+1)). Terms linear in x require only the first inverse. Higher powers of x need neither. For b≥5,
\[
 \mu(b+1)-2e_b\ge 3.
\]
Indeed the case e_b≤1 follows from μ(6)=5. At e_b=j≥2 use b≥(5^j−1)/2. The net bound tends to infinity so all reductions converge. At b=0,1 there is no loss. For b=2,3,4 with a≥1, a single inverse costs at most 1 against a bound of 4. At a=0,b=3,4 a nonresonant first inverse costs nothing against 4. At a=0,b=2,p≥7 neither inverse costs anything against 3.

The only exceptions to these estimates are a=0 and b=w=(p−1)/2 at p=5,7. Those falling coefficients are Δ^w f(0,0)/w!, so they use only k=0,...,w. They are independent of m and s. At x=0 use
\[
 f(k,0)=\frac{W(pk)/W(k)-1}{k}
   +p\sum_{d=1}^{p-1}\frac{W(pk+d)}{(pk+d)W(k)},
\]
with the first term at k=0 defined by −log(4^{p−1}) because J(k,k) starts with 1 plus degree three. Exact reduction gives
\[
 \Delta^2 f(0,0)\equiv 5^6\pmod {5^7},\qquad
 \Delta^3 f(0,0)\equiv 2\cdot7^6\pmod {7^7}
\]
at the respective primes. It suffices to sum the log through degree 8 because j−v_p(j)≥7 for j≥9. Both inverse losses are absorbed. These estimates hold at all x including units.

## Auxiliary transfer

For a term with factor pδ/(pk+d+a) and d+a a unit, the regular coefficient of k^b has order ≥1+μ(b) after removing δ. For the one exceptional d with d+a=pq, factoring δ leaves R_d F_h/(k+q). Its regular coefficient of degree b has order ≥μ(b+1), by polynomial division of the simple-pole fractions of F_h/(k+q), since q is not among its earlier poles. Both bounds imply ≥2 after a single inverse for b≥1. In degree 0 the residual order-one term is independent of x modulo p² after removing δ. Put P(z)=binom(z+w,w), d₀ the exceptional digit. Its coefficient after dividing by p equals
\[
 P'(d₀)+\sum_{d\ne d₀}P(d)/(d-d₀)=0\pmod p.
\]
Indeed summing the polynomial (P(z)−P(d₀))/(z−d₀) over the field gives zero. The omitted constant P(d₀) sums against all nonzero inverses to zero. Hence auxiliary regular terms retain order ≥2 after the one inverse.
