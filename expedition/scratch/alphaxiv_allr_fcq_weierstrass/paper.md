# The All-$r$ Fuss–Catalan Quasimodular Tower and Weierstrass–Eisenstein $p^{2}$ Cusp-Form Congruences

**Ahraz Arifuddin** · v1.1

## Abstract

A quasimodular seed defines a Lagrange flow for every rational $r$. We derive a formula for every column $k\ge1$, compute the first eight columns and locate the first nonzero Ramanujan $\Delta$ projections at $k=13$. For each prime $p\ge5$ and $M=(p-1)/2$, we prove $\Psi_{p,M}\equiv -pL_M\pmod{p^2}$ coefficientwise, where $\Psi_{p,M}=[w^M]H^{-p}$ and the coefficients $L_m=[w^m]\log H$ satisfy a Weierstrass recursion. We identify $L_m$ with $B_{2m}E_{2m}/(2m(2m)!)$ for $1\le m\le10$ (weight at most $20$). After division by $p$, the cusp valuation exceeds the leading valuation by at least $2$ in both splittings. At $p=23$ the gap is $2$ in the derivative splitting and $3$ in the depth splitting. The proposed evaluation of the flow in Paul D. Hanna's bilateral equations for OEIS A355350 and A355360 remains conjectural.

## 1. Introduction and prior work

Hanna's equations for OEIS A355350 and A355360 correspond to $r=0$ and $r=1$ respectively [hannaA355350, hannaA355360]. For $r\in\mathbb{Q}$ we consider the unit solution $A_r(x,0)=1$ of
$$
xy A_r(x,y)^r=\sum_{m\in\mathbb{Z}}(-1)^m x^{m(m+1)/2} A_r(x,y)^m.
$$
Pairing $m$ with $-m-1$ gives a series in $A_r-1$ whose linear coefficient has constant term one in $x$. This determines the solution successively in $y$ over $\mathbb{Q}[[x]]$.

Hanna conjectured coloured-partition formulas for columns 1 and 2. Flowers proved existence and uniqueness over $\mathbb{Z}[[x,y]]$ and the first two column formulas for integer $r$, together with Jacobi's cube identity and the divisor-sum convolutions for columns 3–5 at $r=0$ [flowers]. The all-$r$ calculation here uses series reversion [raney1960], Jacobi's identity [jacobi1829], Ramanujan's derivation [ramanujan1916] and the quasimodular structure studied by Kaneko and Zagier [kanekozagier1995]. Andrews and Rose give a related differential treatment of MacMahon's divisor sums [andrewsrose2013].

Write $T_r(n,k)=[x^ny^k]A_r$ and $J_0(x)=(x;x)_\infty^3=\prod_{n\ge1}(1-x^n)^3$. The formal flow $F_r(u)=\sum_{k\ge0}F_{r,k}u^k$ of Section 4 has $F_{r,0}=1$. Write $F_{r,k}(x)$ for its evaluation at the normalised Eisenstein series with $q=x$. The bivariate conjecture in Section 8 predicts
$$
\sum_{n\ge0}T_r(n,k)x^n=\frac{x^k F_{r,k}(x)}{J_0(x)^k}.
$$
The diagonal can be read off directly. Solve first in $z=xy$ and then set $x=0$ with $z$ fixed. Only $m=0,-1$ remain, so the resulting series $D$ satisfies $D=1+zD^{r+1}$. Reversion gives
$$
T_r(k,k)=C_k(r)=\frac1k\binom{(r+1)k}{k-1}\quad(k\ge1),\qquad C_0(r)=1.
$$

## 2. Weights and constant terms

Give $E_2,E_4,E_6$ weights $2,4,6$. Arbitrary coefficient families may have unbounded weight in $\mathbb{Q}[[E_2,E_4,E_6]]$. Each formal column has bounded weight and belongs to $\widetilde{M}=\mathbb{Q}[E_2,E_4,E_6]$. Write $\widetilde{M}_w$ for its weight-$w$ part and $\mathrm{wt}_w$ for the projection.

On polynomials, $\varepsilon(f)=f(1,1,1)$ adds contributions from every weight because the three normalised series have constant term one. The projection $\mathrm{wt}_0(f)=f(0,0,0)$ keeps only the scalar monomial. Thus $F_{r,3}=C_3(r)+(1-E_2)/24$ gives
$$
\varepsilon(F_{0,3})=1,\qquad \mathrm{wt}_0(F_{0,3})=25/24.
$$

## 3. The Lagrange–Burgers spectral-gap threshold law

Let $\mathcal R$ be a commutative $\mathbb{Q}$-algebra and $r,s\in\mathbb{Q}$. For a seed $\Phi\in\mathcal R[[u]]$ with $\Phi(0)=1$, define $\mathcal L_r(\Phi)=\widetilde F_r$ by
$$
\widetilde F_r(u)=\Phi(u\,\widetilde F_r(u)^r),\qquad \widetilde F_r(0)=1.
$$
Each coefficient depends only on earlier ones. Write $\Phi=(1-u)^{-1}+D(u)$ with $D\in u^g\mathcal R[[u]]$ for an integer $g\ge1$, and $D_j=[u^j]D$.

**Theorem 3.1 (Spectral-gap threshold law).**
The flow satisfies $\mathcal L_0(\Phi)=\Phi$ and $\mathcal L_{r+s}=\mathcal L_r\circ\mathcal L_s$. For $U=\log\widetilde F_r$ the coefficientwise parameter derivative satisfies $\partial_r U=U(u\,\partial_u U)$. For every $k\ge1$,
$$
[u^k]\widetilde F_r=C_k(r)+\sum_{j=1}^{\lfloor k/g\rfloor}
\frac{\binom{rk}{j-1}}{j}[u^k]\!\left((1-u)^{-(rk+1-j)}D(u)^j\right).
$$
Below $g$ only $C_k(r)$ remains. For $g\le k<2g$ the correction is $[u^k]((1-u)^{-rk}D(u))$. At $k=2g$ the quadratic term adds $grD_g^2$.

*Proof.*
Substitution and uniqueness give the group law. Differentiating the fixed point in $r$ and $u$ and eliminating $\Phi'$ gives the equation for $U$. Lagrange inversion gives $[u^k]\widetilde F_r=[u^{k-1}]\Phi'\Phi^{rk}/k$. Equivalently this is $[u^k]\Phi^{rk+1}/(rk+1)$ when $rk+1\ne0$. Expand in $D$ and cancel $rk+1$ before specialising. The resulting polynomial identity covers $rk=-1$ as well. Since $D^j$ vanishes below $jg$, the sum stops at $\lfloor k/g\rfloor$.
□

## 4. The universal Master Formula and root dichotomy

Let $\theta$ be the derivation of $\widetilde{M}$ given by Ramanujan's system
$$
\theta E_2=\frac{E_2^2-E_4}{12},\quad \theta E_4=\frac{E_2E_4-E_6}{3},\quad \theta E_6=\frac{E_2E_6-E_4^2}{2}.
$$
Set $c_0=1$, $c_{m+1}=8\theta c_m+E_2c_m$ and
$$
H(w)=\sum_{m\ge0}\frac{c_m}{4^m(2m+1)!}w^m,\qquad
\Psi_{k,j}=[w^j]H(w)^{-k}.
$$
The series $G(t)=t e^{-t/2}H(t^2)$ has linear coefficient one. Its compositional inverse determines the unit branch $\Phi(0)=1$ by $\Phi(G(t))=e^t$. Henceforth $F_r=\mathcal L_r(\Phi)$ for this seed.

**Theorem 4.1 (Master Formula, weight grading, critical parity).**
For all $k\ge1$ and $r\in\mathbb{Q}$,
$$
F_{r,k}=\frac1k\sum_{j=0}^{\lfloor(k-1)/2\rfloor}\frac{\beta_k(r)^{k-1-2j}}{(k-1-2j)!}\Psi_{k,j},\qquad \beta_k(r)=kr+\frac{k+2}{2}.
$$
The $j$th summand including $1/k$ is the weight-$2j$ slice for $0\le2j\le k-1$. Thus $\mathrm{wt}(F_{r,k})\le2\lfloor(k-1)/2\rfloor$. At $r_*(k)=-1/2-1/k$ the column vanishes for even $k$ and equals $\Psi_{k,m}/k\in\widetilde{M}_{2m}$ for $k=2m+1$.

*Proof.*
Write $F_r=e^t$. Then $u=G(t)e^{-rt}$, so reversion gives $F_{r,k}=[t^{k-1}]e^{\beta_k(r)t}H(t^2)^{-k}/k$. The ladder raises weight by two at each step. Thus $\Psi_{k,j}$ has weight $2j$, and setting $\beta_k(r)=0$ gives the parity statement.
□

Since $\varepsilon(\theta f)=0$, each $c_m$ evaluates to one. Consequently $\varepsilon(G(t))=1-e^{-t}$ and $\varepsilon(\Phi(u))=(1-u)^{-1}$. The flow now gives $\varepsilon(F_{r,k})=C_k(r)$ independently of the bivariate conjecture.

**Theorem 4.2 (Universal $\Sigma_1$-law and Fuss–Catalan roots).**
Write $\Sigma_1=(1-E_2)/24$. The seed defect $D=\Phi-(1-u)^{-1}$ starts with $\Sigma_1 u^3$, so its gap is exactly $3$. For every $k\ge3$,
$$
\mathrm{wt}_2(F_{r,k})=\frac{\beta_k(r)^{k-3}}{(k-3)!}\mathrm{wt}_2(\Sigma_1).
$$
At $k=3$ the multiplier is one. For $k\ge4$ its sole root is $r_*(k)$ with multiplicity $k-3$. The roots of $C_k$ for $k\ge1$ are $s/k-1$ for integers $0\le s<k-1$, each simple.

*Proof.*
Take $r=0$ in the first three columns. Since $[w]H=E_2/24$, we have $\Psi_{k,1}=-kE_2/24$, giving the weight-two law. The $k-1$ linear factors of the binomial in $C_k$ give its roots.
□

**Proposition 4.3 (Columns 1–8 and the cube at $k=6$).**
Set $\Sigma_3=(E_4-1)/240$ and $\Sigma_5=(1-E_6)/504$. The first table in Section 7 gives the eight columns for all rational $r$. In particular,
$$
F_{r,6}=C_6+\frac16\beta_6^3\Sigma_1-\frac32\beta_6\theta\Sigma_1+\frac43\beta_6\Sigma_3.
$$

*Proof.*
Expand $H^{-k}$ through $w^3$ in the Master Formula and substitute the three differential identities. At $k=6$ the quadratic correction is $3r\Sigma_1^2$. Ramanujan's identity
$$
\Sigma_1^2=\tfrac1{12}\Sigma_1-\tfrac12\theta\Sigma_1+\tfrac5{12}\Sigma_3
$$
adds $r/4$ to the linear correction's $\Sigma_1$ coefficient, completing the cube, and changes the other two coefficients by $-3r/2$ and $5r/4$.
□

## 5. The first cusp projections

Since $\mathrm{wt}(F_{r,k})\le 2\lfloor(k-1)/2\rfloor$, every column $k\le 12$ has weight $\le 10$, leaving no room for a cusp form. At $k=13$ the weight-$12$ slice carries $\beta_{13}(r)^0=1$ and equals the element $\frac1{13}\Psi_{13,6}\in\widetilde{M}_{12}$ for every $r\in\mathbb{Q}$.

**Theorem 5.1 ($k=13$ onset and direct-sum uniqueness).**
In $\widetilde{M}_{12}=\mathbb{Q} E_{12}\oplus\mathbb{Q}\Delta\oplus\theta(\widetilde{M}_{10})$,
$$
\frac1{13}\Psi_{13,6}=\frac{231}{54525952}E_{12}-\frac{109967}{150450048000}\Delta+\theta(P_{10}),
$$
and in $\widetilde{M}_{12}=\mathbb{Q} E_{12}\oplus\mathbb{Q}\Delta\oplus E_2\widetilde{M}_{10}$,
$$
\frac1{13}\Psi_{13,6}=\frac{162443}{86082335539200}E_{12}+\frac{32539}{40120012800}\Delta+E_2Q_{10},
$$
with $E_{12}=\frac{441}{691}E_4^3+\frac{250}{691}E_6^2$ and $\Delta=\frac{E_4^3-E_6^2}{1728}$. In each splitting the $E_{12}$-coefficient, the $\Delta$-coefficient, and the weight-$10$ remainder are uniquely determined.

*Proof.*
Use the monomial bases of $\widetilde{M}_{12}$ and $\widetilde{M}_{10}$, ordered first by increasing exponent of $E_6$, then of $E_4$. Adjoin to $E_{12},\Delta$ the images of the five weight-10 monomials under $\theta$ or multiplication by $E_2$. The two determinants have absolute values $175/2985984$ and $1/1728$. Solving with right side $[w^6]H^{-13}/13$ gives the displayed coefficients.
□

## 6. The Weierstrass recursion and the prime congruence

Define $d_2=E_4/240$, $d_3=-E_6/6048$ and
$$
d_m=\frac{3}{(2m+1)(m-3)}\sum_{i=2}^{m-2}d_i d_{m-i}\quad(m\ge4).
$$
Put $L_1=E_2/24$, $L_m=-d_m/(2m(2m-1))$ for $m\ge2$, and $L(w)=\sum_{m\ge1}L_mw^m$.

**Theorem 6.1 (Weierstrass exponential formula).**
We have $\log H=L$ and $H=\exp L$. For all $k\ge1$ and $r\in\mathbb{Q}$,
$$
F_{r,k}=\frac1k[t^{k-1}]\exp\!\left(\beta_k(r)t-kL(t^2)\right).
$$
For Bernoulli numbers $B_{2m}$ and normalised Eisenstein series $E_{2m}$, the classical comparison gives
$$
L_m=\frac{B_{2m}}{2m(2m)!}E_{2m}\qquad(1\le m\le10).
$$

*Proof.*
Put $S=tH(t^2)$, $a=E_2/12$, $g_2=E_4/12$ and $g_3=-E_6/216$. Primes denote $t$-derivatives. The ladder gives $2\theta S=S''-3aS$. Set $Z=S'/S$ and $P=a-Z'$. The first four terms of $S/t$ give
$$
P=t^{-2}+(g_2/20)t^2+(g_3/28)t^4+O(t^6).
$$
We show that $F=P''-6P^2+g_2/2$ vanishes. Write $K=(P')^2-4P^3+g_2P+g_3$. The expansion gives $F=O(t^4)$ and $K=O(t^2)$, with $K'=2P'F$. For $\mathcal D=2\theta-\partial_t^2-2Z\partial_t$, differentiating the equation for $S$ gives
$$
\mathcal D P=-2P^2+4aP-g_2/6,\qquad
\mathcal D F=8(a-P)F+6K.
$$
The second identity follows from $[\mathcal D,\partial_t]=2Z'\partial_t$ and $\theta g_2=4ag_2+6g_3$. If $F$ starts with $ct^n$, then $n\ge4$ is even and $K$ starts with $-4ct^{n-2}/(n-2)$. Comparing terms of degree $n-2$ gives
$$
-n(n-1)+4n=8-24/(n-2).
$$
At $n=4$ the two sides are $4$ and $-4$. For $n\ge6$ the left side is negative and the right side positive. Thus $F=0$. Comparing coefficients of $t^{2m-4}$ now gives the stated recursion for $d_m=[t^{2m-2}]P$. Since $P=a+t^{-2}-(\log H(t^2))''$, integration gives $\log H=L$.
 The coefficient formula then follows by substituting $H=\exp L$ in Theorem 4.1. For $2\le m\le10$ one can check the comparison by substituting $E_4=1+240q+O(q^2)$ and $E_6=1-504q+O(q^2)$ in the recursion. This gives $L_m=B_{2m}/(2m(2m)!)-2q/(2m)!+O(q^2)$, matching the normalised Eisenstein expansion after scaling. In these weights the modular monomials span a space of dimension at most two. When there are two, their ratio is $E_4^3/E_6^2$ in one order, so their constant and linear terms distinguish them. The case $m=1$ follows from $B_2=1/6$.
□

For a prime $p\ge5$ write $M=(p-1)/2$, $R_p=\mathbb{Z}_{(p)}[E_2,E_4,E_6]$ and
$$
A_p=-pL_M,\qquad u_p=\varepsilon(A_p),\qquad N_p=A_p/u_p.
$$
Here $\mathbb{Z}_{(p)}$ denotes localisation at $p$. Through weight $20$ the comparison gives
$$
A_p=-\frac{pB_{p-1}}{(p-1)(p-1)!}E_{p-1},\qquad N_p=E_{p-1}.
$$
The uniform assertion uses $A_p$ and $N_p$. Divisibility in $R_p$ means divisibility of each monomial coefficient in $\mathbb{Z}_{(p)}$. A cusp polynomial is a homogeneous element of $\mathbb{Q}[E_4,E_6]$ of positive weight with zero constant term under $\varepsilon$. Rescaling a cusp basis by a nonunit can change the valuations of its coordinates.

**Theorem 6.2 (Prime congruence and derivative splitting).**
For every prime $p\ge5$, $A_p\in\mathbb{Z}_{(p)}[E_4,E_6]$ has weight $p-1$, $u_p\in\mathbb{Z}_{(p)}^\times$, and
$$
\Psi_{p,M}\equiv A_p\pmod{p^2R_p}.
$$
With $\alpha=\varepsilon(\Psi_{p,M})=(-1)^M\binom{2M}{M}/16^M$ we have
$$
\Psi_{p,M}=\alpha N_p+C_\theta+\theta P,\qquad C_\theta,P\in p^2R_p.
$$
Here $C_\theta\in\mathbb{Q}[E_4,E_6]$ has weight $p-1$ and $\varepsilon(C_\theta)=0$, and $P\in\widetilde{M}_{p-3}$.

*Proof.*
The recursion gives $L_i\in R_p$ for $i<M$. Indeed the initial denominators for $d_2,d_3$ are units when their indices are below $M$, and $2i+1<p$ in the recursive step. At $i=M$ one factor of $p$ suffices, including the initial cases $p=5,7$. In $[w^M]\exp(-pL)$ the linear term is $A_p$. Each term of degree $j\ge2$ uses only indices below $M$ and $j\le M<p$, so lies in $p^jR_p$.

For the constant, $\varepsilon(H(t^2))=2\sinh(t/2)/t$. Invert $z=2\sinh(t/2)$ by Lagrange inversion. Then $[z^{2M}]\,dt/dz=\varepsilon(\Psi_{p,M})$. Expanding $(1+z^2/4)^{-1/2}$ gives $\alpha$, a unit since $2M=p-1$. The congruence makes $u_p$ a unit as well.

Remove the highest power $E_2^d$ of the error $\Psi_{p,M}-A_p$ successively. For $d\ge1$ and $f\in\mathbb{Q}[E_4,E_6]$ of weight $p-1-2d$, the $E_2^d$ coefficient of $\theta(E_2^{d-1}f)$ is $(p-2-d)f/12$. The factor is a unit for $1\le d\le M$. This gives the error as $R+\theta P$ with $R\in\mathbb{Q}[E_4,E_6]$ and $R,P\in p^2R_p$. Take $C_\theta=R-\varepsilon(R)N_p$ and use $\varepsilon(\theta P)=0$.
□

**Proposition 6.3 (Depth splitting and the valuation gap).**
For the same primes,
$$
\Psi_{p,M}=\gamma N_p+C_0+E_2 Q,\qquad C_0,Q\in p^2R_p,
$$
where $C_0$ is a weight-$(p-1)$ cusp polynomial and $Q\in\widetilde{M}_{p-3}$. On $\Psi_{p,M}/p$, write $a_E=\alpha/p$ and $b_E=\gamma/p$. Then
$$
v_p(a_E)=v_p(b_E)=-1,\qquad
v_p(C_\theta/p),\ v_p(C_0/p)\ge1.
$$
Thus the gap is at least $2$ in each splitting. For a polynomial we take the minimum valuation of its nonzero coefficients, with $v_p(0)=+\infty$.

*Proof.*
Set $E_2=0$ in $\Psi_{p,M}-A_p$ to obtain $R_0$. The difference from $R_0$ is $E_2Q$, with $R_0,Q\in p^2R_p$. Take $C_0=R_0-\varepsilon(R_0)N_p$ and $\gamma=u_p+\varepsilon(R_0)$. Then $\gamma$ is a unit and division by $p$ gives the bounds.
□

## 7. Computational evidence

Write $C_k=C_k(r)$ and $\beta_k=\beta_k(r)$. The table gives the first eight columns in the divisor-sum basis.

| $k$ | $F_{r,k}$ |
| --- | --- |
| $1$ | $1$ |
| $2$ | $C_2$ |
| $3$ | $C_3+\Sigma_1$ |
| $4$ | $C_4+\beta_4\Sigma_1$ |
| $5$ | $C_5+\frac12\beta_5^2\Sigma_1-\frac54\theta\Sigma_1+\frac98\Sigma_3$ |
| $6$ | $C_6+\frac16\beta_6^3\Sigma_1-\frac32\beta_6\theta\Sigma_1+\frac43\beta_6\Sigma_3$ |
| $7$ | $C_7+\frac1{24}\beta_7^4\Sigma_1-\frac78\beta_7^2\theta\Sigma_1+\frac{37}{48}\beta_7^2\Sigma_3+\frac{49}{48}\theta^2\Sigma_1-\frac{259}{192}\theta\Sigma_3+\frac{45}{128}\Sigma_5$ |
| $8$ | $C_8+\frac1{120}\beta_8^5\Sigma_1-\frac13\beta_8^3\theta\Sigma_1+\frac7{24}\beta_8^3\Sigma_3+\frac43\beta_8\theta^2\Sigma_1-\frac74\beta_8\theta\Sigma_3+\frac9{20}\beta_8\Sigma_5$ |

For the odd indices below put $w=k-1$. The next table uses the classical leading form $E_w$ and the two remainders $\theta P$ and $E_2Q$, in that order. Denote the two coefficient pairs on $\Psi_{k,w/2}/k$ by $(a_E,a_\Delta)$ and $(b_E,b_\Delta)$. The cusp generators at weights $12,16,18,20,22$ are respectively $\Delta,E_4\Delta,E_6\Delta,E_4^2\Delta,E_4E_6\Delta$. In rows with a cusp, $1728$ is a unit at $\ell$, so both nonzero monomial coefficients of the generator are units. Hence the scalar and polynomial cusp valuations agree. Weight $14$ has no cusp.

| $k$ | $w$ | prime $\ell$ | $v_\ell(a_E,a_\Delta)$ | $v_\ell(b_E,b_\Delta)$ |
| --- | --- | --- | --- | --- |
| $13$ | $12$ | $13$ | $(-1,+1)$ | $(-1,+1)$ |
| $15$ | $14$ | $3$ | $(0,\text{–})$ | $(-5,\text{–})$ |
| $15$ | $14$ | $5$ | $(-1,\text{–})$ | $(-2,\text{–})$ |
| $17$ | $16$ | $17$ | $(-1,+1)$ | $(-1,+1)$ |
| $19$ | $18$ | $19$ | $(-1,+1)$ | $(-1,+1)$ |
| $21$ | $20$ | $7$ | $(-1,0)$ | $(-2,0)$ |
| $23$ | $22$ | $23$ | $(-1,+1)$ | $(-1,+2)$ |

For $p=13,17,19$ both pairs on $\Psi_{p,M}$ itself are $(0,+2)$. At $k=21=3\cdot7$ both cusp coefficients have valuation $0$ at $7$ on $\Psi_{21,10}/21$ and valuation $1$ on $\Psi_{21,10}$. Thus the divisibility by $7^2$ fails if we extend the prime assertion to this composite index.

**Remark 7.1 (A strict gap at $p=23$).**
For this calculation use the normalised form
$$
E_{22}=\frac{57183E_4^4E_6+20500E_4E_6^3}{77683}.
$$
Comparing the two coefficients of the normalised recursive polynomial gives $N_{23}=E_{22}$. Expand $H^{-23}$ through $w^{11}$ and set $E_2=0$ in $\Psi_{23,11}/23$. Matching the two remaining monomials against $E_{22}$ and $E_4E_6\Delta$ gives
$$
\begin{aligned}
b_E&=-\frac{29335391064743}{16251307021061624860508160000},\\
b_\Delta&=-\frac{134220683144021}{240640531850267889500160000}.
\end{aligned}
$$
Solving instead with the images under $\theta$ of the weight-$20$ monomials gives
$$
a_E=-\frac{88179}{50577534877696},\qquad
a_\Delta=\frac{608396599819921}{1396327631616265420800000}.
$$
The depth valuations are $-1$ and $+2$, giving a gap of $3$. The derivative valuations are $-1$ and $+1$, giving a gap of $2$. Both full systems have rank $16$ over $\mathbb{Q}$ and agree with an independent series calculation through $q^{18}$. This weight-$22$ check is outside the formal comparison in Theorem 6.1.

## 8. Formalisation and the bivariate conjecture

The specification contains 16 proof placeholders. The solution discharges all 16. The public comparison permits `propext`, `Classical.choice` and `Quot.sound`. The recorded audit of 107 selected declarations lists only `propext` for each. A separate arithmetic companion outside the 16 targets proves the recursive exponential identity, the prime congruence and derivative splitting, and explicit witnesses at $k=13,15,17,19,21$. Proposition 6.3 is a deduction here from the congruence.

**Conjecture 8.1 (Bivariate identification).**
For every rational $r$, evaluation at the normalised Eisenstein series gives
$$
A_r(x,y)=\sum_{k\ge0}F_{r,k}(x)\left(\frac{xy}{J_0(x)}\right)^k.
$$

In a commutative $\mathbb{Q}$-algebra the abstract ladder assumes a derivation $\theta$, $8\theta J_0=(E_2-1)J_0$ and $J_{m+1}=(8\theta+1)J_m$. It gives $J_m=c_mJ_0$ by the product rule. Passing to the bivariate equation also uses evaluation at series, Ramanujan's system for $\theta=q\,d/dq$, Jacobi's cube identity
$$
J_0(q)=\sum_{m\ge0}(-1)^m(2m+1)q^{m(m+1)/2}
$$
and formal substitution. These steps lie outside this formalisation.

Exact rational checks match columns 1–13 modulo $x^{24}$ for
$$
r\in\{0,1,2,3,-1,-2,1/2,-3/2,5/3,-2/3,-15/26\}.
$$
A separate comparison of the bilateral equation, Master Formula, Eisenstein polynomials and divisor sums matches all 1,800 normalised coefficients for integer $-4\le r\le4$, columns 1–8 and degrees 0–24 in $x$ after normalisation by $J_0(x)^k/x^k$. Direct solution reproduces both OEIS triangles through row 12.

## References

- [hannaA355350] Paul D. Hanna, Sequence A355350 in The On-Line Encyclopedia of Integer Sequences. https://oeis.org/A355350 (2022).
- [hannaA355360] Paul D. Hanna, Sequence A355360 in The On-Line Encyclopedia of Integer Sequences. https://oeis.org/A355360 (2022).
- [flowers] Lucas Daniel Flowers, Proof of Paul D. Hanna's Jacobi-partition conjectures for OEIS A355350. Purdue University, repository lflowers01/oeis-a355350 (2026).
- [jacobi1829] C. G. J. Jacobi, Fundamenta nova theoriae functionum ellipticarum. Bornträger, Königsberg (1829).
- [ramanujan1916] Srinivasa Ramanujan, On certain arithmetical functions. Trans. Cambridge Philos. Soc. 22(9), 159–184 (1916).
- [raney1960] G. N. Raney, Functional composition patterns and power series reversion. Trans. Amer. Math. Soc. 94(3), 441–451 (1960). https://doi.org/10.1090/S0002-9947-1960-0114765-9
- [kanekozagier1995] Masanobu Kaneko and Don Zagier, A generalized Jacobi theta function and quasimodular forms. The Moduli Space of Curves, Progress in Mathematics 129, 165–172, Birkhäuser (1995). https://doi.org/10.1007/978-1-4612-4264-2_6
- [andrewsrose2013] George E. Andrews and Simon C. F. Rose, MacMahon's sum-of-divisors functions, Chebyshev polynomials, and quasi-modular forms. J. reine angew. Math. 676, 97–103 (2013). https://doi.org/10.1515/crelle.2011.179
