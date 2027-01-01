# Ferromagnetic Lee-Yang quotient polynomials

Self-contained proofs for the extensive quotient attached to a finite weighted ferromagnetic Ising graph. Coefficient positivity is proved for order 1, for order 2, and for every order on graphs whose connected components have at most three vertices. Integrality is proved for every order. Positivity at order 3 and higher, on a component with four or more vertices, is left open. No step below is an appeal to a numerical table. The tables at the end are checks of these identities.

## 1. Setup

A graph in this note is a finite simple undirected graph \(G=(V,E,w)\) with a weight \(w_e\in\mathbb{Z}_{>0}\) on each edge. Loops are excluded. Parallel edges are merged by adding their weights before any closed formula is applied. The subset definition is unchanged by that merge, because a cut adds the weights of the edges it separates.

The degree of a vertex is \(d_v=\sum_{e\ni v}w_e\). Write \(x\) for an indeterminate. The physical value is \(x=e^{-2K}\) with \(K>0\), so \(x\in(0,1)\), but every identity below is an identity of polynomials or of formal Laurent polynomials.

For \(S\subseteq V\) let \(w(\partial S)\) be the sum of \(w_e\) over edges with exactly one end in \(S\). The subset partition function is
\[
Q_G(t,x)=\sum_{S\subseteq V}t^{|S|}x^{w(\partial S)}.
\]
Thus \(Q_G(0,x)=1\), and \(Q_G(t,1)=(1+t)^{|V|}\). Taking complements gives the reciprocity \(Q_G(t,x)=t^{|V|}Q_G(t^{-1},x)\).

Let \(q_0=1\) and, for \(m\ge 1\),
\[
q_m(x)=\sum_{|S|=m}x^{w(\partial S)}\in\mathbb{Z}[x].
\]
The cumulants \(G_m\in\mathbb{Z}[x]\) are defined by \(G_m=-m[t^m]\log Q_G\). Equating coefficients in \(t\partial_t Q=Q\cdot\sum_{m\ge 1}(-G_m)t^m\) gives the recurrence used throughout,
\[
G_m=-m q_m-\sum_{j=1}^{m-1}G_j q_{m-j}.
\]
In particular \(G_1=-\sum_v x^{d_v}\), since the singleton \(\{v\}\) has cut weight \(d_v\).

Set
\[
c_m=G_m+|V|(-1)^{m+1},\qquad
\varphi(t)=\sum_{m\ge 1}c_m\frac{t^m}{m}.
\]
The series for \(\log(1+t)\) gives the equivalent form
\[
\varphi(t)=|V|\log(1+t)-\log Q_G(t,x).
\]
The Lee-Yang coordinate is the formal substitution \(u=t/(1+t)^2\), invertible in \(t\mathbb{Z}[[t]]\), with inverse branch \(t=u+2u^2+\cdots\). Define \(\alpha_n\in\mathbb{Z}[x]\) by
\[
\varphi=\sum_{n\ge 1}\alpha_n\frac{u^n}{n}.
\]

**Definition.** The extensive quotient is \(\mathrm{Pal}_n^G(x)=\alpha_n(x)/(1-x)^n\), once Theorem 2 has supplied the division in \(\mathbb{Z}[x]\).

This is the sum-over-vertices normalization. On the cubic lattice the series in arXiv:2612.31314v1 is the per-site series in the variable \(y=e^{-4K}=x^2\): there \(G_m\) is divided by the volume and the constant term is \(\tfrac12\binom{2n}{n}\) rather than \(|V|\binom{2n-1}{n-1}\). For that series the printed values are \(\mathrm{Pal}_1(y)=1+y+y^2\) and \(\mathrm{Pal}_2(y)=3+6y+9y^2+8y^3+7y^4\). Those are not the extensive polynomials studied here. A single edge of weight \(w\) already has \(\deg\mathrm{Pal}_n=n(w-1)\), which exceeds \(2n\) as soon as \(w\ge 4\). The degree bound \(2n\) belongs to the cubic series in \(y\).

## 2. The binomial transform

**Theorem 1.** For every \(n\ge 1\),
\[
\alpha_n=\sum_{m=1}^n\binom{2n}{n+m}c_m
=|V|\binom{2n-1}{n-1}+\sum_{m=1}^n\binom{2n}{n+m}G_m.
\]

*Proof.* Lagrange inversion applies to \(t=u(1+t)^2\). For each integer \(r\ge 1\) and every \(n\ge r\),
\[
[u^n]t^r=\frac{r}{n}[t^{n-r}](1+t)^{2n}=\frac{r}{n}\binom{2n}{n-r}=\frac{r}{n}\binom{2n}{n+r}.
\]
Hence
\[
\frac{t^r}{r}=\sum_{n\ge r}\binom{2n}{n+r}\frac{u^n}{n}.
\]
Substitute \(\varphi=\sum_{r\ge 1}c_r t^r/r\) and read off the coefficient of \(u^n/n\).

The second expression is the same sum after the elementary evaluation
\[
\sum_{m=1}^n\binom{2n}{n+m}(-1)^{m+1}=\binom{2n-1}{n-1}.
\]
Indeed \(\sum_{j=0}^{2n}\binom{2n}{j}(-1)^j=0\). The change of index \(j=n+m\) yields \(\sum_{m=-n}^n\binom{2n}{n+m}(-1)^m=0\). The summand is even in \(m\), so
\[
\binom{2n}{n}+2\sum_{m=1}^n\binom{2n}{n+m}(-1)^m=0,
\]
which is the displayed identity after multiplication by \(-\tfrac12\). Since \(\binom{2n}{n}=2\binom{2n-1}{n-1}\), the constant term is an integer. Each \(G_m\) lies in \(\mathbb{Z}[x]\) by the recurrence, so \(\alpha_n\in\mathbb{Z}[x]\). \(\square\)

## 3. Integrality for every order

Let each vertex lie in the random set \(S\) independently with probability \(s\in(0,1)\), and set \(u=s(1-s)\). Then \(t=s/(1-s)\) and
\[
E_G:=\frac{Q_G(t,x)}{(1+t)^{|V|}}=\mathbb{E}\bigl[x^{w(\partial S)}\bigr]=\exp(-\varphi)=\exp\Bigl(-\sum_{n\ge 1}\alpha_n\frac{u^n}{n}\Bigr).
\]
For an edge \(e\) of weight \(w_e\) write \(\gamma_e=1-x^{w_e}\). On a cut indicator,
\[
x^{w_e\cdot\mathbf{1}_{\mathrm{cut}}}=1-\gamma_e\mathbf{1}_{\mathrm{cut}},
\]
so
\[
E_G=\sum_{A\subseteq E}(-1)^{|A|}\Bigl(\prod_{e\in A}\gamma_e\Bigr)\pi_A,
\]
where \(\pi_A\) is the probability that every edge of \(A\) is cut.

**Lemma 1 (cut degree).** \(\pi_A\in\mathbb{Z}[u]\), and either \(\pi_A=0\) or \(\deg_u\pi_A\le|A|\).

*Proof.* The constraints force the two ends of every edge in \(A\) to lie on opposite sides of \(S\). If any component of \((V,A)\) contains an odd cycle, no such assignment exists and \(\pi_A=0\). Otherwise every component \(C\) is bipartite. Isolated vertices contribute the factor \(1\). A component with part sizes \(a\ge b\ge 0\) contributes
\[
s^a(1-s)^b+s^b(1-s)^a=u^b\bigl(s^{a-b}+(1-s)^{a-b}\bigr).
\]
The polynomials \(p_d=s^d+(1-s)^d\) satisfy \(p_0=2\), \(p_1=1\), and \(p_d=p_{d-1}-u p_{d-2}\), so \(p_d\in\mathbb{Z}[u]\) and \(\deg p_d=\lfloor d/2\rfloor\). The component therefore contributes a factor in \(\mathbb{Z}[u]\) of degree
\[
b+\lfloor(a-b)/2\rfloor=\lfloor(a+b)/2\rfloor=\lfloor|V(C)|/2\rfloor.
\]
Summing over components, \(\deg_u\pi_A=\sum_C\lfloor|V(C)|/2\rfloor\).

For a component with \(v\) vertices and \(e\) edges one has \(e\ge v-1\) and \(\lfloor v/2\rfloor\le v-1\). Adding these inequalities yields \(\deg_u\pi_A\le|A|\). \(\square\)

Expand \(E_G=\sum_{j\ge 0}(-1)^j\beta_j u^j\) with \(\beta_0=1\). Lemma 1 puts
\[
\beta_j=\sum_{A\subseteq E}(-1)^{|A|-j}\Bigl(\prod_{e\in A}\gamma_e\Bigr)[u^j]\pi_A,
\]
the sum running only over those \(A\) with \(|A|\ge j\). For \(w_e>0\),
\[
\gamma_e=(1-x)\sum_{i=0}^{w_e-1}x^i,
\]
so \(\prod_{e\in A}\gamma_e\) is divisible by \((1-x)^{|A|}\) in \(\mathbb{Z}[x]\). Therefore \(\beta_j\in(1-x)^j\mathbb{Z}[x]\).

**Lemma 2 (Newton recursion).** \(\alpha_1=\beta_1\), and for \(n\ge 2\)
\[
\alpha_n=(-1)^{n+1}n\beta_n+\sum_{j=1}^{n-1}(-1)^{j+1}\beta_j\alpha_{n-j}.
\]

*Proof.* Differentiate \(E_G=\exp(-\sum\alpha_n u^n/n)\). Then
\[
E_G\sum_{n\ge 1}\alpha_n u^n=-\,u\partial_u E_G.
\]
The right-hand side has coefficient \((-1)^{n+1}n\beta_n\) on \(u^n\). The left-hand side has coefficient \(\sum_{m=1}^n\alpha_m(-1)^{n-m}\beta_{n-m}\). Isolating the summand \(m=n\), for which \(\beta_0=1\), gives the recursion. The case \(n=1\) is the linear term. \(\square\)

**Theorem 2.** For every \(n\ge 1\) and every finite weighted ferromagnetic graph, \((1-x)^n\) divides \(\alpha_n\) in \(\mathbb{Z}[x]\). Thus \(\mathrm{Pal}_n^G\in\mathbb{Z}[x]\).

*Proof.* The case \(n=1\) is \(\alpha_1=\beta_1\). Assume the claim for all orders strictly less than \(n\). In the recursion, \(\beta_n\) is divisible by \((1-x)^n\), and each product \(\beta_j\alpha_{n-j}\) is divisible by \((1-x)^j(1-x)^{n-j}\). Hence \((1-x)^n\) divides \(\alpha_n\). \(\square\)

The same recursion gives the first orders used below:
\[
\alpha_2=\beta_1^2-2\beta_2,\qquad\alpha_3=\beta_1^3-3\beta_1\beta_2+3\beta_3.
\]
Divisibility does not force nonnegative coefficients. On the star \(K_{1,3}\) one has \(\beta_2/(1-x)^2=2-2x\), whose second coefficient is negative, while every \(\mathrm{Pal}_n\) computed for that star through order 4 has nonnegative coefficients (Section 11). Cumulant quotients are the wrong intermediate.

## 4. Order 1

**Theorem 3.** \(\mathrm{Pal}_1^G(x)=\sum_{v\in V}(1-x^{d_v})/(1-x)\). The coefficient of \(x^k\) is the number of vertices with \(d_v>k\). In particular \(\mathrm{Pal}_1^G\in\mathbb{Z}_{\ge 0}[x]\). If \(G\) has at least one edge and \(d_{\max}\) is the maximum degree, then every coefficient of \(x^0,\ldots,x^{d_{\max}-1}\) is an integer at least \(1\), and every later coefficient is \(0\).

*Proof.* Theorem 1 at \(n=1\) gives \(\alpha_1=c_1=|V|+G_1=|V|-\sum_v x^{d_v}=\sum_v(1-x^{d_v})\). Division by \(1-x\) is the finite geometric sum \(1+x+\cdots+x^{d_v-1}\) on each vertex of positive degree, and is \(0\) on an isolated vertex. Counting the power \(x^k\) produces \(\#\{v:d_v>k\}\). The support statement is that count. \(\square\)

**Corollary.** If \(G\) is \(d\)-regular then \(\mathrm{Pal}_1^G=|V|(1+x+\cdots+x^{d-1})\). This polynomial is a palindrome. Its coefficient sequence is weakly log-concave. It is strictly log-concave only for \(d\le 2\), where no three consecutive coefficients exist inside the support when \(d=2\), and only one coefficient exists when \(d=1\). For every \(d\ge 3\) the first three coefficients are equal to \(|V|\), so strict log-concavity fails. The complete graph \(K_4\) has coefficients \((4,4,4)\). The Petersen graph has coefficients \((10,10,10)\).

An irregular graph need not be weakly log-concave. The star \(K_{1,3}\) has degrees \(3,1,1,1\) and \(\mathrm{Pal}_1=4+x+x^2\). The middle inequality \(1^2\ge 4\cdot 1\) fails. The same holds for \(K_{1,4}\), with coefficients \((5,1,1,1)\).

Palindromicity of \(\mathrm{Pal}_1\) holds whenever the sequence \(\#\{v:d_v>k\}\) reads the same forwards and backwards. Equal degrees are sufficient. The star \((4,1,1)\) shows that a general ferromagnetic graph is not palindromic.

## 5. Order 2

**Theorem 4.** Let \(E_e=d_u+d_v-2w_e\) for an edge \(e=\{u,v\}\). Then
\begin{align*}
\alpha_2
&=\sum_v(1-x^{d_v})^2\\
&\quad+2\Bigl(\sum_v(1-x^{d_v})-\sum_{e=\{u,v\}}x^{E_e}(1-x^{2w_e})\Bigr).
\end{align*}
The expression in parentheses equals \((1-x)\) times
\[
Q_2=\sum_v g(d_v)-\sum_e x^{E_e}g(2w_e),\qquad g(d)=\sum_{i=0}^{d-1}x^i,
\]
and \((1-x)\) divides \(Q_2\) in \(\mathbb{Z}[x]\). Writing \(R=Q_2/(1-x)\),
\[
\mathrm{Pal}_2^G=\sum_v g(d_v)^2+2R.
\]
For every \(k\ge 0\), with \(m=k+1\),
\[
[x^k]R=\sum_v\min(m,d_v)-\sum_e\max\bigl(0,\min(m,d_u+d_v)-E_e\bigr),
\]
and this integer is nonnegative. Hence \(\mathrm{Pal}_2^G\in\mathbb{Z}_{\ge 0}[x]\).

*Proof of the closed form.* From the recurrence,
\[
q_2=\sum_{u<v}x^{d_u+d_v-2W_{uv}},
\]
where \(W_{uv}\) is the total weight between \(u\) and \(v\), or \(0\) if the pair is not an edge. Then \(G_2=( \sum_v x^{d_v})^2-2q_2\). Theorem 1 gives
\[
\alpha_2=3|V|+4G_1+G_2=3|V|-4\sum_v x^{d_v}+\Bigl(\sum_v x^{d_v}\Bigr)^2-2q_2.
\]
Expanding the square and cancelling the pairs with \(W_{uv}=0\) leaves only genuine edges. The surviving pair contribution is \(2x^{d_u+d_v}-2x^{E_e}=-2x^{E_e}(1-x^{2w_e})\) after the global \(-2q_2\) is included, and rearranging produces the displayed formula. Direct expansion of \(\sum_v(1-x^{d_v})^2+2(\sum_v(1-x^{d_v})-\sum_e x^{E_e}(1-x^{2w_e}))\) gives the same polynomial. \(\square\)

*Proof of the coefficient formula.* Since \(1-x^d=(1-x)g(d)\), the bracket equals \((1-x)Q_2\). Evaluation at \(x=1\) gives \(\sum_v d_v- \sum_e 2w_e=0\), so the sum of the coefficients of \(Q_2\) vanishes and \(1-x\) divides \(Q_2\). The coefficient of \(x^j\) in \(Q_2\) is
\[
\#\{v:d_v>j\}-\#\{e:E_e\le j\le E_e+2w_e-1\}.
\]
Summing from \(j=0\) to \(j=k\) counts, for each vertex, \(\min(m,d_v)\) ones, and for each edge the number of integers of \(\{E_e,\ldots,E_e+2w_e-1\}\) that lie in \(\{0,\ldots,m-1\}\). That number equals \(\max(0,\min(m,d_u+d_v)-E_e)\) because \(E_e\ge 0\). \(\square\)

*Proof that the coefficient is nonnegative.* Isolated vertices contribute \(0\) on both sides. For every vertex of positive degree,
\[
\min(m,d_v)=\sum_{e\ni v}\frac{w_e}{d_v}\min(m,d_v),
\]
because the weights at \(v\) sum to \(d_v\). Reindexing by edges,
\[
\sum_v\min(m,d_v)=\sum_e L_e,\qquad
L_e=\frac{w_e}{d_u}\min(m,d_u)+\frac{w_e}{d_v}\min(m,d_v).
\]
It is enough to show \(L_e\ge R_e\) for each edge, where \(R_e=\max(0,\min(m,d_u+d_v)-E_e)\). Both \(d_u\) and \(d_v\) are at least \(w_e\). Write \(w=w_e\), \(D=d_u+d_v\), and \(E=D-2w\).

If \(m\ge d_u\) and \(m\ge d_v\), then \(L_e=2w\). Also \(R_e\le 2w\), because \(\min(m,D)-E\le D-E=2w\).

If \(m\ge d_u\) and \(m<d_v\), then \(L_e=w+mw/d_v\). Here \(\min(m,D)=m\), so the positive part of \(R_e\) is \(\max(0,m-E)\). The comparison against \(0\) is immediate. Against \(m-E\),
\begin{align*}
L_e-(m-E)
&=w+\frac{mw}{d_v}-m+d_u+d_v-2w\\
&=\frac{(d_v-w)(d_v-m)}{d_v}+d_u\ge 0,
\end{align*}
where the last step uses \(d_v>m\) and \(d_v\ge w\). The symmetric case \(m\ge d_v\) and \(m<d_u\) is identical.

If \(m<d_u\) and \(m<d_v\), and if \(m\le E\), then \(R_e=0\le L_e\). If \(m>E\), the two inequalities \(m<d_u\) and \(m>d_u+d_v-2w\) force \(d_v<2w\). The same argument forces \(d_u<2w\). Set \(a=d_u-w\) and \(b=d_v-w\). Then \(0\le a\le w-1\) and \(0\le b\le w-1\). A direct substitution yields
\[
L_e-R_e=\frac{m(w^2-ab)}{(a+w)(b+w)}+a+b.
\]
The numerator factor \(w^2-ab\) is at least \(w^2-(w-1)^2=2w-1\ge 1\). Thus \(L_e\ge R_e\).

Every case has been covered. Therefore \([x^k]R=\sum_e(L_e-R_e)\ge 0\). The left side is an integer, so the inequality of rationals is an inequality of integers. For all large \(m\), both sides of the coefficient formula equal \(\sum_v d_v\), hence \([x^k]R=0\) for all large \(k\). So \(R\in\mathbb{Z}_{\ge 0}[x]\). Each \(g(d_v)^2\) lies in \(\mathbb{Z}_{\ge 0}[x]\), and \(\mathrm{Pal}_2^G=\sum_v g(d_v)^2+2R\). \(\square\)

The formula is applied only after parallel edges have been merged. Two distinct records between the same pair, with weights \(w_1\) and \(w_2\), do not reproduce the single term of weight \(w_1+w_2\).

## 6. Every order, on components of size at most 3

**Theorem 5.** Suppose every connected component \(C\) of \(G\) has \(|V(C)|\le 3\). Then for every \(n\ge 1\),
\[
\mathrm{Pal}_n^G=\sum_C\bigl(\mathrm{Pal}_1^C\bigr)^n\in\mathbb{Z}_{\ge 0}[x].
\]
In particular this covers every ferromagnetic graph on at most three vertices, every disjoint union of edges, and every disjoint union of triangles and two-edge paths.

*Proof.* Vertex-disjoint union multiplies \(Q\) and adds \(\varphi\), so \(\alpha_n\) and \(\mathrm{Pal}_n\) are additive over connected components. Isolated vertices contribute the factor \(1+t\) to \(Q\) and the same factor to \((1+t)^{|V|}\), hence contribute \(0\).

Now fix a component on at most three vertices. For every edge set \(A\) inside that component, Lemma 1 gives \(\deg_u\pi_A\le 1\), because every component of \(A\) has at most three vertices. Therefore \(E_C=1-\beta_1 u\) exactly. The exponential generating function of a linear polynomial forces \(\alpha_n=\beta_1^n\). Since \(\alpha_1=\beta_1=(1-x)\mathrm{Pal}_1^C\), one gets \(\mathrm{Pal}_n^C=(\mathrm{Pal}_1^C)^n\). Theorem 3 puts \(\mathrm{Pal}_1^C\in\mathbb{Z}_{\ge 0}[x]\), and \(\mathbb{Z}_{\ge 0}[x]\) is closed under multiplication and addition. \(\square\)

The same degree count shows that the pure-power conclusion uses \(|V(C)|\le 3\) in an essential way: every connected graph on four or more vertices contains an edge set \(A\) with \(\deg_u\pi_A\ge 2\). A tree on four vertices is either the star \(K_{1,3}\), whose full edge set has degree \(\lfloor 4/2\rfloor=2\), or the path on four vertices, with the same degree. Positivity on those graphs is not implied by Theorem 5. It remains a conjecture for \(n\ge 3\).

The star \(K_{1,3}\) is the smallest illustration that \(E_G\) can have a genuine \(u^2\) term while \(\mathrm{Pal}_n\) stays nonnegative on the computed range: \(\beta_2/(1-x)^2=2-2x\), and
\begin{align*}
\mathrm{Pal}_1&=4+x+x^2,\\
\mathrm{Pal}_2&=12+12x+9x^2+2x^3+x^4,\\
\mathrm{Pal}_3&=40+66x+60x^2+31x^3+15x^4+3x^5+x^6,\\
\mathrm{Pal}_4&=136+304x+352x^2+264x^3+153x^4+60x^5+22x^6+4x^7+x^8.
\end{align*}
These four polynomials were recomputed from the subset recurrence. All coefficients are positive. That is evidence, not the missing general argument.

## 7. Additivity, one edge, and the constant term

**Theorem 6.** \(\mathrm{Pal}_n^{G\sqcup H}=\mathrm{Pal}_n^G+\mathrm{Pal}_n^H\). The edgeless graph has \(\mathrm{Pal}_n=0\). A single edge of weight \(w\) has
\[
\mathrm{Pal}_n=\Bigl(2\frac{1-x^w}{1-x}\Bigr)^n.
\]

*Proof.* The first two statements were proved inside Theorem 5. For one edge, \(Q=1+2tx^w+t^2\), so \(E=1-2u(1-x^w)\). Thus \(\beta_1=2(1-x^w)\) and \(\beta_j=0\) for \(j\ge 2\), hence \(\alpha_n=\beta_1^n\) and the displayed formula follows. \(\square\)

**Theorem 7.** Let \(G\) be connected, with \(N=|V|\ge 2\), and let \(1\le n<N\). Then the constant term of \(\mathrm{Pal}_n^G\) is \(N\binom{2n-1}{n-1}\). At order \(n=N\) the constant term is \(N\bigl(\binom{2N-1}{N-1}-1\bigr)\).

*Proof.* At \(x=0\), every nonempty proper subset has positive cut weight, so \(Q(t,0)=1+t^N\). Then
\[
\log Q(t,0)=\sum_{j\ge 1}(-1)^{j+1}\frac{t^{jN}}{j}.
\]
Comparing with \(\log Q=-\sum G_m t^m/m\) gives \(G_m(0)=0\) unless \(N\) divides \(m\), and \(G_{jN}(0)=N(-1)^j\). For \(n<N\) every \(G_m(0)\) with \(1\le m\le n\) vanishes, so Theorem 1 yields \(\alpha_n(0)=N\binom{2n-1}{n-1}\). Division by \((1-x)^n=1+O(x)\) preserves the constant term. At \(n=N\) the extra summand is \(G_N(0)=-N\). \(\square\)

The complete graph \(K_4\) has constant terms \(4,12,40,136\) at orders \(1,2,3,4\), in agreement with \(4\binom{2n-1}{n-1}\) for \(n<4\) and with \(4(35-1)=136\) at \(n=4\). The full polynomials through order 4 are
\begin{align*}
\mathrm{Pal}_1&=4+4x+4x^2,\\
\mathrm{Pal}_2&=12+24x+36x^2+32x^3+16x^4,\\
\mathrm{Pal}_3&=40+120x+240x^2+328x^3+312x^4+192x^5+64x^6,\\
\mathrm{Pal}_4&=136+544x+1360x^2+2400x^3+3144x^4+3072x^5+2176x^6+1024x^7+256x^8.
\end{align*}
Orders \(2,3,4\) are not palindromes. Vertex-transitivity does not imply palindromicity past order 1. The cycle \(C_5\) happened to be palindromic through order 4 in the same computation. That is not promoted to a theorem.

## 8. The infinite chain

**Theorem 8.** On the infinite one-dimensional Ising chain, with \(y=e^{-4K}\) and per-site pressure normalized as in Section 1, the quotient in the variable \(\xi=(1-y)/(4\cosh^2 h)\) is the constant
\[
\mathrm{Pal}_n^{1\mathrm{D}}=\binom{2n-1}{n-1}.
\]

*Proof.* The transfer matrix with weight \(\exp(K\sigma\sigma'+h\sigma)\) has largest eigenvalue
\[
\lambda_+=e^K\Bigl(\cosh h+\sqrt{\sinh^2 h+y}\Bigr).
\]
The per-site pressure is \(\psi=K+\log(\cosh h+\sqrt{\sinh^2 h+y})\). At \(y=1\) one has \(\psi=\log(2\cosh h)\). The gap against that endpoint is
\[
\Delta=\log(2\cosh h)+K-\psi=-\log\Biggl(\frac{\cosh h+\sqrt{\sinh^2 h+y}}{2\cosh h}\Biggr).
\]
The identity
\[
\frac{\sinh^2 h+y}{\cosh^2 h}=1-\frac{1-y}{\cosh^2 h}
\]
rewrites the argument of the logarithm as \((1+\sqrt{1-4\xi})/2\), where \(\xi=(1-y)/(4\cosh^2 h)\). The fugacity check \(t=e^{-2h}\) gives \(t/(1+t)^2=1/(4\cosh^2 h)\), so this \(\xi\) is \((1-y)t/(1+t)^2\).

The series claimed for the gap is \(g(\xi)=\sum_{n\ge 1}\binom{2n-1}{n-1}\xi^n/n\). Using \(\binom{2n}{n}=2\binom{2n-1}{n-1}\) and \(\sum_{n\ge 0}\binom{2n}{n}z^n=(1-4z)^{-1/2}\),
\[
g'(z)=\frac{1}{2z}\Bigl((1-4z)^{-1/2}-1\Bigr).
\]
The substitution \(u=\sqrt{1-4z}\) integrates this derivative to \(-\log((1+\sqrt{1-4z})/2)\), with the constant fixed by \(g(0)=0\). Therefore \(\Delta=\sum_n\binom{2n-1}{n-1}\xi^n/n\). By the per-site normalization, the coefficient of \(\xi^n/n\) is \(\mathrm{Pal}_n^{1\mathrm{D}}\). \(\square\)

## 8a. Finite unit cycles

**Theorem 10.** Let \(C_N\) be the cycle of length \(N\ge 3\) with every weight equal to \(1\), and write \(c_n=\binom{2n-1}{n-1}\). Then
\[
\mathrm{Pal}_n^{C_N}=
\begin{cases}
N\, c_n\,(1+x)^n & \text{if }1\le n<N,\\
N\,(c_n-1)\,(1+x)^n & \text{if }n=N.
\end{cases}
\]
For \(n>N\) the same shape is false. The triangle has \(\mathrm{Pal}_4=81(1+x)^4\), while \(3\,c_4\,(1+x)^4=105(1+x)^4\).

*Proof.* Order the vertices of the cycle and let the transfer matrix in the subset basis (out of \(S\), in \(S\)) be
\[
T=\begin{pmatrix}1& tx\\ x& t\end{pmatrix}.
\]
An edge between equal states contributes \(1\), and an edge between different states contributes \(x\). The factor \(t\) is attached to the target vertex when that vertex lies in \(S\). Then \(Q=\mathrm{Tr}(T^N)\). The eigenvalues satisfy \(\lambda_++\lambda_-=1+t\) and \(\lambda_+\lambda_-=t(1-x^2)\), so
\[
\lambda_+=\frac{(1+t)+\sqrt{(1+t)^2-4t(1-x^2)}}{2},
\]
taking the branch \(\lambda_+=1+O(t)\) in \(\mathbb{Q}[x][[t]]\). Hence
\[
\varphi=N\log(1+t)-\log(\lambda_+^N+\lambda_-^N)
=N\bigl(\log(1+t)-\log\lambda_+\bigr)-\log\bigl(1+(\lambda_-/\lambda_+)^N\bigr).
\]
Set \(u=t/(1+t)^2\) and \(\xi=(1-x^2)u\). The discriminant identity
\[
\frac{(1+t)^2-4t(1-x^2)}{(1+t)^2}=1-4\xi
\]
gives \(\lambda_+/(1+t)=\bigl(1+\sqrt{1-4\xi}\bigr)/2\). Theorem 8, rewritten in the variable \(\xi\), says
\[
\log(1+t)-\log\lambda_+=\Delta:=\sum_{n\ge 1}c_n\frac{\xi^n}{n}.
\]
The product of the roots gives \(\lambda_-/\lambda_+=\xi\exp(2\Delta)\), because
\[
\frac{t(1-x^2)}{\lambda_+^2}=\frac{\xi}{\bigl(\lambda_+/(1+t)\bigr)^2}=\xi\exp(2\Delta).
\]
Therefore \((\lambda_-/\lambda_+)^N=\xi^N\exp(2N\Delta)\). Since \(\Delta\in\xi\,\mathbb{Q}[[\xi]]\), the exponential is \(1+O(\xi)\) and
\[
(\lambda_-/\lambda_+)^N=\xi^N+O(\xi^{N+1}).
\]
The square of this series starts at \(\xi^{2N}\). For \(N\ge 1\) one has \(2N\ge N+1\), so
\[
\log\bigl(1+(\lambda_-/\lambda_+)^N\bigr)=\xi^N+O(\xi^{N+1}).
\]
Thus \(\varphi=N\Delta-\xi^N+O(\xi^{N+1})\).

The constant term of \(1-x^2\) is \(1\), so multiplication by \((1-x^2)^k\) preserves \(u\)-valuation. Substituting \(\xi=(1-x^2)u\) yields
\[
N\Delta=\sum_{n\ge 1}N c_n(1-x^2)^n\frac{u^n}{n},
\]
and the error \(-\xi^N\) contributes exactly \(-(1-x^2)^N u^N\) at order \(u^N\). Comparing with \(\varphi=\sum_n\alpha_n u^n/n\) gives
\[
\alpha_n=N c_n(1-x^2)^n\quad(1\le n<N),
\]
\[
\alpha_N=\bigl(N c_N-N\bigr)(1-x^2)^N.
\]
Division by \((1-x)^n\) replaces \((1-x^2)^n\) with \((1+x)^n\). \(\square\)

The identity was recomputed from the subset recurrence on \(C_3,\ldots,C_8\) for every order \(n\le\min(6,N)\), including the diagonal \(n=N\) for \(N\le 6\). Every coefficient matched Theorem 10.

A bridge is not a disjoint union. Two disjoint unit edges have \(\mathrm{Pal}_1=4\). The path on those two edges has \(\mathrm{Pal}_1=3+x\). Additivity uses the product of the subset polynomials, which holds only when no edge runs between the pieces.

## 8b. Leading coefficient when the total weight is small

**Theorem 11.** Let \(G\) have at least one edge, maximum degree \(d\), exactly \(m\ge 1\) vertices of degree \(d\), and total weight \(W=\sum_e w_e\). If \(W<2d\), then for every \(n\ge 1\) the polynomial \(\mathrm{Pal}_n^G\) has degree \(n(d-1)\) and leading coefficient \(m^n\).

In particular, every star with at least two edges has a unique vertex of maximum degree, namely the center, and \(W\) equals that degree. Hence \(W<2d\) and the leading coefficient is \(1\) at every order. The unit star on four vertices therefore satisfies
\[
[x^{2n}]\mathrm{Pal}_n=1\qquad(n\ge 1).
\]
Its order-3 polynomial \(40+66x+60x^2+31x^3+15x^4+3x^5+x^6\) ends with that proved coefficient. The same holds at orders \(4,5,6\), where the computed minimum is also \(1\).

*Proof.* As in Section 3, \(\beta_1=\sum_v(1-x^{d_v})\) has degree \(d\) and leading coefficient \(-m\). For \(j\ge 1\), every summand of \(\beta_j\) is an integer multiple of \(\prod_{e\in A}\gamma_e\) with \(\gamma_e=1-x^{w_e}\). That product has degree \(\sum_{e\in A}w_e\le W\), so \(\deg\beta_j\le W\).

Claim: \(\alpha_n\) has degree \(nd\) and leading coefficient \((-m)^n\). For \(n=1\), \(\alpha_1=\beta_1\). Assume the claim through order \(n-1\), and take \(n\ge 2\). Lemma 2 writes
\[
\alpha_n=\beta_1\alpha_{n-1}+\sum_{j=2}^{n-1}(-1)^{j+1}\beta_j\alpha_{n-j}+(-1)^{n+1}n\beta_n.
\]
The first summand has degree \(d+(n-1)d=nd\) and leading coefficient \((-m)(-m)^{n-1}=(-m)^n\). For \(j\ge 2\),
\[
\deg(\beta_j\alpha_{n-j})\le W+(n-j)d\le (2d-1)+(n-j)d=nd-(j-2)d-1\le nd-1,
\]
and \(\deg\beta_n\le W\le 2d-1<nd\). No other summand reaches degree \(nd\).

Now \((1-x)^n\) has degree \(n\) and leading coefficient \((-1)^n\). Therefore \(\mathrm{Pal}_n=\alpha_n/(1-x)^n\) has degree \(nd-n=n(d-1)\) and leading coefficient \((-m)^n/(-1)^n=m^n\). \(\square\)

The hypothesis is sharp enough to exclude a disjoint union of two unit edges: there \(W=2=2d\), and \(\mathrm{Pal}_n=2^{n+1}\), whereas \(m^n=4^n\). On \(C_4\) one has \(W=2d\), and the order-2 leading coefficient is \(12\), not \(4^2\). Both lie outside the hypothesis. The unit path on four vertices has \(W=3\), \(d=2\), \(m=2\), so the theorem applies and the leading coefficient is \(2^n\). Its order-3 polynomial is \(40+60x+36x^2+8x^3\), and \(8=2^3\).

The leading \(1\) on the four-vertex star is the value to record as the minimum in the open region (a component on at least four vertices, order at least \(3\)). It is an integer coefficient that the polynomial actually has, so no smaller positive integer is available, and the deep enumeration's smallest coefficient on that region is this \(1\). The negative values of \(e_2/(1-x)^2\), including \(-2\) on the unit star and \(-400\) on leaf weights \((200,200,200)\), sit in a different polynomial. They do not change the leading coefficient of \(\mathrm{Pal}_n\).

## 9. The algebraic lemma behind the moment bound

**Theorem 9.** For every integer \(n\ge 1\),
\[
\sum_{k=0}^{n-1}(k+1)\lambda^k=\frac{1-(n+1)\lambda^n+n\lambda^{n+1}}{(1-\lambda)^2}
\]
as rational functions, or equivalently
\[
1-(n+1)\lambda^n+n\lambda^{n+1}=(1-\lambda)^2\sum_{k=0}^{n-1}(k+1)\lambda^k.
\]
For every real \(\lambda\in[0,1]\) the right-hand side is nonnegative, hence
\[
(n+1)\lambda^n\Bigl(1-\frac{n}{n+1}\lambda\Bigr)\le 1.
\]

*Proof.* Let \(S=\sum_{k=0}^{n-1}(k+1)\lambda^k\). Then
\begin{align*}
(1-\lambda)S
&=1+\sum_{k=1}^{n-1}\lambda^k-n\lambda^n
=\frac{1-\lambda^n}{1-\lambda}-n\lambda^n.
\end{align*}
Clearing the remaining denominator,
\[
(1-\lambda)^2 S=1-\lambda^n-n\lambda^n(1-\lambda)=1-(n+1)\lambda^n+n\lambda^{n+1}.
\]
On \([0,1]\) every factor \((k+1)\lambda^k\) and the prefactor \((1-\lambda)^2\) is nonnegative. The bound is the rearrangement \(1\ge (n+1)\lambda^n-n\lambda^{n+1}\). \(\square\)

The polynomial identity was expanded and compared as an element of \(\mathbb{Z}[\lambda]\) for every \(n\) from 1 through 30. All thirty differences were the zero polynomial.

In arXiv:2612.31314v1 the moments are \(m_n(y)=2((1-y)/4)^n\mathrm{Pal}_n(y)\), and the text invokes \(0\le m_n\le 1/\sqrt{n+1}\). The input to that estimate is the Lee-Yang circle theorem: for ferromagnetic couplings and \(x\in(0,1)\), the zeros of \(Q\) lie on \(|t|=1\), so the normalized moments are moments of a probability measure on \([0,1]\) and in particular satisfy a bound of absolute value at most 1. Theorem 9 is the elementary comparison that turns a bound of that shape into the printed factor \(1/\sqrt{n+1}\) inside the paper's argument. The circle theorem itself is Lee and Yang, Phys. Rev. 87 (1952). It is not re-proved here. Coefficientwise positivity of \(\mathrm{Pal}_n\) is not an input.

Pointwise, the same circle theorem yields \(\mathrm{Pal}_n^G(x)\ge 0\) as a real number for each fixed \(x\in[0,1]\). That statement is strictly weaker than \(\mathrm{Pal}_n^G\in\mathbb{Z}_{\ge 0}[x]\). The star calculation \(\beta_2/(1-x)^2=2-2x\) is a polynomial that is nonnegative on \([0,1]\) and still has a negative coefficient.

## 10. Mechanisms that stop short of coefficient positivity

The following standard inputs were tested against the coefficient statement and do not yield it.

- The Lee-Yang circle theorem, Asano contraction, and the Grace-Walsh-Szegő coincidence theorem preserve zeros on the unit circle. They prove the pointwise bound of Section 9.
- The Griffiths-Kelly-Sherman inequalities say that ferromagnetic spin correlations are nonnegative. The GHS inequality controls the sign of a third field derivative. Both speak about expectations at fixed \(x\), not about the coefficients of \(\mathrm{Pal}_n\) in \(x\).
- The random-current representation and the switching lemma likewise produce correlation identities. They were not converted into a positive weight for \([x^k]\mathrm{Pal}_n\).
- The Ursell expansion of \(\log Q\) is supported on connected clusters, because a Bernoulli cut factors across vertex-disjoint edge sets. The Ursell signs alternate. Alternation is compatible with Theorem 2 and is the obstruction to reading nonnegativity off the recursion.
- Planar Temperley-Lieb smoothings of the \(2\times 3\) and \(3\times 3\) grid traces equal the Kirchhoff cofactors \(15\) and \(192\). The corresponding \(45^\circ\) crossing counts are the Martin values \(16\) and \(240\). The two pairs differ, so the crossing enumeration is not the spanning-tree enumeration. Neither integer is a coefficient of \(\mathrm{Pal}_n^G\). The comparison does not supply a sign for those coefficients.
- Multi-edge allocation is Theorem 4. The same bookkeeping at order 3 produces a remainder polynomial whose nonnegativity is not proved in this note. No partial formula is asserted.

A positive combinatorial representation is known in three regimes only.

1. Order 1: \([x^k]\mathrm{Pal}_1\) counts vertices of degree greater than \(k\).
2. Order 2: \([x^k]\mathrm{Pal}_2\) is the integer produced by the allocation in Theorem 4.
3. Components of size at most 3: \(\mathrm{Pal}_n\) is an explicit sum of \(n\)th powers of order-1 polynomials.

There is no proved representation of \([x^k]\mathrm{Pal}_n\) as a weighted count of subgraphs, currents, or walks for general \(n\). The identity
\[
|V|\log(1+t)-\log Q_G=\sum_{n\ge 1}\mathrm{Pal}_n^G(x)\frac{\xi^n}{n},\qquad\xi=(1-x)u,
\]
is an equality of formal series, and it is an equality of numbers for small positive \(t\) when \(x\in(0,1)\). Lee-Yang already makes each numerical summand nonnegative for \(x\in[0,1]\) and \(\xi>0\). The \(1/\sqrt{N}\) remainder in the cubic paper uses that numerical bound, not coefficientwise positivity. A sign-free Monte Carlo sampler for the coefficients would require the missing positive model. That consequence stays closed.

## 11. Log-concavity, unimodality, palindromes, real roots

Weak log-concavity means \(a_k^2\ge a_{k-1}a_{k+1}\) whenever the three coefficients exist. Strict log-concavity means the inequality is strict.

Proved facts:

- Every regular graph is weakly log-concave at order 1, and every regular graph of degree at least 3 fails strict log-concavity at order 1. This includes every vertex-transitive graph of degree at least 3.
- The stars \(K_{1,3}\) and \(K_{1,4}\) fail weak log-concavity at order 1, with all coefficients still positive.

Computed on the shared definition, and not claimed as theorems:

- \(K_4\), the Petersen graph, the cube \(Q_3\), \(C_5\), and \(C_8\) were weakly log-concave at every order computed (\(n\le 4\) for \(K_4\) and \(C_5\), \(n\le 3\) for the others). For \(n\ge 2\) on this list the inequalities were strict. The oracle verify run reports 0 weak-log-concavity failures on 396 vertex-transitive polynomials, of which 56 are the flat order-1 ties, and 330 have \(n\ge 2\).
- Unimodality fails on a ferromagnetic tree. For \(K_{1,4}\),
  \[
  \mathrm{Pal}_2=15+14x+17x^2+12x^3+3x^4+2x^5+x^6.
  \]
  The coefficients fall from 15 to 14 and then rise to 17. The log-concavity defect at the second place is \(14^2-15\cdot 17=-59\). This polynomial was produced by an independent subset enumeration and matches the oracle.
- Real-rootedness fails. \(K_4\) has \(\mathrm{Pal}_1=4(1+x+x^2)\), and \(1+x+x^2\) has discriminant \(-3\).
- An external computation reports that one 12-vertex, 16-edge Chakana graph has a palindromic and strictly log-concave quotient at order 12. That polynomial was not recomputed here. One graph does not prove a general vertex-transitive statement.

## 12. Signed weights

The ferromagnetic hypothesis is used where \(1-x^{w_e}\) must lie in \((1-x)\mathbb{Z}[x]\) and where the allocation uses \(w_e>0\). For arbitrary integer weights the subset series is Laurent. On at most three vertices the degree bound of Lemma 1 still kills every \(u^2\) term, so \(\mathrm{Pal}_n=(\mathrm{Pal}_1)^n\) continues to hold in the Laurent ring. Signs then follow the sign of that power. They do not obey a one-line rule "a negative weight produces a negative coefficient."

Exact Laurent polynomials:

- One edge of weight \(-1\): \(\mathrm{Pal}_n=(-2x^{-1})^n\). Orders 1 and 3 are negative. Order 2 is the positive monomial \(4x^{-2}\).
- Triangle of weights \((1,1,-1)\): \(\mathrm{Pal}_n=(1+x)^n\) through the orders imposed by Theorem 5. Every coefficient is nonnegative.
- Triangle of weights \((1,-1,-1)\): \(\mathrm{Pal}_1=-x^{-2}-x^{-1}\), so the square \(x^{-4}(1+x)^2\) is nonnegative and the cube is nonpositive.
- Triangle of weights \((1,1,-3)\): order 1 has coefficients \((-2,-2,1,1)\) on degrees \(-2,-1,0,1\). Order 2 has a negative coefficient and an internal zero.
- Triangle of weights \((-1,-1,-1)\): \(\mathrm{Pal}_1=-3x^{-2}-3x^{-1}\). Order 2 has coefficients \((9,18,9)\). Order 3 is nonpositive.
- The ferromagnetic triangle \((1,1,1)\) has \(\mathrm{Pal}_n=(3+3x)^n\).

## 13. What was enumerated

Two independent implementations of Theorem 1 were compared.

The first, written for this note, evaluates the subset recurrence in integer arithmetic. It covers:

- all \(9^3=729\) weight patterns on three vertices with weights in \(\{0,1,\ldots,8\}\), orders \(1\) through \(4\);
- all \(64\) simple graphs on four labeled vertices, orders \(1\) through \(4\);
- \(300\) random graphs on \(5\) or \(6\) vertices, edge probability \(0.4\), weights drawn from \(\{1,1,1,1,2,2,3,5,10,20\}\), seed \(493\), orders \(1\) through \(3\);
- a triangle with an edge of weight \(50\) through order \(6\), a path of weights \(1,2,100\), a dumbbell of two triangles joined by a bridge of weight \(9\), \(K_4\) with one edge of weight \(20\), and a broom.

That is \(4093\) polynomials. None has a negative coefficient. The zero polynomial occurs \(11\) times, each time on an edgeless graph. Every graph with at least one edge has minimum coefficient at least \(1\).

The second implementation is the exact oracle distributed with this project. Its verify run reports \(194\) graphs, \(776\) polynomials at orders \(3\) through \(6\), \(0\) negative coefficients, \(0\) internal zero coefficients at those orders, and minimum coefficient \(1\). The minimizing witness is the star on three vertices with edge weights \(1\) and \(50\), at order \(3\). The run also reports \(0\) failures of the unit-circle test on \(204\) evaluations and \(0\) negative coefficients in \(218\) even-degree substitutions of the shape \(\mathrm{Pal}(x)=(1+x)^n P(x^2)\). The SHA-256 digest of that verify transcript is `f675a722c737aecd7281fd777c7730f0ad14b1aea069ba16f3e3525894df49df`.

Agreements between the two implementations and the earlier nonnegativity probe:

- \(K_4\) at order 2 is \(12+24x+36x^2+32x^3+16x^4\), minimum \(12\) at order 3 equals \(40\), and the constant terms of Theorem 7 match.
- The Petersen graph has minimum \(10,30,100\) at orders \(1,2,3\).
- The triangle of weights \((1,1,5)\) has order-2 polynomial
  \[
  9+18x+21x^2+24x^3+28x^4+32x^5+24x^6+16x^7+12x^8+8x^9+4x^{10}.
  \]
  Theorem 5 explains the absence of a negative coefficient at every order on this triangle: the graph has three vertices, so \(\mathrm{Pal}_n=(\mathrm{Pal}_1)^n\).

The same oracle's deep enumeration, rerun by the independent auditor under three interpreters with identical transcripts, reports \(6931\) graphs, \(6832\) unique, \(6925\) with at least one edge, and \(26860\) polynomials of order at least \(3\). Negative coefficients: \(0\). Internal zero coefficients at those orders: \(0\). The minimum coefficient on a graph with an edge is \(1\). One minimizing witness is the path on three vertices with unit weights, whose polynomials are
\[
\mathrm{Pal}_1=3+x,\qquad\mathrm{Pal}_2=9+6x+x^2,\qquad\mathrm{Pal}_3=27+27x+9x^2+x^3.
\]
Theorem 5 forces these values: the path has three vertices and \(\mathrm{Pal}_1=3+x\), so \(\mathrm{Pal}_3=(3+x)^3\). The coefficient \(1\) is the leading term of that cube. It is a value a correct proof must return, not a near-counterexample. The verify-mode witness, the three-vertex star with weights \(1\) and \(50\), is in the same class. Its center is the unique vertex of maximum degree, so \((\mathrm{Pal}_1)^3\) has leading coefficient \(1\).

The deep set contains every simple graph on at most five vertices, every weight in \(\{0,1,2,5\}\) on four vertices, \(432\) Prüfer trees on six vertices through order \(4\), and \(1200\) seeded graphs on \(4\) to \(9\) vertices. The deep transcript body has SHA-256 `3d9986dc11aafb6b85c420ce6bcb5d10d95d66e1b18a619fd5d22b38333e6064`.

Edge allocation is not proved at order \(3\). Newton's formula \(\alpha_3=\beta_1^3-3\beta_1\beta_2+3\beta_3\) still contains the quotient \(\beta_2/(1-x)^2\), which on \(K_{1,3}\) equals \(2-2x\). The logarithm cancels that negative coefficient on every computed graph, including \(K_{1,3}\) through order \(4\), and no identity in this note shows the cancellation for a component on four or more vertices. The open place is that component, at order \(3\).

## 14. Prior expansion, and the grade of the conjecture

Moussa, Ann. Inst. H. Poincaré Sect. A 38 (1983), equations (29), (43), and (46), is the lattice expansion identified with \(\mathrm{Pal}_n\) by equation (B.1) of arXiv:2612.31314v1. Those equations record positive integer coefficients for the usual lattices. They are prior art for that observation. They are not a counterexample: nothing in them exhibits a negative ferromagnetic coefficient. They are not a theorem about every finite weighted graph.

Bessis, Drouffe, and Moussa, J. Phys. A 9 (1976) 2105, tabulate the same positivity for an expansion in \(1-\tanh^2(\beta H)\). That paper likewise does not treat an arbitrary finite weighted graph.

An independent probe by subset expansion, covering the Petersen graph through order 4, the \(3\times 3\) torus through order 4, the wheel on six vertices through order 8, a weighted \(K_4\) through order 10, a weight-9 bridge through order 8, triangle weights \((1,2,7)\) through order 12, \(K_{3,3}\) plus a chord through order 6, and a 7-vertex circulant through order 5, found every coefficient to be an integer at least \(1\). The same probe matched the triangle \((1,1,5)\) at order 2 with the polynomial in Section 13, and it did not adopt the order-2 allocation as a proof. Theorem 4 is that missing proof. The probe is consistent with Theorems 2 through 5 and does not promote the open case.

Pointwise nonnegativity on \([0,1]\) is the content of the representation \(\mathrm{Pal}_n^G(x)=(1-x)^{-n}\sum_j r_j(x)^n\) with \(r_j(x)=4\cos^2(\theta_j(x)/2)\in[0,4]\) coming from the Lee-Yang circle theorem. The polynomial \((1-x)^2\) is nonnegative on that interval and has a negative coefficient, so the pointwise bound does not imply \([x^k]\mathrm{Pal}_n^G\ge 0\). The elementary symmetric route is blocked on the same examples: \(e_2/(1-x)^2=\beta_2/(1-x)^2\) equals \(2-2x\) on \(K_{1,3}\). A proof at order \(3\) or higher has to use the connected logarithm, not the nonnegativity of \(e_m/(1-x)^m\).

Grade, aligned with the independent recomputation of the proofs in this note:

- N0. The order-1 counting formula once the transform is fixed. The order-1 ties on regular graphs of degree at least \(3\). Theorem 9. The one-dimensional binomial, Theorem 8. Pointwise nonnegativity on \([0,1]\), which is Lee-Yang 1952. The lattice coefficient tables in Moussa 1983.
- N1. Coefficientwise nonnegativity of \(\mathrm{Pal}_2\) for every positive integer weighting, Theorem 4. Coefficientwise nonnegativity at every order when every component has at most three vertices, Theorem 5. Theorem 10, the full polynomial shape of the unit cycle for \(1\le n\le N\), is a finite-ring identity past the constant term. Theorem 11, the leading coefficient \(m^n\) whenever \(W<2d\), includes the leading \(1\) on every star with at least two edges. None of these is the open all-graph claim.
- N2 is not granted. Coefficient signs at order \(3\) and higher, on a component with four or more vertices, are open. No negative coefficient appears in the batteries above. Weak log-concavity for every vertex-transitive graph at order \(2\) and higher had \(0\) failures in those batteries and is unproved. No positive combinatorial model for general \(n\) is proved, so the sign-free sampler stays shut.

A formalization that matches this note may include Theorems 3, 4, 5, 8, 9, 10, and 11, the witness \(\beta_2/(1-x)^2=2-2x\) on \(K_{1,3}\), the non-palindrome \(K_4\) order-2 polynomial, and the \(K_{1,4}\) defect \(-59\). It does not assert nonnegativity for a general graph at order \(3\) or higher. The star coefficients \((4,1,1)\) are the witness that order-1 palindromicity needs a hypothesis on the degrees. The leading coefficient \(1\) of Theorem 11 is not that nonnegativity statement: the elementary quotient on the same star remains \(2-2x\).
