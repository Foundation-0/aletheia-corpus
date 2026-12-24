## Goodman, the marked matroid argument and adjacent branches

### Goodman #1516 · PR [#1749](https://github.com/1337isnot1337/solved-conjectures/pull/1749) · `ee7520d87`

**N0 VERIFIED at the stated scope.** [The linear estimate](https://github.com/1337isnot1337/solved-conjectures/blob/ee7520d8745fc983b4583de884411c17565095a5/results/goodman-multivalent/linear.md) concerns a polynomial of degree at most $p$ composed with a normalized univalent disk map. For $n>p$, the proposed weights multiplying the initial $|b_k|$ are

```math
 C_{p,k}=\frac{2k(n+p)!}{(p+k)!(p-k)!(n-p-1)!(n^2-k^2)}.
```

The PR gives every quadratic index and $n\ge20(p-1)$ in general. Research `b5cc8af12` adds all cubic indices. The analytic inputs include the slit approximation, exterior area, de Branges and its odd square-sum estimate. The audit takes these as dependencies.

* With $H=-f^{-1}(-v)$, the transport of $1/H$ has Laurent lead $v^{-1}$, whose derivative supplies the positive forcing for $Q=1-v/H$. The constant differentiates to zero. This leaves nonnegative weights after bounding phases, so removing $a_2 D_{p-1,k}$ from $D_{p,k}=[v^p]H^k$ retains the exact Koebe bound. Absolute values before that subtraction lose the cancellation. The remaining determinant reduces two degrees at a time. At Koebe the two adjacent factorial weights telescope.
* In [the quadratic calculation](https://github.com/1337isnot1337/solved-conjectures/blob/ee7520d8745fc983b4583de884411c17565095a5/results/goodman-multivalent/quadratic.md), the sign of the reciprocal square root follows from differentiating in decreasing radius parameter. The moving pole is outside the image by the omitted ray for $s\le r$. The argument change has magnitude $2\arctan(2u|\sin\theta|/(1-u^2))<\pi$, since the unsquared Cayley transform has positive real part. At $n=5$ the part-three contribution is paid from the part-two slack, at six the central pair occurs once. Re-expanding the cube gives precisely the third difference. At the cubic endpoint $n=6$ the extra triples raise the budget to $8361/128$, and omitting that slack would fail this comparison. The first-column recursion `86f2dc9d5` preserves signs because the two exponents differ by $2j-2$. It requires the smaller degrees at every relevant index.
* The reverse count on ordered compositions is symmetric only after summing. Each adjacent merge samples two slots with mean sum $2n/p$, including repeated parts. Even the displayed PR proof allows $n(p+2)\ge20p(p-1)$, whose threshold increases with $p$. No conclusion here extends to arbitrary $p$-valent analytic functions.

**N1 STRENGTHENED · review candidate.** The same sharp weights hold by this argument at

```math
 (2p+3)n\ge 30p(p-1),
 \qquad\text{in particular at }n\ge15(p-1),\qquad n>p\ge2.
```

This improves the range relative to the audited branch. Priority and external review are unestablished.

**Draft for #1749.** The largest loss I found was replacing every higher coefficient of $P_r$ by two in the moving-pole estimate. Keep the actual radial growth bound already used in quadratic (6). With $u=|w_r(z)|, |z|=\rho, M=\rho/(1-\rho)^2$ and $P_r=(1-w_r)/(1+\lambda_r w_r)$,

```math
 |P_r|^2\le\frac{1+u}{1-u}\Re\frac{1-\lambda_r w_r}{1+\lambda_r w_r}
 \le \sqrt{1+4rM}\Re\frac{1-\lambda_r w_r}{1+\lambda_r w_r}.
```

The first bound uses $|1-w_r|\le1+u$, the second uses $u/(1-u)^2\le rM$. The real part has circle mean one. Integrating in $r$ bounds the Parseval integral by $I=2(R^2+R+1)/(3(R+1))$ where $R=(1+\rho)/(1-\rho)$. Thus in quadratic (4) one may use

```math
 \widetilde C_N^2=\frac{\rho^{3-2N}I}{8(1-\rho)^2(1-\rho^2)},\qquad
 \rho=\frac{2N-3}{2N+1}.
```

In linear (3) use $\lambda=3/5+53/[5(m-1)]$. Up to $m=8$ this is at least two. For $m\ge9$, keep $W,D,a,L$ as in linear §2 with that new multiplier, set $\epsilon=m^{-2}, c=3+\epsilon, t=\max(1/3,c-2\lambda a)$. For each $j=m,m-1$ use $N=j-1$ and the exact $U,V$ from quadratic §4. Replace the error by

```math
 E_j=2N-1+2\widetilde C_N+2U/\sqrt{2N-1}+\frac{2}{\epsilon N(2N-1)}
       +3\sqrt{N-1}+\sqrt D V .
```

Young's inequality on the phase term costs $\epsilon d_{j-1}$, giving $c$ in place of $31/10$. The pairs with parts 1, 2 and 4 are disjoint for $m\ge9$. It suffices to check $a>0, t\le c, c-t\le2\lambda a, ct-3\le4\lambda a^2, L>t$ and

```math
 E_m+tE_{m-1}+\frac92 t(m-4)\frac{L}{L-t}
 <\lambda\big(W/2+2a(m-2)\big).
```

The exact upper-rounded maximum for $9\le m<160$ is below $0.977746$ of budget at 23. For $m\ge160$, $\lambda a\ge\lambda a^2\ge\lambda-24/(m^2-1)\ge3/5+10/m$, hence $t\le9/5-19/m, ct-3\le12/5, L/(L-t)\le8/5$. Since $I\le R$, the original large-$N$ estimate $2\widetilde C_N\le3m^2/2$ still applies. Use $U\le N^{3/2}, V\le N^{5/2},\sqrt D\le7/m$ to bound both errors by $3m^2/2+4m+2+3\sqrt m+7m^{3/2}\le2.1m^2$. The cost is below $6m^2$, the budget at least $3W/10>6m^2$. The averaged multiplier is now

```math
 \frac{p-1}{n-p+1}\left[\frac35\left(\frac{2n}{p}-1\right)+\frac{53}5\right]\le2
```

precisely at the proposed threshold. Monotonicity of $p(p-1)/(2p+3)$ preserves the induction.

**N1 BUG_FOUND in isolated execution.** The branch's `check_linear.py` imports its sibling by bare name. Under `-I` this fails with `ModuleNotFoundError: check_quadratic`. The documented ordinary invocation differs from the requested isolation mode. With `-O` the upstream bare assertions also disappear. This affects reproducibility under the requested modes. A stand-alone checker with explicit failure branches is in the receipts.

**Stage 1 · N1 exact transfer.** For [math0](https://github.com/Foundation-0/math0/tree/9b958fa95421d51803d5042f02a04b86ce0b68b5), pass the rational radicands, integer root brackets and final rational margins to a second evaluator. Check $v^2q\le10^{12}p<(v+1)^2q$ for each $p/q$ and use the upper endpoint only in monotone positive terms. The algebraic object behind $V^2$ is the convolution cube of $1/(2i-1)$ for $i\ge1$, followed by the squared ramp. The independent oracle uses this to avoid triple enumeration. The same bracketing can test positive dyadic inputs to [point-charges/ia.py](https://github.com/Foundation-0/point-charges/blob/a2fd159bccb24d2922a127ad83f28b9f44e2ceba/ia.py) by squaring its rounded endpoint ratios exactly. The coefficient inequality itself requires a holomorphic univalent map and the slit representation. A three-dimensional inverse-distance field supplies neither.

### Worker 33 · [#336](https://github.com/1337isnot1337/solved-conjectures/issues/336) · `605fba25b`

**N1 BUG_FOUND · draft for the marked-slices proof.** In [simultaneous-marks.md, lines 21–37](https://github.com/1337isnot1337/solved-conjectures/blob/605fba25baf9cab5dfaff447973e2a68705ca0a5/research/stanley-pure-o-sequence/simultaneous-marks.md#L21-L37), $d_T=r_N(U\cup T)-|T|$ is asserted to be at least $r+k-|T|$. That requires $U\cup T$ to span the parent. Consider binary columns $a,b,c,e,d=(1,2,4,1,8)$ in bit notation, $U=\{a,b,c\}$, $S=\{e,d\}$, $r=3,k=1$. Here $r_N(U)=3, r_M(S)=2$. For $T=\{e\}$, $d_T=2<3$. The restriction after contraction has loop $a$ and two coloops, so its generic initial ideal is $(x_1)$ although $X$ is empty. This changes the slice in degree one. The four required divided slices are $1,1,1+t+t^2,1+t$ for the empty, $e$, $d$, and double stratum. If the singleton uses $z_e$ for its necessary generator and the double stratum arbitrarily labels the generator $z_d$, then $z_e^2z_d$ is allowed while its divisor $z_e^2$ is forbidden. This refutes the proposed proof step. It leaves existence with a suitable label open in general.

**N1 VERIFIED repair with a precise hypothesis.** Require $r_N(S)\le k+1$ and keep $r_N(U)\ge r$. This retains every two-mark instance and coincides with the proposed condition if $r>k+1$. Put $K=(N/U)|S, b=r_N(U)-r$. For each independent $T$, $d_T=r+b-\nu_K(T)$, where nullity $\nu_K(T)=|T|-r_K(T)$. Since contracting $U$ lowers the rank on $T$ by at most its rank loss on all $S$ (submodularity),

```math
 \nu_K(T)\le r_N(S)-r_K(S)\le b+1.
```

Only $d_T=r-1$ requires a generator variable beyond $X$. Use the least element in a circuit of $K|T$ for this variable, in one fixed order. A circuit exists since the nullity is $b+1\ge1$. Nested strata both requiring this label have equal nullity, so every added element is a coloop in the larger restriction and the circuit union is unchanged. Thus the labels agree on every inclusion where necessary. This repairs the divisor check and also purity when adding a mark raising $r_N(U\cup T)$, since that extension keeps $d_T$ and the initial ideal unchanged. The original free-variable and Hilbert series arguments now apply. When $r\le k+1<r_N(S)$ the one-extra-variable argument need not apply. For example three basis columns in $U$, two marked parallel copies of different basis columns and two marked new independent columns give $r=3,k=2$ and $d_T=1$ on the two parallel copies.

**N1 concrete transfer and obstruction · [aletheia #96](https://github.com/Foundation-0/aletheia/pull/96) `918fc6d6e`.** Use the rank-five truncation of $AG(6,2)$ before adjoining the coalescing points in the affine Gabidulin construction. The parent rank is seven, $k=2$. Any three distinct marked points are independent, and the other 61 span since affine hyperplanes contain only 32. A fixed independent set of size $j$ has $a_0=64, a_j=64-2^{j-1}$ possible next points for $j>0$. Write $B(j,i)=\prod_{l=0}^{i-1}a_{j+l}/i!$. For $q=|T|$, count independent extensions from $U$ by $f_i=\sum_l(-1)^l\binom{3-q}{l}B(q+l,i-l)$ with $0\le l\le\min(i,3-q)$, then apply $\sum_i f_i t^i(1-t)^{5-q-i}$. The four vectors in increasing degree are

```math
 (1,56,1596,30856,446571,4982432),\quad (1,57,1653,31919,445450),
 \quad(1,58,1681,31300),\quad(1,58,1621).
```

Recombine with weights $\binom3q t^q$ to get $(1,59,1770,35990,547429,6414303)$, independently reproduced from all 64 points. These are independence-complex $h$-vectors. The subsequent 72-point configuration and its dual Chow polynomial use different data. A flag count or real-root test cannot be inferred from the slices.

### Worker 33 · [#1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204) · `e1526be43`

**N1 STRENGTHENED · draft for early witness rows.** The [fourth-moment estimate](https://github.com/1337isnot1337/solved-conjectures/blob/e1526be43a057f95ee27c937f712be8474dd4728/research/erdos-208-squarefree-gaps/early-witness-rows.md) leaves a logarithmic margin. In the same notation take $a=(1+\sqrt{13})/6, L=\log H, Y=H^a L^{1/3}$, and still $k=\lfloor bY/L\rfloor$. The first-order saving in the logarithm becomes $H^a/L^{2/3}$. Specifically

```math
 r/k=2a+2(1/3-a)\log L/L+O(1/L),\qquad
 \log(CkL)=aL+\tfrac13\log L+O(1).
```

The first Hölder base therefore has logarithm $(3a^2-a-1)L/2+(a/2-5/12)\log L+O(1)$. The first coefficient vanishes and the second is negative. The second base is $O(H^{3a-5/2}/L)$. Both vanish. The row primes still satisfy $\sqrt H<Y=o(H)$, so the interval length is at most the row prime, the pool remains disjoint and $4s/3\ge2r$ with $s=4k$. The occupied-bin argument loses at most $H40^k e^{20k}$, absorbed by the vanishing bases. Pair swapping uses $R\asymp Y/L$ rows and $b$ sufficiently small to keep the exponent at least $40k$. The modulus inflation leaves $20-8\log4>0$. Thus at least $m!\exp(-CH^a/L^{2/3})$ starts occur by $M_{\min}(H)\exp(-cH^a/L^{2/3})$. This improves how early a run is guaranteed, with a weaker count of starts at that earlier cutoff. The uniform upper bound on gaps is still open.

### Additional draft notes for branches outside main

* **N1 STRENGTHENED · worker19, 1b7c93161, #1349.** The [quadratic run obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/1b7c93161b34e5ab5e37e12999a94d2b76c878c1/research/erdos-357-distinct-consecutive-sums/quadratic-runs.md) extends to approximants $u+P(j)/D$ for any integer-coefficient polynomial, even of varying degree. All that is used is $h\mid P(j+h)-P(j)$. More generally any integer-valued function with this divisibility works. With fixed $D$ even $C=o(\log\log L)$ works. Indeed put $H=\lfloor L/2\rfloor$, $B=\lceil DN+2DC\rceil$, $y=\min(H,B)^{1/4}$. The count of distinct prime factors up to $y$ has mean $T+o(1)$ on integers up to $HB$, and $2T+O(1)$ on products of independently sampled rectangle coordinates, where $T=\sum_{p\le y}1/p$. Both variances are $O(T)$. To see uniformity, one- and two-prime divisibility frequencies are given by the corresponding reciprocal or product up to $O(1/H+1/B)$ using integer parts and inclusion-exclusion on each coordinate. Summing all errors costs $O(y^2/\min(H,B))$. Split the count at $3T/2$ and use Chebyshev on integers above the threshold and on pairs below it. This gives $O(HB/T)$ products. Each product admits $O_D(C+1)$ differences, while nonpositive factors only give differences at most $2C$. Since $H\le N+1$ for any extant run and $T\asymp\log\log L$, the mark count is $O_D(N(C+1)/\log\log L)=o(N)$. The missing structural implication to long runs is unchanged.
* **N0 VERIFIED locally · worker19, 1b7c93161, #925.** In the spherical graph, $h=57/125$ gives $4h^2/(1-h)-1>0$ with square strictly above $(1-h)/2$. This makes the diamond-tip angular inequality strict. The projected negative threshold has absolute value below $0.86$, and $\sqrt{3.72}+0.02<1.96$. A cone of this diameter has at most $0.98^{k-1}$ of the ball volume. The union over cell subsets costs $\exp(O(401^{k-1}))$, dominated by the tail with exponent of order $-\exp((9.8-\eta)k)$. This controls neighborhoods. Independent sets taking at most one vertex per line remain uncontrolled.
* **N0 VERIFIED at the boundary · worker10, fd340f214, #96 in solved-conjectures.** In [BOUNDARY.md](https://github.com/1337isnot1337/solved-conjectures/blob/fd340f214616aff39bf700acef5dd433242804e4/research/pereira-plosker-trumping/BOUNDARY.md), splitting the derivative tails at $4^k|1-w|=1$ gives a uniform $O(q_j)$ bound from block $j$ on. Each block has unweighted coefficient mass $4/N$, while its integrated sequence has absolute mass at least $1/2$ before multiplying by $q_k$. The dyadic denominator exponent is already tight at $k=1$. With a finite positive multiplier, choosing $m>b$ in the short-delay estimate forces integrability of the original density. The example therefore distinguishes a continuous relative boundary derivative from holomorphic extension. The integer-rounding argument is valid because the added convolution error is bounded by $|A|*r$ and the positive buffer includes this entire sequence. Source interpretation and priority remain separate gates.
* **N0 PARTIAL · worker05, c152af807, #62 and #1560.** In the boundary-chain argument the total area inequality gives $-2<D<1$ from $D<\sum t_j$ and $3\sum t_j<2+D$. The area debt of a bad successor can be assigned to its unique outgoing predecessor edge without charging any predecessor twice. The projection and height argument presupposes the linked exterior-face lemma. Neither residual disk is excluded. In the restricted divisor-sum proof the sieving of prime representatives uses fixed $m$ before taking the limit. The quadratics account for all upward factors only through exponent three. Larger exponents outside the exceptional set reintroduce an uncontrolled upward factor.
* **N0 OBSTRUCTION · worker02, b01590b3a, #47.** The interval sieve controls local prescribed factors. The congruences for $u,\sigma(u)$ give a residue for $s(u)$ when the indicated inverses exist. They give no bound on the multiplicity of lifts. The missing estimate is the weighted sum with $h>qq'X^{-\beta/2}$, needing $o((\log X)^2)$ total. No density claim follows from this draft.
* **N0 VERIFIED for the construction, PARTIAL on external inputs · Grekos [#1724](https://github.com/1337isnot1337/solved-conjectures/pull/1724), issue #1719, 29bc8526f.** In the symmetric construction subtract the last coefficient after enforcing the target sum. A nonzero constant surviving vector needs at least an entire block and leaves at most $h-2$ old terms at length $2h-2$. A balanced pair at deletion can be padded with the marked witness and its opposite. Disjoint fresh supports allow deletions of cardinality below the ambient cardinal without a regularity assumption. In the uniform quotient argument only positive slots can use the new block. Three distinct reduced vectors would sum to at least $3L$ across coordinates, impossible, and the two-vector case has $(d+u)(d+v)\ge2dm$. In the sharp common-term proof the old remainder has size at most $h-p-1$. At $p=h-2$ negating its one element uses $p-1$ positions, just fitting $H=h-1$ after the other two. Smaller odd characteristic can exceed that budget. The asymptotic for translatable semigroups uses earlier upper and one-sided theorems as dependencies. No general exact formula is obtained here.
* **N0 VERIFIED at proof level · Yan–Peng [#1646](https://github.com/1337isnot1337/solved-conjectures/pull/1646), issue #1633, 7691f878c.** The collision term $\binom r2 S_2$ consumes the available loss first. Bounded excess sample size requires the per-vertex link hypothesis to pay for adding light vertices. For large excess, the variance and Markov bounds admit a common sample. In the embedding lemma the four forbidden-choice budgets sum to $3/4$. The factor-of-two falling-factorial loss is valid even after the additional $rK$ deletions and the final neighbor load is $8r\varepsilon=1/8$. The injection coupling preserves every already-true nonneighbor event, giving the required conditioning direction. The sharp scale comes from $(8K)^{r-1}\rho$ with $\rho=O(1/t)$, $K=O(m/t)$. In the extension proof, the second exceptional class would consume more missing links than (1) allows. Reversing one symmetrization deletes both low-degree sets before vertex reinsertion. The limits require fixed $r$, then large $t$, then large host size. The exponent is sharp, the constant and the entire quadratic linear-hypergraph range are separate questions.

**Reproduction.** Run the independent goodman.py in the evidence directory under each requested Python mode. It imports only the standard library. Its integer root enclosures at scale $10^6$ verified 15 quadratic comparisons (largest upper ratio below 0.985179 at five), 117 old linear comparisons (below 0.899349 at 27), 151 improved comparisons, cubic six and seven, and the revised threshold through degree 499. It also checks the binary rank witness, the affine slice recombination, eight dyadic blocks, the spherical constants and the squarefree exponent signs. The three good.*.log outputs agree byte for byte with SHA-256 56c59167e726326d4f3d639816ef4252a2fe7b260940a4522487057491b853e9. The separate goodruns logs reproduce the upstream import failure. These are arithmetic checks alongside the written arguments. They cannot certify analytic approximation theorems, asymptotic estimates or priority.
