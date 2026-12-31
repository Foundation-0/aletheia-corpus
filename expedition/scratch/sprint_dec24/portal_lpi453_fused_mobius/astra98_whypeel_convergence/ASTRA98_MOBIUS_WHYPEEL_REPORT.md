# ASTRA-98 · What the fused Möbius transformer actually computes

**Decision.** Fix the radius identity and the benchmark harness first. The strongest architectural evidence concerns which past tokens compete in softmax. The strongest reusable kernel idea is to stream different histories per head group through one online normalizer. The learned loop has a real contraction theorem, but its stopping signal does not satisfy the theorem's hypothesis.

| Question | Finding | Decisive check |
|---|---|---|
| Is damping exact? | Yes for a frozen field at a specified rapidity. The cap changes the clock. The shipped epsilon also changes the operator. | §§1–4, exact norm defect in §4 |
| What explains the length result? | Decay alone recovers 94.16% of the observed 2048 BPC improvement, or 96.29% of the slope improvement, along one comparison path. | §5, D0/D2/D5 |
| Is 1.44× an isolated kernel win? | The ratio follows from the reported times. The two harnesses do unequal work. | §6, distinct loss and gradient paths |
| Is the compressed cache sufficient? | It beats sharing every head in several tests. Full per-layer KV still wins mean long BPC in both sibling corpora. | §7, separate storage, reads and task quality |
| Is adaptive stopping certified? | A zero query update can coexist with a strictly wrong query state. | §8, two positive attention rows |

### Evidence key and scope

All repository paths below refer to these snapshots. Numerical results are the authors' archived values or arithmetic on them. I inspected source and ran the independent CPU certificate. I did not train a model, execute Triton, profile a GPU or file an issue.

- **F** [fused-mobius-transformer at 352bff0](https://github.com/lianglongwu01/fused-mobius-transformer/tree/352bff0ee5e6f6613c00fd1a0af861699cca95fd). **S** [selective-nope-lastkv at 2fbaa5f](https://github.com/lianglongwu01/selective-nope-lastkv/tree/2fbaa5fbcfe09de827ea9ee1418d4efc17fce78c). **Z** [zero-fixpoint-banach at 339a95a](https://github.com/lianglongwu01/zero-fixpoint-banach/tree/339a95a517a73658b93d0bede4c9949128621b6f). F and S result names below are relative to `results/`.
- [Portal dossier](../MOBIUS_PORTAL_DOSSIER.md) §§2–3 supplies the paper excerpts, caveat and original claims. [DAG](../NESTED_LINKS_DAG.json) `nodes` and `edges` pin F, link the paper and LastKV, identify both siblings and distinguish external enwik8 from bundled Shakespeare. S and Z pins above are from this inspection. I test the transcribed equations as written. A transcription fault remains possible.
- [Interposition](../interpose_hits.json) `law5_guard` and `pillar_matrix` give candidates only. Of five hits, the two resting on “damping” and “cache” alone supply no operator. §9 checks the other three against code or witnesses. Local paths start at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`, **D24** means `scratch/sprint_dec24/` and **SF** means D24 `portal_lpi438_evaccorp_spinorflow/repo/include/spinorflow/` at `3cb46d2b99c83a5321d8b992242ffe33dbe2439f`.
- [Exact certificate](verify_mobius_operators.py) uses sparse integer polynomial expansion for universal equalities and rational coordinate tests for implementations and counterexamples. Analytic arguments, positivity conditions and empirical inferences are distinguished below. SOP-27 labels follow D24 `SOP27_WHY_PEEL_SAVANT_SWEEP_12.md` lines 4–8. T1 records observations, T2 exposes choices, T3 stops at a proof or obstruction, T4 records the open causal question.

## 1. Lorentz action and the damping clock

Take column vectors, $D\ge2$, $x\cdot x=1$, $R=\sqrt D$, $X=Rx$, $a=p^Tp<1$, $s=p^Tx$, $d=1+2s+a$. The kernel's ideal target is $Y=R M_p(X/R)$ where

$$M_p(x)=\frac{(1-a)x+2(1+s)p}{d}
=p+(1-a)\frac{x+p}{\|x+p\|^2}.$$

Here $d\ge(1-\sqrt a)^2$. The direction $x$ is on the boundary, not an interior hyperbolic state. For physical boost coordinate $P=Rp$, the dot and square terms are $P^TX/D$ and $P^TP/D$. Substitution of raw $X$ in the unit formula is invalid.

### The representation

Use time first, $\eta=\operatorname{diag}(1,-I)$ and
$$K(h)=\begin{pmatrix}0&h^T\\h&0\end{pmatrix},\qquad
B(p)=\frac1{1-a}\begin{pmatrix}1+a&2p^T\\2p&(1-a)I+2pp^T\end{pmatrix}.$$

$K^T\eta+\eta K=0$. Write $p=rn$, $n$ unit. On time and $n$, $K(n)$ swaps coordinates and squares to identity. On the spatial perpendicular space it vanishes. Exponentiating the two-dimensional block gives diagonal $\cosh\chi=(1+r^2)/(1-r^2)$ and off-diagonal $\sinh\chi=2r/(1-r^2)$ for $r=\tanh(\chi/2)$. Thus $B=\exp(\chi K(n))$, $B^T\eta B=\eta$, $\det B=1$, $B_{00}>0$, $B^{-1}=B(-p)$. The case $p=0$ is identity. Applying $B$ to $(1,x)$ gives time $d/(1-a)$ and spatial part equal to that time times $M_p(x)$. The null constraint proves unit norm.

For any proper future Lorentz matrix $L$, project $L(1,x)$ by dividing by its time. Positive scalar multiples project identically, so composition is matrix multiplication in order. Faithfulness follows if every null ray is fixed. For each unit $x$ the images of $(1,\pm x)$ sum to $2Le_0$, whose spatial part must lie along every $x$, hence vanishes. Time orientation and unit norm give $Le_0=e_0$, so both ray multipliers are one. Those rays span. Conversely set $p=(Le_0)_{\rm space}/(1+(Le_0)_0)$. Then $B(-p)L$ fixes $e_0$ and is $\operatorname{diag}(1,U)$ with $U\in SO(D)$. This proves the isomorphism with the group of boundary boosts **and rotations**. Pure boosts alone are a section of the group. No classification of arbitrary conformal diffeomorphisms is needed.

### Exact flow, sign and factor two

For constant $h=Hn$, $H=\|h\|>0$, evolve $(T,Z)'=K(h)(T,Z)$ from $(1,x_0)$. The quotient $x=Z/T$ obeys $x'=h-(h\cdot x)x$. This gives a global solution since $T>0$, unique by smoothness. In three dimensions the vector triple product gives $-x\times(x\times h)$. On radius $R$, $X'=R[h-(h\cdot X)X/D]$. For physical drive $f$ in $X'=f-(f\cdot X)X/D$ use $h=f/R$.

With $z=n\cdot x_0$, $w=x_0-zn$, $\chi=Ht$,
$$x(t)=\frac{(z\cosh\chi+\sinh\chi)n+w}{\cosh\chi+z\sinh\chi}
=M_{n\tanh(Ht/2)}(x_0).$$
Both poles are stationary. In the chart $\zeta=w/(1+z)$ from the negative pole, $\zeta(t)=e^{-\chi}\zeta(0)$. The opposite chart reverses that exponent. Positive $p$ attracts toward $+n$. The slope at zero is $2(I-xx^T)p$ to first order in $p$, fixing the half-angle. Equivalently for $r=\tanh(\chi/2)$, $dr/d\chi=(1-r^2)/2$. The verifier differentiates the rational quotient with that substitution at **all** $r$, including zero. $h=0$ gives identity.

This is a Lie exponential evaluated without a discretization error. A time parameter remains. It is not the sphere's geodesic exponential. For example the equatorial trajectory has longitudinal component $\tanh(Ht)$, whereas the initial tangent geodesic gives $\sin(Ht)$.

For F's unscaled sublayer vector $F$, $m=\|F\|$, $n=F/m$, $\gamma=\operatorname{softplus}(g)$, $0<V<1$, the intended boost has
$$r=V\tanh(\gamma m/(2V)),\quad
\chi_{\rm eff}=2\operatorname{atanh}r,\quad
t_{\rm eff}=\chi_{\rm eff}/m\quad(h=F).$$
At $V=1$ this is time $\gamma$. For $0<V<1$ and $\gamma m>0$, strict concavity of positive tanh gives $r<\tanh(\gamma m/2)$, so $t_{\rm eff}<\gamma$. The first-order clock agrees and the rapidity saturates at $2\operatorname{atanh}V$. Even this interpretation freezes $F$. Recomputing attention or FFN at the new state changes the vector field. F `bench_2x2_muon.py` lines 106–165 uses $\gamma_{\rm init}=0.35/R$ on raw $F$, consistent at initialization with `bench_round2.py` lines 39–52, 151–178 using $0.35$ on $F/R$. Learned raw gains, epsilons and arithmetic can differ.

## 2. Thomas–Wigner rotation and the limits of the analogy

Put $b=q^Tq<1$, $c=p^Tq$, $\Delta=1+2c+ab\ge(1-\sqrt{ab})^2>0$. The interior operation is
$$u=p\oplus q=\frac{(1+2c+b)p+(1-a)q}{\Delta},\qquad
1-\|u\|^2=\frac{(1-a)(1-b)}{\Delta}.$$
Indeed $B(q)e_0=((1+b),2q)/(1-b)$. Applying $B(p)$ and taking space divided by time **plus one** gives $u$. This is hyperboloid-to-ball projection. Time alone is the light-cone projection used earlier. The boundary $b=1$ gives $M_p(q)$ by continuity.

$B(-u)B(p)B(q)$ fixes $e_0$. Its rotation block is
$$G=\operatorname{gyr}[p,q]=I+\frac{2}{\Delta}\left((1+c)W+W^2\right),\qquad W=pq^T-qp^T.$$
For an explicit multiplication check, $W^2=c(pq^T+qp^T)-bpp^T-aqq^T$. Write $U=\Delta u$, $L=(1-a)(1-b)$ and $N(v,k)=(k^2-\|v\|^2)B(v/k)$. Substitution using this $W^2$ gives
$$N(U,\Delta)\operatorname{diag}(\Delta,\Delta G)
=\Delta^2 N(p,1)N(q,1).$$
The function `symbolic_group` expands both sides on arbitrary $(l,x)$ in the formal span of $p,q,x$ over independent Gram entries. This is coefficient comparison with no dimension assumption. Since $\Delta^2-\|U\|^2=\Delta L$, division proves $B(p)B(q)=B(u)\operatorname{diag}(1,G)$ and therefore
$$M_p(M_q(x))=M_{p\oplus q}(Gx),\qquad p\oplus(q\oplus w)=(p\oplus q)\oplus(Gw).$$
The latter follows by acting on $B(w)e_0$. The rotation fixes the plane's orthogonal complement. On the plane its cosine is $1-2(ab-c^2)/\Delta$, with oriented skew term $2(1+c)W/\Delta$. For $p=2e_1/5,\ q=-e_1/7+e_2/3,\ w=e_1/5$ the verifier checks unequal parenthesizations. Collinear boosts give $G=I$.

Direct multiplication gives $[K(h),K(k)]=\operatorname{diag}(0,hk^T-kh^T)$, the generator $-(h\times k)\times$ in three dimensions. Reversing order flips the sign. Lorentz matrices and maps compose associatively. Discarding the rotation on projecting to a boost parameter loses closure. RoPE is a commuting family of fixed-plane rotations, with $R_i^TR_j=R_{j-i}$. General rotations and unit quaternions are associative and usually noncommuting. Unit quaternion conjugation on imaginary quaternions fixes lengths and produces angle $2\theta$ about $n$ for $\cos\theta+n\sin\theta$ by direct expansion. The kernel of this action is $\{\pm1\}$. No corresponding phase is stored in F's scalar decay.

### What “Loxo-Rel” can mean here

On $S^2$ represent $(T,Z)$ by the Hermitian matrix with diagonal $T\pm Z_3$ and upper entry $Z_1-iZ_2$. Its determinant is $T^2-\|Z\|^2$. $AHA^\dagger$ for $\det A=1$ preserves this determinant and the future cone of positive matrices. The diagonal spinor with entries $e^{\pm(\chi-i\theta)/2}$ realizes the axial boost and rotation, giving $\zeta\mapsto e^{-\chi+i\theta}\zeta$ in the lower/upper spinor chart. Conjugating the axis by unitary spinors gives all boosts and rotations by the decomposition above. A matrix acting trivially fixes identity and commutes with every Hermitian matrix, hence is $\pm I$. This derives $PSL(2,\mathbb C)\simeq SO^+(3,1)$. A nonzero boost plus nontrivial coaxial twist is loxodromic. A generic boost-times-rotation needs classification. A half-turn flipping the boost axis, for instance, yields an involution. Coaxial twist retains azimuthal evolution while the chart radius still decays.

Three source distinctions matter.

1. Dossier §2.2 Eq. (3.5) as transcribed has $h_0=1+a/4$ and linear $h_0$ in the diagonal terms. At $s=0$, squared numerator norm minus squared denominator equals $4ah_0(h_0-1)>0$ for $a>0$. Replacing those two diagonal $h_0$ terms by $h_0^2$ gives exactly $M_{p/h_0}$, as in SF `ctrl_gpu_evaluator.cuh` lines 86–123 after a Cayley rotation of angle $2\arctan(c_{\rm om}\|B\|)$. The comment's denominator floor $0.25$ fails near antiparallel alignment as $\|p\|\uparrow1$, where $(h_0-\|p\|)^2\to1/16$. Taking $\|p\|=4/5$ already gives $81/625$. The effective radius $\|p\|/h_0$ corresponds to $\tanh(\chi/4)=\|p\|/2$ by double angle. The squared-norm variant quoted in §2.2 does not follow.
2. SF `codegen_llglab_ptx.h` lines 1206–1245 rotates planes, applies gyro transport and a capped boost, then rotates again. Its `p2=p_scale²·v0` uses the actual squared field norm even though the divisor uses $\sqrt{v_0+10^{-12}}$. That is directly reusable. D24 `portal_lpi438_evaccorp_spinorflow/PORTAL_SPINORFLOW_DIGEST.md` lines 66–72 and the inspected source support algebraic updates and fixed decode graphs. Neither a BAOAB time integrator nor an adaptive-K stopping implementation was established in this snapshot.
3. SF `mobius_ir.h` lines 526–553 uses, ignoring clamps and norm epsilon, a key boost of rapidity $\phi=\min(\eta d,8)$, axial component $(u+\tanh\phi)/(1+u\tanh\phi)$ and perpendicular scale $\operatorname{sech}\phi/(1+u\tanh\phi)$. The score adds $-\delta d+\log[(1+e^{-2\phi}+u(1-e^{-2\phi}))/2]$. SF `codegen_llglab_ptx.h` lines 1520–1645 instead weights 32 planes by $e^{-(\lambda_i-\lambda_{\min})d/2}$, forms key-energy survival sums and paired Hermitian weights, then uses inverse-square-root normalization. Neither is reducible in general to F's single additive slope. D24 `lpi392_loxo_rel_vs_rope/deliverable/LOXO_REL_VS_ROPE_REPORT.md` opening and §A explicitly test other variants including multiplicative rotary logits. Their local/remote reversal motivates separate tests, without transferring those scores to F.

## 3. What conformality certifies, including finite-bit errors

Let $u=x+p$, $H_u=I-2uu^T/(u^Tu)$ and $\sigma_p(x)=(1-a)/d$. Differentiate the inversion expression of §1 along a sphere curve with velocity $v\perp x$ to get
$$D_xM_p[v]=\sigma_p(x) H_u v.$$
The rank-one projector squares to itself, so $H_u^TH_u=I$. Direct substitution gives $H_u x=-M_p(x)$, hence the image velocity is tangent. The ambient reflection flips the normal as well. The boundary map is connected to identity by $M_{tp}$, $0\le t\le1$. Rescaling $X\mapsto RM_p(X/R)$ cancels in the differential.

All $D-1$ tangent singular values equal $\sigma$. The pointwise condition number is **one**. The pullback scales the norm of an output tangent covector by exactly $\sigma$. For $r=\|p\|\le V$, $-r\le s\le r$ yields
$$L^{-1}\le\frac{1-r}{1+r}\le\sigma\le\frac{1+r}{1-r}\le L,\qquad L=\frac{1+V}{1-V}.$$
Both inner extrema occur at the poles. Outer extrema are suprema/infima if the cap is approached only asymptotically. At $V=2/5$ the range is $[3/7,7/3]$, and the cross-sphere ratio is $L^2=49/9$. At $V=9/10$ that ratio is $361$. Neither ratio is a pointwise condition number or a prediction of training failure. For frozen compositions scales multiply along the orbit. For learned $p(x)$ the extra term $D_pM_p\,Dp$ is uncontrolled. Even near $p=0$ taking $p(x)=-\tfrac12(x-x_0)$ locally annihilates the tangent derivative at $x_0$. For the literal boundary quotient extended off the sphere with fixed $p$, the ambient derivative at unit $x$ is $\sigma[I-2(x+p)p^T/d]$. It agrees with the Householder formula on tangents because $x^Tv=0$. On the radial direction it already differs at $p=0$, where this extension gives identity and the reflection flips $x$.

### A finite displacement theorem

Lorentz invariance of the pairing of $(1,x),(1,y)$ gives
$$\|M_p(x)-M_p(y)\|^2=\sigma_p(x)\sigma_p(y)\|x-y\|^2.$$
Thus the same two-sided constants hold for **finite chords**. The same Lipschitz inequalities for geodesic distances follow by integrating along shortest arcs and applying the inverse. This avoids treating a straight chord as a tangent curve.

Specify $b\ge2$ bits per coordinate with signed levels $j/N$, $N=2^{b-1}-1$, $-N\le j\le N$. Round unit coordinates to nearest with ties upward. Let $y$ be the raw vector, $e^2=D/(4N^2)<1$, and $Q_b(x)=y/\|y\|$. Then $\|y-x\|\le e$, $A=x^Ty>0$, $B=y^Ty>0$. The exact slack
$$B\|y-x\|^2-(B-A^2)=(B-A)^2$$
gives $A/\sqrt B\ge\sqrt{1-e^2}$. Consequently
$$\boxed{\ \|M_p(Q_b(x))-M_p(x)\|^2
\le \min\{4,\ 2L^2(1-\sqrt{1-e^2})\}\le 2L^2 e^2.\ }$$
The inner ray bound is sharp for unrestricted Euclidean perturbations of size $e$ by tangency to a ray. Grid attainability need not coincide. At $D=384,b=8,V=2/5$, $e^2=96/16129$ and the looser squared bound is $9408/145161$. Multiply squared errors by $D$ for radius $R$. At sufficiently low resolution $y=0$ is possible, e.g. the flat $D=384,b=4$ vector. Use an explicit nonzero code, an adaptive scale or a fallback and rederive the error budget. Without a reconstruction guarantee only the diameter bound survives for two sphere points.

If the parameter also rounds, $M_p(x)=-H_{x+p}x$. For nonzero $u,v$ the difference of their rank-one projectors has operator norm $|\sin\angle(u,v)|$ by its two-dimensional trace zero and determinant $-\sin^2\angle(u,v)$ on the spanning plane, with equality zero for collinear vectors. Projecting $u-v$ perpendicular to $v$ bounds this sine by $\|u-v\|/\|u\|$. Thus for $\|p\|,\|q\|\le V$,
$$\|M_p(x)-M_q(y)\|\le L\|x-y\|+2\|p-q\|/(1-V).$$
For consecutive fixed-field updates with post-step rounding errors $\delta_i$, $E_{i+1}\le L_i E_i+\delta_i$ by the triangle inequality. No independence is assumed. Learned fields require their own stability bounds. W8A8 layer-input rounding and weight quantization do not satisfy this sphere contract by default.

## 4. Line-by-line kernel audit

### [F Möbius](https://github.com/lianglongwu01/fused-mobius-transformer/blob/352bff0ee5e6f6613c00fd1a0af861699cca95fd/kernels/triton_mobius.py) · lines 20–57, 74–133, 136–211

Use $m=\|F\|$, $b=m/R+\epsilon$, $\alpha=V\tanh(\gamma m/(2V))$, $c=\alpha/b$, $p=cF/R$, $s=cF^TX/D$, $A=\alpha^2$, $d_A=1+2s+A$. The actual normalized output is
$$y=\frac{(1-A)x+2(1+s)p}{d_A},\qquad
\|p\|^2=A\left(\frac{m}{m+R\epsilon}\right)^2.$$
The $1/D$ and $1/R$ factors are correct. **The use of $A$ in place of $\|p\|^2$ is inconsistent.** Expanding the numerator without assuming a unit input gives
$$d_A^2(\|y\|^2-1)=(1-A)^2(\|x\|^2-1)+4(1+s)^2(\|p\|^2-A).$$
The second term is strictly negative for positive gain, $m>0$ and $\epsilon>0$ on the unit sphere. Even the embedding starts inside because of `norm + 1e-5` in F `bench_2x2_muon.py` lines 153–165. In exact real arithmetic an inside state stays inside for this update with $V<1$. Floating casts can change the sign of small errors. The independent test `kernel_audit` witnesses the defect at $D=4,m=5,\epsilon=10^{-5}$ using a rational tanh value. F's eager reference shares the mismatch. README lines 62–65 report FP32 maximum forward difference $2.15\cdot10^{-6}$, $dx$ $1.43\cdot10^{-6}$, $dF$ $2.03\cdot10^{-6}$, relative raw gain error $8.34\cdot10^{-6}$ and radius error $2.48\cdot10^{-5}$. These are agreement and drift diagnostics.

**Repairs have different semantics.** Retain the regularized field and set $A=c^2m^2/D$ everywhere including differentiation. For the intended ideal operator instead set $u=\gamma m/(2V)$, $c=R\gamma\,\operatorname{tanhc}(u)/2$ where $\operatorname{tanhc}(u)=\tanh(u)/u$, extended at zero by $1-u^2/3+2u^4/15+O(u^6)$. Use consistent $A$, a small-argument branch and matched derivatives. Normalize nonzero embedding rows exactly in the reference and define a zero-row convention. The ideal small-field derivative is $R\gamma(I-xx^T)$ with respect to raw $F$ at zero. The shipped positive epsilon makes $cF=O(m^2)$ and that derivative **zero**. Simply setting epsilon to zero leaves a division by zero.

**Reverse-mode check.** For upstream $g_y$, set $u_x=g_y^TX,\ u_f=g_y^TF,\ k=F^TX,\ h=1/d_A,\ a_x=(1-A)h,\ a_f=2(1+s)ch$. Bars denote partial adjoints. Differentiating the implemented quotient gives
$$\begin{aligned}
\bar d&=-h^2[(1-A)u_x+2(1+s)c u_f],&
\bar A&=-h u_x+\bar d,\\
\bar s&=2ch u_f+2\bar d,&
\bar k&=\bar s c/D,\\
\bar c&=2(1+s)h u_f+\bar s k/D,&
\bar\alpha&=2\alpha\bar A+\bar c/b,\\
\bar m&=-\bar c\alpha/(Rb^2)+\bar\alpha\gamma(1-\tanh^2 u)/2,&
\bar\gamma&=\bar\alpha m(1-\tanh^2u)/2,\\
\bar X&=a_xg_y+\bar k F,&
\bar F&=a_fg_y+\bar k X+(\bar m/m)F.
\end{aligned}$$
This matches the regular branch. The certificate checks all nine coordinate directions against direct quotient differentiation on a nonorthogonal fixture, treating the tanh value and its differential formally. For the regularized repair route $\bar A$ into $\bar c$ and $\bar m$ with factors $2cm^2/D$ and $2mc^2/D$, removing the direct $2\alpha\bar A$ term. Scalar $\bar\gamma$ must be summed across rows.

- Line 124 drops the radial term at $0<m\le10^{-12}$. At zero the shipped derivative above is well defined. The forward linear softplus branch for raw $g>20$ has exact slope one, while line 187 always uses sigmoid. Its real discrepancy is below $e^{-20}$, usually lost to FP32 rounding. At very negative $g$, `log(1+exp(g))` can round to zero while the analytic derivative remains nonzero. Near zero `1-exp(-2|u|)` loses relative precision. Use stable log1p/expm1 equivalents or series. Saturated rounded tanh can zero the backward slope.
- Inputs are promoted for the reductions, then outputs and gradients are cast to destination dtypes. Squaring very large finite fields can overflow before saturation. Require finite data, scalar gain, matching contiguous row shapes, correct $1/R$ and $0<V<1$. The wrapper flattens by the input's last dimension and loads a single gain. No general broadcast or per-channel contract follows. S `selective_lastkv/triton_mobius.py` lines 27–49, 78–97 repeats the squared-norm mismatch.

### [F Add+RMSNorm](https://github.com/lianglongwu01/fused-mobius-transformer/blob/352bff0ee5e6f6613c00fd1a0af861699cca95fd/kernels/triton_rmsnorm.py) · lines 17–59, 62–145

Let $r=X+F$ (or $X$), $\rho=(r^Tr/D+\epsilon)^{-1/2}$, $z=\rho r$, $Y=w\odot z$. For $v=g_y\odot w$,
$$\bar r=g_r+\rho[v-z(z^Tv)/D],\qquad
\bar w=\sum_{\rm rows}g_y\odot z,\qquad \bar X=\bar F=\bar r.$$
This follows by $d\rho=-\rho^3r^Tdr/D$. The residual skip and channel reduction are correct with consistent saved values. Plain RMSNorm has no added residual and no second input gradient. The weight pointer assumes contiguous unit-stride channels.

**Mixed-precision mismatch.** Lines 22–31 normalize the FP32 sum but save the residual in $X$'s dtype. Lines 52–56 use that saved sum with the original FP32 $\rho$. BF16 $X_1=1,F_1=1/256$ rounds the saved midpoint to one under ties-to-even. The forward pre-cast normalized coordinate is $(257/256)\rho$ while the reconstructed coordinate is $\rho$. Even $\bar w_1$ differs for unit upstream in a cast-as-identity backward. Also `dr2` rounds before adding the external gradient. Save or recompute the same FP32 sum, or explicitly round before both paths. This caveat targets reduced-precision residuals. The model creates FP32 parameters and uses autocast, so a BF16-only microbenchmark does not establish its occurrence on every training path. Neither module is tested here for higher-order derivatives.

## 5. SOP-27 · Why the empirical negatives matter

### A. Why did length extrapolation improve?

**T1.** F [dissection data](https://github.com/lianglongwu01/fused-mobius-transformer/blob/352bff0ee5e6f6613c00fd1a0af861699cca95fd/results/results_dissect_muon_rope.json), `bench_dissect_muon_rope.py` lines 18–96, 164–179, 182–255. Muon hybrid, enwik8, seed 42, 50 s, training length 256. Lower BPC is better.

| Arm | Steps | 256 | 2048 | Δ | Mean scale |
|---|---:|---:|---:|---:|---:|
| D0 RMS + RoPE | 660 | 2.0706 | 2.7119 | +0.6413 | 9.19 |
| D1 boost + RoPE | 614 | 2.0886 | 2.6237 | +0.5350 | 9.40 |
| D2 RMS + RoPE + decay | 621 | 2.0498 | 2.0284 | −0.0214 | 8.72 |
| D3 RMS + two NoPE | 678 | 2.0679 | 2.6375 | +0.5696 | 8.91 |
| D4 D3 + decay | 659 | 2.0365 | 2.0050 | −0.0315 | 8.63 |
| D5 D4 with boost | 665 | 2.0329 | 1.9860 | −0.0469 | 8.87 |

The README's “~90%” corresponds to $0.6835/0.7259$ for absolute 2048 improvement. For Δ the fraction is $0.6627/0.6882$. D4→D5 gains 0.0190 at 2048. D0→D1 gains 0.0882. These path-dependent differences cannot be added as independent effects. Missing factorial cells, unequal step counts and one dissection seed limit identification. F `bench.py` lines 317–333 uses deterministic strided windows, with 256 short windows versus 24 long ones here, so Δ changes sampled text as well as context. The three-seed F `results_enwik8_9m.json` matrix changes residual and positional rule together. Its M2/M3 Δ means +0.7732/−0.0389 support a bundle effect.

**T2. Why can a score bias do what a sphere constraint cannot?** The score is $\ell_j=\beta\hat q_i^TR_{j-i}\hat k_j-\lambda(i-j)$ for $j\le i$, identity rotation on NoPE heads. Both vectors have norm at most one in real arithmetic. $\beta=\sqrt{d_h}\operatorname{softplus}(s_h+0.5413)$, $\lambda=\operatorname{softplus}(g_h)$ when enabled. Initial half-lives are 16, 64 and 256 in pairs. Increasing phase angle does **not** make the dot product unbounded. The learned scale can change, and unseen phases can alter the distribution. The logged maximum is a maximum of layer means, not an individual-head cap.

**T3. Why does distance change competition?** Set $r=e^{-\lambda}$, $N=i+1$, and consider lags $\ge W$, $1\le W<N$. Tail-to-near odds satisfy
$$\frac{P_{\rm far}}{1-P_{\rm far}}\le e^{2\beta}\frac{r^W(1-r^{N-W})}{1-r^W}\quad(0<r<1).$$
Bound each far content weight by $e^\beta$ and each near weight below by $e^{-\beta}$ and sum both geometric series. With tied logits and no decay, far probability is exactly $(N-W)/N$, or $7/8$ at $2048,256$. With decay and tied logits it is at most $2^{-W/h}$ for half-life $h$, thus $1/65536,1/16,1/2$ at the three initial half-lives. The worst-case factor $e^{2\beta}$ may make this bound loose. A distant unique target loses to a near distractor whenever $\lambda$ times their lag gap exceeds $2\beta$. A residual boost alone provides no lag penalty.

**T3. Could rank collapse explain D1?** Repeating the *same* boost $k$ times multiplies $\zeta$ by $e^{-k\chi}$. All rows except the repeller approach the same direction, so a finite stack of such rows approaches rank one. At any finite $k$ the map is invertible. Alternating $p,-p$ cancels exactly. Fixed rotations preserve pairwise distances and a coaxial twist still contracts in the chart. F has state-dependent fields, fixed depth across lengths and no measured row-rank trajectory. Rank collapse is neither necessary nor established. **T4.** Content dilution, altered correlations, learned scales and optimization remain confounded. F `results_exp3_sparse.json` even gives 2.0391 for G0 all local versus 2.0572 for G6 at 2048 on one run. Good extrapolation BPC alone cannot certify distant recall.

### B. Why did “kills outliers” fail?

**T1.** F `results_w8a8_outliers.json` M0/M2/M3 gives max crest 51.02/55.78/52.26, mean kurtosis 22.11/12.97/13.15, tensor activation drift +0.0033/+0.0039/+0.0025 and token drift +0.0003/+0.0006/+0.0003. F `results_exp2_outliers.json` S0→S1 reduces maximum crest 59.35→6.93 but worsens unquantized BPC 2.0610→2.1619 and drops steps 592→460.

**T2. Why can crest exceed $\sqrt{384}$?** F `bench_w8a8_outliers.py` lines 64–156 hooks every block Linear **input**, one 8×256 slice, computes one flattened max/RMS and centered fourth-moment ratio per call, then aggregates. This is not per-channel crest. The fake quantizer rounds nonembedding matrices per row and block inputs either per tensor or token. The projection after attention and the down-projection input $\operatorname{SiLU}(W_gx)\odot W_1x$ (F `bench.py` lines 220–228) need not lie on the residual sphere.

**T3.** The row $Re_1$ has RMS one and crest $R$. An equal mixture of $\pm Re_1$ rows has flattened zero mean and kurtosis $D$. A linear functional can attain $R\|w\|$ by alignment and intermediate products have no radius constraint. One large absolute maximum sets the entire tensor quantization step to max/127. **T4.** The largest kurtosis drop already occurs in the RMS optimizer comparison. The missing boost-only outlier arm and unreported per-module maxima preclude unique attribution to Muon or a particular sublayer.

### C. Why did two half passes miss R=1?

**T1.** F `results_exp4_prop6.json` half passes move from +0.0196 shock to +0.0018 final versus R=1, asymmetric to 0.0000, and $1+\epsilon$ to −0.0014 with gate 0.0474→0.0307. F `results_exp5_commutator.json` C0 slab 2,3 gives +0.0201→+0.0024 and gates 0.9693/0.1876. C2 single block gives +0.0038→+0.0010 and gates 0.5869/0.5165. C1 single $1+\epsilon$ finishes −0.0008. These are small, mixed outcomes.

**T2.** F `exp4_prop6_warm_unroll.py` lines 19–31, 64–91 and `exp5_commutator_test.py` lines 32–54, 63–105, 115–129 scale the *softplus gain*, recompute attention and FFN, clamp gates independently and fine-tune both gates and backbone for 200 AdamW steps against the pre-fine-tune baseline. Neither a fixed gate sum nor a matched continued-R=1 control is imposed. One block still contains two subupdates.

**T3.** Even with one constant direction and zero epsilon put $z=\tanh(\gamma m/(4V))$. Two half-gains combine to $2Vz/(1+V^2z^2)$ while one full gain gives $2Vz/(1+z^2)$. The first exceeds the second for $0<V,z<1$. True equal rapidity halves use $p_{1/2}=p/(1+\sqrt{1-\|p\|^2})$. For two fixed generators $A,B$, expanding exponentials shows $(e^{tB/2}e^{tA/2})^2-e^{tB}e^{tA}=t^2[A,B]/4+O(t^3)$. Re-evaluating a learned field adds its own derivatives. **T4.** The archived shock mixes all three effects. The “zero-commutator” label does not isolate a bracket, and there is no impossibility theorem for trained loops.

## 6. SOP-27 · Where the time and memory go

**T1.** F README lines 50–65 reports BF16 forward + backward at $M=16\cdot256=4096,D=384$ in 1.219 ms eager boost, 0.397 ms Triton boost and 0.573 ms fused Add+RMSNorm. The ratios are 3.07× and 1.44×. F `results_enwik8_9m.json` matrix, means over seeds 42, 123, 2026, gives the following different end-to-end result.

| Arm | tokens/s | peak allocated MiB | 2048 BPC |
|---|---:|---:|---:|
| M0 RMS, rotary, AdamW | 70,570 | 709.5 | 2.7608 |
| M1 boost, decay, two NoPE, AdamW | 67,425 | 727.0 | 2.0687 |
| M2 RMS, rotary, Muon hybrid | 54,935 | 671.8 | 2.8341 |
| M3 boost, decay, two NoPE, Muon hybrid | 52,710 | 691.4 | 1.9906 |

F `bench_enwik8.py` lines 27–101 updates parameters during warmup, resets the peak, subtracts periodic validation time from the clock and reads peak allocation **before** final long evaluation. The peak can include intermediate validation. It is neither a 2048 peak nor a kernel workspace measurement.

**T2. Why can the smaller intermediate lose overall?** F `kernels/triton_mobius.py` lines 136–190 uses one program per row, four warps and a 512-element tile with 128 masked entries for 384 channels. It reduces two forward dot sums and two upstream sums, recomputes scalars and reduces one gain partial per row. Four FP32 row buffers cost 64 KiB total, of which AS/AF (32 KiB) are written then discarded. RF/FX persist for backward. The gain partial is 16 KiB. In F `kernels/triton_rmsnorm.py` lines 102–145 the $M\times D$ FP32 weight partial alone is 6 MiB, logically written then read for reduction. The returned BF16 residual is another 3 MiB, with a separate external-gradient addition. These counts explain a plausible advantage over this implementation. Cache hits, tensor lifetimes and allocator reuse prevent equating them with measured DRAM traffic or additional peak. A tiled cross-row weight reduction could avoid the full partial.

**Benchmark confound.** F Möbius lines 262–276 call `y.backward(upb)`. RMS lines 183–195 time `(rb*grb + yb*gyb).sum().backward()`, including two multiplies, addition, reduction and their graph. Its second output is also useful work. A fair primitive comparison passes explicit upstream tensors to both, separately prices the skip, matches dtypes, warms both and reports CUDA-event distributions plus host time. The published ratio cannot isolate the cost of `dw_part`.

**T3. Future-back inversion.** Suppose the same model now hits target BPC, distant recall and latency. Work backward from the bytes and dependencies that still had to be paid.

| Path | What remains after a perfect row update | What would have to change |
|---|---|---|
| RMS + RoPE | Per-channel gain gradient, Q/K rotation, dense causal attention and FFN | Reduce channel partials in tiles and avoid materialized GQA duplicates |
| Boost + damped heads | Per-row reductions and nonlinear scalars, then explicit mask creation, attention and FFN | Generate lag and causal mask inside the score tile, share grouped KV and measure at matched support |
| SF residual or proposed recurrent split | Plane/gyro/field reductions, then each dependent step. A proposed BAOAB split would also need defined drift, force and thermostat substeps | Count field evaluations and synchronizations per accepted output. No BAOAB timing is available here |
| SF Loxo-Rel | Per-key energy, attenuation, cross terms, matrix accumulation and normalization in the paired implementation | Fuse into score traversal or change support. A scalar decay kernel alone cannot price these operations |

For F `bench_round2.py` lines 98–143, per layer at one length the cached FP32 relative matrix and boolean mask require $5T^2$ bytes assuming one byte per boolean. A materialized BF16 $H\times T\times T$ bias requires another $2HT^2$ bytes, 48 MiB at $H=6,T=2048$. The FP32 precursor is twice that size. Caches retain multiple lengths. A bias separable as $-\lambda i+\lambda j$ permits dropping the row constant and computing the key term on-chip in exact softmax, with origin centering for precision. Removing the bias tensor does not remove dense pairs. For explicit scoring the causal pair count is $HT(T+1)/2$ per sample per layer. A fixed number of linear-time residual operations cannot remove that quadratic term. At short $T$, dense projections and F `bench_2x2_muon.py` lines 22–90 five-step matrix optimizer can be significant.

**T4.** M1 trails M0 by 4.46%, yet D5 beats D0 on that one timed run. Without a matched mask toggle and profiler counters there is no unique causal allocation of milliseconds. The architectural constraint at long context is how much history must remain accessible, how often it is read and how much sequential computation each answer requires. Short-run dominance by any specific kernel remains open.

## 7. SOP-10 · Selective NoPE-only LastKV

### Storage, computation and selection are separate

F `exp6_dual_manifold_kv.py` lines 75–142, 220–263 and S `selective_lastkv/model.py` lines 151–215 keep each layer's local RoPE history and append the final layer's NoPE **input-projection KV** after finishing the chunk. Current chunk KV remains layer-local. At BF16 a token-head pair costs $2\cdot64\cdot2=256$ bytes. For $T=32768,C=W=64$ the published capacity model gives

| Scheme | token-head pairs | MiB |
|---|---:|---:|
| P0 | $18T$ | 144 |
| P1 | $3(T-C)+18C$ | 24.234375 |
| P2 | $(T-C)+12W+6C$ | 8.265625 |

Thus $144/8.265625=17.42$ rounded. This is an idealized rolling cache for one sequence. S's views may retain base storage, `torch.cat` copies growing histories, and training autograd can retain prefixes. The formula does not budget coexisting old/new chunks, attention workspaces or training states. Repeated donor concatenation alone copies $\sum_{i=1}^{T/C}iC$ token positions per K or V for whole chunks. Global query heads in each layer still scan the donor. Storage sharing does not imply one history read.

**What was measured.** F `results_exp6_isostep396.json` gives P2−P1 = −0.0418, −0.0493, −0.0473, −0.0595 BPC at 256/512/1024/2048. Its filename and README §6 supply the step count. F `exp6_dual_manifold_kv.py` lines 282–353 instead runs by time. F `results_exp6_dual_manifold_kv.json` gives **worse** 2048 P2−P1 at 50 s, +0.0550 and +0.0457, with 323/324 versus 396/395 steps. The sibling changes the execution path.

S `results/exp7_verify_selective_lastkv.json` and README lines 16–38 report mean 2048 P0/P1/P2 of 2.2276/2.3072/2.2748 for enwik8 (three seeds) and 2.3159/2.3660/2.3533 for Shakespeare (two seeds). At 256 Shakespeare seed 42 P2 loses 2.3778 versus 2.3764. The reported 32K capacity is extrapolated beyond 2048 quality evaluation. S `benchmarks/run_verify.py` lines 53–59, 120–138 names P2 “SingleSDPA” but constructs the default SPLM. S `attention.py` lines 134–180 defaults to Triton when eligible. Lock and log the backend to reproduce the historical run. F lines 121–134 apply the donor past bias only to NoPE in P2, S applies a learned past bias also on local rotary history for non-donors. The change can affect chunk boundaries.

**Selection bias.** P1→P2 changes donor sharing and attention support together. NoPE heads start at the longest half-life and occupy a fixed GQA group. No equal-cache swapped assignment isolates phase sensitivity, head index or decay rate. NoPE still has a distance penalty. For a *pure support restriction* discarding mass $m$, the dense output decomposes as $(1-m)y_{\rm kept}+m y_{\rm removed}$, so the error is at most $2m\max_j\|v_j\|$. A dropped rare answer can have high $m$. Replacing keys and values with another layer's projections also changes the retained logits and values, outside that bound.

### [S ragged kernel](https://github.com/lianglongwu01/selective-nope-lastkv/blob/2fbaa5fbcfe09de827ea9ee1418d4efc17fce78c/selective_lastkv/triton_selective_lastkv.py)

- Lines 43–142 map $h$ to $\lfloor h/G\rfloor$ without expanding KV. RoPE past has length $W_p$ and offset $P-W_p$, NoPE has length $P$ and offset zero. The current chunk starts at `START_POS`. Only $0\le d<W$ is valid for rotary heads. Scores are $qk^T-\gamma d+b_{\rm past}$ on past keys and omit the last term locally. Queries arrive pre-scaled. Two loops share online max, denominator and value numerator. In base two, update $m'=\max(m,\max s)$, $(l',o')=2^{m-m'}(l,o)+\sum_j2^{s_j-m'}(1,v_j)$ with $s=\ell\log_2 e$. The all-masked initial tile is guarded. The saved LSE returns to natural units. This merges histories exactly in real arithmetic.
- Lines 189–269, 301–364, 389–436 reconstruct $p_j=e^{\ell_j-\mathrm{LSE}}$ and $d\ell_j=p_j\,g^T(v_j-o)$. Thus $d\gamma=-\sum d\,d\ell$, $db=\sum_{\rm past}d\ell$, $dQ=d\ell K$, $dK=d\ell^TQ$, $dV=p^Tg$. One program owns each KV tile and sums grouped queries. The README's zero-atomic qualification holds for **dK/dV**. Lines 267–269 use atomic addition for both scalar gradients, so full bitwise determinism is unproved. Casting probabilities and score gradients before dot products and using the stored rounded output in $g^To$ introduce error. The fallback also rounds the bias to query dtype. S `benchmarks/bench_triton_kernel.py` lines 50–88 prints differences without a pass threshold.
- Require $P=$ `START_POS` for the contiguous full prefix, $H$ divisible by KV count and the rotary split aligned to groups. Lines 456–474 and 508 infer these dimensions. Unaligned splits disagree between query and KV ownership. Absolute FP32 positions can alias adjacent indices at $2^{24}$, so subtract integer offsets first. Limit the public wrapper to valid head dimensions and shapes.
- **Concrete API failures.** S `model.py` lines 151–204 truncates $T$ via floor division. $T=65,C=64$ produces 64 logits and $T<C$ leaves no chunks to concatenate. The cache keeps exactly one previous chunk and hardcodes `:2` and `2:`. For $C=32,W=64$ the first query at 64 needs key 1, already lost. For $C=64,W=32$ the first chunk takes the unwindowed branch in `attention.py` lines 181–202. Subsequent padding at lines 150–163 assumes the rotary cache length is $\min(P,W)$, so concatenation can fail. The estimator also hardcodes six layers/heads. The reported $C=W=64$ divisible-length setup avoids these examples.
- S `triton_kernel_bench.json` and `benchmarks/bench_triton_kernel.py` lines 91–175 compare against zero-padded SDPA including duplication and mask creation. BF16 $C=d_h=64,H=6,B=8$ forward reaches 6.85–14.69× across four prefixes. At $P=8192$ it is 5.2984→0.6398 ms and 273.9→17.4 MiB allocated peak. Training $B=16,P=2048$ is 7.5904→0.8059 ms and 168.1→58.5 MiB. Logical score slots before masks scale as $C[4(W_p+C)+2(P+C)]$ versus $6C(P+C)$, asymptotically a 3× ratio. Larger speed ratios include other costs. S README lines 72–74 reports only +7.8% end-to-end at length 256 in a separate 20 s comparison.
- Separate later path S `triton_read_once.py` lines 1–14, 212–326 selects a winner **per split**. If the two best chunks are in one split, only one wins. This differs from global top-k. A donor log-partition's directional second derivative is the softmax variance of directional key scores, obtained by differentiating twice. A first-order reuse rule therefore has curvature error unless that variance vanishes. This approximation is distinct from the exact ragged traversal.

## 8. SOP-10 · Zero-fixpoint Banach

[Z layers](https://github.com/lianglongwu01/zero-fixpoint-banach/blob/339a95a517a73658b93d0bede4c9949128621b6f/zero_fixpoint_banach/layers.py) lines 7–10, 41–111 and `benchmarks/bench_pointer_ood25.py` lines 29–109 compute attention once from graph pointers and IDs. For fixed input $X$ and signs $|s_i|\le1$, write
$$T_X(Z)=\tanh(\operatorname{diag}(s)PZW_v^T+ZW_s^T+X),\qquad
\|Z\|_{\infty,2}=\max_i\|Z_i\|_2.$$
Row stochasticity bounds each mixed row by the maximum input norm via convexity. Coordinatewise tanh is 1-Lipschitz by its derivative. Thus $\|T_X(Z)-T_X(Y)\|_{\infty,2}\le\kappa\|Z-Y\|_{\infty,2}$ for $\kappa=\|W_v\|_2+\|W_s\|_2\le0.95$ under the intended caps. The Frobenius claim would fail for identical one-hot rows copying one node, with amplification $\sqrt N$. Dense positive rows can approach this example. If $P$ depends on $Z$, the term $(P(Z)-P(Y))Y$ needs separate control. A cap sum of 1.03 fails the sufficient test, without proving divergence.

Let $\Delta_k=\|Z_k-Z_{k-1}\|_{\infty,2}$. Successive differences shrink geometrically, so the iterates are Cauchy in finite dimensions, converge to a fixed point by continuity, and two fixed points have distance at most $\kappa$ times itself. Summing the tail gives
$$\|Z_k-Z^*\|_{\infty,2}\le\frac{\kappa}{1-\kappa}\Delta_k.$$
At 0.95 the factor is 19. Even a **global** threshold 0.15 would certify only 2.85. Bias cancels in differences. Bias-free projections imply $T_0(0)=0$, but $T_X(0)=\tanh X$ on injected rows. Exactly zero initialization plus a truly zero fixed point everywhere would transmit no signal.

**Counterexample to the implemented stopping certificate.** Take scalar rows, $W_v=1/2,W_s=0$, positive signs, $P=((1/2,1/2),(3/4,1/4))$, $X=(u,-u)$ with $u=\operatorname{atanh}(1/2)$. These strictly positive rows are softmaxes of $(0,0)$ and $(\log3,0)$. From zero, $Z_1=(1/2,-1/2)$ and $PZ_1=(0,1/4)$. At step two the first row has arrived and its difference is **zero**, yet row two increases to $\tanh(-u+1/8)$. At a fixed point with first component $1/2$, injectivity forces the second to be $-1/2$, contradicting the second update. The query-only rule fails even with fixed positive attention and contraction. This tests the general assertion, without claiming that this fixture was in the benchmark.

A correct stopping test uses the global $\Delta_k$ and class margin $m>\max_{j\ne c}\|w_c-w_j\|_2\,\kappa\Delta_k/(1-\kappa)$ for current winner $c$ and head rows $w_j$. Cauchy–Schwarz proves the winner cannot change. This certifies agreement with the limit, not ground-truth accuracy. If the evaluated map has bounded step error $\delta$, add $\delta/(1-\kappa)$ by the triangle inequality. Reaching the step cap needs a distinct uncertified status.

Z `results/cycle20_scale_3seeds.json` reports all three h=25 pointer buckets at 1.0 accuracy and 26 steps versus fixed-14 accuracies 0.5156, 0.4818, 0.4974. Z `results/cycle21_xor_banach.json` h=15 gives 1.0 at 18.03 steps versus 0.9707 at 17.66 for the looser cap. The signed task multiplies node signs on the message path (`bench_xor_parity.py` lines 35–60, 87–91). These synthetic results establish neither a universal $h+1$ floor for dense softmax nor a latency factor. Sharpness alone misses the dot-product gap. If every other score is below the winner by at least $g$, its mass is at least $1/(1+(N-1)e^{-g})$. Tied keys stay tied at any temperature. The loop computes all rows for all samples before `where` freezes inactive samples. It recomputes spectral scaling inside each step and tests active status on the host. Fewer credited sample steps can coexist with unchanged dense work.

[Z Lean file](https://github.com/lianglongwu01/zero-fixpoint-banach/blob/339a95a517a73658b93d0bede4c9949128621b6f/lean/Theorem8_BanachCert.lean) lines 1–27 form a single block comment. There is no theorem declaration, import or proof term to type-check. Even a successful file parse would certify nothing. FP32 SVD scaling in `spec_norm_scale` is also a numerical procedure, not an outward-rounded proof. Validate caps and signs, cache the scaled weights at inference and keep the global residual certificate separate from the query heuristic.

## 9. Law 5 · Which operators transfer?

| Local source | Reusable operation | Boundary of the transfer |
|---|---|---|
| D24 `codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k/ASTRA42_GPU_REPORT.md` lines 3–7, 29–35 | SPANCONF-32 uses minimum pointer margin minus span-length, short-name and gap penalties. A hit replaces the record, a full miss requires at least minimum resident priority, oldest write loses ties. Its 256K score was 541/576. | S's window is deterministic lag admission. SPANCONF is keyed replacement. Two same-age candidates with distinct scores can receive opposite decisions. A lag mask cannot implement the table. The ragged traversal can consume an already selected set if positions and masks follow records. |
| D24 `codex_ultra_blitz_dec29/kernels103_graph_intelligence/KERNELS_103_DELTA_AND_CORE_IDEA.md` lines 14–22, archived comment 8235303550 | SiliKernels #103 separates clause-local binding from persistent graph state. SPAN-PTR-v2 got 5,760/5,760 operands yet both gates got 0/72 clean at 512K, with 1,872/2,664 true current facts called retract. | Identical operands under assertion and negation imply different writes. A key-only gate must fail one. Preserve scope and polarity before committing. Neither NoPE sharing nor higher cache capacity supplies the missing variable. |
| `repos/siliconcordat-weft/src/weft/` `compiler.py` lines 381–417, `cross_isa.py` lines 840–883, `certificate.py` lines 92–115 | For an adapter $BA$, $\|(W+BA)\|_2\le\|W\|_2+\|BA\|_2$. A strict positive contraction slack can pay for edits to $W_v,W_s$. | Weft computes quantized factors and scaled integer checks after numerical QR/SVD. For a proof attach rational upper bounds, e.g. verify $u^2I-W^TW\succeq0$ by exact congruence or use Frobenius bounds. Require the sum of base and update bounds below one. Changing state-dependent Q/K needs another term. |
| `repos/math0/certs/analysis-numerics/runge-kutta-butcher-stability/README.md` lines 1–12, `barrier.py` and `verify.py` | Polynomial residual checking over exact coefficient rings transfers to the cleared Lorentz factorization in §2 and to fixed-point scalar inequalities. | Positive denominators, recurrence hypotheses and analytic tanh identities need separate proofs. No existing RK certificate or comment-only Lean file verifies this model. |
| `track-s67-blockh4-and-reentrant-flip-ceer/RTX3080_S67_BLOCKH4_CEER_REPORT.md` §2.1, `track-s164-fourier-mux-holosphere-v5/REPORT.md` §2, `track-s131-rational-cayley-steering/REPORT_S131_RATIONAL_CAYLEY_STEERING.md` lines 42–59 | For orthogonal $U$, $UM_p(x)=M_{Up}(Ux)$ by dot-product invariance. SiliQuant $H_4/2$ blocks and HoloSphere's normalized $H_{256}/16$ permit exact dyadic basis tests. A fixed Cayley plane preserves the orthogonal complement. | The basis can change rounding cells, never the ideal conformal range. Along a vector perpendicular to $p$, a boost multiplies the observed coordinate by $\sigma$. A fixed-plane rotation outside that coordinate preserves it exactly. A state-chosen rotation need not. |

A relevant negative control is `track-s219-kv2bit-had16-rht/STAGE1_REPORT.md` lines 1–17. Its real 2.0625-bit KV variants in the displayed table fell to 0/40 passkeys versus 40/40 BF16. Those were different quantizers and models. The transferable requirement is to test recall alongside reconstruction error. For SF, any adaptive-K use of §8 would require a contractive state, an invariant restricted domain or an independently proved error estimate. An invertible onto sphere boost with two fixed poles cannot contract the entire sphere strictly. In fact a strict contraction would shrink its diameter.

## 10. Three decisions worth testing

These are proposed gates, chosen before running the experiments. No scores are implied. Use paired seeds 42, 123, 2026, fixed validation offsets and identical token streams within comparisons. On the specified RTX 4060 8 GB, cap peak allocation at 7 GiB, run arms sequentially and reduce microbatch uniformly with accumulation if needed. Record actual allocated and reserved peaks, backend, dtype and software versions. Separate a failed feasibility check from a failed scientific effect.

### 1 · Does lag suppression explain most of the gain on identical target bytes?

**Operator and null.** Run a $2\times2$ with all six heads rotary, fixed 2:1 GQA, F's $D=384$, six layers and Muon hybrid. Cross F pre-RMS residual versus §4 ideal capped boost with $\ell_j=\beta q_i^TR_{j-i}k_j-\lambda_h(i-j)$ versus exactly $\lambda_h=0$. Use the same explicit causal bias path even at zero. Initialize positive slopes as in D2. No NoPE change. Train 600 updates at effective batch 16, $T=256$, identical step-based cosine schedule. Use enwik8 if supplied under the documented split, with bundled Shakespeare as a separate feasibility run. For 64 fixed validation windows score only the final 128 targets under nested contexts of 256 and 2048 ending at the same byte. Also record far attention mass by lag and head.

**Kill gate.** Let $E_{r,d}$ be the paired long-minus-short BPC and $G=E_{\rm RMS,0}-E_{\rm boost,decay}$. Require every seed to have $G\ge0.20$, $E_{\rm RMS,0}-E_{\rm RMS,decay}\ge0.90G$ and $E_{\rm RMS,decay}\le0.03$. Kill the claimed dominant recovery if any inequality fails. This tests transfer to matched targets. It does not retroactively change the original path ratios. **Disposition.** Worth a small 4060 run after fixing the radius. A minimal F issue can already include the symbolic defect and zero-field gradient distinction.

### 2 · Can an exact ragged implementation beat two unpadded calls?

**Operator and null.** Use S §7 support and one online softmax per row, grouped indices, integer relative positions, rolling local history and preallocated donor append. Use a fixed-order second reduction for slope and past bias. The null is two head-group SDPA calls with identical unpadded KV, masks, scale, chunk offset and biases. Keep the padded path only as a historical reference. Time the attention sublayer including cache management and backward, with precomputed inputs common to both. Test $H=6,d_h=64,B=2,C=W=64,P=1024,4096$. Before timing, check $T=65$, $C/W=32/64,64/32$, partial tails, no donor bias and a nonzero bias against independent FP64 dense attention on small cases. Disable reduced-precision FP32 dot modes for parity.

**Kill gate.** For FP32 outputs and each of nine gradients require $\|\mathrm{err}\|_\infty/(1+\|\mathrm{ref}\|_\infty)\le 2\cdot10^{-4}$, zero dropped positions and no nonfinite outputs. Require identical scalar gradients across 20 replays on one build. In BF16 use 30 warmups and 100 alternating timed pairs per shape with CUDA events, synchronized at boundaries. Kill if median forward+backward speedup is below 1.20× or peak incremental allocation exceeds 85% of the unpadded control at either prefix. **Disposition.** First GPU priority. The tail/window fixes and backend pin are independently actionable S issues. Timing wins must survive the stronger control.

### 3 · Does rounding after a boost protect the expanding pole?

**Operator and null.** At one frozen residual site compare post-boost $Q_8^U(M_p(x))$ with pre-boost $M_p(Q_8^U(x))$, where $Q_b^U(x)=U^TQ_b(Ux)$, $U=I$ or repeated $H_4/2$. Same signed levels, one quantization each, same unrounded field and ideal boost reference. Keep the basis matched within each pair. The pre-boost squared error equals the input chord error times $\sigma_p(x)\sigma_p(Q_b^U(x))$ exactly. No corresponding lower bound forces post-boost rounding to win. Start with $D=384,\|p\|=2/5$, 4096 synthetic pairs per seed in each of $n^Tx\in[-1,-0.9]$ and $[0.9,1]$, uniform axial coordinate and isotropic perpendicular direction. Then replay one site on held-out states from experiment 1 without forcing alignment. Recompute subsequent layers normally.

**Kill gate.** For the dyadic basis require median per-seed ratio of mean squared post/pre error at most 0.60 on the expanding stratum, reported also for identity. Kill deployment if natural held-out BPC regresses by more than 0.005 against pre-rounding on any seed or if no held-out site has at least 1% of rows with $\sigma\ge1.5$. Count any zero code as failure. **Disposition.** CPU geometry first, then a 4060 replay only if the stratum exists. This tests one quantization boundary. It supplies no generic W8A8 claim and no evidence for replacing SF precession.

## 11. Certificate scope and replay

`symbolic` checks the radius defect, Lorentz chord numerator, tangent identities, endpoint slacks, Riccati time substitution, stereographic scaling, spinor coefficients and halving obstruction. `symbolic_group` checks the Lorentz quadratic form and full factorization with independent Gram symbols. `geometry` checks actual matrices, inverse, determinant, order, bracket, ball associator, tangent images and the flow subgroup in dimensions 2, 3, 4, 5, 9 and 16. Physical rescaling is tested in square dimensions and on a nonorthogonal 384-channel fixture with exact radical cancellation. The verifier also checks dyadic H4 equivariance. `quant` compares exact $A+B\sqrt n$ signs by squaring only after separating signs. It checks 4, 6 and 8 bits without approximating the normalization radical. `kernel_audit` tests the regular backward on one rational fixture. A failed check raises `ArithmeticError` even under optimization.

Run in this directory with `PYTHONDONTWRITEBYTECODE=1` exported.

```sh
python3 -I -B verify_mobius_operators.py
python3 -I -O -B verify_mobius_operators.py
python3 -I -B -W error verify_mobius_operators.py
```

On Python 3.14.8 all three invocations exited 0 with identical 397-byte stdout and empty stderr. The work directory contained no bytecode or cache directories. The receipt records the stdout digest.

The proof of each universal inequality uses the stated sign and domain conditions. Finite coordinate checks do not certify GPU execution, transcendental library accuracy, learned dynamics or language-model quality.
