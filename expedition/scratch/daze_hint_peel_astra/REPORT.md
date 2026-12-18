# DAZE hint portal · Which loop, which operator, which state?

**LPI-130 · local mathematical audit · 18 December 2026**
Scope is pure mathematics. All work products are confined to this directory. No private quotations or images are reproduced. No message was sent to the peer.

## 1. Decision on the central gap

**The proposed implication fails for the displayed single-valued operators. The missing identification for the original $H$ remains unverified.** The distinction matters. A meromorphic function, its square-root line, a loop in physical space and a family of eigenspaces are different objects. Agreement of a sign does not specify a map between them.

| Question | Sharp answer |
|---|---|
| What returns with $(-1)^m$? | The horizontal lift for $\tfrac12 d\log f$, also a unit vector lifted along the positive eigenline of an explicit two-real-parameter pencil built from $f$. |
| What returns unchanged? | Each single-valued meromorphic matrix or scalar germ, including the finite delay determinant, the Cayley load and the resolvent around an isolated eigenvalue. The infinite family can lack a spectral loop altogether. |
| Does a seam give a state? | An actual $-1$ **eigenvector** of the spectral Cayley transform of $H-tI$ does. A background seam, a determinant phase, or a point of continuous spectrum does not suffice. |
| What is the strongest test here? | In a specified infinite delay graph, a rank-one relative determinant can tend to zero with no eigenvector. At nonresonant heights the missing condition is exactly finite radial slope. Even a genuine eigenvector can coexist with a natural boundary. |
| Does the hint resolve an RH wall? | None of W-1 through W-4. W-5 separates parity, full multiplicity and completeness of the divisor. |
| What survives from Pascal? | A binomial involution, exact step reversal after recentering, and full order recovery from normalized jets. The proposed finite-mesh vanishing tower is false. |

### Primary context and evidence boundary

I inspected the four-page guide and the three images in the local `12-17` folder, including the abstract and follow-up, and read the local `math0` branch `feat/prime-mirror-cayley-scattering` at commit `444b8df7d2bbdaf83d122c03fdfa24807f9c9ff1`. The local tracking ref and #180 receipt agree. In `studies/prime-mirror-cayley-scattering` I checked the study README, report and Lean sources `PrimeMirrorCayley/Basic.lean` and `Scattering.lean`. That project uses Lean/Mathlib 4.33.1. This companion uses the requested independent Init-only 4.36.0 option.

The guide describes radial scaling, delay cells, a relative vacuum, a bordered comparison, state reconstruction and positive delay. The abstract gives a marked source equation. The supplied material lacks the full technical manuscript, a domain-level definition of the original operator and a connection over the punctured spectral base with an intertwiner. A claimed map or comparison is a hypothesis to check. A counterexample to a proposed deduction from the available data does not adjudicate unspecified extra hypotheses.

The prior Lean results give a precise starting point. `T4_isometric_fixed_point_confinement` assumes a nonzero fixed point and its propagated $\ell^2$ vector. `T5a_vacuum` requires an invertible reference denominator. `T5b_prime_mirror` proves finite reflection and off-line nonvanishing for arbitrary real bases greater than one. Lean's total field division in `DV` assigns a value even at denominator zero. Only regular values and the analytically continued quotient germ have the intended spectral meaning. `T6_helicoid_*` controls a metric limit. None of these statements constructs the missing lift or proves the source-to-domain map.

**Evidence labels.** General mathematical results below have derivations. `Lean` refers to algebraic statements in the companion, `Python` to exact finite certificates. Analytic limits, spectral domains and number theory are paper arguments or cited inputs. N0 covers classical mechanisms, N1 the local combination of tests and proofs. No priority, RH, zero simplicity or global spectral equivalence claim is made.

## 2. Turn zero · SOP-19 and Law 5

After inspecting the primary context I used [the stripped input](primitives.txt) with the requested title. The file [sop19_interpose.json](sop19_interpose.json) is the original JSON result. The local test plan and input hashes are in [tests.md](tests.md) and [test-design.sha256](test-design.sha256). They describe the integrated replay design, with no claim of blinded preregistration.

```bash
python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" \
  --title "Half-Log Holonomy, Cayley Seam Transport and Signed Pascal Reversal" \
  --text "$(cat primitives.txt)" --json > sop19_interpose.json
```

Stage A retained a half-residue connection, a double cover, a unitary reflection, a diagonal exponential, a relative determinant, a resolvent, an integer triangular transform, a jet filtration, a Hankel form and a real symmetric eigenline. Stage B retained their domains, actions, kernel conditions and conserved or discarded data. The archive was available. Four of seven keyword categories fired, with scores 5 for architecture, 3 for optimization, 2 for pure mathematics and 1 for historical material. Biology, physical engineering and verification scored zero. No empirical transfer follows from a score.

| Direct retrieval, in rank order | Audit of the proposed transfer |
|---|---|
| W4Z quaternion holonomy | On a fixed axis, the spin lift $q=\cos(\theta/2)+\mathbf k\sin(\theta/2)$ projects to rotation by $\theta$. At $2\pi m$ its endpoint is $(-1)^m$. This is the same covering homomorphism on the circle. A general Hopf phase varies continuously and need not be a sign. |
| S85 mesh transformations | Its signed two-sheet graph uses $(v,\epsilon)\mapsto(w,\epsilon\sigma_{vw})$. Lifting a subdivided loop changes sheet by $\prod\sigma$. Use transition signs between local square roots. This gives the exact discrete cocycle, without constructing a physical connection. |
| S76 loop Schur | Eliminating an invertible block preserves a kernel by the explicit map in section 4 below. A form $(I-U)^*G^{-1}(I-U)$ with positive definite $G$ detects the same kernel. Its eigenvalues are the squared singular values of $G^{-1/2}(I-U)$. Its determinant loses the complex winding. |
| S84 and S83 meshes | Edge signs change by vertex gauges, triangle products are invariant and their product over a tetrahedron is $1$ since each edge occurs twice. This checks consistency only. A flat sign system on a filled disk must have trivial boundary holonomy. An odd loop needs a puncture or a defect. |
| Foundation-0/hawking | No supplied map from that repository's data to this domain, connection or divisor. No transfer admitted. |
| S113 multisensor | Split observations have no specified invertible map to analytic jets or a complex log derivative. Finite sampling fails the polynomial insertion test in section 6. |
| S155 Woodbury | For a rank-one update, $\det(I-vw^*)=1-w^*v$ and the inverse requires that scalar to be nonzero. The determinant reduction transfers exactly. An inverse at the candidate crossing is forbidden by its own denominator. |

I checked the W4Z findings and the S83–S85, S76 and S155 local reports for the corresponding mechanisms. A covering radius, a sign-pruning mask and an integer divisor sieve have no implied relationship to a branched cover or analytic divisor. The genuine finite-difference and binary Walsh transfers are derived in section 7. The physical and verification questions receive independent proofs and checks below.

## 3. Test A · Compute the transports before comparing them

### 3.1 Half-log and real sign

Let $f$ be meromorphic, neither identically zero nor infinite, and write $f(s)=(s-s_0)^m g(s)$ in a disk, with $m\in\mathbb Z$ and $g$ a holomorphic unit. Work on the punctured disk. For $\nabla=d-\tfrac12 df/f$ the horizontal equation is $dy=\tfrac12(df/f)y$. A local solution is a constant times $\sqrt f$. For a closed path avoiding the divisor,

$$
 \operatorname{Hol}_f(\gamma)=\exp\left(\tfrac12\oint_\gamma df/f\right)
 =(-1)^{\mathrm{wind}(f\circ\gamma,0)}.
$$

A positive meridian contributes $(-1)^m$ since $g$ has a logarithm on the disk. Repetition multiplies the exponent by the winding number. On a plane domain with the loop bounding a chain in the domain the argument principle gives the sum of enclosed orders with indices. A pole of order one has the same sign as a zero of order one. The residue of $df/f$, including its sign, retains the integer. The connection form in the convention $d+A$ has residue $-m/2$.

For a real analytic carrier $F(t)=(t-t_0)^m u(t)$, $u(t_0)\ne0$, the ratio of the signs immediately to the right and left is $(-1)^m$. This applies to Hardy's real carrier where the local phase is smooth and nonzero and the zero order is unchanged. A real interval through a zero is not a loop in its punctured complex neighborhood. An analytic real-on-line function can have a double zero without a change of sign.

**Exact comparison criterion.** Let $F$ be another nonzero meromorphic function on the same base with both divisors removed. The two square-root flat lines are isomorphic precisely when
$$
 \frac{1}{2\pi i}\oint_\gamma d\log(F/f)\in 2\mathbb Z
 \quad\text{for every closed }\gamma .
$$
Indeed this is equality of their characters. Integrate the half-difference from a basepoint and exponentiate to obtain a single-valued gauge, choosing its initial value so $b^2=F/f$. Multiplication by $b$ intertwines the horizontal equations. Conversely such a root forces even winding. Locally this is equality of orders mod two. On a multiply connected domain add all periods, since even an everywhere nonzero function can wind. Equality in a specified trivialization requires equality of connection forms for all paths. Even a local unit can alter open-path transport. A general vector transport must first exhibit a preserved line or an explicitly identified cover, with this character and the claimed intertwiner.

### 3.2 The actual algebraic family

Use $s=\tfrac12+it$ on the line, $\lambda=-i(s-\tfrac12)$ for the spectral coordinate, $L_j=\log p_j>0$, $Z=\operatorname{diag}(e^{-(s-1/2)L_j})$, $V$ constant unitary. Put
$$
 N=I-VZ,\quad B=I+Z,\quad G=Z(I+Z)^{-1},\quad
 M=NB^{-1}=I-(V+I)G,\quad D_V=\det M .
$$
In finite dimension the delays are entire. The following are single-valued as meromorphic germs wherever specified.

* $D_V=\det N/\det B$ has integer order $\operatorname{ord}\det N-\operatorname{ord}\det B$. On a regular chart for $B$ it is holomorphic. At $V=-I$, $N=B$ and $M=I$, so $D_{-I}\equiv1$ even after removable continuation. The reference boundary condition and the relative determinant have different roles.
* The question's $S_V=(Z-I)(Z+I)^{-1}=2G-I$ is independent of $V$. Its entries are $-\tanh((s-\tfrac12)L_j/2)$. Each $z_j=-1$ gives a simple pole. The cell $\Theta_j=(z_j-r_j)/(1-r_jz_j)$ with $r_j=p_j^{-1/2}$ is a different meromorphic function. Its defect is $(1-r_j^2)(1-|z_j|^2)/|1-r_j z_j|^2$. Neither formula extracts a square root.
* At an isolated eigenvalue $t_0$ of a self-adjoint $H_a$, split off the spectral projection $P$. Then $(H_a-\lambda I)^{-1}=-P/(\lambda-t_0)+R_{\rm reg}(\lambda)$ with $R_{\rm reg}$ holomorphic. Pole order is one even for rank $m>1$. At continuous or nonisolated spectrum such a punctured resolvent disk need not exist. If the resolvent variable is denoted $s$ it must be in the spectral coordinate. A literal nonreal $s$ lies in the self-adjoint resolvent set.

**Obstruction theorem.** Analytically continuing any of these single-valued germs around a puncture returns the original germ, as each Laurent exponent is integral. A meromorphic matrix has no intrinsic parallel transport merely by being a matrix. Even the pure gauge $dY=dM\,M^{-1}Y$ on the invertible locus gives $Y(s)=M(s)M(s_b)^{-1}Y(s_b)$, hence identity return. No single-valued change of frame conjugates this return into $-1$ on a nonzero invariant line. Eigenvalue branches or moving eigenspaces require a separate analysis.

For an exact counterexample take one actual delay, $V=1$, near $s=1/2$. The local coordinate $u=(1-z)/(1+z)$ has $u'=L/2$ there. Equivalently $z=(1-u)/(1+u)$. Then $D_1=u$, $S_V=-u$, and on $u=w^2$ the deck operation $w\mapsto-w$ fixes $u,-u,1/u$ and reverses $w$. Taking $m$ identical channels gives $D=u^m$. Taking $V=-1$ gives $D=1$ in the same chart.

**Reflection is a different operation.** For $s^\sharp=1-\bar s$, $Z^\sharp=\bar Z^{-1}$. Write $N^\sharp=(-V)(I-V^*\bar Z)\bar Z^{-1}$ and $B^\sharp=(I+\bar Z)\bar Z^{-1}$. Taking determinants, cycling factors and transposing gives
$$
 D_V(s^\sharp)=\det(-V)\overline{D_V(s)},\qquad |\det(-V)|=1.
$$
Indeed $\det(I-V^*\bar Z)=\det(I-\bar Z V^*)=\overline{\det(I-VZ)}$. On the line a constant half-phase makes $D_V$ real where regular. Reflection is antiholomorphic. It is not continuation of a branch around a meridian. If all moduli are strictly below one or all strictly above one, $VZx=x$ contradicts equality of norms for nonzero $x$. Mixed moduli defeat this, e.g. swap two coordinates with delays $2,1/2$.

### 3.3 What the geometry specifies

The positive radial quantity $u=(R-r_0)^2$ in this paragraph is a spatial coordinate. For $u>0$, $u^{-s/2}=\exp(-s\log u/2)$ is entire in $s$. Fixed real half-density weights and the length factor $\sqrt{r^2+a^2}$ for real positive radius are unchanged by a spectral loop. In the coordinate $x=\tfrac12\log u$, the weighted mode $u^{1/4}u^{-s/2}$ becomes $e^{-itx}$ on the line. It has constant modulus and is not by itself an $L^2(dx)$ eigenstate on the full real axis. A unitary identification of Hilbert spaces preserves this distinction.

A physical turn on a helicoid with nonzero pitch has axial displacement $2\pi a$. It needs a quotient or seam to close. With antiperiodic gluing the seam factor on $n$ spatial traversals is $(-I)^n$. The entire propagation around a delay loop includes the delay too. With the scalar gluing $-1$, a fixed wave needs $-e^{-itL}=1$. The spatial winding $n$ and spectral order $m$ are independent until a map identifies them mod two.

For comparison only, take the ordinary warped metric $dr^2+b(r)^2d\theta^2$ with $b=\sqrt{r^2+a^2}$ on a periodic quotient. In frame $(\partial_r,b^{-1}\partial_\theta)$ the connection sends the first frame vector to $b'(r)$ times the second per unit angle. Parallel vectors rotate by $-2\pi b'(r)=-2\pi r/\sqrt{r^2+a^2}$ mod $2\pi$ at fixed radius. This varies with radius. It is a calculation for that chosen metric and gluing, not a definition of the peer's spectral connection. The guide specifies no horizontal equation on the punctured $s$-disk for the determinant line, a spin lift or the event phase. Its extra monodromy is **underdetermined**. Adding a flat sign line can change it while leaving the displayed local scalar families intact.

### 3.4 Two exact ways to obtain the half-phase, and a false shortcut

1. Pull back the square map $\mathbb C^\times\to\mathbb C^\times$ along $D_V$. Its local section $y^2=D_V$ obeys $dy/y=\tfrac12\,\mathrm{tr}(M^{-1}dM)$ by differentiating the determinant on the invertible locus. The character is $(-1)^{\operatorname{ord}D_V}$ locally. A spin or metaplectic implementation must prove that its lifted path has this very covering character. The name alone supplies no winding map to $\Lambda$.
2. For $f=x+iy\ne0$, let $A(f)=\left(\begin{smallmatrix}x&y\\y&-x\end{smallmatrix}\right)$. With $f=r e^{i\theta}$ its eigenvalues are $\pm r$ and the positive unit vector is $v=(\cos(\theta/2),\sin(\theta/2))$. Since $v^Tdv=0$, the projected real connection transports it horizontally. Its return is $(-1)^{\mathrm{wind}(f)}$. The real-linear identification $v\mapsto\sqrt r(v_1+i v_2)$ sends that horizontal frame to $\sqrt f$ and may be extended on the complexified line. This is an explicit Berry/Longuet-Higgins realization. For $f=z^m$ it is the pullback of a cone, with a higher-order degeneracy for $m>1$. Shifting by $3I$ preserves the line on $|f|\le1$ and removes zero energy everywhere there. Thus even this exact realization need not produce a zero-energy mode of the pencil, much less one of $H$.
3. For a single-valued skew matrix of even size in a fixed frame, $\det A=\operatorname{Pf}(A)^2$ and the Pfaffian is polynomial in its entries. All determinant orders are even. The skew block $\left(\begin{smallmatrix}0&M\\-M^T&0\end{smallmatrix}\right)$ has Pfaffian $\pm\det M$, giving a square of the original determinant. Orientation-reversing frame transitions can change a Pfaffian via $\operatorname{Pf}(Q^TAQ)=\det(Q)\operatorname{Pf}(A)$. Such a line needs specified transition functions and a proof of its orientation character.

## 4. When a crossing really gives an eigenvector

### 4.1 The spectral Cayley transform and the source equation

For a self-adjoint $H$ let $A=H-tI$ on its actual domain, $t\in\mathbb R$. The unitary
$$
 C_H(t)=(A-iI)(A+iI)^{-1},\qquad C_H(t)+I=2A(A+iI)^{-1}
$$
satisfies
$$
 \ker(C_H(t)+I)=(A+iI)\ker A .
$$
The inverse maps into $\operatorname{Dom}H$ and is injective. This proves equivalence for **point spectrum**. On $L^2[-1,1]$ multiplication by $x$ at $t=0$ gives $-1$ in the spectrum of $C_H(0)$, with no eigenvector since a singleton has measure zero. A separate constant seam $-I$ can also be paired with $H=[2]$ at $t=0$, with trivial $\ker H$. Neither is the required eigenvector test. The loaded $S_V$ in section 3 is a different expression. For example its value at $z=1$ is $0$.

Here is a sufficient comparison for the original problem. If an analytic index-zero Fredholm pencil $M(t)=I+K(t)$ with trace-class $K$ has zero Fredholm determinant, $M(t)$ has a nonzero kernel. One needs a reconstruction $J_t:\ker M(t)\to\operatorname{Dom}H$ with $(H-t)J_t=0$ and a left inverse there, or at least a nonzero image. To infer the determinant zero from $\Lambda$ requires an independent local divisor identity such as $\det M=E\Lambda$ with $E$ a holomorphic unit after known pole factors are separated. For a converse or equality of dimensions, prove surjectivity onto $\ker(H-t)$ too. A unit local factor need not be bounded on a whole strip.

The marked alternative in the abstract has genuine force. If $M(s)x_s=E_0(s)b^*(s)e_0$ and a bounded inlet functional has value one on $x_s$, evaluation at a zero gives a nonzero kernel vector **provided** the equation and the finite state extend there in the required domains. A pole in another component can destroy evaluation. For example $M(z)=\left(\begin{smallmatrix}1&-z\\0&z^2\end{smallmatrix}\right)$ sends $(1,1/z)$ to $(0,z)$. At zero the kernel is spanned by $(0,1)$ and has no inlet-one state for the first inlet. The determinant alone does not repair this.

**Where the original arithmetic implication would enter.** Suppose, for each zero $\rho$ in the open strip, the marked kernel can be carried without annihilation to $\eta\in\ell^2\setminus\{0\}$ and $Z(\rho)\eta\in\ell^2$ satisfying $\eta=W Z(\rho)\eta$ for the specified isometry $W$. Then
$$
 0=\|\eta\|^2-\|Z(\rho)\eta\|^2
  =\sum_p(1-p^{1-2\Re\rho})|\eta_p|^2.
$$
The two finite squared norms justify the sum. Every nonzero term has one strict sign off the line, forcing $\Re\rho=1/2$. This is the conditional confinement proved in the earlier study. It needs neither a lift nor a proof of simplicity. For the stronger claim of an eigenvector of the original operator, one must still prove membership in its domain and the eigen-equation. In particular, the graph model below imposes an additional length weight.

A usable elimination certificate for $T=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)$ with invertible $D$ is
$$
  v\longmapsto (v,-D^{-1}Cv),\qquad
  \ker(A-BD^{-1}C)\ \simeq\ \ker T .
$$
Block multiplication proves this with projection as inverse, assuming domain compatibility. Bordering can instead **remove** a kernel. The block $\left(\begin{smallmatrix}b&1\\1&0\end{smallmatrix}\right)$ has determinant $-1$ even at $b=0$. Invertibility of a bordered family alone cannot prove nonvanishing of the original scalar. A comparison that discards a minor, or divides by the disputed scalar, fails this test.

### 4.2 Delay graph and a finite crossing theorem

The following is a fully specified comparison model, without identifying it with the original operator. Take finitely or countably many intervals $[0,L_j]$, $\inf L_j>0$, and unitary $V$ on the boundary space. On $\bigoplus_j L^2(0,L_j)$ use
$$
 H_V=i\,d/dx,\qquad
 \operatorname{Dom}H_V=\{f\in\bigoplus_j H^1(0,L_j): f(0)=V f(L)\}.
$$
Here $f(L)$ denotes the vector of right traces. Uniform endpoint estimates on fixed short collars give bounded traces to $\ell^2$. Piecewise linear functions on disjoint endpoint collars realize arbitrary pairs of $\ell^2$ traces with controlled $H^1$ norm. Integration by parts gives the endpoint difference of inner products times $i$. It vanishes on the unitary graph. Testing an adjoint vector first against compactly supported functions forces componentwise $H^1$ with square-summable derivatives, then against all endpoint data forces the same unitary boundary condition. This proves self-adjointness.

Solving the eigen-equation on each edge gives the exact criterion
$$
 f_j(x)=\eta_j e^{-itx},\quad
 \eta=V Z_t\eta,\quad Z_t=\operatorname{diag}(e^{-itL_j}),\quad
 0<\|f\|^2=\sum_j L_j|\eta_j|^2<\infty . \tag{1}
$$
The derivative norm is $|t|\|f\|$. With finitely many channels the mass bound is automatic. When $B$ is invertible an $M$-kernel vector $y$ gives $\eta=B^{-1}y$. A spectral vector of a different boundary system needs its own proof of (1) or its analogue.

**Finite relative-order theorem.** Let $U(t)=V e^{-itL}$ and $K=\ker(I-U(t_0))$, $k=\dim K$, $d=\#\{j:e^{-it_0L_j}=-1\}$. Then
$$
 \operatorname{ord}_{t_0}\det(I-U)=k,\qquad
 \operatorname{ord}_{t_0}D_V=k-d,\qquad
 \operatorname{Hol}_{\sqrt{D_V}}=(-1)^{k-d}. \tag{2}
$$
Indeed $U(t_0)$ is unitary so $K$ reduces it and the complementary block of $I-U(t_0)$ is invertible. Both off-diagonal blocks vanish there. With $h=t-t_0$, the Schur complement on $K$ is $ihP_K L|_K+O(h^2)$ since $(I-U)'=iUL$. The compression is positive definite, giving a nonzero leading determinant coefficient of degree $k$. Every vanishing factor of the denominator is simple. This proves (2), also for a removable quotient. Without a nonsingular crossing form the scalar pencil $[h^2]$ has nullity one and order two.

| Scalar case | $k$ | $d$ | Local order of $D$ | Half-log sign | Physical mode |
|---|---:|---:|---:|---:|---|
| $V=1,\ z=1$ | 1 | 0 | 1 | $-1$ | yes |
| $V=1,\ z=-1$ | 0 | 1 | $-1$ | $-1$ | no |
| $V=-1,\ z=-1$ | 1 | 1 | 0 | $+1$ | yes |
| $V=-1,\ z=1$ | 0 | 0 | 0 | $+1$ | no |

The two rows for each sign disprove a sign-only decision rule. If $d=0$, an odd meridian of the **proved lift of this determinant** does force a mode in the finite graph. Even $k>0$ still gives a positive sign. The Pascal test on the numerator recovers more information. At fixed $t_0$, the first nonzero normalized difference of $\det(I-U)$ gives $k$, including even $k$. For the swap of channels 1 and 2 with channel 3 fixed, lengths $1,2,3$ and $X=e^{-it}$, the numerator is $(1-X^3)^2$, the denominator at $X=1$ is 8 and the kernel has basis $(1,1,0),(0,0,1)$. The second jet in $X$ is 18. The first is zero. This is a direct operator link between the stencil and mode multiplicity.

## 5. Infinite delays · A sharper obstruction and a positive rescue

### 5.1 Which continuation actually exists?

For $L_p=\log p$ write $\delta=\Re s-\tfrac12$. On the right, $|z_p|\le 2^{-\delta}<1$. On the left $|z_p^{-1}|\le 2^\delta<1$ and $G=(I+Z^{-1})^{-1}$. The bounded operator $G$ is norm holomorphic on each open half-plane separately, by locally uniform exponential bounds on derivatives. When $V+I$ is trace class, $M-I$ is trace class there. For $Mx=0$ put $\eta=(I-G)x$, $Z\eta=Gx$. Then $\eta=VZ\eta$ and off-line strict norm imbalance forces $\eta=0$, hence $x=0$. The index-zero Fredholm alternative gives invertibility and $D_V\ne0$ on each side. Since $G(s^\sharp)=I-G(s)^*$,
$$
 M(s^\sharp)=(-V)\,[I-(I+V^*)G(s)^*] .
$$
Multiplicativity and cycling the trace-class perturbation give the same reflection with $\det_F(-V)$. The hypotheses matter. Raw $Z$ is trace class only when $\Re s>3/2$ by the prime reciprocal sum, and is unbounded on the left. Taming does not identify the resulting determinant with an arithmetic section.

There is no loop winding around a boundary point within one of these half-planes. Indeed the reference frequencies $(2k+1)\pi/L_p$ are dense on the real $t$ axis, with nearest error at most $\pi/L_p$ for each $p$. Each such point is a pole in one diagonal entry of the Cayley load. A bounded-operator meromorphic extension across an interval would have a nondiscrete set of poles. Also $\|Z_{t+\pi/L_p}-Z_t\|=2$ for arbitrarily small increments. Taking an infinite limit before analytic continuation can change the question from trivial monodromy to **undefined monodromy**. The determinant may cancel every pole, as it does in the vacuum.

The graph of section 4 with unbounded lengths has $\sigma_{\rm ess}(H_V)=\mathbb R$ for every unitary $V$. Choose a smooth unit $L^2$ bump $\chi$ supported inside $(0,1)$, set $f_j=L_j^{-1/2}\chi(x/L_j)e^{-itx}$ on successive long edges and zero elsewhere. These orthonormal domain vectors satisfy $\|(H_V-t)f_j\|=\|\chi'\|/L_j\to0$. Weyl's criterion proves the claim. Embedded eigenstates remain possible. The isolated-resolvent calculation cannot be presumed here. Dense pure point spectral measures are also compatible with essential spectrum.

### 5.2 Rank-one model with an exact boundary criterion

Let $V=-I+2uu^*$, $\|u\|_{\ell^2}=1$, $a_j=|u_j|^2$. This is a self-adjoint unitary and $V+I$ has rank one. For $\delta>0$ let $r_j=e^{-\delta L_j}$, $z_j=e^{-itL_j}$. The rank-one determinant identity gives
$$
 D_\delta(t)=1-2u^*G u
   =\sum_j a_j\frac{1-r_jz_j}{1+r_jz_j},
 \qquad
 \Re D_\delta(t)=\sum_j a_j\frac{1-r_j^2}{|1+r_jz_j|^2}. \tag{3}
$$

**Boundary slope theorem.** Assume $z_j\ne-1$ for every $j$ at the chosen $t$. Then $t$ is an eigenvalue of this graph exactly when
$$
 D_\delta(t)\longrightarrow0,\qquad
 \lim_{\delta\downarrow0}\frac{\Re D_\delta(t)}{\delta}
   =2\sum_j\frac{L_j a_j}{|1+z_j|^2}<\infty . \tag{4}
$$
The identity for the limit also holds with value $+\infty$. For each summand divide by $\delta$ and take the limit. The inequality
$$
 4|1+rz|^2-(1+r)^2|1+z|^2=2(1-r)^2(1-\Re z)\ge0
$$
bounds it by $4a_j\tanh(\delta L_j/2)/(\delta|1+z_j|^2)\le2L_j a_j/|1+z_j|^2$. Use dominated convergence for a finite sum of bounds and Fatou's lemma for infinite total mass. With finite slope, $\eta_j=u_j/(1+z_j)$ has finite weighted norm, and Cauchy–Schwarz gives $\sum_j a_j/|1+z_j|<\infty$. The same denominator bound permits termwise passage in $D_\delta$. Equation (1) is $(I+Z_t)\eta=2u(u^*Z_t\eta)$. Every nonzero solution is a multiple of this candidate and the remaining equation $2u^*Z_t\eta=1$ is precisely the zero limit of $D_\delta$. With that normalization the slope is twice the wave mass. A resonant reference channel requires separate uneliminated equations.

**Two exact outcomes at $t=0$.** Here $D_\delta=\sum a_j\tanh(\delta L_j/2)\to0$ for every $u$. Its slope is $\frac12\sum a_jL_j$. Choose primes $p_n$ with $L_{p_n}\ge n^2$ and all other coordinates zero.

* Take $u_{p_n}\propto1/n$. The only boundary fixed line is $\mathbb C u$, with infinite weighted mass since each unnormalized contribution is at least 1. Thus a genuine boundary zero limit and a nonzero $\ell^2$ fixed point coexist with **no eigenstate**. This is not a holomorphic simple zero.
* Take $u_{p_n}\propto1/(n\sqrt{L_{p_n}})$. The mass is finite by $\sum n^{-2}<\infty$. The wave exists. For finite support on a single channel the stronger meromorphic picture also holds.

**Natural boundary in both infinite-support cases.** For each active channel at each of its reference frequencies, (3) gives $\Re D_\delta\ge a_j\coth(\delta L_j/2)\to+\infty$. Active frequencies are dense. Meromorphic continuation across any interval would require dense poles. Thus even rank-one coupling and a genuine eigenvector need not provide a spectral meridian for $\sqrt{D_V}$. This refutes a general inference from trace class off the line. It makes no assertion that the original coupling has this property.

### 5.3 A test that does not require finite rank

For arbitrary unitary $V$ in this graph, at a nonresonant height put $G_\delta=rZ_t(I+rZ_t)^{-1}$ with diagonal $r$, $M_\delta=I-(V+I)G_\delta$. A necessary and sufficient test is the existence of a **fixed** $w\in\ell^2\setminus\{0\}$ such that
$$
 M_\delta w\to0\ \text{in norm},\qquad
 \liminf_{\delta\downarrow0}\delta^{-1}
   \Re\langle w,(I-2G_\delta)w\rangle<\infty . \tag{5}
$$
Apply the bound in (4) with weights $|w_j|^2$. It gives finite mass for $\eta_j=w_j/(1+z_j)$ and norm convergence $(I-G_\delta)w\to\eta$ by domination. Hence $G_\delta w\to Z_t\eta$, so the first condition is exactly $(I+Z_t)\eta=(V+I)Z_t\eta$. Conversely set $w=(I+Z_t)\eta$ for an eigenstate and reverse the proof. No determinant or boundary continuation is required. This is a concrete target for a marked source after proving that the peer's operator and mass norm are the ones being used. Vectors depending on $\delta$ that escape along longer edges cannot substitute for the fixed $w$ in this proof.

## 6. Test B · Five walls and exact negative controls

### W-1 · The pole at one

$b^*(s)=\zeta(s)/\zeta(s+1)$ has a simple pole at $1$ with residue $1/\zeta(2)=6/\pi^2$. Shifting the denominator leaves the pole. In $0<\Re s<1$ the denominator is a holomorphic unit by absolute convergence. Each finite Euler truncation at one is $\prod_{p\le P}(1+1/p)$, finite but divergent in the limit. Each finite relative $D_V(1)$ is regular and nonzero by strict contraction. So is the trace-class relative model in section 5 under its hypotheses. A unit times that determinant cannot have the pole on a domain containing $1$. The half-sign of $b^*$ there is $-1$, versus $+1$ for the regular unit. This is a consistency test, not a cure. Specify the domain and remove a known factor such as $s-1$, or account for it explicitly. An assertion restricted to the open critical strip is not directly contradicted by a boundary pole.

### W-2 · The archimedean factor

Use $\zeta(s)=\chi(s)\zeta(1-s)$, $\chi(s)=\pi^{s-1/2}\Gamma((1-s)/2)/\Gamma(s/2)$, as in [DLMF 25.4](https://dlmf.nist.gov/25.4). If $\zeta=E D_V$ on a symmetric region, then where the ratios are regular
$$
 \frac{E(1-\bar s)}{\overline{E(s)}}=\frac{\chi(1-\bar s)}{\det(-V)} .
$$
The gamma recurrence gives $\chi(-1/2)=-1/(4\pi)$ and $\chi(-3/2)=-3/(16\pi^2)$. The modulus is not constant. The [standard vertical-strip gamma asymptotic](https://dlmf.nist.gov/5.11#E9) also gives $|\chi(1-\bar s)|\sim(|t|/2\pi)^{\Re s-1/2}$. Taking a half-log discards local unit information essential to this equation. For $\Delta=E b^*$ the corresponding arithmetic mirror ratio for $b^*$ has the additional factor $\overline{\zeta(s+1)}/\zeta(2-\bar s)$. Completed $\xi$ already incorporates the archimedean and pole factors and has symmetric reflection. These are distinct targets. The wall constrains the proposed normalization and comparison, without ruling out a correctly completed construction.

### W-3 · What distinguishes the prime system?

Positive delays, finite reflection and the fixed-point norm argument need only $p_j>1$. The same proof works on $3/2,5/4,7/3,11/10$. [Diamond, Montgomery and Vorhauer](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/46253/208_2005_Article_638.pdf) construct generalized primes with zeta zeros approaching the line $\Re s=1$ along $\sigma=1-a/\log t$. This tests the universality of the delay argument. Independently, the [Davenport–Heilbronn example studied by Bombieri and Ghosh](https://www.mathnet.ru/links/e7afb6db5b1455efb3e6e6d7bfb33906/rm9410_eng.pdf) tests reliance on a functional equation without the required Euler structure. These examples attack different subsets of hypotheses. Neither refutes RH for $\zeta$. Every meromorphic example has the same local half-log rule. A successful comparison must use further arithmetic information that the substitutions fail to preserve.

### W-4 · Independent unit or circular quotient?

At a candidate zero, $E=\Delta/b^*$ is a unit exactly when the orders agree, assuming meromorphic continuation of both nontrivial functions. Defining a quotient cannot prove that agreement. At $\rho=3/4+2i$, let $\alpha=1-\bar\rho$ and
$$
 B(s)=\frac{(s-\rho)(s-\bar\rho)}{(s-\alpha)(s-\bar\alpha)} .
$$
The identity $|s-\rho|^2-|s-\alpha|^2=(1-2\Re\rho)(2\Re s-1)$ gives $|B|=1$ on the line. $B$ is a unit on the Euler anchor $\Re s>1$. Replacing the arithmetic section by $B b^*$ inserts a zero and makes a previously unit quotient $E/B$ singular at $\rho$. Even stronger, $B^2$ changes **no half-log character on the common complement**, while inserting even orders. Boundary modulus and all those characters together cannot certify the unit.

An independently proved holomorphic unit and exact equality on an open anchor do extend the identity by the identity theorem on a connected continuation domain. The counterexample concerns insufficient observations, not equality of analytic germs on an open set. An outer function in a specified Hardy or Smirnov space carries additional boundary conditions. A local holomorphic unit alone does not assert outerness. No such factorization or global bounds are established by parity.

### W-5 · Even multiplicity and off-line blindness

**Impossibility theorem.** The map taking a real-on-line holomorphic carrier to its real sign changes and local half-log characters at observed real zeros cannot recover its divisor. Even the half-log character on the full common punctured base factors through the divisor mod two locally, with possible global period data. For the real-sign tests use $t=-i(s-\tfrac12)$.

* $t^2$ has order two, no real sign change and trivial square-root return. The values at the zero itself can detect vanishing. The sign character alone cannot distinguish order $0$ from $2$, or $1$ from $3$.
* $t^2+c^2$ is strictly positive on real $t$ and has zeros $\pm ic$. For $c=1$ these lie outside the critical strip. For $c=1/4$ they correspond to $s=1/4,3/4$ inside it. Thus $t^2-1$ and $(t^2-1)(t^2+c^2)$ have identical sign observations, including the real zero set and simple orders at $\pm1$, while the biquadratic has two extra zeros. A small spectral loop around **one** extra simple zero detects it. A loop enclosing both returns $+1$. Squaring the positive factor makes even individual loops blind to the added orders.
* For any finite nonempty set of real sample nodes $a_j$ and any jet cutoff $r$, take $Q(t)=1+\epsilon\prod_j(t-a_j)^{2(r+1)}$ with $\epsilon>0$. This nonconstant polynomial is positive on $\mathbb R$ and equals 1 through jet $r$ at every node. Multiplying by $Q$ preserves those jets and all real signs while adding nonreal zeros. If reflection in $t\mapsto-t$ is required use a symmetric node set. This gives a finite-data lower bound. Exact full analytic data at an accumulation set would be a different premise.

**Finite Dirichlet-polynomial control.** Put $X=16^{1/2-s}=4\,16^{-s}$ and
$$
 P(X)=(X^2+1)(X-2)(2X-1)=2X^4-5X^3+4X^2-5X+2 .
$$
$P(X(s))$ is an ordinary finite Dirichlet polynomial supported on $16^k$ for $0\le k\le4$. It is reciprocal, $X^4P(1/X)=P(X)$. The completed carrier $F=-P(X)/X^2$ is a finite Laurent polynomial in $X$, invariant under $s\mapsto1-s$. On the line $y=X+X^{-1}=2\cos(t\log16)$ and
$$
 F=y(5-2y),\qquad 5-2y\ge1.
$$
It has exactly the same signs and simple line zeros as $y$ at $X=\pm i$. The other simple roots $X=2,1/2$ occur at real parts $1/4,3/4$, repeated at heights $2\pi k/\log16$. The completion introduces no finite zeros because $X$ never vanishes and $X'=-X\log16\ne0$. This is an exact finite symmetry control, not the classical Davenport–Heilbronn function or an Euler product. The example defeats a line-sign-plus-reflection argument even inside the strip.

**Conclusion for W-1–W-5.** The first four requirements are unchanged. Jets restore a local integer at a point, but determining all locations is an additional problem. A proof could also bypass the half-log entirely by establishing an injective source-to-state map at every candidate zero. That would have to include the off-line cases and the unbounded-delay domain.


## 7. Test C · The signed Pascal bridge

### 7.1 Three actions and one exact stencil

Use $T_h f(t)=f(t+h)$ and **$\Delta_h=I-T_h$** throughout. The opposite forward-difference convention changes the overall sign in odd degree. For $0\le k\le m$ let $a_{m,k}=(-1)^k\binom mk$. The binomial theorem gives
$$
 \Delta_h^m f(t)=\sum_{k=0}^m a_{m,k} f(t+kh),\qquad
 (R_m a_m)_k=a_{m,m-k}=(-1)^m a_{m,k}.
$$
The second formula uses binomial symmetry and $(-1)^{-k}=(-1)^k$. The matrix $P^-=(a_{m,k})$ is lower triangular with zeros above the diagonal. It acts on sequences, while $R_m$ acts on one row. For $j\le m$,
$$
 ((P^-)^2)_{mj}=\binom mj\sum_{\ell=0}^{m-j}(-1)^\ell\binom{m-j}{\ell}=\delta_{mj}.
$$
This holds on all sequences by finite row sums and every leading principal truncation. Equivalently its finite transpose sends polynomial coefficients to those of $p(1-z)$, which squares to the identity. The row reversal, the matrix involution and iterating a translation difference must not be conflated.

**What changing the mesh actually does.** Reindexing $k\mapsto m-k$ gives
$$
 \Delta_{-h}^m f(t)=(-1)^m\Delta_h^m f(t-mh).
$$
The unshifted equality already fails for $m=1$, $f(t)=t+t^2$, $t=0$ since $h-h^2\ne h+h^2$ for $h\ne0$. Center instead at a fixed midpoint
$$
 C_h^m f(t)=\Delta_h^m f(t-mh/2),\qquad C_{-h}^m=(-1)^m C_h^m.
$$
This sign is exact at every step, independently of the zero order of the function. It reads the chosen **stencil degree**. The degree has to be found by another measurement before it can be identified with multiplicity.

### 7.2 Repairing the vanishing tower

The proposed lower differences at a fixed nonzero step are generally nonzero. At a double zero $f(t)=t^2$, $\Delta_h f(0)=-h^2$ and $\Delta_h^2 f(0)=2h^2$. Even for a simple zero, a finite difference of an analytic function can accidentally vanish on a selected grid. Unscaled limits for positive degrees also vanish for every continuous function and carry insufficient information.

For an analytic germ $f(t_0+x)=\sum_{d\ge0}c_d x^d$ the exact series for sufficiently small $h$ is
$$
 \Delta_h^r f(t_0)=\sum_{d\ge0} c_d h^d M_{r,d},\qquad
 M_{r,d}=\sum_{k=0}^r(-1)^k\binom rk k^d.
$$
The generating function $\sum_d M_{r,d}x^d/d!=(1-e^x)^r$ starts at $(-1)^r x^r$. Thus $M_{r,d}=0$ for $d<r$, $M_{r,r}=(-1)^r r!$ and in general $M_{r,d}=(-1)^r r!\,\left\{\begin{smallmatrix}d\\r\end{smallmatrix}\right\}$ with Stirling numbers of the second kind. Use $0^0=1$ for the constant monomial. Consequently
$$
 J_r=[h^r]\Delta_h^r f(t_0)
 =\lim_{h\to0}h^{-r}\Delta_h^r f(t_0)
 =(-1)^r r!\,c_r=(-1)^r f^{(r)}(t_0).
$$
For a finite order $m$, **$J_0=\cdots=J_{m-1}=0$, $J_m=(-1)^m m!c_m\ne0$**. This is an exact statement in formal series by coefficient extraction, and in analysis by limits. At $r<m$ the raw lower differences are $O(h^m)$. Centering leaves the leading coefficient unchanged since $\sum a_{r,k}(k-r/2)^r=M_{r,r}$ by the lower moment cancellations. Centered parity kills the next degree, giving an $O(h^2)$ error after normalization for fixed $r$. An identically zero germ has no finite first nonzero jet.

The first nonzero coefficient survives multiplication of $f$ by a holomorphic unit up to its nonzero value at $t_0$. For a meromorphic pole, first remove the known principal power or test the reciprocal. The method does not determine unknown poles by evaluating an undefined sample.

### 7.3 Pascal, Fibonacci, Krawtchouk and the Cayley coordinate

**Shallow diagonals.** For the unsigned array,
$\sum_k\binom{n-k}k=F_{n+1}$ with initial values $1,1$. For the signed version $b_n=\sum_k(-1)^k\binom{n-k}k$, Pascal recursion gives $b_n=b_{n-1}-b_{n-2}$ with $b_0=b_1=1$, so $b_{n+3}=-b_n$ and the period is six. The generating functions are $1/(1-x-x^2)$ and $1/(1-x+x^2)$. Changing signs changes the diagonal dynamics. No prime lengths or spectral generator follow from these recurrences.

**An exact common operator.** In degree $n$ set
$$
 (K_n p)(z)=(1+z)^n p\!\left(\frac{1-z}{1+z}\right),\qquad
 K_{jk}=[z^j]\, (1+z)^{n-k}(1-z)^k .
$$
This is the binary Krawtchouk matrix in the degree-first convention of the local `math0/certs/codes-information/coding-theory-macwilliams-delsarte/krawtchouk.py`. It is the homogeneous degree-$n$ action of the two-point Hadamard matrix. The same entries arise by summing the Walsh characters $(-1)^{|A\cap B|}$ over all $|A|=j$ for fixed $|B|=k$. The projective coordinate $c(z)=(1-z)/(1+z)$ satisfies $c(c(z))=z$ and $(1+z)(1+c(z))=2$, so $K_n^2=2^n I$. Thus $2^{-n/2}K_n$ is an involution. Its normalization for an orthogonal basis also involves binomial weights.

On polynomials, reversal is $R_np=z^np(1/z)$. As $c(1/z)=-c(z)$,
$$
 R_nK_n=K_n\operatorname{diag}((-1)^k),\qquad
 K_ne_n=a_n,\qquad
 K_{jk}=\sum_{\ell=0}^j\binom{n-\ell}{j-\ell}2^\ell P^-_{k,\ell}.
$$
The final identity expands $c(z)=1-2z/(1+z)$. This proves an exact factorization and an intertwiner. The **last column** is precisely the signed Pascal row written vertically. For the scalar load $S=(z-1)/(z+1)$, $c=-S$, and $(1-z)^n=(1+z)^n(-S)^n$. Substituting the translation $T_h$ in the cleared polynomial identity gives the stencil with no inverse assumption on $I+T_h$. For prime delays this identity acts channel by channel. It provides no state map to a general coupled operator $V$.

### 7.4 Hankel and explicit-formula neighbors

**Recovering a finite divisor.** For a simple positively oriented contour bounding a region where $f$ is meromorphic, with finitely many distinct divisor points $x_j$ of orders $m_j\ne0$ inside and none on the boundary, define
$$
 \mu_k=\frac1{2\pi i}\oint z^k\frac{f'(z)}{f(z)}\,dz=\sum_{j=1}^d m_j x_j^k .
$$
In the height variable take $f(t)=\Lambda(1/2+it)$, with the chain rule included. This is a contour moment of the logarithmic derivative. Taylor coefficients at an arbitrary center would include a unit's analytic background. For $H_d=(\mu_{i+j})_{0\le i,j<d}$ and $V_{ij}=x_j^i$ one has
$$
 H_d=V\operatorname{diag}(m_j)V^T,\qquad
 \det H_d=\left(\prod m_j\right)\prod_{i<j}(x_i-x_j)^2 .
$$
The transpose is ordinary, without complex conjugation. Infinite Hankel rank is $d$, counting distinct locations. $\mu_0$ is total signed order. With $d$ known, solve $H_d(q_0,\ldots,q_{d-1})^T=-(\mu_d,\ldots,\mu_{2d-1})^T$. The monic polynomial $X^d+\sum q_iX^i$ vanishes at the $x_j$ by the invertible Vandermonde system. Recover $m_j$ from the first $d$ moments. One singular smaller leading minor need not identify rank for signed or complex support.

**Finite real-root test.** After removing poles, assume positive weights and a conjugation-stable set of nodes and weights. Then $H_d$ is real positive semidefinite exactly when every node is real. For real nodes the quadratic form is $\sum m_j p(x_j)^2\ge0$ for real coefficient vectors. For a nonreal pair interpolate values $i,-i$ there and zero elsewhere with degree below $d$. Conjugation symmetry and uniqueness give real coefficients and a strictly negative form. For $t^2+1$ this gives $\operatorname{diag}(2,-2)$ and determinant $-4$. Thus the missing off-line data can be detected if one controls **all** the required contour moments. For nodes $-2,1,3$ with orders $2,1,3$, rank is three and mass is six. Finite positivity on a verified enclosed divisor does not prove positivity over an unbounded sequence of contours.

**Weil explicit formula.** For a test $g$ in a translation-stable admissible class, e.g. the inverse Fourier transform of a smooth compactly supported function, the [Guinand–Weil formula](https://www-users.cse.umn.edu/~garrett/m/mfms/notes_2015-16/04_Guinand_explicit_fml.pdf) pairs the zero distribution with prime-power, pole and archimedean terms. Use $\widehat g(\xi)=\int g(t)e^{-it\xi}\,dt$. Translation gives
$$
 \widehat{\Delta_h^r g}(\xi)=(1-e^{ih\xi})^r\widehat g(\xi),\qquad
 \widehat{C_h^r g}(\xi)=(-2i\sin(h\xi/2))^r\widehat g(\xi).
$$
This inserts known multipliers at $\xi=\pm\log n$ and differences the zero-side tests. Every other term must be transformed as well. For an even-test convention, symmetrize the result or start with an even test and take an even centered order. For an even input, odd-order centered differences are odd and cancel against a symmetric divisor. No global positivity follows from the multiplier identity. The integer weights in the zero sum are supplied by the logarithmic derivative, not reconstructed by the parity character.

## 8. SOP-27 · Why the signs coincide

**Own terms first.** A divisor order is an integer obtained by integrating a logarithmic derivative. A spatial winding counts turns around a glued coordinate. A stencil degree counts factors of a difference. A spectral multiplicity is a kernel dimension for the appropriate pencil. The Berry model uses the winding of a planar vector. Writing $m$ for all of them prematurely would assume the desired comparison.

**Future-back inversion.** In a successful proof one could start with any zero $\rho$ and exhibit a marked source in the correct domain, its nonzero boundary trace and its reconstructed wave. Substitution into the domain equation would be checkable without choosing a square root. If a lift were essential, the proof would specify the common base, path map, horizontal equation and transition signs, establish a gauge as in section 3.1 and prove the spectral kernel comparison separately. More matches at simple real zeros are predicted even by the negative controls.

| Why layer | Mathematical answer | Concrete outcome |
|---|---|---|
| 1. Why a minus sign? | A full turn lifts to a half-angle. On $w\mapsto w^2$ the deck involution sends $w^m$ to $(-1)^mw^m$. | The real eigenline construction implements this horizontal lift. |
| 2. Why does a row do the same thing? | The homogeneous row is $(X-Y)^m$. Swapping $X,Y$ negates the generator. | Send $w^m$ to $(X-Y)^m$ on the two one-dimensional spans. This intertwines the deck involution with reversal. Krawtchouk extends it to all columns. |
| 3. Why can the AB seam agree? | Its spatial character is $n\mapsto(-1)^n$. Pull it back along $s\mapsto f(s)/\lvert f(s)\rvert$. A meridian then makes $m$ signed turns. | This construction uses $f$ as input and cannot independently derive its divisor. A fixed single turn already fails at order two. |
| 4. Why might a phase identify a state? | A relation to a spectral equation, e.g. $I+C_H(t)=2(H-t)(H-t+i)^{-1}$, can provide the missing vector. | Require a nonzero trace and domain estimates. Equations (2), (4) and (5) give tests that can fail. |
| 5. Why stop inferring from signs? | The homomorphism $\mathbb Z\to\{\pm1\}$ has kernel $2\mathbb Z$. All half-log characters are unchanged under $f\mapsto f g^2$ on the common complement. | An exact impossibility proof ends the sign-only branch. |

**Minimal shared structure.** Let $\varepsilon$ be the real sign representation of $C_2$. Send integer degree $m$ to $\varepsilon^{\otimes m}$, using duals for negative powers. Addition becomes tensor product and the map on isomorphism classes factors through $\mathbb Z/2$. For loops this yields a sign local system, equivalently a homomorphism from the fundamental group to $C_2$ or its class in $H^1(-;\mathbb Z/2)$ on these spaces. The orientation class of a real eigenline is its first Stiefel–Whitney class. A row with an involution is a representation. It becomes a bundle over a spectral plane only after specifying a base and gluing data. Neither a Krawtchouk matrix nor a particular Hamiltonian is forced by the minimal character.

**Bedrock stop.** Any sign-only decoder has identical inputs at $m$ and $m+2$ and would have to produce different outputs. This noninjectivity ends the recursion for that observable. If one independently knew two pole-free functions had only simple zeros and compared every local meridian at every candidate point, parity would determine the reduced divisor. Neither completeness nor simplicity follows from the hint.

## 9. SOP-25 and SOP-22 · Invert mismatches and test neighbors

### Expectation mismatches

| Failed assumption | Replacement and deciding test |
|---|---|
| $\Delta_h^r f(t_0)=0$ for all $r<m$ at finite $h$ | Extract $[h^r]$ or take the normalized limit. The first difference of $t^2$ at zero is $-h^2$. |
| Reversing $h$ alone reverses a sampled row | The basepoint moves by $-mh$. Center the grid to cancel the displacement. |
| The reference seam detects spectral crossings | Separate numerator and denominator orders. The four scalar cases in section 4 give opposite state verdicts for each sign. |
| A normalized inlet or $\ell^2$ boundary vector is a wave | Reconstruct in the graph norm. A rank-one perturbation already exhibits the mass defect. |
| Relative trace class gives a loop through the line | Test one active channel at each vacuum frequency. Positivity forces dense singularities in (3). Use (5) instead. |

### Neighbor excavation at depths one and two

| Route | First operation | Next theorem or obstruction |
|---|---|---|
| U-1 · composition | Apply the signed stencil to the **numerator** of a finite unitary delay pencil. | Positive crossing form makes the jet order the physical dimension. The regularized relative quotient subtracts $d$. |
| U-2 · parameter-free inverse | Integrate $df/f$ on a controlled contour and form the Hankel pencil. | Locator and weights recover the finite divisor. Rank alone misses repeated nodes. |
| U-3 · information threshold | Replace $1/2$ by $1/q$ in the connection. | The return is $e^{2\pi i m/q}$. A finite collection of positive integer orders $q_i$ distinguishes $0\le m\le M$ exactly when $\operatorname{lcm}(q_i)>M$. Equal returns mean the difference is a multiple of every $q_i$. With no bound, any finite collection fails. |
| U-4 · dual comparison | Combine a marked source with the inverse Cayley graph or Schur reconstruction. | A left inverse protects nonvanishing. A singular eliminated block, a vector outside the domain or a unit assumed via the quotient breaks the proof. |
| U-5 · continued test | Replace a spectral contour by a fixed boundary vector and the real part of the tamed load. | Condition (5) gives an exact graph criterion even at a natural boundary. A zero limit without finite slope fails by the $1/n$ example. |

**Combination test.** Pascal plus Cayley yields a polynomial identity. Adding positive delay converts the jet to a finite mode count. Passing to the half-log retains only relative parity. Restoring the reference order repairs the subtraction, but losing the even part cannot be undone without jets, residue data or additional covers. A branch-independent state map would address W-1–W-4 only if its arithmetic source, normalization and domain were independently proved.

## 10. Verification and handoff

Run `./replay.sh` from this directory. It checks the design hashes, runs the verifier in three modes, compares stdout byte for byte, checks for caches and proof placeholders, builds the target, audits each named theorem and replays the module from a fresh kernel environment. It requires the installed Lean 4.36.0 toolchain and Python standard library.

| Receipt | Observed result |
|---|---|
| [Python verifier](verify_daze_hint.py) | Python 3.14.8, `-I -B`, `-I -O -B` and `-I -B -W error` each RC=0. All 2,217 checks pass in every mode. R4 3/3 byte identical. PYCACHE=0. |
| Python stdout SHA-256 | `6b829d887f329e8574e93128edf842c8bbe31afe949a5cbe96604c90200e5a9e` |
| [Standalone Lean file](DazeHintOperators.lean) | `import Init` only, Lean 4.36.0. 51 named theorems, zero unfinished proofs or added axioms. `lake build` RC=0. |
| [Axiom audit](axioms.log) | 51/51 declarations reported, each a subset of `propext`, `Classical.choice` and `Quot.sound`. |
| [Combined log](verification.log) | `lake env "$HOME/.local/bin/leanchecker" --fresh DazeHintOperators` RC=0. Fresh replay uses Lean's own kernel. |

**Python coverage.** 407 Cayley, 204 transport, 28 finite delay, 374 boundary and symbol, 165 wall, 1,019 Pascal, 18 Hankel and 2 source checks. Integers and fractions represent all rational data including Gaussian pairs. No float or complex numeric literals and no bare assertions. The reflection grid uses exact independent rational unit phases, without claiming simultaneous realization at a single height. Noncommuting unitary matrices, missing conjugation, nonunitarity, mixed moduli, denominator singularities, shifted Berry energy, Pfaffian squaring and repeated modes exercise failure cases. The degree-six determinant is certified by seven-point interpolation. Pascal and Krawtchouk tests cover degrees 0–12, diagonals 0–24, and include higher-order tails. W-2 checks the rational gamma recurrence coefficients. Infinite-series arguments and external number-theoretic examples are outside this finite verification.

**Lean coverage.** `SignedPascal.reversal`, `stencil`, `intertwinement` and `involution` hold for all indices or integer sequences as appropriate. `zero_moment`, `top_moment`, `jets_exact` and `first_jet` prove the formal coefficient identities and first-index equivalence. `grid_reversal` and `centered_reversal` distinguish grids. `Daze.deck_action`, `row_deck` and `spatial_power` give character algebra. `cayley_crossing` proves the two-way graph implication under explicit cancellation, no-two-torsion, range and faithfulness hypotheses. `marked_transfer` proves nonzero reconstruction given the maps. `gaussian_reflection` and `radial_bound_identity` are cleared polynomial identities. Negative results include `no_multiplicity_decoder`, `simple_mismatch`, `pole_no_fixed`, `vacuum_hidden`, `unrelated_seam`, `double_zero`, `nonreal_pair`, `same_real_observation`, `off_circle` and `SignedPascal.lower_counterexample`. The ordered sign statement covers rational arguments by clearing positive denominators. Complex analysis, infinite-dimensional self-adjointness, limits and the original DAZE operator are outside this Init formalization.

**What to request from the peer.** The shortest decisive submission would specify the lifted spectral bundle and its horizontal equation, give the exact nonzero marked source in the original domain, and prove the reconstructed vector has finite mass with a trace that cannot vanish. A local comparison of numerator and reference orders, plus how the arithmetic unit is fixed before inversion, would show which divisor the phase measures. No reply has been sent.
