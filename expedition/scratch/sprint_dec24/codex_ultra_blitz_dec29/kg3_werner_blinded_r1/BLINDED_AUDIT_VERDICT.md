# Blinded audit of the two-qubit Werner visibility certificate

**Overall verdict — PASS** for the supplied certificate and the real, order-three, binary-projective claim. Audit date 2026-12-30. The input directory was read only. CPU only, `CUDA_VISIBLE_DEVICES=""`, CPython 3.14.8 on little-endian x86-64 Linux.

I find no factor, orientation, branch, aliasing, remainder, packing or rounding error that defeats
$$v_c\ge \frac{13839711}{20000000}=0.69198555,\qquad K_G(3)\le\frac{20000000}{13839711}<1.4451168815.$$

**The independent integer proof gives additional margin.** For the same mixture I obtain the following outward enclosures. Here and throughout, the tail includes only odd degrees 3 through 3401.

| Quantity | Safe inequality |
|---|---:|
| $q$ | $17592168494175/17592186044416$ |
| Uniform functional error | $\le 3158847168315704350916/2^{100}$ |
| $c_1$ | $\ge 0.691986389114326$ |
| $\sum \lvert c_n\rvert$ over the tail | $\le 0.000000028871376$ |
| $q c_{1,\rm lo}/(1+1.7823 S_{\rm hi})$ using the exact fractions | $>0.69198566317002088$ |
| Independent excess over the headline | $>1.1317002088\cdot10^{-7}$ |

The exact lower bound computed in `independent.out` is
$$\frac{2469087479915483320995285507601187996730806765625}{3568119415371223530125725194745157784574804592128}.$$
The short outward decimals in the table alone give more than 0.691985663170019. The candidate verifier gives the smaller lower bound 0.691985551485010 when rounded down. Its internal margin over its stated claim is only about $1.48501\cdot10^{-9}$. The independent improvement comes from smaller weight and argument errors, full cubic moments and direct per-level absolute masses. Neither proof uses the floating-point diagnostic as evidence for an inequality.

**Priority assessment.** Both prior decimals are accurate. I found no better public numerical bound in the same direction in the sources searched. This is a date-limited literature finding. It cannot establish universal priority or peer review. The conclusion here concerns this fixed input, with the missing derivations supplied below. It does not certify the verifier as a general checker of arbitrary JSON.

## Decision table

| Link | Decision | Decisive check |
|---|---|---|
| L1 | PASS | Haar normalization, absolute convergence, positive polynomial density, exact removal of odd degrees above 3401 |
| L2 and theorem | PASS | Rational sinh test, sign correction, all masses including the zero-tail case, unbiased binary law |
| L3 | PASS | Negative integer from both recurrence and Rodrigues expansion |
| L4 | PASS | Positive Stokes factor, north-side orientation, 92 simple graphs, cap and reversal controls |
| L5 | PASS | Analytic square root on the entire strip, centered cosine comparison and two-term product-rule error |
| L6 | PASS | All fine radii, endpoint separation, full Taylor remainder, midpoint and quantization allowances |
| L7 | PASS | All 1,025 cells, five global outer-radius cases, derivative remainder transfer |
| L8 | PASS | Correct odd recurrence, rounding propagation, no slot spill for the input |
| L9 | PASS | Convex Chebyshev representation, paired weights, downward recurrence error covered |
| Code against proof | PASS for the hashed input | All 643 lines reviewed, all three unmodified runs identical, reporting and general-input limitations below |
| Independent exact recomputation | PASS | 951,160,000 products from raw coefficients, all 1,701 degrees, exact final comparison |
| Independent numerical cross-check | PASS | 992,374,608 shifted-grid products, all 1,701 degrees inside the independent enclosures |
| Prior art | Supported within search scope | Pinned manuscript and later catalogue agree on both comparison values |

## Findings and concrete fixes

Severity here describes the consequence for the fixed-input proof or for reuse where explicitly stated. **No CRITICAL defect or unresolved mathematical blocker was found.** The two MAJOR findings concern missing justification in the release and reuse beyond the supplied instance. The audit closes the first and checks every relevant premise of the second on this instance.

1. **F1 — MAJOR, omitted numerical proof details.** REPORT lines 121–137 state error allowances without enough derivation to verify the machine representation. The delicate parts are signed inter-lane carries, derivative normalization, the use of speed mass versus rounded mass, recurrence slot capacity, and the 90-bit conversion. Include the estimates in the source-audit section and make the numerical envelope explicit. The bounds are sufficient here.
2. **F2 — MAJOR for general reuse, insufficient input domain checks.** Verifier lines 459–479, 558–569 and 604–606 allow Python indexing semantics in the level field. For example, level $-3$ refers to level zero in arrays but fails `l == 0`, suppressing its mirror. This breaks the coverage argument for arbitrary inputs. Also, shape tests do not enforce the fixed precision envelope for arbitrary coefficient sizes, frequencies, grids, radii list length, degrees or small normalization denominators. This observation does not show that a changed file would pass the final claim. Require integer-only unique-key JSON, explicit rational lengths and positive denominators, exact level membership, counts and the proved bounds on the input domain, or pin this one digest. All levels here are 0, 1 or 2. The candidate does not pin a digest, and the independent script reports the digest for comparison with this audit.
3. **F3 — MINOR, upper bounds printed downward.** `dec` truncates positive numbers. Lines 631–633 and the report display the tail, common error and aliasing cost below their internal upward enclosures. Safe displayed replacements are 0.000000106186947, 0.000000013219353 and 0.000000000240014636 respectively. Use directed ceiling for upper bounds or print exact fractions. The claim, the downward visibility display and guarded reciprocal display are sound.
4. **F4 — MINOR, strict trig error comment is false.** At $3M/2$ the cosine table can err by exactly $2^{-64}$. Use $2^{-63}$ as a simple rigorous bound and document the step and propagation analysis. The downstream guards still suffice.
5. **F5 — MINOR, implicit endpoint condition.** The positive $2^{-50}$ shift in `deposit` could push an argument beyond the Markov interval in a different example. The present minimum separation exceeds $3.6219\cdot10^{-10}$. Clamp the argument or prove the short-extension bound given below. Also specify the actual rounded-bin cuts in place of the approximate cutoffs in REPORT line 122.
6. **F6 — MINOR, sign convention on the boundary.** Assigning $-1$ everywhere outside an open region fails literal oddness on its boundary. Specify an antipodally odd tie rule. The problem has zero probability under the Haar integrations. State the induced boundary orientation in the lemma.
7. **F7 — MINOR, analytic proof compressed.** The report quotes Riesz near a maximum without the precise interval, the centered calculation or the separate cross-product supremum used by the code. Add the comparison and denominator arguments below. State explicitly that $G^{(l)}$ means a Fourier coefficient and that Taylor order $Q$ uses $Q$ terms.
8. **F8 — MINOR, portability and purity.** Native `memoryview.cast` assumes little-endian 16/32/64-bit fields and the pool needs `fork`. Check byte order and sizes at startup or decode explicitly. A count of slash sites alone cannot prove their types. Distinguish the path join from numerical division and reject nonintegral JSON before computation.
9. **F9 — MINOR, packaging and references.** REPORT lines 182–188 list `SHA256SUMS`, absent from this snapshot. The verifier header names a different report and several comments refer to wrong lemma numbers, including L7 for aliasing. Ship a manifest, fix the cross-references and label the JSON and gzip hashes separately. The audit supplies `snapshot.sha256`.
10. **F10 — MINOR, parity status and mutation scope.** The report's pending third run is resolved by this audit. The 148 negative controls include low-degree substitutions on a subsampled grid and a cache described as originating in another computation. They cannot establish full recomputation parity or general soundness. Record the verifier digest and settings with any cache and distinguish these controls from end-to-end reruns. I inspected that harness and used the older cache only in a separate diagnostic.
11. **F11 — MINOR, reporting the prior art.** Equation (5) of the finite-test paper explicitly gives the visibility interval. Cite the pinned band manuscript for the paired $K_G(3)$ decimal. Márton et al. quote a non-strict $1.44705$ and list Bene before Diviánszky. Cite Porto et al. directly for the strict version and correct the author order. Keep the search date and the preprint qualification.

## Reproducibility and SHA-256

| Object | SHA-256 |
|---|---|
| Input gzip | `b46cc5d6cd04cd8381a0341d2d460b37d1b886c0ab012c2487499a5e0eccd356` |
| Decompressed JSON | `5bb4953771dc78a25ec65f3c08b9105ae5bf18a5f32f70bba23de59a5b78adb2` |
| Candidate verifier | `5ff393196f0221080f04d17d90f178bccc14a8a9ebeb4326941e3e69f7f32619` |
| Candidate report | `9963c82f659c9e728f0190345dea27907200549102730605134845722eb5b0b7` |
| Candidate archived stdout and all three reruns | `5bcd2d15d480311fa112dbfa141c944f7090376aa092547a9930897965ad5b46` |
| `independent_kg3_recheck.py` | `1630d70cc02e9b94697501693c7ae65d6cd746b681b70a887da3e3aa2b88e483` |
| Independent 90-bit node grid | `959af526d69fa7b21922bcc770eaade2d007d783536e28e82e7cf1cd43fc7cbe` |
| Independent stdout in both finish modes | `f2cc3b4bab1329bcdc1a38d29f00aecf515cd9796900b3a5e4d239f9d73491f5` |
| Independent coefficients with error radii | `d563af5c315b3fe5c607574e8a7e5e7b64de0c58287db69f7691e6edf039853e` |
| Direct floating coefficients | `b18c570d18c74b091ed98727bd236f54a65bcf0279d332e6dd8dfddda394b53e` |
| Empty stderr | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

| Execution | Exit | Stderr bytes | Wall seconds | Parity |
|---|---:|---:|---:|---|
| Candidate `-I -B` | 0 | 0 | 502 | byte-identical to archive |
| Candidate `-I -O -B` | 0 | 0 | 328 | byte-identical to archive |
| Candidate `-I -B -W error` | 0 | 0 | 497 | byte-identical to archive |
| Independent `-I -B -W error` finish | 0 | 0 | 84 | identical stdout and coefficient file to optimized finish |
| Independent `-I -O -B` finish | 0 | 0 | 79 | identical stdout and coefficient file |

Timings include competing CPU work. The independent computation was staged during development. The grid came from the certificate and the four integer partitions were generated once from it, with no candidate intermediates. Each finish recomputed and checked the grid, checked the four partition digests in `counts.json`, and repeated the remainder of the proof. The two timings exclude the 951,160,000-product accumulation. The large grid and partition intermediates can be regenerated by the full rebuild below. This tests parity of those stages only. The two different algorithms agree on the inequality and have different error budgets and output formats. The exploratory `grid.log` includes a ResourceWarning from an unclosed file in a one-off launcher. The subsequent script executions and candidate warning run have zero stderr.

For an independent full rebuild, run in the audit directory. The default `all` path regenerates the grid and partitions and needs only the gzipped certificate from the snapshot. The floating control is a separate optional x86-64 AVX-512/OpenMP program. The exact script uses standard-library Python only.

```bash
export CUDA_VISIBLE_DEVICES="" TMPDIR="$PWD"
python3 -I -B -W error independent_kg3_recheck.py all > rebuilt.out
cmp rebuilt.out independent.out
python3 -I -B -W error endpoint_check.py
python3 -I -B -W error geometry_crosscheck.py
bash numerical.sh
python3 -I -B -W error compare_checks.py
bash parity.sh warning
bash parity.sh base
bash parity.sh optimized
sha256sum -c snapshot.sha256
```

## Mathematical audit of REPORT.md

I use probability measure $\sigma=dA/(4\pi)$, real spherical harmonics, bilinear complex dots for analytic continuation and Hermitian norms for size. The physical scope is one copy, binary projective measurements, and real $K_G(3)$. A flip on one side supplies the singlet minus sign. For finite menus the convex hull of sign products has support function $\max_{\epsilon,\delta}\sum M_{ij}\epsilon_i\delta_j$. Separation gives the threshold $1/K_G(3)$ by the definition of this real constant. A shared fair flip removes one-site means while preserving every product. For binary outputs the two means and product determine the probabilities. This also explains the [Acín–Gisin–Toner equivalence](https://arxiv.org/abs/quant-ph/0606138) without appealing to a numerical estimate of that constant.

### L1, lines 24–46

For two independent uniform directions the dot product is uniform with density $1/2$ on $[-1,1]$. Haar averaging commutes with both sphere integrals. Since $\int_{-1}^1P_jP_n=2\delta_{jn}/(2n+1)$, the coefficient is $(2n+1)\int fgP_n\,d\sigma d\sigma$, giving $(2n+1)/(16\pi^2)$ for area integrals. With harmonics orthonormal for $\sigma$, the projection kernel is $(2n+1)P_n$. Thus the coefficient is an inner product of degree-$n$ projections. Parseval and Cauchy–Schwarz give $\sum|c_n|\le1$ after averaging. The addition theorem gives $|P_n|\le1$. Hence the series converges uniformly and equals the rotational average everywhere by continuity of rotations in $L^2$ and uniqueness. Oddness eliminates all even degrees including zero.

Write $H=P_m/(t-r_m)$ with its removable value at the root. This nonzero polynomial has degree $m-1$. If $Z=\int_{-1}^1H^2>0$, the law in $t$ is $H^2/Z$ and the area density about $b$ is $H^2/(2\pi Z)$. Azimuthal averaging of $P_n(a\cdot b')$ at fixed $t=b\cdot b'$ gives $P_n(a\cdot b)P_n(t)$ by the addition theorem. This is a local randomization of Bob's input. The multiplier is $\lambda_n=\int P_n H^2/Z$, of magnitude at most one. For $n=1$ subtract $r_m$ and use $\int P_m H=0$. Degree $3402=2m-2$ is even. Every odd degree above 3401 is at least 3403 and vanishes exactly. No omitted tail is estimated numerically.

### L2 and theorem, lines 48–64

Divide the degree-$n$ harmonic evaluation vector by $\sqrt{2n+1}$ to obtain a real unit vector with kernel $P_n$. Tensor powers have inner product equal to the corresponding power of that kernel. The two squared norms in the report sum the positive sinh series at $c=\operatorname{arsinh}(1)$ and each equals one. Alternating one side gives the sine series. A countable isonormal Gaussian family suffices, since each unit vector yields a convergent Gaussian series in mean square and almost surely for any finite list. No infinite-dimensional identity-covariance random vector of finite norm is needed. Two projected signs disagree with probability $\arccos(t)/\pi$ by planar rotational invariance. Consequently their product has mean $2\arcsin(t)/\pi$, also at $t=\pm1$. As $c<1<\pi/2$, inversion of the sine has the stated branch.

The independent rational upper bound for $\sinh(\pi/(2\kappa))$ is below 0.999939841603. Mixing with zero correlation gives the exact factor $1/\kappa$, and a sign flip gives either sign. For $z_n=\lambda_n c_n$ and $s=\sum_{n=3,5,\ldots,N}|z_n|$, the denominator $1+\kappa s$ normalizes masses $1$ and $\kappa|z_n|$. Each added numerator is $-z_nP_n$, including when $z_n<0$. Skip zero terms. If $s=0$ the first model has full weight. The common flip still gives both means zero. Since $s\le\sum|c_n|\le S$, $q>0$ and the certified first coefficient is positive, replacing the numerator by its lower bound and the denominator by its upper bound is valid.

### L3, lines 66–73

Orthogonality against lower degrees implies $m$ simple roots in $(-1,1)$, by testing against the product of the linear factors at interior sign changes. On $(r_m,1]$ the sign is constant and $P_m(1)=1$. Even just the intermediate value theorem between $q$ and 1 suffices. No second-largest-root test is needed. Multiplying $kP_k=(2k-1)tP_{k-1}-(k-1)P_{k-2}$ by $(k-1)!D^k$ gives the stated square $(k-1)^2$, with $A_0=1,A_1=X$. For $q=17592168494175/17592186044416$ I also evaluated the independent Rodrigues expansion
$$ A_m=m!2^{-m}\sum_{j=0}^m {m\choose j}^2(X-D)^j(X+D)^{m-j}. $$
The exact integers coincide and are strictly negative with 90,687 magnitude bits.

### L4, lines 75–96

For any constant vector $v$, Stokes applied to $Fv$ gives $\oint Fv\cdot dx=\int x\cdot(\nabla F\times v)\,dA=\int v\cdot L_xF\,dA$. Use the outward sphere normal and the induced boundary direction. Applying this twice gives the positive mixed operator $L_x\cdot L_y$. Since $L_yP_n=-L_xP_n$, this equals $-L_x^2P_n=n(n+1)P_n$. Each one-variable mean of $P_n$ is zero for $n\ge1$. Expanding the two signs leaves $4\int_D\int_E P_n$. Thus the factor is **positive** $4/[n(n+1)]$ and the coefficient of the unnormalized line integral is $(2n+1)/(4\pi^2 n(n+1))$. A reversal on exactly one side changes the sign.

For a cap with height cutoff $a$, set $I_n(a)=(P_{n-1}(a)-P_{n+1}(a))/(2n+1)$. Integrating over cap longitudes gives an independent prediction for the line integral divided by $4\pi^2$, namely $n(n+1)I_n(a)I_n(b)P_n(c)$ for axis dot $c$. The controls in `geometry.log` use degrees 1, 2, 3, 5, 7 and 12. Two tilted great circles with $c=3/5$ give $3/10$ at degree one and $-27/400$ at degree three. Caps at $3/5,-5/13$ with $c=-4/5$ give $-4608/21125$ at degree one. Full-period $53\times47$ grids, a one-sided reversal and, for odd degrees on great circles, half-period $23\times27$ grids give maximum discrepancy below $6\cdot10^{-17}$.

Odd modes imply $x(s+\pi)=-x(s)$ and the same for $x'$. With odd $n$, either individual half shift reverses both factors of the integrand, leaving the product unchanged. The full double integral is four times the half-square integral. The grid factors are $4(\pi/M_1)(\pi/M_2)$, leaving exactly $(2n+1)/(n(n+1)M_1M_2)$ times the double sum. No speed factor is missing because the dot already uses parameter derivatives.

Set $J=X_1X_2'-X_2X_1'$. Its derivative is the third component of $X\times X''$, bounded by $S_0S_2$ using the frequency norms. For real arguments a pair of cosine and sine vectors acts on a unit two-vector, so the Frobenius norm suffices. The independent minimum after variation exceeds 0.2838. The planar radius exceeds 0.9984 and $d\phi/ds=J/(X_1^2+X_2^2)>0$. In the verifier the planar radius at each left endpoint exceeds the maximum displacement over a whole step, with rounding slack. The planar image of the entire step lies in an open half-plane centered on that initial direction. This excludes hidden full turns as well as a right-angle step. Independent sign separation $|X_1|>2^{-37}$ at the sampled nodes makes the computed flips reliable for this input. Opposite endpoints of the half period and one crossing force a longitude gain $\pi$. An independent full polygon test also gives one upward crossing of the positive horizontal ray. Hence each curve winds once, has no repeated point before closure and bounds the northward region on its left. Both members have this orientation. Antipodes exchange the open sides. On the measure-zero boundary assign a sign according to the first nonzero Cartesian coordinate to make oddness literal.

### L5, lines 98–111

For $\widehat G_l$ integrate $G(s)e^{-ils}$ on the line displaced by $-i\,\mathrm{sign}(l)\eta$. The vertical edges cancel. The bound is $B e^{-|l|\eta}$ and summing the two signs of nonzero multiples of $2M$ gives $2B/(e^{2M\eta}-1)$. The half-period mean equals that full-grid mean. For integral means $I$ and discrete means $Q$,
$$ I_s I_t-Q_s Q_t=(I_s-Q_s)I_t+Q_s(I_t-Q_t). $$
The untouched variable is real in each summand. The cost is exactly bounded by the sum of the two one-variable estimates times the opposing real speed. There is no missing product term or further factor of two.

Write $X=U+iV$ and $A=\Re(X\cdot X)=|U|^2-|V|^2$. With $a_k$ the coefficient norm at frequency $k$, the real-part deviation from the corresponding real curve is at most $\sum a_k(\cosh k\eta-1)$, and the imaginary norm is at most $\sum a_k\sinh k\eta$. These bounds increase with the absolute strip height. The independent gap between the lower real norm and the upper imaginary norm exceeds 0.919 throughout. Thus $A>0$ in the entire closed strip. The principal square root is single-valued, analytic on a neighborhood and periodic.

For $x=a+ib=X/\sqrt{X\cdot X}$, bilinearity gives $a^2-b^2=1,\ a\cdot b=0$. Write $|a|=\cosh\tau, |b|=\sinh\tau$. Complex scalar multiplication changes $|U\times V|$ by the squared modulus of that scalar. Therefore $\sinh(2\tau)=2|U\times V|/|X\cdot X|$, implying $\tau\le |U\times V|/A$. Projections onto the orthogonal axes put $x\cdot y$ in the filled Bernstein ellipse for any real unit $y$, including the degenerate segment at $\tau=0$. On its boundary $T_k((w+w^{-1})/2)=(w^k+w^{-k})/2$, $|w|=e^\tau$. The maximum principle and L9 give $|P_n|\le e^{n\tau}$. Differentiate to obtain $x'=(X'-x(x\cdot X'))/\sqrt{X\cdot X}$. The complex norm squared of $x$ is $\cosh(2\tau)$, giving the stated derivative estimate. For $2\tau\le1$ the series gives $\cosh(2\tau)\le1+4\tau^2$.

For clarity, the Riesz cosine comparison follows by normalizing a real degree-$d$ trigonometric polynomial to sup norm one. At any point of value strictly between $-1$ and 1 its derivative has magnitude at most $d\sqrt{1-h^2}$. Otherwise shrink the polynomial slightly while retaining the strict violation, and match it there by a translated cosine of frequency $d$ with the same slope sign. Differences alternate strictly at the cosine extrema. In the matching interval the wrong crossing direction forces two extra zeros, contradicting the $2d$ zero bound. Integrate the derivative inequality for $\arccos h$ from a maximum, using continuity at the extrema. This proves comparison out to distance $\pi/d$. Constant polynomials need no division.

For range $[L,H]$ subtract its midpoint. With $c=\cos(d\delta/2)>0$, the sample nearest a maximum is at least $[(1+c)H+(1-c)L]/2$. If sample values are nonpositive and $L\ge-B$, then $H\le B(1-c)/(1+c)=B\tan^2(d\delta/4)$. For $h=e\cdot(U\times V)-\tau_0 A$ hold $e$ fixed until after this bound, then align it with the cross product. Both factors are antipodal under a half shift, so their products have a full mesh of spacing $\pi/M$. Degree is at most 1278. Here $d\delta/4\le1278\pi/(4\cdot3200)<0.314$, and the code even checks its upward surrogate is at most $1/2$. It uses $\cos(2z)\ge1-2z^2$ and $\tan z\le z/(1-z^2/2)$. To bound the absolute cross product everywhere apply the uncentered comparison to its projection at the largest norm, then divide the largest sampled norm by $\cos(2z)$. This proves the first term of `B`. Its second term bounds $\tau_0 A$.

The independent calculation uses both sampled extrema instead. For sampled bounds $[l,u]$, combining the same comparison at both extrema gives an enlargement on each side by $(u-l)(1/c-1)/2$. Apply it to $A$ and separately to the projected difference with sampled range $[-B_{\rm node},0]$. The resulting lower bound for $A$ on the two lines exceeds 0.9437. Conjugation gives the second line at no additional cost in the supremum.

### L6, lines 113–126

Use $Q$ terms, powers $0,\ldots,Q-1$. If $M_R$ bounds the polynomial on the circle of radius $R$, Cauchy gives the geometric remainder $M_R(h/R)^Q/(1-h/R)$ for $0\le h<R$. For the two focal distances write $a=u,2-u$ and use opposite signs of $c=\cos\phi$. Under $2R\le\min(u,2-u)$ the linear parts $a\pm Rc$ are positive and at least $a/2$. The square-root tangent bound gives
$$ |1-z|+|1+z|\le 2+R^2(1-c^2)(1/u+1/(2-u))\le 2+2R^2/[u(2-u)]. $$
The left side is $2\cosh\eta\ge2+\eta^2$. Always the triangle inequality gives $2+2R$ instead. These prove both formulas, including equality in the interior test, with the global formula valid at each focus. On the folded side $u\in[0,1]$ the interior denominator increases with $u$. A single minimum $u$ per fine level suffices. For the endpoint level the global formula is used for every bin. At fine widths $2^{-20},2^{-24},2^{-28}$ the respective errors are below $1.565,0.380,0.614$ times $10^{-9}$. Every fine radius is strictly larger than its half-width. The fallback condition is important. Requiring the interior test in every cell would incorrectly reject valid endpoint cells.

For $p=T_k$ or $P_n$ of degree at most $N$ the function $F(\theta)=p(\cos\theta)$ has sup norm at most one and $\|F^{(j)}\|_\infty\le N^j$ by iterated trigonometric Bernstein. Hence $|p'|\le N/s$ for $s=\sin\theta>0$, and Markov gives $N^2$ including the endpoints. On level zero the **center** has $s\ge\sqrt{(1/32)(2-1/32)}$. The identities
$$ F''=s^2p''-\cos\theta\,p',\qquad F'''=-s^3p'''+3s\cos\theta\,p''+s p' $$
give $|p''|\le(N^2+N/s)/s^2$ and $|p'''|\le(N^3+3s|p''|+N)/s^3$. Since $Ns>800$ there, division by $2!,3!$ gives the two bounds used in line 536 of the verifier. The true-to-tabulated segment is allowed a smaller sine, half of the nominal minimum at each of the two interior thresholds. Even subtracting a half-bin and $2^{-47}$ from either nominal threshold leaves more than half that threshold. Along a segment at distance $u$ from the nearest endpoint, $s^2=u(2-u)$. This justifies those halved denominators.

In signed bin units $|e|,|e_c|\le1/2$ and replacing 16 low bits by their midpoint moves $e$ by at most $2^{-17}$. The square and cube derivatives there have magnitude at most 1 and $3/4$. The charged $2^{-16}(x^2+x^3)$ is conservative. The linear term keeps the low bits. Mirroring an odd polynomial reverses both the value and the offset, hence moment $q$ receives sign $(-1)^{q+1}$.

### L7, lines 128–132

Let $w=2^{-b}$, $L=j-i+4$, $u_0=(i+j)w/2$, $h=Lw/2$, and $z=(u-u_0)/h$. At bin $r$ we have $z=(2r-i-j+2e)/L$. The distance of its center to the cell center is at most $(j-i)w/2$. The radius-$2w$ circle therefore stays in the closed $h$ disc. Taylor remainders are analytic on the larger disc because all functions here are polynomials. Cauchy on that smaller circle bounds the fine functional of the coarse remainder by the coarse error times $\sum_{q=0}^3(1/4)^q<4/3<3/2$, also for the midpoint powers. In particular, a bin exactly at an endpoint causes no singularity.

The candidate and independent checks cover 862, 149 and 14 consecutive cells in the respective levels. The first and last bin indices inclusive are $(32769,1048576),(4096,524304),(0,65536)$. All 1,025 coarse outer radii exceed $h$. At outer radius the interior test holds for all cells on the first two levels and 9 of 14 on the last. The other five use the global formula. Each level's worst remainder is below $10^{-9}$. The separate bound at radius $h$ for propagation is below 403.

### L8, lines 134–138

In the quotient by $z^{24}$ use $t=1-u_0-hz$. The recurrence follows from cosine addition. Initializing both previous and current values to $T_1$ is correct because $T_{-1}=T_1$. The multiplier $4t^2-2$ is exact at 80 fractional bits, as $2(b+1)\le58$. A local error after one update contributes $U_j(T_2(t))$ times that error after $j$ more updates. For $t=(w+w^{-1})/2$ in the ellipse take $1\le |w|\le e^\eta$. Then $U_j(T_2(t))=\sum_{r=0}^j w^{2j-4r}$ by continuity even at the removable singularities. Here $2j\le N$ for propagated errors of the retained outputs. On $|z|=1$ its magnitude is at most $(j+1)e^{N\eta}$. Each normalized Taylor coefficient obeys the same bound by Cauchy. The truncation cannot feed higher powers back to lower ones.

Put $E=\max e^{N\eta}$ as bounded on cell discs and $\ell=24E$. With one unit of local error in each coefficient, a retained coefficient error is at most $\ell(J+1)^2 2^{-80}$, allowing for at most 24 terms in a convolution. The sum of absolute unrounded moments for each monomial across cells is bounded by $4/3$ times total absolute deposited mass. Floors add at most $1025\cdot2^{-60}$ per monomial. Multiplying by 24 and the propagated bound is covered by line 541's much larger factor $24+4\ell$. Moment rounding against the exact Taylor coefficients costs at most $1025\ell 2^{-60}$. This decomposition also covers the interaction of the two roundings.

### L9 and conclusion, lines 139–166

Expand each factor of the generating function by the binomial series for $|t|<1$ and pair conjugates. The terms of order $n$ have coefficients $g_jg_{n-j}$ with $g_j={2j\choose j}4^{-j}$ and harmonics $n-2j$. They are positive and sum to 1 at angle zero. Odd $n$ has no central term, so the half sum must be doubled, exactly as the verifier's shift by 179 instead of 180 does. A common functional error therefore passes to each Legendre value unchanged. Multiply by $(2n+1)/(n(n+1))$, subtract the resulting error at degree one and add it to the absolute value at every higher odd degree. This gives the correct one-sided inequality without assuming coefficient signs or cancellation of rounding errors.

## Source audit and omitted arithmetic details

I read `verify_kg3_werner.py` lines 1–643. The following analysis is specific to the hashed input and the little-endian 64-bit Linux machine used here. Every objection about generality below is separate from the decision on that input.

| Verifier lines | Audit |
|---|---|
| 1–40, 498–517 | Constants are integral or explicit fractions. One path operator and 35 rational division sites were classified using the actual calling types. `accounting.log` lists them. Negative `//` and right shifts are floors. No float literal, inexact arithmetic, complex number or removable assertion is in the proof path. The AST check alone would be insufficient to infer all this. |
| 42–106 | `up` is ceiling even for signed rationals. Integer square root of the floored scaled radicand is a lower bound and adding one unit is safe. Machin's formula has coefficients 16 and −4. The first omitted term at 60 terms has denominator $121d^{121}$. Both rational pi endpoints also pass an independent arctangent identity. The exponential upper sum rounds each positive term up. After range reduction to at most $1/2$, even twice term 23 dominates the tail. The lower sum through 15, flooring and repeated squaring preserve order. The sinh expression is increasing in the substituted exponential. |
| 108–128 | Radii are tested strictly. The small-radius branch has the factor 2 under the square root. All other cases go global. All centers here are in the proved domain. The scaled recurrence has correct seeds and signs. |
| 132–195 | The sine table uses cosine at a negative quarter-period offset. The grids are even. The packed linear transform exactly represents a polynomial in $2^{128}$ after subtracting the offset. The strict trigonometric error comment needs correction below. |
| 198–302 | Real derivative signs and imaginary part at $s+i\eta$ are $k(b\cos-a\sin)$ and $(b\cos-a\sin)\sinh(k\eta)$. Cosh uses the reciprocal of a lower exponential and sinh subtracts the reciprocal of an upper exponential. Projection to tangent, strip denominator, Riesz and alias bounds have the correct rounding directions. The mean speed is computed from the tabulated derivatives. |
| 305–381 | Derivative quantization, asymmetric coordinate scales, actual thresholds, half-bin rounding, signed low words, four moment deposits and four-worker sums checked below. The per-pair factors are $w/(2^{40}M_1M_2)$. |
| 384–456 | Four biases are removed after the byte arrays are summed. Mirror slices have the correct reversed endpoints and exclude the fixed center from the extra addition. Moment scaling, odd step and signed slots check out. |
| 459–495 | Contiguity and final coverage hold for the supplied nonnegative indices. The coefficient growth guard passes. The Legendre conversion has the required factor two. |
| 518–555 | Every error in the common functional is multiplied by the spherical factor exactly once. Each absolute tail term is rounded up. The root, positivity, rational claim, both comparisons with earlier records and reciprocal all pass. |
| 558–643 | The digest covers decompressed bytes. The schema is only partial. The actual JSON has no duplicate keys, floats, Booleans, ignored surplus tuple data or invalid shapes. Sorting and splitting allocate each pair once. There are exactly four bias contributions even if pool width changes. Cell distribution by residue modulo 16 neither repeats nor drops cells. Printed upper errors have a direction problem detailed below. |

### Node and strip allowances

For $3200\le M\le5600$, $\pi/M<10^{-3}$. In the verifier's 160-bit step series, each term error from floor is less than two units by geometric contraction. Terms have vanished by order 17 since $10^{-51}<2^{-160}$. Per-step series and rotation errors below $100\cdot 2^{-160}$ accumulate over at most 11,200 steps with negligible amplification. The initial step differs from $\pi/M$ by below $10^{-30}/M+2^{-160}$. Thus before flooring to 64 bits the total error is below $2^{-97}$. After flooring it is safely below $2^{-63}$. At index $3M/2$ the exact cosine is zero. The use of `PI_LO` shifts the angle below $3\pi/2$ by more than $7\cdot10^{-31}$, far exceeding the rotation arithmetic error. The stored value is consequently $-1$ in table units. This disproves the comment's strict inequality at a known index without invalidating the computation.

Direct input bounds in the independent run give $S_0<3,S_1<6,S_2<320$, weighted absolute real coefficient sum below 8 in physical units and complex derivative majorant below 26. Using the Frobenius bound on each of six real coefficients, the sum of their absolute values per frequency is at most $\sqrt6$ times the amplitude. This also bounds the packed complex loads with the exponential factor, well below the 128-bit bias. The explicit `load` bound has a further sign bit of room. Tabulating and flooring real vectors at 70 bits therefore costs less than $2^{-58}$ in norm for either $X$ or $X'$. Product perturbations in $J$ and norms are below the $2^{-50}$ guard. With $|X|>0.99$ and $|X'|<6$, the integer square root, the normalized vector and the projected derivative give errors below $2^{-56}$ for the 60-bit vector and $2^{-51}$ for the 56-bit derivative. For example, normalization changes by at most $2|\Delta X|/0.99$, the orthogonal projector changes by at most twice the unit-vector change, and reciprocation costs at most $|\Delta X|/0.99^2$. Add the square-root floor below $2^{-70}$ and at most $\sqrt3$ final units. With speeds below 2 the total product error after mixing is below $2^{-48}$. The mass multiplying $2^{-45}$ is safely above one, independently estimated as 1.389472208474529 using `endpoint_check.py` with well under $10^{-12}$ uncertainty after allowing for candidate rounding.

The strip coefficient exponentials here have $k\eta<11$. The upper-series tail excess after reduction is bounded by $3(1/2)^{23}/23!$ before squaring. The lower-series relative deficit is below $2(1/2)^{16}/16!$ plus fixed-point loss, amplified by at most 32 under squaring. In particular the reciprocal lower-exponential error in cosh is below $10^{-16}$, so even summed over the raw coefficient mass it fits the budget $8K2^{-44}$ along with nearest coefficient rounding, table error and final floors. For vector error $\epsilon$ on each part, the cross error is at most $\epsilon(|U|+|V|)+\epsilon^2$ and the real-denominator error is at most twice that. The code's `slack` covers both. If $r$ is the maximum tabulated ratio and $a$ the smallest tabulated denominator, $(ra+\mathrm{slack})/(a-\mathrm{slack})$ dominates all corrected ratios by monotonicity in the denominator. A nonpositive sample denominator necessarily enters the update that checks its sign. The continuous lower bound subtracts the variation $2\Delta(|U|+|V|)\sup|X'|$ with $\Delta$ the half spacing. The complex speed bound uses a lower square root and the alias denominator a lower exponential. All denominators are strictly positive here. The verifier's separate real analytic-strip check covers the interior.

### Signed arithmetic and bin moments

The position scales are $2^{56}$ and $2^{60}$. The dot scale is $2^{116}$. Adding $2^{66}$ means adding $2^{-50}$ to $u$, then the retained 52 fractional bits incur less than $2^{-52}$ extra loss. The coordinate rounding above, including dropping four low bits on the left, brings the total below $2^{-49}<2^{-47}$. Consequently even before downshifting the unrounded $u$ lanes are positive and far below $2^{128}$. The high-word rounding at bit 95 is the nearest $2^{-20}$ bin, and the 32 bits below bit 96 encode the signed residual, including ties rounded up.

I checked the actual endpoint separation independently. Place the 90-bit normalized right nodes and their negatives in cubes of side $2^{-11}$ and test all 27 neighboring cubes of every left node. Other cubes have distance at least $2^{-11}$. Subtracting 64 units of $2^{-90}$ from the integer distance lower bound covers both node errors. Since $1-|t|=\min_\pm\|x\pm y\|^2/2$, `endpoint.log` proves $1-|t|>3.6219\cdot10^{-10}$ on the entire grid. Thus the biased arguments actually stay in the Markov interval. Even for an overshoot of $2^{-49}$ one can replace $n^2$ by $2n^2$ along that short extension, from $T_k'(\cosh a)=k\sinh(ka)/\sinh a\le k^2 e^{ka}$ and $a\le\sqrt{2\cdot2^{-49}}$, with L9. The unused slack in `T_ERR` suffices.

The left weighted tangent is floored at effective scale $2^{68}$ because $56+40-28=68$. The product with the right tangent has scale $2^{124}$ and the signed high word has scale $2^{60}$. A negative lane can borrow from its neighbor. To quantify this, let $B=2^{128}$ and write the linear combination as $\sum p_i B^i$. Here $|p_i|<2^{102}$ from the actual speeds, weights below $1/16$ and $M_1M_2\ge10^7$. The carry into lane $i$ has magnitude at most $2^{39}$ in its low units by induction on $\lfloor(p_{i-1}+\mathrm{carry})/B\rfloor$. The extracted signed high word is $\lfloor(p_i+\mathrm{carry})/2^{64}\rfloor$. It differs by less than $1+2^{-25}$ high units from the exact scaled product before accounting for left weighting. That floor costs at most $\sqrt3\cdot 2/256$ high units. Total error is below two units per pair of nodes.

The strict central cut uses indices 32769 through 2064383 before reflection. The neighboring cut indices themselves go to finer bins, so the prose thresholds are approximate. Reconstructing `v` gives units $2^{-52}$. Reflecting by $2^{53}-v$ changes the weight sign. The test $v\ge2^{40}$ means $u\ge2^{-12}$ and next rounding gives indices 4096 through at most 524304. Smaller values round into 0 through 65536. The shifts by 4 and 8 restore the common 32-bit offset scale. The middle lookup sign-extends its top 16 bits, restores the exact linear low part and uses the stated midpoint for the other powers. The mirror of $2^{20}$ is itself and is counted once.

Write $C=951160000$, $u_d=2^{-60}$ and $M_*$ for the verifier's mass. To avoid mixing rounded and true masses, first replace the true tangents, then replace the weights **at true arguments** at cost below $2Cu_d$. The rounded absolute mass summed over all bins is bounded by $M_*+2Cu_d<2$. The finer levels have direct sums of absolute deposited weights, padded by $Cu_d$ each. For level zero the use of $M_*$ alone for the Taylor, argument and midpoint costs could miss at most $2Cu_d$ times the sum of their unit costs. That sum is below $10^{-7}$ from the radii, sine and midpoint estimates above. This is absorbed many times over by the remaining $2Cu_d$ of the integer-weight charge. The separate recurrence estimate already includes the larger mass. This resolves a potential dependency between successive rounding steps.

With total absolute integer mass below $2^{61}$ and offsets at most $2^{31}$, magnitudes of the four moment fields are at most $2^{61},2^{92},2^{123},2^{154}$. These fit the separate worker biases $2^{96},2^{126},2^{156},2^{236}$ and the four-bias sums in widths 100, 130, 160 and 250. No carry across bins can occur. For monomial degree $j$ the code forms
$$ L^{-j}\sum_{q=0}^{\min(j,3)}{j\choose q}2^{q-32q}\sum_r m_{rq}(2r-i_{\min}-i_{\max})^{j-q}, $$
where $m_{rq}$ are the raw integer moments. The shared extra 96 bits cancel. Its floor costs under one unit even for negative entries.

At 80 fractional bits the true local Chebyshev coefficients are bounded by 403 in physical units. The propagated error above is less than one unit in **physical** scale. With $|t_0|,h\le1$, the absolute sum of the three multiplier coefficients is at most 14. The unshifted convolution has magnitude below $14\cdot404\cdot 2^{160}<2^{179}$ per slot. This proves inductively that the signed bias, shift and mask implement separate floors and that the high discarded powers cannot contaminate lower powers. For the moment dot product the magnitude per convolution slot is below $24\cdot404\cdot2^{80+72}<2^{179}$. The mirrored reversed-moment multiplication extracts exactly degree 23. The packed integers are polynomial encodings, so subtraction between steps need not be performed limb by limb.

For the downward 90-bit approximation of $g_j$, the recurrence contracts previous error and adds less than $2^{-90}$. Thus $0\le g_j-\tilde g_j\le j2^{-90}$. Total weight perturbation is at most $n(n+1)2^{-90}$ because each factor is at most one. Even bounding each computed Chebyshev functional by 3 from mass and the other errors, and including the final $2^{-140}$ floor, the allowance $2^{-40}M_*$ suffices. The final upward dyadic rounding of the common error and of every tail term is safe.

## Independent computation and error proof

The independent script reads only the certificate from the snapshot. It never imports the verifier or reads its source, cache, archived stdout or other answers. It uses arbitrary-precision integers, rationals, directed dyadic rounding, integer square roots, explicit exceptions and exact binomial coefficients. Multiprocessing, hashing, file handling and serialization use the Python standard library. The 46 weight numerators range from 1386558764 to 66315169426 and sum exactly to 1099511627776. There are 92 three-component curves, each coordinate with 320 cosines and 320 sines. Every numeric leaf is an integer.

### Elementary enclosures and geometry

I used $\pi/4=\arctan(1/2)+\arctan(1/3)$ with 110 alternating terms each. The two omitted positive terms times four sum to less than $2^{-216}$. The direct sinh series uses odd terms through 31 and a tail below twice term 33 for argument below one. The absolute value of $A_m$ encoded as unsigned minimal big-endian bytes has SHA-256 `3192692d6788f4f79377f748995ee200ebb8432c4fc38fa8519bdd88da6ee92d`.

For $0\le x\le128$ generate exponential terms downward at 192 bits through degree 768 or stop at the first rounded zero. All later rounded terms would then be zero. Each unit lost at term $j$ costs at most $e^x$ units in the sum by bounding subsequent factorial ratios. The omitted positive tail is less than $(384/769)^{769}/(1-1/6)$ using $n!\ge(n/e)^n$. The total relative deficit is below $2^{12-192}$, so dividing the lower numerator by $2^{192}-2^{12}$ gives an upper bound. Every exponential argument passes the domain test.

The trigonometric step uses a 180-bit angle and 168-bit rotation. Ten terms per component at $|\theta|<10^{-3}$ leave an error below $10^{-60}/20!$. Over 11,200 iterations combined step and complex-product errors stay below $2^{-148}$ by summing a per-step error below $5\cdot2^{-168}$ with growth factor at most $(1+5\cdot2^{-168})^{11200}$. Rounding to 100 bits costs under one unit in total. The independent transform uses 224-bit signed lanes. The checked absolute coefficient loads times the table bound are below $2^{222}$. Real sample and derivative vector errors are below $2^{-95}$ using the load bound of 8. The $2^{-84}$ slack covers the determinant and norm tests. For strip nodes, rounding upper hyperbolic factors at 54 bits with $S_0<3$ costs below $2^{-51}$ per vector including table and exponential errors. The $2^{-44}$ correction covers the cross-product and real-denominator errors since the norms are below 4. The two-extrema Riesz procedure in L5 then gives a weighted aliasing error below $2.347274\cdot10^{-10}$.

Normalization takes $\lfloor2^{48}\sqrt{X_{\rm int}\cdot X_{\rm int}}\rfloor$. With real length above 0.99 and derivative below 6, the perturbation estimates in the source audit now give errors below $2^{-85}$ in norm after 90-bit rounding. At $0,\pi/2$ the raw vectors and derivatives are exact integers in coefficient units. Squared rational inequalities with separate sign tests verified all six components within one unit on all 92 curves. The additional scalar Fourier evaluation in `geometry_crosscheck.py` uses 206 bits, a different pi formula and complex Horner evaluation. On 72 nodes across nine pairs, the largest coordinate discrepancies in 90-bit units were below 0.499604 for positions and 0.497292 for derivatives.

### Independent deposition and propagation

Both positions and the right derivative are rounded at 60 bits. The left tangent is rounded after including the mixture weight and both grid denominators, at 88 bits. Product scales before high-word extraction are $2^{120}$ and $2^{148}$. The latter includes $w_p/(M_1M_2)<1/(16\cdot10^7)$ with speeds below 4. Each signed lane including bias has magnitude below $2^{126}$. Its carry to the next lane has magnitude below $2^{63}$ by the base-$2^{128}$ recurrence. Adding $2^{63}$ and taking the high word costs at most one high unit. No signed top-lane overflow is possible.

The total argument error is below $2\cdot2^{-56}$ including both coordinate roundings. Reflection precedes bin choice, and clamping $|t|$ to one only reduces that error. The left tangent rounding adds at most $\sqrt3\cdot4/(2\cdot16)$ units at scale $2^{84}$. Including high-word rounding, use $2\cdot2^{-84}$ per node pair. True-to-tabulated derivative products, including the right 60-bit rounding, cost below $2^{-54}$ after normalized mixing. Change weights first at true arguments, then use empirical absolute rounded masses with the global Markov estimate $N^2$. This removes any need for a lower bound on $\sin\theta$ in the independent calculation.

Offsets $z$ are integers in units of $2^{-36}$ bin widths, with $|z|\le 2^{35}$. The encoding $d(1+2^{169}z)(1+2^{320}z^2)$ has fields at positions 0, 169, 320 and 489. Absolute sums are bounded by $2^{89+35q}$ for $q=0,1,2,3$ even using just the speed and quantization bounds, inside all signed gaps and the 704-bit width. Four partitions are summed and decoded by balanced residues. Full offsets are retained in all powers. Measured absolute masses by level are
$$2^{-84}(12983838056027720656843217,\ 907200044789345776397113,\ 7256819757327303790797).$$

For each normalized cell let $V_{k,i}$ be the fine functional of $z^iT_k(t_0-hz)$ reduced modulo $z^{24}$. Round the 24 initial moments once at 110 fractional bits from the exact first four bin powers. Put $V_{k,24}=0$. Initialize the second vector by $t_0 V_{0,i}-h V_{0,i+1}$ and use
$$V_{k+1,i}=2t_0V_{k,i}-2hV_{k,i+1}-V_{k-1,i}.$$
Every degree uses ordinary signed integers. Each new rounding costs at most $2^{-110}$. Replacing multiplication by $z$ with the nilpotent shift is exact in this quotient. Initial error propagates by $T_k$ and each later error by $U_j$ of the same linear operator. By the circle bound in L8 the matrix row sums are at most $24E$ and $24(j+1)E$. Summing gives at most $1025\cdot24E(N+2)^2\,2^{-110}$. The final Legendre conversion uses exact integers $\binom{2j}{j}$ and the denominator $4^n$ without rounding any $g_j$.

| Source of independent error | Safe upper bound in the common functional |
|---|---:|
| Strip aliasing | $2.347274\cdot10^{-10}$ |
| Tangents and deposited weights | $1.539\cdot10^{-16}$ |
| Dot arguments | $2.306776\cdot10^{-10}$ |
| Fine remainder | $1.068488\cdot10^{-9}$ |
| Coarse remainder | $9.579984\cdot10^{-10}$ |
| Functional recurrence | $8.839\cdot10^{-20}$ |

The program sums rational allowances before rounding up to a common 100-bit error. Table entries are individually rounded upward for display. Each coefficient radius is the spherical prefactor times the common allowance. Each absolute tail enclosure is rounded upward at 140 bits. The exact inputs to the final division are
$$c_{1,\rm lo}=\frac{224562422146698368799558440474199}{324518553658426726783156020576256},\qquad
S_{\rm hi}=\frac{20120411896176114855006678074812253}{696898287454081973172991196020261297061888}.$$
`compare_checks.py` independently reconstructs the final division using $q,\kappa=17823/10000$ from the printed fractions and also checks the shorter outward decimals.

### Separate direct quadrature

`numerical.cpp` synthesizes the trigonometric polynomials and derivatives in long double, including the normalization derivative. Left grids have size $M_1+79$ shifted by $3/8$ step. Right grids have size $48(\lfloor M_2/48\rfloor+3)$ shifted by $5/11$ step. For each of 992,374,608 products a double-precision vector recurrence evaluates all odd Legendre degrees directly. Eliminating the intervening degree gives
$$P_{n+2}=[1+\beta+\alpha(t^2-1)]P_n-\beta P_{n-2},\qquad
\alpha=\frac{(2n+3)(2n+1)}{(n+1)(n+2)},\quad
\beta=\frac{(2n+3)n(n-1)}{(n+1)(n+2)(2n-1)}.$$
The first step has $\beta=0$. No binned values, Chebyshev basis, candidate nodes or archived answers enter this calculation. A scalar long-double sum also gives $c_1=0.6919863928521625854$.

| Quantity | Independent integer centers | Direct shifted-grid diagnostic |
|---|---:|---:|
| $c_1$ | 0.69198639285216258748 | 0.69198639285216260000 |
| Tail | $1.09061330595821\cdot10^{-8}$ | $1.09061330749304\cdot10^{-8}$ |

The maximum absolute difference is below $1.252\cdot10^{-17}$ at degree one. The sum of absolute differences is below $5.944\cdot10^{-17}$. All 1,701 modes fall within the independent intervals. The largest ratio to a certified radius is below $2.17\cdot10^{-8}$. These comparisons test implementation and constants. No assumption of floating-point exactness enters the verdict.

For a separate historical diagnostic only, `reference_accounting.py` reads the older `kg3_analysis.json.gz`, checks its input tag and approximates the current charges at high precision. The cached coefficient differences from direct quadrature peak below $2.386\cdot10^{-10}$ with sum below $2.643\cdot10^{-10}$, consistent with the stated cross-check scale. The cache does not establish identity with the current internal coefficient list. Even allowing one last displayed unit on the candidate tail, the printed first lower bound and exact $q$ give more than 0.691985551485009.

## Prior art and scope of the comparison

I checked the pinned [band manuscript source](https://github.com/nazeeh111/open-physics/blob/d198d84246b39ef4d3cf6d444e370ab480f20ee1/problems/werner-projective/paper/band.tex) at revision `d198d84246b39ef4d3cf6d444e370ab480f20ee1`, file blob `f01043a028ee9c05e387a2fbbd9281b03d5d04ac`. Its theorem uses $v_c>0.69198527604950$ and $K_G(3)<1.445117453523$. The stated decimal product is exactly 1.0000000000000636412973885, so the directed reciprocal comparison works. The shorter explicit local-model decimal in the paper is distinct from its strict threshold inequality. [Hexagon 2612.08251 v1, equation (5)](https://hexagonmath.org/pdf/2612.08251v1#page=2) confirms the visibility comparison. Its Theorem 1.1 goes in the opposite direction, $K_G(3)>10^6/691999$, and is compatible with this result.

I checked the [project page](https://github.com/nazeeh111/open-physics/tree/main/problems/werner-projective), [Open Quantum Problems N11](https://open-quantum-problems.vercel.app/p/N11), the [order-three index](https://aixiv.online/problems/real-grothendieck-constant-of-order-three) and searches for stronger order-three upper bounds and projective Werner lower bounds, including searches on the exact and nearby decimals. The earlier [spherical sign tests](https://hexagonmath.org/pdf/2612.08869v1#page=1) give the weaker 0.691985193865. [Marseille Team Maths](https://hexagonmath.org/pdf/2612.01243v1#page=1), [Porto et al.](https://arxiv.org/abs/2612.28059) and [Márton et al.](https://arxiv.org/abs/2611.22893) are consistent with the comparison, subject to F11. The Pokutta, Correia and Prospe values also appear in section 1.1 of the finite-test paper. I verified the quoted comparisons without replicating the earlier authors' proofs. The [general-measurement equivalence preprint](https://arxiv.org/abs/2612.41286) does not supply a tighter numerical order-three constant in its stated equivalence. I make no extension of this audit to that theorem.

The improvement over the cited visibility decimal is exactly $547901/2000000000000=0.00000027395050$. The reduction from the cited $K_G(3)$ upper decimal is $0.000000572108351962913\ldots$. These are differences of bounds. I found no superseding numerical claim in the same direction in the searched sources as of the audit date. The record language should remain qualified accordingly.

