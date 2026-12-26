# W17-D · DAZE, the two measures and the missing state

20 December 2026 · Audit of the 12-19 images against the available 12-18 record  
[Recursive peel](SOP27_WHY_PEEL_W17D_DAZE_12_19.md) · [Verifier](verify_w17d_daze_12_19.py) · [Results](verify_w17d_daze_12_19.json) · [Receipt](RECEIPT_W17D_DAZE_12_19.md)

## Finding

A fixed rule can encode every zeta zero in a scalar and confine every nonzero closed state to the line. **The missing implication is that the scalar zero produces a state satisfying the full closed equation.** Even granting RH would leave the claimed bijection and its multiplicities to prove.

The strongest evidence here is specific to the supplied model. The Lean attempt to produce agreement between two propagation laws ends at the original existential goal. Moreover, the particular vector in `nativeABUniqueOccupiedMode` has **unbounded squared cut norms at every fixed $1/2<\Re s<1$** by the prime number theorem. This rules out a proposed uniform estimate for those coordinates, independently of whether there is a zero. A different representation or a registered count remains possible.

The geometric calculation survives careful inspection. So does the link between the half power and Gaussian normalization. The important distinctions are a point versus an angular average, and uniform angle versus uniform coordinate. Each has a short exact test.

## Evidence boundary and source map

I compared the [transcription](TRANSCRIPTION_12_19_IMAGES.md) with both original JPEGs and inspected `12-18/3/image.jpg` directly. Paths beginning with a date are under `~/Documents/aletheia/share/`. Lean references below are relative to `12-18/daze-core-2026-12-19/daze/DAZE/`. PDF equation numbers refer **only** to `12-18/DAZE_Parallel_Contact_AR_20261125.pdf`, 53 pages. Its fresh `pdftotext -layout` output matched the earlier LPI-163 extraction byte for byte by SHA-256.

| Requested evidence | What the audit could establish |
|---|---|
| `DAZE_Source_to_State_Proof_Merged_Edition.tex`, lines 525–593 and 1778–1809 | Unavailable. No TeX member in the peer archive. Both ranges, the author's ballot convention and the TeX potential remain unverified. PDF text offsets cannot stand in for these lines. |
| `DAZEConcordanceMeridionalRestriction.lean` and `off_line_bulk_and_meridional_kernels_trivial` | Neither the file nor this identifier occurs in the archived Lean sources. The theorem's actual hypotheses and even its precise type remain unknown. Image 1 is the source for that attribution. |
| Search coverage | Checked the extracted share tree, tar member names and contents, filename searches under home and temporary paths, related analyses, and Drive name search. No matching edition surfaced. The PDF lists a Content Credentials attachment. |
| Pinned archive | `daze-core-2026-12-19.tar.gz`, SHA-256 `e2d4de138acc5447b6a61ef664445bc5c733d6bc952fcdf18950def735aa06d8`. All 115 ordinary files among 236 entries match the extracted files. There are 100 DAZE Lean modules plus `lakefile.lean`. |
| Verification scope | Source inspection. The archive's configured root `daze/DAZE.lean` is absent. I did not rebuild DAZE or replay the GRH or abc projects. [Lean 4.35.0 controls](LEAN_SHAPE_W17D.txt) independently check the propositional reduction, a countervaluation, and the count inequality. An isolated final `show E` predictably reports an unsolved goal. |

The package spans revisions. For example, `../agent.md` lines 3–27 records a failure at line 162, while that line now binds a matrix in `occupiedGreenWork`. The attempted RH theorem **does** occur in the current files. The proof dependencies below take priority over the old progress log. This audit claims no priority for the mathematics (Law 4, N0).

## 1 · Image 1 and the quantifiers

Fix $s=\sigma+it$ in the open strip. Write $Z(s)$ for $\zeta(s)=0$, $K(s)$ for a nonzero vector in the specified operator domain killed by the **full** operator, and $L(s)$ for $\sigma=1/2$. For a boundary representation require a nonzero boundary component and the remaining rows as well.

* **Steelman of point 2.** Primes, the rule for the family and the function are fixed independently of our beliefs. The Euler product on $\sigma>1$ determines the meromorphic continuation uniquely. An analytic logarithm is fixed there by its value at infinity. Around a zero of order $m$ a logarithm acquires $2\pi i m$ on continuation. Global single-valuedness of $\zeta$ does not make $\log\zeta$ single-valued there.
* **Expectation mismatch.** Confinement is $K\Rightarrow L$. Its contrapositive is $\neg L\Rightarrow\neg K$. The valuation $(Z,K,L)=(1,0,0)$ obeys both and violates $Z\Rightarrow L$. This is a countermodel to an inference, with no claim of an actual off-line zeta zero. The missing producer $Z\Rightarrow K$ is a coupling to a different predicate, strictly speaking not the logical converse $L\Rightarrow K$. An off-line-only contradiction suffices. A bijection requires still more, including soundness $K\Rightarrow Z$ and multiplicity registration.
* **Point 3 inverts the proof.** In Lean one may introduce `hz : riemannZeta ρ = 0` and `hoff : ρ.re ≠ 1/2` about the very same function and derive `False`. This changes no coefficient. Declaring the conjunction impossible because RH is “true in reality” imports the target. The apology endorses that premise and disowns the valid reductio instead of discharging its hypothesis. That is the observable sycophancy error. The image cannot establish the assistant's private motives or the content of earlier requests. Reusing existing definitions is good practice. It does not fill a proof obligation.

### The exact stopping point in this archive

`NativeABSelbergRoot.lean` 121–148 splits the strip, reflects the left side and calls `occupiedFrameAgreement_of_gateZero` at 126. In `RootCollisionAssembly.lean` 64–87 the contradiction uses agreement and a nonzero coordinate. The arguments `_hz` and `_hstrip` do no work in that consumer. Lines 105–119 obtain the scalar zero, unit width, a two-ray field and a nonzero spike vector. Lines 125–127 end the producer with

```lean
show ∃ eta : PrimeBoundary, eta ≠ 0 ∧
  allPrimeStoneFlight rho eta =
    allPrimeHalfDensityFlight rho hs.le eta
```

A new declaration follows. The displayed tactic restates the goal. There is no witness or proof of the equality. By `ABSelbergGateHamiltonian.lean` 69–71 and `CompletedFrameLocus.lean` 41–93 the equation at prime $p$ is

\[
p^{-it}\eta_p=p^{-\delta-it}\eta_p,\qquad \delta=\sigma-\tfrac12.
\]

For $\delta>0$ the difference has norm at least $(1-2^{-\delta})\|\eta\|$ on $\ell^2(\mathcal P)$. Thus even **approximate** agreement cannot hold on unit vectors at a fixed strict-right parameter. A nonzero spike vector alone cannot supply it. Similarly `FullRootAttempt.lean` 37–48 obtains eigenvalue $t$ and tries to rewrite it as $-i(s-1/2)=t-i\delta$. Equality of the imaginary parts is already the disputed conclusion.

## 2 · What the arithmetic actually transports

The earlier 12-18 image ends with a direct inference from a divisor to a nonzero mode. Its preceding identities deserve independent credit.

1. The shallow Pascal diagonal $\sum_{k\le m/2}\binom{m-k}{k}=F_{m+1}$ counts ordered 1- and 2-steps by the final step. The squared-row identity $\sum_k\binom Nk^2=\binom{2N}N$ follows by coefficient extraction. These are distinct readouts. The totient uses an additional primitive-residue or gcd operation, $\varphi(n)/n=\sum_{d\mid n}\mu(d)/d$. See PDF (2.1)–(2.2), (4.1)–(4.5) and `PascalVariational.lean` 69–81.
2. To obtain the claimed centered transform put $\mu_{\rm occ}=\sum_{n\ge1}\varphi(n)n^{-3/2}\delta_{\log n}$. For $\sigma>1$,
\[
\int e^{-(s-1/2)x}d\mu_{\rm occ}(x)=
\sum_{n\ge1}\frac{\varphi(n)}{n^{s+1}}
=\prod_p\frac{1-p^{-s-1}}{1-p^{-s}}
=\frac{\zeta(s)}{\zeta(s+1)}=:b^*(s).
\]
The atom at $n=1$ has mass one and $n=6$ has mass $2/6^{3/2}$. Support only at prime logs cannot give this series. “Prime occupation” can describe its multiplicative generation. No equality of raw measures follows.
3. On the same half-plane $r_p=p^{-1/2}$, $z_p=p^{1/2-s}$ give $(r_p z_p)^k=p^{-ks}$. Repetition with weight $1/k$ gives $\log\zeta=\sum_{p,k\ge1}p^{-ks}/k$ where $p$ ranges over primes. Negative differentiation gives $-\zeta'/\zeta=\sum_{p,k\ge1}(\log p)p^{-ks}$. The quotient, the logarithm and the derivative have distinct weights. In particular, $\log b^*$ inserts $1-p^{-k}$ in the first sum. `SelbergFirstWinding.lean` 110–159, 187–203, 870–887 and `NativeABHamiltonian.lean` 183–205 exhibit the repetition and finite test-function derivative at $k\log p$. A bare delta at $\log p$ does not by itself implement the repetitions.

**The scalar continuation works.** Put $c_0=1/\zeta(2)$ and $E(x)=\sum_{n\le x}\varphi(n)/n-c_0 x$. The divisor sum and the floor error give $|E(x)|\le3+\log x$. Partial summation gives, for $\sigma>0$, $s\ne1$,

\[
\Phi_X=\sum_{n\le X}\frac{\varphi(n)}{n^{s+1}}-\frac{c_0X^{1-s}}{1-s},\qquad
\Phi_X-b^*=X^{-s}E(X)-s\int_X^\infty E(x)x^{-s-1}\,dx.
\]

First identify on $\sigma>1$, then continue by local uniform convergence, as in PDF (4.12)–(4.17). Consequently $\Phi_X\to b^*$, and $b^*$ has exactly the zeta divisor inside the strip since $\zeta(s+1)$ is a unit there. The uncompensated sum grows in modulus there. `MathlibRH.lean` 119–125 defines the ratio and compensated cutoff. `CompleteFiniteCompositeInletBound.lean` 691–721 defines a totient discrepancy profile and a finite Abel moment with $s(1-s)I_X-c_0s=(1-s)\Phi_X$. This is a different observable from either Hausdorff sequence in Image 2.

**A scalar determinant is available.** `SelbergFirstWinding.lean` 809–821 defines `helicoidPascalDeterminant` as `completedRiemannZeta s / Gammaℝ s` and the catenoid scalar as its reciprocal. The first equals $\zeta(s)$ for $s\ne0$ with Mathlib's conventions. `ABSelbergGateHamiltonian.lean` 198–202 installs it in $D(s)P+(I-P)$ on two channels, $P$ rank one. This genuinely has determinant $D(s)$ and has kernel $\operatorname{ran}P$ at a zero. The scalar is an input to that matrix. It remains to identify the kernel with the independently confined operator. Even $\operatorname{diag}((s-\rho)^2,1)$ has nullity one at a double determinant zero.


## 3 · The geometry and the operator domain

### Free surface, winding and shear

Write $D=r^2+a^2$, $G=\sqrt D$, $a=e^{-\pi}>0$. The immersions $(r\cos\vartheta,r\sin\vartheta,a\vartheta)$ and $(G\cos\vartheta,G\sin\vartheta,a\,\mathrm{arsinh}(r/a))$ induce $dr^2+D\,d\vartheta^2$. Thus $dA=G\,dr\,d\vartheta$, $G'=r/G$, $G''=a^2/G^3$ and

\[
K=-G''/G=-a^2/D^2<0,\qquad K(0)=-e^{2\pi},\qquad KG=(-r/G)'.
\]

The total curvature over both ends and one full angular period is $-4\pi$. On the unwrapped full surface $r,\vartheta\in\mathbb R$, completeness follows from the metric lower bound $dr^2+a^2d\vartheta^2$ and local equivalence. It is simply connected and CAT(0) by [Cartan–Hadamard globalization](https://www.math.toronto.edu/vtk/Alexandrov.pdf#page=140). On the periodic catenoid the two half-neck arcs between antipodes are distinct minimizers of length $\pi a$ by that same lower bound. The quotient is locally CAT(0) and fails global CAT(0). Truncated and moving strips require their own boundary analysis.

For the free Laplacian and the requested angular convention,

\[
-\Delta=-G^{-1}\partial_r(G\partial_r)-G^{-2}\partial_\vartheta^2,\qquad
\psi=G^{-1/2}u(r)e^{im\vartheta}.
\]

In normalized angular coordinates the multiplier is unitary from $L^2(dr)$ onto the mode space, since $G|G^{-1/2}|^2=1$. The two $u'$ contributions cancel. The transformed operator is

\[
H_m^{(0)}=-\partial_r^2+V_m,\qquad
\boxed{V_m=\frac{m^2}{D}+\frac{G''}{2G}-\frac{(G')^2}{4G^2}
=\frac{m^2}{D}+\frac{2a^2-r^2}{4D^2}}.
\]

Here $m\in\mathbb Z$ on the untwisted circle. On the unwrapped helicoid one has a direct integral over real frequency, with plane waves generalized. No spectral condition on $s$ results from this unitarity.

**Check against the available source.** `FirstWindingRadial.lean` 13–29, 382–393, 1493–1504 and 1532–1583 give the density, pitch, flat-cone barrier and

\[
V^{\rm Lean}_m=\frac{m^2D+2a^2-r^2}{4D^2}=V_{m/2},\quad
V_m-V^{\rm Lean}_m=\frac{3m^2}{4D},\quad
V^{\rm Lean}_m+\frac34K=\frac{m^2-1}{4D}.
\]

The factor of four has a credible origin. PDF (6.2)–(6.4) uses the Dirichlet interval $(-\pi,\pi)$ with normalized first eigenfunction $\phi_1(y)=\cos(y/2)/\sqrt\pi$, eigenvalue $1/4$. Odd half-frequency exponentials are antiperiodic on the ordinary circle. The interval explains a possible frequency convention. It does not establish separation of the full moving surface. At $m=1$, $V^{\rm Lean}_1=-3K/4>0$. Adding $3K/4$ cancels it by design, uniquely among constant multiples of $K$ (1611–1625). With the requested periodic $m=1$ that same addition leaves $3/(4D)$. Gauss–Bonnet does not mandate adding a potential to the scalar Laplacian.

The rectification deserves a direct check. For $R>r_0$ let $\rho=R-r_0$, $\vartheta=\rho y/G(R)$ up to a constant, $\alpha=1/\rho-R/(R^2+a^2)$, $d=R/(R^2+a^2)$. The fixed-angle derivative becomes $D_R=\partial_R-\alpha y\partial_y$. Expanding $-D_R^2-dD_R-\rho^{-2}\partial_y^2$ gives
\[
-f_{RR}+2\alpha y f_{Ry}-(\alpha^2y^2+\rho^{-2})f_{yy}
-d f_R+(\alpha'-\alpha^2+d\alpha)y f_y.
\]
This agrees with `FirstWindingRadial.lean` 55–75, 689–692 and 1145–1154. Its 1585–1599 radial test sets angular derivatives to zero and uses the corrected barrier at $R-r_0$ while the drift uses $R$. It is an identity of derivative values. For $\phi_3=\cos(3y/2)/\sqrt\pi$,
\[
\langle\phi_3,\phi_1\rangle=0,\quad
\langle\phi_3,y\phi_1'\rangle=3/4,\quad
\phi_3(0)\phi_1(0)=1/\pi.
\]
In particular the mixed derivative contributes $(3/2)\alpha f'(R)$ in the third channel on $f(R)\phi_1(y)$. The first channel alone is generally not invariant. A radially constant-in-angle field also fails the transverse Dirichlet condition unless zero.

### A point, a meridian and a projected trace

Image 1 writes a surface point interaction, then a line Hamiltonian with the same couplings. These need separate constructions.

* On a line, $|u(x_0)|^2\le2\|u\|_2\|u'\|_2\le\epsilon\|u'\|_2^2+\epsilon^{-1}\|u\|_2^2$ for $H^1(\mathbb R)$. Finitely many real couplings define a form with continuous $u$ and jumps $u'(x_p+)-u'(x_p-)=\theta_p u(x_p)$. For the infinite array $x_p=\log p$, local finiteness holds but uniform separation fails. A sufficient absolute form control is bounded total absolute coupling on every unit interval, by the local 1D trace estimate. It must be checked or replaced by another domain argument. Intrinsic meridian arclength is $dr$. Restricting the metric defines a 1D kinetic energy. Restricting a 2D solution does not remove its transverse derivatives.
* In a coordinate disk around one surface point let $w_L=1$ inside radius $e^{-2L}$, $w_L=\log(e^{-L}/d)/L$ for $e^{-2L}<d<e^{-L}$ and zero outside. The Euclidean Dirichlet energy is $2\pi/L$, squared mass at most $\pi e^{-2L}$. Metric comparison and smoothing inside the constant collars preserve the limits and the central value. Thus even **one** nonzero point term fails a free $H^1$ form bound. The annuli can avoid every other station. A codimension-one curve interaction has a different trace theorem.
* For $-\Delta$, unit outward flux of $-\nabla[(2\pi)^{-1}\log(1/d)]$ explains the singular coefficient. A customary finite-point extension uses $u=A_j(2\pi)^{-1}\log(\ell/d_j)+B_j+o(1)$ near each puncture, with $B=\Theta A$ for Hermitian boundary data, a fixed scale and a specified background realization. In this convention the Krein resolvent adds $\gamma(z)(\Theta-M(z))^{-1}\gamma(\bar z)^*$, with regularized diagonal of the Green matrix $M$. See [Brüning, Geyler and Pankrashkin on the diagonal singularity](https://arxiv.org/pdf/math-ph/0411078) and [their extension and point-interaction construction](https://arxiv.org/pdf/math-ph/0611088). Infinite, increasingly close stations require an actual boundary space and convergence, domain and extension estimates. Self-adjointness of a complex-parameter pencil at each $s$ is an extra claim. A real flux and a complex contact impedance play different roles.
* Even at the level of smooth test functions, a point at $(r_p,\vartheta_0)$ couples Fourier channels $m,n$ by $\theta_p e^{i(n-m)\vartheta_0}/(2\pi G(r_p))$ in Liouville coordinates. This follows by multiplying the two normalized mode values at the point. At $\vartheta_0=-\pi/2$ the $0,1$ entry is $-i\theta_p/(2\pi G(r_p))$. This is a test of the proposed reduction, not a definition of the singular form. A fixed mode plus $V_m$ is exact for the free operator and compatible angle-independent potentials. The stated point array requires a new argument. Eliminating complementary modes generally introduces a spectral-parameter-dependent Schur term.

**The earlier PDF has a serious alternative.** Its p. 4 explicitly selects a rectified flat Gate form. PDF (6.1)–(6.10) uses a closed Dirichlet strip form with Kelvin coordinate $x=(2\pi\rho)^{-1}$ and a weighted **angular projection**
\[
(\Gamma_G v)_p=\sqrt{(1-p^{-1})/p}\int_{-\pi}^{\pi}v(\log p,y)\phi_1(y)\,dy .
\]
The trace first averages transversely, then evaluates a radial $H^1_{\rm loc}$ function. The row estimate for $J=\Gamma_G A_G^{-1/2}$ is $\|J^*e_p\|^2\le C_G(1-p^{-1})/[p(\log p)^2]$. Summation gives Hilbert–Schmidt $J$ and trace-class $Q=JJ^*$. This avoids the point-capacity objection. It also uses $x=\log p$ in Kelvin coordinates, distinct from imposing $r=\log p$ in the image. The third-mode test distinguishes the two traces exactly.

| Available Lean construction | What it does |
|---|---|
| `MeridionalGreen.lean` 16–26, 356–423 and `AllPrimeGate.lean` 501–518 | Abstract bounded energy trace, response $TT^*$ and strict-right boundary operator $I-V\Theta$ with $V$ unitary. The row estimate is a hypothesis in the abstract construction. |
| `ResolvedMeridionalGreen.lean` 4349–4366, 4584–4606 | Finite matrix $A-\Gamma^*B^{-1}\Gamma$ and a linear kernel equivalence with $B-Q_G$ **assuming** $\Re s\ne1/2$. Preserves kernel dimension in that finite problem. |
| `NativeABHamiltonian.lean` 3697–3723, 3741–3794 and `SelbergFirstWinding.lean` 187–203, 280–282 | Width $W=1+\lvert b^*\rvert$ where the terminal converges. The form rescales $v=\sqrt W\,u$ and finite samples at $(\log p,0)$ with real flux $-\arg(1-p^{-s})$. The second-derivative identity has a transverse term proportional to $W^{-2}-1$. Width one follows at a scalar zero. Point values of an arbitrary field and an identity on derivatives give no closed point-interaction domain. The real width is generally nonholomorphic. |
| `SourceTransport.lean` 872–882, 971–990 | $B_p=i\kappa_p(z_p+1)/(z_p-1)$, $\kappa_p=(1-r_p)/(1+r_p)$. Where defined, $\Im B_p=\kappa_p(\lvert z_p\rvert^2-1)/\lvert z_p-1\rvert^2$. This strict sign is useful for confinement. It would preclude interpreting $B_p$ itself as a real delta strength off the line. |

I found no archived realization identifying the three displayed $H_{\rm cone},H_{\rm HP},H_{\rm rad}$ as self-adjoint operators with transported domains for the literal screenshot array. The earlier constructions should be judged on their own definitions.

