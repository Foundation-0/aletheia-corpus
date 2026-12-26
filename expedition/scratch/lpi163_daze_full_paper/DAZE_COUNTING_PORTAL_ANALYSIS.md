# LPI-167 · What would count as a zero coming out?

19 December 2026 · Live DAZE portal · Counting remains open

> i think simplest is to count. if every zero going in is online going out then there is nothing off line

**The pivot works logically.** Count a finite multiset of certified critical-line zeros at each height. It suffices to come within **one** of the input count along any unbounded sequence of heights. No off-line state is needed. The strongest new obstruction in the archive is more immediate than a possible deficit. The literal uncut line return has infinitely many crossings in every open height interval. Its arithmetic trace, meanwhile, recovers the entire zeta divisor. Neither object by itself supplies the desired finite output count.

## 1 · Steelman and future-back inversion (Laws 2 and 2b, SOP-25)

Fix a divisor symmetric under $s\mapsto 1-\bar s$ in $0<\Re s<1$. Count with order in $0<\Im s\le T$, writing $N,N_0,R$ for the whole strip, its midline and its strict-right half. Use regular endpoints for contours. Move the side edges just inside the strip to enclose the finite interior divisor and keep boundary zeros out. For positive-height exhaustion use a lower edge below the first positive ordinate. For zeta, real strip points are zero-free by the alternating eta series. Other functions can require a separate real-axis test.

The old request, PDF (9.31)–(9.38), asks for
$$
  (B-Q)x_\rho=E_0 b^*(\rho)e_0,\qquad (x_\rho)_0=1,\qquad
  b^*(s)=\zeta(s)/\zeta(s+1).
$$
At a right zero a finite multiplier kills the right side. Injectivity forces $x_\rho=0$. Division by the vanished scalar cannot restore the inlet. A pole of a multiplier would require redoing the order computation. See [the earlier peel](SOP27_WHY_PEEL_LPI163_DAZE.md) and [DazeConservedCurrent.lean](DazeConservedCurrent.lean), especially lines 162–204 and 260–286. Confinement applies to an already occupied state.

Instead, obtain the input by a positive contour around the strip zeros, with poles added back if necessary. In this strip $\zeta(s+1)$ is holomorphic and nonzero, so
$$
 N(T)=\frac1{2\pi i}\oint_{\partial D_T}\frac{(b^*)'}{b^*}\,ds
     =\frac1{2\pi i}\oint_{\partial D_T}\frac{\xi'}{\xi}\,ds .
$$
These divisions occur only on zero-free contours. The count is exact. A Riemann–von Mangoldt main term with a remainder is insufficient for equality.

Independently let $c(t)$ be the number of selected output events over $t$. Demand local finiteness and **soundness** $0\le c(t)\le\operatorname{ord}_{1/2+it}\zeta$ with integer weights, zero away from actual zeros. Write $C=\sum_{0<t\le T}c(t)$. For aggregate exclusion even $C\le N_0$ suffices. The decisive equation, valid for every comparison function with the stated symmetry, is
$$
 \boxed{N(T)-C(T)=2R(T)+\big[N_0(T)-C(T)\big]\ \ge\ 2R(T).}
$$
Every witnessed right zero makes equality impossible for a sound counter once included. Conversely $N(T_j)-C(T_j)<2$ for $T_j\to\infty$ forces $R(T_j)=0$, hence $R\equiv0$ by monotonicity. This avoids assigning any particular input zero to an eigenvector. If exact registration is the goal, require zero loss as well. A bijection to arbitrary real labels does not give soundness. A density-one theorem allows even a fixed missing pair. A sign-change counter for a real Hardy function counts odd orders once and misses even orders. A self-adjoint spectrum gives real labels but needs an independent comparison with the arithmetic zeros.

## 2 · Law 1 re-entry and evidence

I compared all 115 regular non-AppleDouble members of the [raw archive]([REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-18/daze-core-2026-12-19.tar.gz) byte for byte with the [extraction]([REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-18/daze-core-2026-12-19/daze) including 101 Lean files. The scratch directory holds selected copies. Fresh layout text from the [separate PDF]([REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-18/DAZE_Parallel_Contact_AR_20261125.pdf) matched [the scratch text](DAZE_Parallel_Contact_AR_20261125.txt). SHA-256 for the archive is `e2d4de138acc5447b6a61ef664445bc5c733d6bc952fcdf18950def735aa06d8` and for the PDF is `20d5f871d2c6e3bcbc1a0fd0a528eb3df0fffe229e51bc87bc4ae1d9fae37a2a`.

I searched the sources, notes, scripts and paper for count, zero order, divisor, argument principle, contour, winding, phase velocity and shift, crossing, scattering, transfer, flux, current, spectral flow, Krein, Birman, Levinson and the in/out language. Paths below are relative to the archive's `daze/`. This is source inspection. I did not rebuild the peer project.

| Where | What is actually counted or transported |
|---|---|
| PDF (11.1)–(11.4) | The aperture is $1+|b^*|$. The relative Euler phase continues as the phase of $b^*$. A small positive circle gives $\oint d\arg b^*=2\pi m$ at **any** order-$m$ zero. This is a determinant-free local arithmetic count. |
| `DAZE_RH_PROOF_RECORD.md` (20)–(24), `DAZE_RH_NATIVE_PROOF.md` §§3–4, `DAZE_NATIVE_CHAIN_IO.md` | First angular winding fixes the polarization. The repetition index $j\ge1$ remains free. The sum of $p^{-js}/j$ gives $\log\zeta$ on $\Re s>1$. Analytic continuation carries the full divisor. The desired Hardy support is a further step. |
| `DAZE/NativeABHamiltonian.lean` 185–198, 275–354 and `NativePascalConeChain.lean` 1284–1433 | `nativeABSpikeTrain` samples $(j\log p)$ with repetition weights. `selbergOccupationDeterminant_germ` recovers zeta from the compensated terminal times the shifted factor. `nativeABSelbergHP_completed_divisor` gives **analytic order** and log derivative equality. The separate strip-set equality alone forgets multiplicity. |
| `SelbergFirstWinding.lean` 909–922 and `NativeRootComposition.lean` 50–90, 214 ff. | The regularized spike trace is defined by $-\mathrm{logDeriv}$ of the helicoid determinant. Its meromorphic continuation has residue $-m$, pole order one even for multiple zeros. Integrate with a minus sign. Evaluation of a totalized quotient at the pole cannot read that residue. The assembled local real AB energies depend on $s$ and do not identify $-i(s-1/2)$ as a real eigenvalue of a fixed operator. |
| PDF (8.3), (12.3)–(12.5), (12.26)–(12.33) | The paper gives scattering $U=WZ$, edge kernel $\ker(D_*-t)\simeq\ker(I-U(t))$ on the stated weighted domain, a positive event turn and a crossing form. It explicitly requires additional analytic registration to equate the event dimension and arithmetic order after (12.33). |
| `SU11Transfer.lean` 169, 229, `PrimePhaseCrossing.lean` 139–150, 224, 345, 471 and 624 | Actual transfer, cell phase, Euler–Poisson density, three-way current identity and finite sewn crossing form. The script `scripts/verify_cone_solenoid_selberg.py` also tests local velocity. |
| `AllPrimeJuliaCurrent.lean` 67 ff., `FirstWindingAdjacentAB.lean` 966 ff. | The former balances squared norm loss against a sum of signed coordinate defects. The latter preserves modal intensity under a phase. Neither sums arithmetic zero orders. |
| `NativeABHamiltonian.lean` 3225–3244, 3369, 3463, 4813–4837 and `CompletedBoundaryReturn.lean` 141 | A finite return determinant zero gives an occupied crossing, with lower form bound $\log 2$. Reconstructing the finite flight from collected traces and extending a finite kernel by zero still starts with a finite physical determinant zero. |
| `NativeCompletedABCrossing.lean` 206–250, 324–339 | The most literal output is `CompletedNativeABCrossing t`, kernel of $I-U(t)$. The associated set lives on the line by its parameter. Its raw count fails below. |

The archive contains Birman–Schwinger kernel transport, including `GateHamiltonian.lean` 438 ff. I found no Birman–Krein spectral shift construction, Levinson formula, global winding or spectral flow theorem equating these two counts, or defined pair of height counters under the live wording. The strongest claims deserve a direct check.

* PDF Theorem 9.2 and (9.31)–(9.38) route the physical divisor through the old normalized section. The proof record (37)–(39) **asserts** a post-lift Fredholm determinant equal to zeta and kernel equivalence. If established with analytic multiplicities and confinement, that would settle the issue by the original route. A completed characteristic is distinct from the arithmetic germ.
* `agent.md` about lines 4349–4356 records the missing equality for the sum over occupied modes. `docs/daze_rh_derivation.md` steps 6–7 and §2 record a residual obstruction and a completed identification target. Its older line references have drifted. In the actual `NativeABSelbergRoot.lean` the contradiction invokes `occupiedFrameAgreement_of_gateZero`. In `RootCollisionAssembly.lean` 105–129 that proof ends with a bare `show ∃ eta ...` restating the goal. `CompletedGateTransport.lean` gives a nonzero spike and a two-ray field without their required frame agreement. `CompletedFredholmTarget.lean` describes a target outside the default build. No completed counting theorem follows from these declarations.

## 3 · Adversarial test of the literal output

From `StateFirstConfinement.lean` 185, `MathlibRH.lean` 309, `NativeABHamiltonian.lean` 3019–3042 and `NativeCompletedABCrossing.lean` 16–31, 88–103, 206–246, the unit vector at prime $p$ obeys
$$
 U(t)e_p=\omega_p e^{-it\log p}e_p,\qquad
 \omega_p=\frac{2\sqrt p+i(p-1)}{p+1}=e^{i\alpha_p}.
$$
The identity $4p+(p-1)^2=(p+1)^2$ gives modulus one. Every
$$
 t_{p,k}=\frac{\alpha_p+2\pi k}{\log p},\qquad k\in\mathbb Z,
$$
is an occupied crossing of this kernel. Single-coordinate vectors also have finite logarithmic weight. For any interval $(a,b)$, all sufficiently large primes have spacing $2\pi/\log p<b-a$. Taking $k=\lfloor(a\log p-\alpha_p)/(2\pi)\rfloor+1$ hits it. Applying this to disjoint subintervals proves infinitely many **distinct** heights, even before multiplicity. In particular a zeta-free open interval still contains crossings. For a finite prime cut the raw count on $(a,b]$ is the sum of floor differences at $b,a$ for $(t\log p-\alpha_p)/(2\pi)$. Its leading term is $(b-a)\sum_{p\le X}\log p/(2\pi)$ with error at most $\pi(X)$. This is a proved overcount for the diagonal return alone. A different coupled $W$, an occupied sector carrying extra equations, or a relative trace needs its own test.

There is a second concrete obstruction to using that definition for a contour. In `CompletedDAZEReturn.lean` 44–56 the line branch is the above flight. From the right, `CompletedJuliaReturn.lean` 34–46 and `AllPrimeGate.lean` 124–128 give instead $\omega_p\Theta_r(z)$ with $r=p^{-1/2}$, $z=p^{1/2-s}$. Thus the right limit minus the line value, divided by $\omega_p$, is
$$
 \Theta_r(z)-z=\frac{r(z^2-1)}{1-rz}.
$$
Take $t=\pi/(2\log 2)$ at $p=2$, so $z=-i$. Even this matrix coefficient jumps. The piecewise return therefore cannot itself be a holomorphic Fredholm family through the line. The post-lift map in the same file goes from state to **boundary** via readout. One must specify the common space before taking a determinant. This test does not preclude another analytic chart.

The available flux equation is particularly instructive. For $r=p^{-1/2}$, $z=e^{-it\log p}$, the PDF and `PrimePhaseCrossing` give
$$
 -\partial_t\arg\Theta_p
 =\frac{(1-r^2)\log p}{|1-rz|^2}
 =\log p+2\log p\sum_{j\ge1}r^j\cos(jt\log p).
$$
Multiplication by $|a_p|^2$ gives $\log p\,|\eta_p|^2$ and half the normal derivative of the norm defect times $|a_p|^2$. Finite sewing gives $iU^*U'=\mathrm{diag}(\log p)$. The raw positive density diverges on summing all primes since each term is at least $(1-r)\log p/(1+r)$. Subtracting the free term leaves oscillatory signed terms. One cannot retain the positivity by fiat after subtraction or exchange the prime sum and boundary limit without an estimate.

## 4 · Phase, argument principle and negative index

Let $\rho=1/2+\delta+i\gamma$, $\rho^*=1-\bar\rho$, $\delta>0$, $u=t-\gamma$. In increasing $t$ orientation define
$$
 B_\rho(s)=\frac{s-\rho}{s-\rho^*},\qquad
 B_\rho(1/2+it)=\frac{-\delta+iu}{\delta+iu}
 =\frac{u^2-\delta^2+2i\delta u}{\delta^2+u^2}.
$$
Its continuous lifted phase $-\pi-2\arctan(u/\delta)$ starts at zero and ends at $-2\pi$. Direct logarithmic differentiation gives
$$
 \partial_t\arg B_\rho
 =\Im\left(\frac{i}{-\delta+iu}-\frac{i}{\delta+iu}\right)
 =\frac{-2\delta}{\delta^2+u^2}<0.
$$
On $[a,b]$ the change is $-2[\arctan((t-\gamma)/\delta)]_a^b$. On $|u|\le k\delta$ it is $-2\pi+4\arctan(1/k)$ with error strictly between zero and $4/k$ for $k>0$. A finite-height phase integral has tails from both sides of the endpoints.

**The paper already has the opposite turn.** PDF (12.26)–(12.27) uses a real event at $\lambda$ with width $h>0$,
$$
 A_{\lambda,h}(t)=\frac{\lambda-t+ih}{\lambda-t-ih}
 =\frac{t-\lambda-ih}{t-\lambda+ih},\qquad
 A_{\gamma,\delta}(t)B_\rho(1/2+it)=1.
$$
Its derivative of argument is $+2h/((t-\lambda)^2+h^2)$, total $+2\pi$ and weak limit $2\pi\delta_\lambda$ as $h\downarrow0$. Multiplicity scales the turn. The lifted action in (12.30) then scales by $\pi/2$. This cancellation is exact **if the factors are multiplied in that convention**. A simple zero of a real line function changes sign, with a phase difference of $\pi$ modulo $2\pi$. A positive small contour gives $2\pi$. The DAZE crossing form itself uses **minus** the phase derivative. A clockwise turn is not intrinsically a lost physical mode.

For the finite multiset of right zeros selected **first** by $0<\gamma\le T$, set $B_T=\prod B_\rho^{m_\rho}$ over distinct centers. With $\Delta$ on the entire upward line, the exact identity is
$$
 \boxed{\quad N-N_0=2R=-\frac1\pi\Delta_{-\infty}^{+\infty}\arg B_T.\quad}
$$
Equivalently, a positively oriented contour around just the right zeros gives $R=(2\pi i)^{-1}\oint F'/F$ in a pole-free region. Its left edge runs downwards. This explains the orientation reversal. The box is an exact finite-divisor identity, with no assumption of an infinite product. Constructing $B_T$ from already known zeros is diagnostic and supplies no independent proof of equality.

Three different observations must be separated.

1. The ordinary symmetric **product** on the line gives $(s-\rho)(s-\rho^*)=-(\delta^2+u^2)$. Its phase derivative is zero. Multiplying a real line function by $1+u^2/\delta^2$ hides two zeros from all sign tests. To keep conjugation and $s\leftrightarrow1-s$ too, include the mirrored factor at $-\gamma$. The negative loop belongs to the **quotient**. No functional equation forces that quotient into a specified scattering determinant.
2. A complete closed contour counts all enclosed zeros less poles. A bare line winding can omit pairs or trade phase against other factors. Even for a deliberately assembled product of one $A$ per line zero and one $B$ per pair, the full turns give $N_0-R$, whereas $N=N_0+2R$. Equality of these particular phase totals is not an automatic conservation law.
3. With a scalar unitary boundary value, zeros can remain inside. In fact for $x=\Re s-1/2>0$,
$$
 1-|B_\rho(s)|^2=\frac{4x\delta}{|s-\rho^*|^2}>0.
$$
**Even global innerness of this factor permits the right zero.** To use contractivity, prove it for a specified analytic object in which each forbidden zero forces an uncancelled pole or a nonzero fixed state under strict contraction. Alternatively prove a suitable zero-free outer factorization. No theorem requires all successful counts to proceed via innerness.

### A precise Krein interpretation

For a self-adjoint scattering pair in the usual trace-class setting, the [Birman–Krein formula](https://nms.kcl.ac.uk/alexander.pushnitski/papers/paper12.pdf) gives $\det S(\lambda)=e^{-2\pi i\xi_{\rm sp}(\lambda)}$ almost everywhere. A compatible continuous lift for the isolated $B$ turn has shift change $+1$. The determinant alone loses the integer branch. A reference pair, trace ideal estimates, normalization and a proof matching the arithmetic divisor would all be needed here. This spectral shift and the negative index of an indefinite form are distinct.

A direct finite **negative-squares model** does exist. Put $z=s-1/2$, $a=\delta+i\gamma$, $b_a(z)=(z-a)/(z+\bar a)$ and $K_f(z,w)=(1-f(z)\overline{f(w)})/(z+\bar w)$ away from poles. Then
$$
 K_{b_a}(z,w)=\frac{2\delta}{(z+\bar a)(\bar w+a)},\qquad
 K_{1/b_a}(z,w)=\frac{-2\delta}{(z-a)(\bar w-\bar a)}.
$$
Thus one inverse factor has one negative square. For $B=\prod_{j=1}^R b_{a_j}$ telescope $K_{fg}=K_f+f(z)\overline{f(w)}K_g$. Its positive features are $\sqrt{2\Re a_j}\prod_{k<j}b_{a_k}(z)/(z+\bar a_j)$. They are independent by evaluating at $a_1$, removing the first term, dividing by $b_{a_1}$ and iterating, including repetitions. Removing finitely many evaluation points preserves independence by analyticity. Since $K_{1/B}=-K_B/(B(z)\overline{B(w)})$, its maximal negative Gram index is exactly $R$. This gives
$$
 N-N_0=2\,\mathrm{ind}_-K_{1/B_T}.
$$
Here the reciprocal and lost-pair convention are essential. The [continuum PTKrein module]([REDACTED_SECRET:unix_home_path]/Projects/continuum/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/PTKrein.lean) proves conserved forms, null norms and Schur transport in its finite Gaussian integer setting. The displayed Gram factorization is a concrete interface for extending that work. A DAZE realization preserving this kernel and its index has not been supplied.

## 5 · Law 3 stress tests

**Davenport–Heilbronn.** Use the real periodic sequence on residues $0,1,2,3,4$ given by $(0,1,\kappa,-\kappa,-1)$ with $\kappa=(\sqrt{10-2\sqrt5}-2)/(\sqrt5-1)$. The completion is $(5/\pi)^{s/2}\Gamma((1+s)/2)f(s)$ and is symmetric. This is a combination of conjugate character series without the usual Euler product. [Gritsenko's account of the function and Voronin's result](https://www.mathnet.ru/eng/present13282) gives a linear lower bound in fixed strict-right substrips and also describes zeros beyond 1. Restrict the contour accordingly. A lower bound of order $T$ alone does not give a positive fraction of a $T\log T$ total.

The probe independently certifies a simple zero in $|s-(0.80851718+85.69934849i)|<10^{-6}$, using the [reported location](https://github.com/louisbelot/zeta-explorer) only as a starting center. Reflection gives a distinct left zero, so $N(86)-N_0(86)\ge2$. No hypothesis on any other zero is needed.

**Henriksson.** The [deposited Lean source](../lpi161_strike2_and_portals/selberg_audit/SelbergZerosFull.lean) and its [Zenodo record](https://doi.org/10.5281/zenodo.25378276) give the appropriate stronger control. See `Realization.param` at 1950, `alternative` at 7686, `Paper.degree25_counterexample` at 7734 and `Review.expanded` at 7795. The last statement supplies real coefficients, unit local parameters, meromorphic completion with functional equation, and a positive-height zero $1/2<\Re z<1$. Nonvanishing completion factors there give $1-\bar z$ as well. Therefore $N(T)-N_0(T)\ge2$ for $T\ge\Im z$. This is existential. In the constructed branch the polynomial parameters vary by prime, with $-1$ on a block, zero elsewhere below a threshold and controlled small tail coordinates. The alternative branch uses $\zeta^{25}$ if zeta already has a right zero. Neither a specified ordinate nor positive density is needed.

**Why the constant-$t$ test fails as stated.** The polynomial in [SelbergNonIntegrality.lean](../lpi162_headline_frontier/strikes/selberg_unconditional/SelbergNonIntegrality.lean) satisfies
$$
 P_t(X)=(1-X)Q_t(X),\quad Q_t=1+(1-t)\sum_{j=1}^{23}X^j+X^{24},\quad Q_t(1)=25-23t.
$$
For $t>25/23$ a root lies in $(0,1)$, already contradicting unit local roots. At $12/11$, $Q_t(1)=-1/11$. The lemma `nonintegral_window` is about coefficients. There is a stronger global obstruction for **every** fixed $1<t\le12/11$. As $\sigma\downarrow1$,
$$
 \prod_p P_t(p^{-\sigma})^{-1}=\zeta(\sigma)^t H(\sigma),\qquad
 H(1)=\prod_p (1-1/p)^t/P_t(1/p)\in(0,\infty).
$$
Indeed the linear terms cancel, giving $1+O(p^{-2\sigma})$ in the ratio, and $P_t(x)=1-tx+x^{24}(t-x)>0$ for $0\le x\le1/2$. Hence the divergence has noninteger order $t$, impossible for a meromorphic function at 1. The proposed fixed product has no such Selberg count. The actual degree-25 theorem defeats a universal argument based only on Euler structure, symmetry and real local spectra. It does not refute a zeta-specific construction. No premise here identifies either control with the peer's exact zeta operator.

## 6 · Recursive why-peeling and a constructive target

| Test | Result |
|---|---|
| T1 · Why does counting help? | The contradiction needs a shortage of fewer than two in the registered line count. It never needs a right-hand inlet. |
| T2 · Why does the same trace not suffice? | Change from a contour to a line. The contour retains hidden pairs. The product loses their phase. The quotient resolves one signed turn per pair. The raw diagonal return adds dense extra events. |
| T3 · What would a successful proof need? | Work back from $N-C<2$. Specify the occupied sector or subtraction, prove local finiteness and $C\le N_0$, then derive a lower bound $C>N-2$ independently at unbounded regular heights. |
| T4 · Where must the controls fail? | With a right zero the boxed shortfall is at least two. A sound general procedure must lose the lower bound there. Identify the zeta-specific lemma responsible for that bound. Local current conservation survives the test. |

One possible finite-cutoff target is an analytic event characteristic $G_X$ with a zero-free normalizer, all counted roots on the line, and uniform convergence on compact strip neighborhoods to a nonzero holomorphic multiple of $b^*$. Then on each zero-free rectangle boundary, Rouché gives equality of total orders for large cuts. Small isolating circles force the limiting divisor onto the line. Even a homotopy with no boundary zeros on **each isolating contour** suffices. This is a proposed sufficient condition. The pointwise terminal limit is arithmetic, and the dense raw return cannot satisfy this condition with all its roots retained. A purely aggregate bound from a separate sound line counter would be weaker and avoids this analytic identification.

## 7 · Verification record

[verify_daze_counting_blaschke.py](verify_daze_counting_blaschke.py) uses only the standard library. All three invocations passed, with explicit failure checks and zero bare assertions.

```sh
python3 -I -B verify_daze_counting_blaschke.py
python3 -I -O -B verify_daze_counting_blaschke.py
python3 -I -B -W error verify_daze_counting_blaschke.py
```

* 812 rational phase samples check quotient against product, the paper's reciprocal, and the negative diagonal. Four window sizes use alternating arctangent bounds and Machin's identity. The universal limit is also formalized. 144 divisors and 936 sound registrations test the shortfall. A finite prime sample gives at least 137 modes per open unit interval from $1024<p\le2048$ alone and tests the branch mismatch.
* For Davenport–Heilbronn, all numerical enclosures use outward integer endpoints in units of $2^{-144}$. Logarithms use the atanh series. Exponentials use a Taylor bound followed by squaring. For a mean-zero coefficient cycle $a$ let $A$ have mean zero and $A(n)-A(n-1)=a(n)$. Summation by parts from $n=M$ produces $-A(M-1)f(M)$ and the tail with $A(n)(f(n)-f(n+1))$. Each primitive increases the sup bound by at most two using the shorter arc of the five-cycle. Iterate 22 times at $M=1024$. On the radius-$1/4$ disk, $\Re s>1/2$, $|s+j|<110$ for $0\le j<22$. Integrating derivatives over a unit cube bounds differences of $n^{-s}$ by $110^j n^{-1/2-j}$. The remaining error is at most $(220/M)^{22}(1+M/(22-1/2))/\sqrt M$. The full function has modulus below 65 on that disk by the same bounds.
* For center $c$ and $h=10^{-6}$ the code encloses $f(c),f(c+h)$. Cauchy's coefficient estimate bounds the linear remainder by $E=65(4h)^2/(1-4h)$ and the difference quotient error by $E/h$. It verifies $|f(c)|<10^{-7}$, $|f'(c)|>1$ and $|f(c)|+E<h|f'(c)|$. Rouché against $f'(c)(s-c)$ gives exactly one zero. For Henriksson the probe pins the local source hash, checks theorem premises and polynomial algebra, and uses the published existential witness as input. It does not replay the 4.28.0 development or numerically manufacture its zero.
* [DazeCounting.lean](DazeCounting.lean) checked with Lean 4.36.0 and matching mathlib using `lake env lean` from `scratch/portal_lsernau_abc_lean/repo` on the absolute file path. Six unconditional lemmas cover the two phase coordinates, lifted derivative, strict sign, full-turn limit, finite count implication and lattice hit. All six axiom reports list only `propext`, `Classical.choice`, `Quot.sound`. The count lemma takes the partition, soundness and loss bound explicitly. The analytic realization, the general negative-index identity and RH are outside this Lean file.

## 8 · Draft for the peer

Counting gets around needing a nonzero closed state at an off-line zero. Which crossings count on the way out, given that the raw prime crossings are dense? How do you show they’re zeta zeros and get the same total with multiplicity? An off-line pair can hide on the line and gives a −2π turn in the Blaschke ratio. What rules that out for zeta when Davenport–Heilbronn and Henriksson’s Selberg example both have off-line pairs?
