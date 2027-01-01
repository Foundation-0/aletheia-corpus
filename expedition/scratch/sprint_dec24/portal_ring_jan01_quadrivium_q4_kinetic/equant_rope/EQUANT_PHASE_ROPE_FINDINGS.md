# Equant phase warp vs RoPE / YaRN / Loxo-Rel

Phase-1 computation only. Scripts: `equant_series.py` (exact rationals through \(e^5\)), `bench_clocks.py` (positional clocks). Machine receipts: `series_coefficients.json`, `bench_results.json`.

Convention: unit deferent, pericenter on the positive axis, Earth at \(+\alpha e\), equant at \(-\beta e\). Mean anomaly \(M\) is the polar angle at the equant. Equated angle \(\theta\) is the polar angle at the Earth. Both angles increase through a full turn together, so the \(O(e)\) terms share a sign. An apogee chart on one side and a pericenter chart on the other flips that sign and leaves a spurious \(4e\sin M\).

## 1. Series

Closed forms used as the generator (convergent for offsets inside the deferent):

\[
M=\psi+\sum_{n\ge 1}(-1)^n\frac{q^n}{n}\sin(n\psi),\qquad
\theta=\psi+\sum_{n\ge 1}\frac{p^n}{n}\sin(n\psi),
\]

with \(p=\alpha e\), \(q=\beta e\), and \(\psi\) the central angle. Reversion is a degree-truncated Fourier algebra over \(\mathbb{Q}[\alpha,\beta]\). Cosine modes of \(\theta-M\) are identically zero. Kepler's equation of the center, derived in the same algebra, matches the published expansion through \(e^5\) on every harmonic:

| harmonic | \(v-M\) |
|---|---|
| \(\sin M\) | \(2e-\frac14 e^3+\frac{5}{96}e^5\) |
| \(\sin 2M\) | \(\frac54 e^2-\frac{11}{24}e^4\) |
| \(\sin 3M\) | \(\frac{13}{12}e^3-\frac{43}{64}e^5\) |
| \(\sin 4M\) | \(\frac{103}{96}e^4\) |
| \(\sin 5M\) | \(\frac{1097}{960}e^5\) |

General equant, leading terms (full polynomials are in the JSON):

\[
\theta-M=(\alpha+\beta)e\sin M+\frac12\alpha(\alpha+\beta)\,e^2\sin 2M+O(e^3).
\]

On the double-eccentricity family \(\beta=2-\alpha\):

\[
\theta_\alpha(M)=M+2e\sin M+\alpha e^2\sin 2M+O(e^3).
\]

That is the stated theorem, including the coefficient \(\alpha\) on \(\sin 2M\).

Residual, equant minus Kepler, on that family:

- \(\sin 2M\): \(\big(-\frac54+\alpha\big)e^2+\big(\frac{11}{24}-2\alpha^2+\alpha^3\big)e^4\)
- \(\sin 3M\), \(e^3\): \(-\frac{17}{12}+\alpha+\frac14\alpha^2\)
- \(\sin M\), \(e^3\): \(\frac54-3\alpha+\frac54\alpha^2\)

\(\alpha=1\) (Ptolemy, bisected): equant minus Kepler starts at \(-\frac14 e^2\sin 2M-\frac12 e^3\sin M-\frac16 e^3\sin 3M\). Kepler therefore sits \(+\frac14 e^2\sin 2M\) above the bisected equant, plus higher terms.

\(\alpha=\frac54\) (Earth:equant \(=5:3\)): the \(e^2\sin 2M\) residual is zero, and so is the \(e^3\) piece of \(\sin 2M\). The \(e^3\) residual is not zero:

\[
\big(\theta_{5/4}-v\big)_{\sin 3M}=\frac{43}{192}e^3+O(e^5),\qquad
\big(\theta_{5/4}-v\big)_{\sin M}=-\frac{35}{64}e^3+O(e^5).
\]

The quadratic \(-\frac{17}{12}+\alpha+\frac14\alpha^2=0\) has roots \(\approx -5.109\) and \(\approx 1.109\). Neither is \(\frac54\). One parameter cancels the \(e^2\) harmonic. It does not cancel the \(e^3\) harmonic.

Numeric check: truncating at \(e^5\) and comparing with the geometric angle at \(e=0.03\) gives max absolute error \(2.75\times 10^{-9}\) (\(\alpha=\beta=1\)), \(4.32\times 10^{-9}\) (\(\alpha=\frac54\)), \(5.12\times 10^{-10}\) (\(\alpha=\frac12,\beta=\frac32\)).

## 2. Möbius chart versus the equant versus the area law

The dilation

\[
\phi(t)=2\arctan\big(\lambda\tan(t/2)\big),\qquad\lambda=\sqrt{(1+e)/(1-e)}
\]

is exactly the true anomaly as a function of eccentric anomaly: \(\tan(v/2)=\lambda\tan(E/2)\). Its Fourier series in the eccentric anomaly is geometric, \(v-E=2\sum_{k\ge 1}(\mu^k/k)\sin(k E)\) with \(\mu=(1-\sqrt{1-e^2})/e\).

The equant map \(M\mapsto\theta\) is a different function. On a grid at \(e=0.1\), \(\tan(\theta/2)/\tan(M/2)\) spans \(1.202\times 10^{-3}\) for the bisected equant and \(1.220\times 10^{-2}\) for \(\alpha=\frac54\). A Möbius dilation would make that ratio constant.

Matching the equant through \(e^2\) to a pure dilation of \(M\) forces \(\alpha=\beta\) (the \(\sin 2M\) coefficient becomes \(e^2\), the bisected value). Kepler's \(\frac54 e^2\) is the extra quarter that appears when the dilation in \(E\) is composed with \(M=E-e\sin E\). The vicarious slide \(\alpha=1\to\frac54\) copies that quarter through \(O(e^2)\) and stops there.

\(L^2(0,\pi)\) distance of each schedule to \(v(M)\) at the vicarious-mean eccentricity \(e=0.09282\):

| schedule | \(L^2\) |
|---|---|
| linear \(M\) | \(0.13135\) |
| Möbius dilation of \(M\) | \(0.06563\) |
| bisected equant | \(1.579\times 10^{-3}\) |
| vicarious \(\alpha=\frac54\) | \(3.328\times 10^{-4}\) |

Vicarious over bisected is \(0.2107\). The area-law match is a real factor of about \(4.7\) in \(L^2\). It is a statement about approximating \(v(M)\), not about attention.

## 3. Mars arcminutes, and the \(1276'\) sign clash

Modern Mars \(e=0.0934\), full geometric residual, consistent pericenter on both sides:

| quantity | arcmin |
|---|---|
| \(\max\|v-\theta_{\alpha=1}\|\) | \(8.9608\) |
| same residual at the octant \(M=\pi/4\) | \(8.9606\) |
| bare \(\frac14 e^2\) | \(7.4973\) |
| \(\max\|v-\theta_{\alpha=5/4}\|\) | \(2.1522\) |
| \(\max\|\theta_{\alpha=1}-\theta_{\alpha=5/4}\|\) | \(8.2343\) |

The \(8.96'\) figure is the full bisected-versus-Kepler maximum at this eccentricity. The bare quarter-coefficient is \(7.50'\) at the same \(e\). Vicarious cuts the maximum residual from \(8.96'\) to \(2.15'\).

At the historical mean eccentricity \(e=0.09282\) (vicarious offsets \(11332\) and \(7232\) per \(100000\), halved), \(\max|4e\sin M|=1276.37'\). That is what an apogee/perihelion sign clash prints: the \(2e\sin M\) terms add instead of cancelling. It is not an equant residual.

Perihelion and aphelion rates \(d\theta/dM\) at \(e=0.09282\), \(\alpha=\frac54\): \(1.210\) and \(0.834\). The physical Martian warp is an \(O(1)\) rate change.

## 4. Positional clocks

Lag \(\ell\) is measured from the query. Calibration length \(L_0=512\), head dimension \(128\), base \(10000\), eccentricity of the warp \(e=0.55\) (predeclared; Earth offset \(\frac54\cdot 0.55=0.6875<1\)).

- RoPE: \(\theta_j=\omega_j\ell\), \(\omega_j=10000^{-2j/128}\).
- NTK-aware: base \(\mapsto\) base \(\cdot s^{d/(d-2)}\), \(s=L/L_0\). Static bloc97 form.
- YaRN: Hugging Face ramp, `beta_fast=32`, `beta_slow=1`, factor \(s\). The mscale \(0.1\ln s+1\) is recorded and not applied. A global positive scale does not change argmax.
- Loxo-Rel: hyperbolic-spiral log clock, \(g(\ell)=L_0\log(1+\ell/s_0)/\log(1+L_0/s_0)\), \(s_0=L_0/4\), endpoint-matched at the calibration length.
- Möbius: \(g(\ell)=L_0\arctan(\lambda\ell/L_0)/\arctan\lambda\), \(\lambda=\sqrt{(1+e)/(1-e)}\).
- Equant: geometric \(\theta_\alpha\) on the anomaly \(2\arctan(\ell/L_0)\), normalized so \(g(L_0)=L_0\). Vicarious \((\alpha,\beta)=(\frac54,\frac34)\) and bisected \((1,1)\) are both reported.
- eq-adapt: Möbius \(g\) on channels with at least one turn over \(L_0\); slower channels stay linear.

NTK and YaRN see the test length. The projective clocks are calibrated at \(L_0\). A retargeted column calibrates them at \(L\), the same privilege YaRN has. Content draws are paired (one energy vector, one distractor-maximum vector per length, \(48\) reps, seed \(9155\)).

## 5. Uniform-index retrieval, collision, extrapolation

Content-match hit rate: one key shares the query vector, the other \(L\) keys are random unit vectors, score \(=\sum_j a_j\cos\Delta\theta_j\). Depths are \(2\%,10\%,25\%,50\%,90\%\) of \(L\).

Hit rates at \(L=8192\) (\(s=16\)):

| clock | 2% | 10% | 25% | 50% | 90% | mean |
|---|---|---|---|---|---|---|
| YaRN | 0.938 | 0.917 | 0.521 | 0.771 | 0.125 | 0.654 |
| NTK | 1.000 | 0.604 | 0.271 | 0.333 | 0.417 | 0.525 |
| RoPE | 0.625 | 0.062 | 0.000 | 0.000 | 0.000 | 0.137 |
| equant, fixed at \(L_0\) | 0.375 | 0.188 | 0.104 | 0.417 | 0.271 | 0.271 |
| eq-adapt | 0.792 | 0.062 | 0.000 | 0.000 | 0.000 | 0.171 |
| equant retargeted at \(L\) | 0.229 | 0.000 | 0.000 | 0.000 | 0.000 | 0.046 |

At \(L=L_0\) the three linear clocks coincide (mean hit \(0.758\)). The fixed equant mean there is \(0.671\).

Far-pair collision at \(L=8192\): fraction of sampled lag pairs with \(|\ell_1-\ell_2|\ge 16\) and \(|\mathrm{mean}_j\cos(\theta_j(\ell_1)-\theta_j(\ell_2))|>0.75\). RoPE \(0\), NTK \(0\), YaRN \(0\), Möbius \(0.004\), equant \(0.008\), bisected equant \(0.010\).

Adjacent separation \(1-\mathrm{mean}_j\cos(\theta_j(1))\) at the \(L_0\) calibration: RoPE \(0.0298\), YaRN-at-\(16\times\) \(0.0287\), Möbius \(0.0806\), Loxo \(0.1435\), bisected \(0.1668\), equant \(0.2272\).

Short-lag kernel drift, \(\max_{\ell\in\{1,2,4,8,16,32\}}|\kappa_L(\ell)-\kappa_{L_0}(\ell)|\), at \(16\times\): RoPE \(0\), fixed equant \(0\), YaRN \(0.0929\), NTK \(0.1059\), equant retargeted at \(L\) \(0.1075\).

## 6. Caustic burst

Timestamps: \(160\) older events at spacing \(6\), a gap of \(40\), then \(32\) events at spacing \(0.04\). The unit is one radian of RoPE's fastest channel. Lag is time-to-query, query at the last event. Phase noise \(0.05\) rad per channel. Forty seeds, identical noise field inside each seed.

Recent-burst top-1 (mean \(\pm\) std over seeds):

| clock | top-1 | std | mean margin |
|---|---|---|---|
| equant \(\alpha=5/4\) | 0.9969 | 0.0094 | \(5.06\times 10^{-4}\) |
| bisected equant | 0.9656 | 0.0319 | \(2.51\times 10^{-4}\) |
| Loxo | 0.9437 | 0.0426 | \(1.89\times 10^{-4}\) |
| Möbius | 0.8367 | 0.0731 | \(6.72\times 10^{-5}\) |
| RoPE | 0.5969 | 0.0814 | \(2.5\times 10^{-6}\) |
| YaRN, \(s=4\) | 0.5828 | 0.0817 | \(1.6\times 10^{-6}\) |
| NTK, \(s=4\) | 0.5563 | 0.0871 | \(\sim 0\) |

Older-event top-1 is \(1.0\) for every clock: spacing \(6\) is an easy problem once any monotone clock is applied. The noiseless tail margin (true similarity minus best other, no noise, single geometry) is \(0.265\) for RoPE and \(0.113\) for the equant. The burst gain spends tail margin.

\(\alpha=\frac54\) leads \(\alpha=1\) on this burst (\(0.997\) vs \(0.966\)). Both lead YaRN by a wide margin. The \(5{:}3\) coefficient is a small slice of the burst gap. The warp itself is the slice that moves top-1.

## 7. SOP-27

**Uniform token index.** YaRN's mean hit rate at \(16\times\) is \(0.654\). The equant's is \(0.271\). Retargeting the equant to the test length, which gives it YaRN's knowledge of \(s\), drops the mean to \(0.046\). Collision moves the other way: the equant creates a few far pairs above similarity \(0.75\), and RoPE/YaRN create none in this sample. The obstruction is structural. A projective clock applies one scalar function \(g(\ell)\) to every frequency. YaRN applies a different gain to each frequency and leaves the fast channels on the original base. Those are different group actions. An \(O(1)\) rate ratio, even the boosted \(e=0.55\) clock whose adjacent separation is \(7.6\times\) RoPE, does not retune a base-\(10000\) ladder.

**What \(\alpha=\frac54\) actually buys.** It buys the Kepler \(L^2\) factor \(4.7\) and the cancellation of \(\frac14 e^2\sin 2M\). On the uniform-index hit rate, bisected and vicarious are within a few points of each other. The \(O(e^3)\) remainder \(43/192\) is the algebraic reason a one-parameter equant cannot be the area law. It is not an attention result.

**Where the warp leads.** On the predeclared burst (spacing \(0.04\) under a fastest frequency of \(1\) rad per unit time, noise \(0.05\)), equant top-1 is \(0.997\) and YaRN top-1 is \(0.583\). Loxo and Möbius sit between them. Tail identity stays perfect at spacing \(6\), with a smaller margin. That is the variable-rate regime: one shared time warp matches a caustic density, and per-frequency interpolation of a uniform index does not see the caustic.

**Metric bias to keep in view.** Content-match hit rate rises whenever a clock wraps less, including a clock that sends the whole tail to one phase. The collision rate and the tail margin are the columns that record that collapse. Here the equant does not collapse the tail enough to lose older-event top-1, and it does lose uniform-index retrieval to YaRN. Both columns are in the JSON.

## 8. Rational cubic obstruction

The family polynomials in `series_coefficients.json` match the closed list of \(\theta_\alpha-M\) through \(e^5\) on every harmonic (`rational_cubic.py`). On \(\beta=2-\alpha\):

- \(e^1\sin M\): \(2\)
- \(e^2\sin 2M\): \(\alpha\)
- \(e^3\sin M\): \(1-3\alpha+\frac54\alpha^2\), and \(e^3\sin 3M\): \(-\frac13+\alpha+\frac14\alpha^2\)
- \(e^4\sin 2M\): \(-2\alpha^2+\alpha^3\), and \(e^4\sin 4M\): \(\alpha^2\)
- \(e^5\sin M\): \(\frac32-5\alpha+\frac{33}{4}\alpha^2-\frac{21}{4}\alpha^3+\frac{35}{32}\alpha^4\)
- \(e^5\sin 3M\): \(-\frac34+\frac52\alpha-\frac{37}{8}\alpha^2+\frac98\alpha^3+\frac{21}{64}\alpha^4\)
- \(e^5\sin 5M\): \(\frac{3}{20}-\frac12\alpha+\frac98\alpha^2+\frac38\alpha^3-\frac{1}{64}\alpha^4\)

Equant minus Kepler at order \(e^3\) is \(\frac54-3\alpha+\frac54\alpha^2\) on \(\sin M\) and \(-\frac{17}{12}+\alpha+\frac14\alpha^2\) on \(\sin 3M\). In lowest terms \(\alpha=p/q\) those zeros are the integer forms

\[
Q_M=5p^2-12pq+5q^2,\qquad Q_3=3p^2+12pq-17q^2.
\]

Completed squares, checked as polynomial identities:

\[
(5p-6q)^2-11q^2=5\,Q_M,\qquad (3p+6q)^2-87q^2=3\,Q_3.
\]

Squares mod \(3\) are \(\{0,1\}\) and \(11\equiv 2\), so \(11q^2\) is a square mod \(3\) only for \(q\equiv 0\). Then \(5p^2\equiv 0\pmod 3\) forces \(p\equiv 0\). Squares mod \(5\) are \(\{0,1,4\}\) and \(87\equiv 2\), so \(2q^2\) is a square mod \(5\) only for \(q\equiv 0\). Then \(3p^2\equiv 0\pmod 5\) forces \(p\equiv 0\). The same forms are never squares for \(q\neq 0\), because \(v_{11}(11q^2)=1+2v_{11}(q)\) is odd and both \(v_3(87q^2)\) and \(v_{29}(87q^2)\) are odd. Each equation has only the integer solution \(p=q=0\). Each harmonic separately still has two real roots, \((6\pm\sqrt{11})/5\) and \((-6\pm\sqrt{87})/3\), and both pairs are irrational.

A common zero of \(Q_M\) and \(Q_3\) satisfies \(3Q_M-5Q_3=4q(25q-24p)\), so \(p=25t\) and \(q=24t\). Substitution gives \(Q_M(25,24)=-1195\) and \(Q_3(25,24)=-717\), hence \(-1195\,t^2=0\). The Sylvester resultant of the two quadratics is \(-3824=-16\cdot 239\), and \(-1195=-5\cdot 239\).

\(\alpha=\frac54\) remains the unique family value with a zero \(e^2\sin 2M\) residual. It leaves \(-\frac{35}{64}\) and \(\frac{43}{192}\).

Float check of these same polynomials. At \(e=10^{-3}\), vicarious equant minus Kepler minus the residual series through \(e^5\) has max abs \(8.88\times 10^{-16}\). The cubic piece alone leaves max abs \(1.046\times 10^{-12}\). At \(e=0.01\), \(M=0.73\), truncation through \(e^5\) against the circle is \(-6.95\times 10^{-13}\) (\(\alpha=1\)), \(-2.01\times 10^{-12}\) (\(\alpha=\frac54\)), \(-4.62\times 10^{-14}\) (\(\alpha=\frac{7}{10}\)). The grid max on a full turn is \(3.77\times 10^{-12}\), \(5.92\times 10^{-12}\), \(1.65\times 10^{-12}\).

## Verdict

The equant phase-warp theorem is confirmed through \(O(e^5)\), with an explicit nonzero \(e^3\) remainder at \(\alpha=\frac54\). No rational \(\alpha\) attains either \(e^3\) Kepler harmonic, and no real \(\alpha\) attains both. The Mars \(8.96'\) is the full bisected residual at \(e=0.0934\). The \(1276'\) print is the sign clash. A vicarious or Möbius positional clock is a lag reparametrization. It raises boundary resolution and it resolves the sub-radian burst. It does not replace YaRN on a uniform long index. Hold the attention claim. The series is ready for a prover; this phase stops at the scripts and this note.
