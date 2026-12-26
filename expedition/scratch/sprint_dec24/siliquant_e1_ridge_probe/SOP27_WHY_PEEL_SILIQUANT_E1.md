# SOP-25 × SOP-27 why-peel for SiliQuant E1

**LPI-345 / LPI-347 · HOLD for Moissanite-Labs/quant.** The three-term law is exact. On the pinned anti-aligned and mixed fixtures, adding the calibration cross moment lifts the two-term ridge above the original best magnitude proxy in 10 of 12 comparisons. Against the full set of controls, the scalar wins 0 of 6 cells and the spectral fit wins 2 of 6. The signed replay energy formulas pass. The fixture obstruction has two forms. A scalar can reach the held-out scalar optimum and lose to a spectral null, and the fitted spectral gain can spend more than its held-out excess-risk budget.

## T1 · Peel the expectation mismatch

1. **Why did the exact result and the fixture disagree?** The original [Stage 1 verifier](verify_e1_ridge.py#L38) multiplies the signal and error sign-pair PMFs. This makes the transported cross moment zero in its mathematical model. The 3,201 exact checks and the optima $5/7,5/3$ hold on that domain. Lines 126–128 already include a correlated counterexample. The [Stage 1 verdict](STAGE1_VERDICT.json) reports a native-codec replay outside that zero-cross-moment model.
2. **Where did the extra term come from?** Stage 1 lines 256–268 set $E=\widehat W-W$ after PC-WSC encoding and BF16 decode. Lines 163–168 replay $S=r W_0+W_1$ and $E=r E_0+E_1$, then compute $c=\langle SE\rangle$. Lines 180–182 score $g(S+E)-S=(E-aS)/(1+a)$, where $g=1/(1+a)$. In the requested $+2Ca$ convention, $C=-c$. The [Stage 1 receipt](E1_RIDGE_RECEIPT.md) gives diagonal curvature-weighted raw signal/error correlations from $-0.13432$ to $-0.07492$ on anti/mixed. Aggregate $C$ in the requested convention is positive there. The deterministic native codec includes E8 rounding, conditional radial Voronoi clipping, PC-WSC feedback and BF16 output. This probe measures their combined error and does not attribute the moment to one codec substep.
3. **Did anti-alignment reverse an energy sign?** Stage 1 lines 276–302 use the signed $r_k$ for both arrays. Recomputing $A_k=r_k^2\langle W_0^2\rangle+\langle W_1^2\rangle+2r_k\langle W_0W_1\rangle$ and the analogous $B_k$ on both splits agrees within $10^{-12}$. Anti-alignment reverses the lag term in both energies as intended. Lines 303–307 deliberately remove pole sign in the magnitude arms and average the two relative signs for the scramble. At alignment the original $B/A$ arms coincide with their matching magnitude controls by construction. The two-term fit dropped $C$, while the actual MSE scorer retained it. Stage 1 lines 309–319 already logged the diagonal cross-aware fit as a diagnostic. The peel independently fits it and tests matched cross-aware controls.
4. **What metric was actually scored?** Stage 1 lines 238–252 build the eigenbasis from the calibration Hessian. With held-out projected activations $X$, the scoring metric is $M=X^\mathsf{T}X/256$, generally dense in that basis. For a scalar, use $A=\langle SMS^\mathsf{T}\rangle$, $B=\langle EME^\mathsf{T}\rangle$, $C=-\langle SME^\mathsf{T}\rangle$, where the average is over replay pairs. These give the exact scalar numerator. For spectral gains set $Z=S+E$, $H=M\odot\langle Z^\mathsf{T}Z\rangle$, $p=(M\odot\langle Z^\mathsf{T}S\rangle)\mathbf 1$. Then
   $$
   R(g)=g^\mathsf{T}Hg-2p^\mathsf{T}g+A
   =\sum_{k,l}M_{kl}
   \frac{\langle(E_k-a_k S_k)(E_l-a_l S_l)\rangle}
        {(1+a_k)(1+a_l)}.
   $$
   The single sum of mode-wise three-term laws is exact under the diagonal calibration metric, with weights $\lambda_k$. The verifier reconstructs the full held-out MSE with the dense formula. This is the deterministic-quantizer boundary identified by the [past-value closure peel](../past_value_closure/SOP27_WHY_PEEL_PAST_VALUE_CLOSURE.md).

## T2 · Three-term ridge and boundary

For $D=A+B-2C=\langle\|S+E\|^2\rangle$ in the scoring metric,

$$
R(a)=\frac{Aa^2+2Ca+B}{(1+a)^2},\qquad
R'(a)=\frac{2[(A-C)a-(B-C)]}{(1+a)^3}.
$$

The substitution $t=a/(1+a)$ gives $R=B-2(B-C)t+Dt^2$. For $D>0$, let $t_0=(B-C)/D$ and $t_*=\operatorname{clip}_{[0,1]}(t_0)$. If $B\le C$, take $a=0$. If $A\le C$, take the zero-gain limit $a\to\infty$, an infimum on the finite-damping domain. Otherwise the interior solution and exact excess are

$$
a_*^{\rm cross}=\frac{B-C}{A-C},\quad
R(a_*)=\frac{AB-C^2}{D},\quad
R(a)-R(a_*)=
\frac{[(A-C)a-(B-C)]^2}{D(1+a)^2}
=\frac{(A-C)(a-a_*)^2}{(1+a)^2(1+a_*)}.
$$

At either constrained endpoint the general excess is $D(t-t_*)(t+t_*-2t_0)$. If $D=0$, the decoded signal vanishes in the metric and every gain gives the same loss. Setting $C=0$ in the interior recovers the original $B/A$ law. The Stage 1 correlated witness $S=1,E=-1/2$ has $C=1/2$. Its optimum is $a=0$, with risk $1/4$ versus $9/25$ at the two-term choice $a=1/4$.

[The verifier](verify_e1_peel_q.py) reuses Stage 1 fixture generation and runs the pinned study sources from Git objects. It checks both source hashes, all six packed fixture hashes, the stored replay moments and all original arm risks. The fixtures use seeds 101, 202, 303, width 64, rank 16, 256 calibration and 512 held-out replay pairs per seed, and independent 256-token activation splits. Scalar fits weight calibration moments by calibration curvature. Spectral fits minimize each calibration mode. The fitted gains are frozen before held-out scoring.

The matched cross-aware scramble averages calibration moments at $r$ and $-r$ with equal weight. It drops inter-view contributions while preserving same-view $\langle W_iE_i\rangle$ and amplitudes. Both the original two-term and matched three-term nulls score against the identical signed held-out replay. Cross-aware magnitude controls use $|r|$ on calibration. They provide a sign-blind comparator with the same cross-term correction and coincide with the signed counterparts when aligned.

## T3 · Matched controls and finite-sample threshold

Held-out output MSE. The strongest rival is the minimum over six fixed/native arms, three original proxies, both two-term signed arms, both resolutions of each scramble, and both cross-aware magnitude arms. The no-damping arm is checked separately. All comparisons use strict pointwise ordering on these fixtures.

| Seed | Pole | Cross scalar | Cross spectral | Best original proxy | Strongest rival |
| --- | --- | ---: | ---: | ---: | --- |
| 101 | Aligned | 0.008906093 | 0.008912775 | 0.008972214 | 0.008906093 cross magnitude scalar |
| 101 | Anti | 0.009025241 | 0.009040191 | 0.009025521 | 0.009017024 cross scramble spectral |
| 101 | Mixed | 0.009013343 | 0.009033323 | 0.009040790 | 0.009013343 cross magnitude scalar |
| 202 | Aligned | 0.010027552 | 0.010031975 | 0.010112715 | 0.010027552 cross magnitude scalar |
| 202 | Anti | 0.009978068 | 0.009955278 | 0.009975391 | 0.009971104 cross scramble spectral |
| 202 | Mixed | 0.010094809 | 0.010093292 | 0.010139564 | 0.010087280 cross scramble spectral |
| 303 | Aligned | 0.009889422 | 0.009889422 | 0.010005522 | 0.009889422 cross magnitude scalar |
| 303 | Anti | 0.009490166 | 0.009493729 | 0.009523562 | 0.009486111 cross scramble spectral |
| 303 | Mixed | 0.009643284 | 0.009643008 | 0.009724698 | 0.009643284 cross magnitude scalar |

Across anti/mixed, each fit beats every fixed/native and both two-term signed arms in 6/6 cells, and the best legacy proxy in 5/6. The scalar loses or ties the best matched cross magnitude in all six and loses or ties the best scramble in all six. The spectral fit beats both sets of controls only on seed 202 anti and seed 303 mixed. Both fits beat the best original two-term scramble in 5/6 cells each. Against no damping the scalar wins 0/6 and the spectral wins 3/6.

For a held-out box oracle $g_*$, let $\delta=g-g_*$ and define the exact excess $P(g)=\delta^\mathsf{T}H\delta+2(Hg_*-p)^\mathsf{T}\delta$. Strictly beating a comparator $b$ is equivalent to $P(g)<P(b)$, including the linear boundary term. For repeated calibration draws at a fixed scoring quadratic, the exact condition for a strict win in expected MSE is
$$
\operatorname{tr}(H\operatorname{Cov}(\widehat g))<
R(b)-R(\mathbb E\widehat g).
$$
In the scalar interior this is $\operatorname{Var}(\widehat g)<(b-g_*)^2-(\mathbb E\widehat g-g_*)^2$. With $A,B$ fixed and both gains interior, swapping only $C$ changes the gain by $(A-B)(\widehat C-C)/(\widehat D D)$. At the boundary use the clipped gains. These are exact conditions on calibration variability and bias at a fixed evaluation quadratic. Three seeds do not identify a population variance or a required calibration sample size.

On seed 101 anti, the spectral fit spent $38.252\times10^{-6}$ above its full held-out spectral oracle, against the best rival's budget of $15.085\times10^{-6}$. Substituting held-out diagonal $C_k$ into the original spectral fit with calibration $A_k,B_k$ fixed reduces its loss by $37.026\times10^{-6}$. This held-out diagnostic would clear the strongest fitted rival in all six anti/mixed cells and reduces the spectral loss in all six. It isolates how much these cells respond to changing $C$, while the calibration-to-held-out difference can include sampling variation and realized split differences. The full held-out spectral oracle also beats the held-out diagonal oracle by $0.255\times10^{-6}$ to $1.535\times10^{-6}$ across anti/mixed, quantifying the remaining metric cost when both fits use held-out moments. On seed 202 anti the scalar already sits at the full held-out scalar optimum $a=0$, MSE $0.009978068$, above the legacy proxy $0.009975391$ and the cross spectral scramble $0.009971104$. A better scalar estimate cannot fix that cell.

## T4 · Law-4 certificate

| Test | Finding | Evidence level |
| --- | --- | --- |
| T1 | Signed energy expansion passes. The two-term fit omits a measured native-codec cross moment. Dense activation geometry is present in the held-out scorer. | N1 algebra, N0 fixture measurements |
| T2 | The three-term stationary point, boundaries, excess and dense spectral form are certified. Calibration-only replay recovers 10/12 legacy-proxy comparisons. | N1 identities, N0 replay |
| T3 | The matched controls defeat the proposed all-cell ordering. The held-out gain budget explains exactly which pointwise comparisons fail. The $C$-only intervention and scalar oracle distinguish estimation error from a scalar capacity limit on these fixtures. | N1 threshold, N0 measured obstructions |
| T4 | **Certified fixture obstruction · HOLD.** A claim that this ridge repair alone unlocks promotion is falsified on the pinned fixtures. Population transfer, downstream task loss, and general sign-specificity remain open. | N1 scoped certificate, N2 broader boundary |

The exact certificate passed 17,273 Fraction checks. Maximum residuals were $6.66\times10^{-16}$ for signed energy, $5.20\times10^{-18}$ for the scalar law and $3.47\times10^{-15}$ for the full quadratic. In the dense held-out metric, the anti/mixed raw cross correlation ranges from $-0.14896$ to $-0.07214$. At the scalar $B/A$ gain, dropping the cross term from the predicted MSE understates it by $8.42\times10^{-5}$ to $1.83\times10^{-4}$.

CPU-only Python 3.12.16 and PyTorch 2.12.1+cpu. The full verifier produced byte-identical stdout in three `-I -B` runs, one `-I -O -B` run, and one `-I -B -W error` run. All five exited zero with empty stderr. Stdout SHA-256 is `126a85a93ee8d7fbccd90c6774c31edb6642ced5e9cd8a24ac11cf9f2d4d184f`. GPU and Claude usage were zero.
