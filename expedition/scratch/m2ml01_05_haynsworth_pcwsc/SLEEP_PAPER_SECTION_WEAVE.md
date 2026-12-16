### What fixes the pressure when two edits share a curvature metric?

Two edits can act on disjoint channels and still undo one another at the output. This matters for sleep consolidation because a wake update which has already been rounded fixes part of the error, and the remaining degrees of freedom determine how much of that error can be recovered. We separate the cost of the fixed update from the cost of its continuation.

**Proposition (conditional distortion).** Let $H=X^\top X\succeq0$, and partition $M=H+D=\left(\begin{smallmatrix}A&C\\C^\top&B\end{smallmatrix}\right)\succeq0$ into free and retained coordinates. For $A\succ0$, retained error $y$ and free error $x$, write $S_D=B-C^\top A^{-1}C$. Then

$$
(x,y)^\top M(x,y)=y^\top S_Dy+(x+A^{-1}Cy)^\top A(x+A^{-1}Cy),\qquad
\operatorname{In}(M)=\operatorname{In}(A)+\operatorname{In}(S_D).
$$

Here $(x,y)$ denotes vertical concatenation. Expanding the square gives the first identity. The lift $(-A^{-1}Cy,y)$ is orthogonal in $M$ to every $(z,0)$. The change to residual and retained coordinates is an invertible shear, so it preserves the maximal dimensions of positive and negative subspaces and the nullity, which proves the second identity. For a singular pivot, positivity on $(tz,y)$ for $z\in\ker A$ and every $t$ forces $z^\top C=0$. Replacing the inverse by the range inverse therefore gives the same split with lifts unique modulo $\ker A$. A grid adds the squared distance in $A$ from the continuous lift to the feasible error set. The raw cross term is $2x^\top Cy$, which need not be small even when the channel supports are disjoint.

**Proposition (which pressure is optimal?).** Write $\|E\|_H^2=\operatorname{tr}(EHE^\top)$. For a wake matrix $W$, $a>0$ and $0\le\gamma\le1$, the minimiser of $\mathcal L(Z)=\|Z-W\|_H^2+a\|Z-\gamma W\|_F^2$ is $Z_*=W(H+\gamma aI)(H+aI)^{-1}$. Indeed the defining equation cancels the mixed term and leaves excess $\|Z-Z_*\|_{H+aI}^2$. With $F=(\lambda+\gamma a)/(\lambda+a)$ we have

$$
\frac{(1-\gamma)^2a}{4}-\lambda(1-F)^2
=\frac{(1-\gamma)^2a(\lambda-a)^2}{4(\lambda+a)^2}.
$$

For $\gamma<1$ the mode $\lambda=a$ absorbs the most distortion per unit squared signal over the nonnegative spectral axis. At $\gamma=1$ every mode ties. Neither observation selects $a$.

To optimise pressure, consider a column $w$ with $\mathbb Eww^\top=sI$, $s>0$, and replay $y=Xw+e_b$, with $\mathbb E e_bw^\top=0$ and $\mathbb E e_be_b^\top=v_bI$. Use $\gamma=0$ and $\hat w_a=(H+aI)^{-1}X^\top y$. The identity $(H+aI)X^\top=X^\top(XX^\top+aI)$ gives the same decoder in replay coordinates. On mode $i$ the estimation error is $((X^\top e_b)_i-aw_i)/(\lambda_i+a)$. Squaring and taking expectations gives, for $a_*=v_b/s$,

$$
R(a)=\mathbb E\|X(\hat w_a-w)\|^2
=\sum_{\lambda_i>0}\frac{\lambda_i(sa^2+v_b\lambda_i)}{(\lambda_i+a)^2},\qquad
R(a)-R(a_*)=\sum_{\lambda_i>0}\frac{s\lambda_i^2(a-a_*)^2}{(\lambda_i+a)^2(\lambda_i+a_*)}.
$$

Thus any positive mode fixes a unique optimum. For a centred uniform error of width $2A2^{-b}$, integration of the square gives $v_b=A^2/(3\,4^b)$, so the optimum quadruples on removing one bit. The result depends on where the noise enters. Independent weight noise filtered after rounding instead gives numerator $\lambda_i(sa^2+v_b\lambda_i^2)$, with a distinct optimum $v_b\lambda_i/s$ on each positive mode. A pressure shift measured on a finite search grid can test the trend without establishing the second-moment assumptions.

**Controlled comparison.** We used 20 paired seeds, $d=32,64$, two rank-two edits on opposite halves of an eight-row weight matrix and a covariance of mean eigenvalue one. Eigenvalues followed $j^{-\log(10^6)/\log d}$ up to normalisation. The top eigenvector concentrated on one channel in each half. Each arm used $8db$ bits on a saturated midrise grid over $[-3,3]$, either for weight codes with sequential inverse-Cholesky compensation or for the entries of $XW^\top$ with $X$ known. Replay reconstructs full precision weights. The two experiments use different stored objects.

We compared $tI$, $t=0.15$, with $3\,4^{-b}I$ and a trace-matched penalty proportional to $\operatorname{diag}(g(H_{AA}),g(S_0))$. For $L=\lambda_{\max}(H)$ and $g(x)=(L-x)^2/(x+t)$ this is the positive gap $R^{-1}(2d_0R-I)^2$ up to scale, evaluated at $R=(Z+tI)/(2d_0(L+t))$ on each block $Z$, $d_0>0$. This is one choice of how to allocate pressure. If the extrema of $H+D$ are $\ell,u$, it improves conditioning precisely when $u(\lambda_{\min}(H)+t)<\ell(L+t)$. For a closed spectral perturbation ball of radius $\rho$, strict positivity survives every perturbation exactly when $\ell>\rho$, by testing a negative rank-one perturbation on the lowest mode and bounding every Rayleigh quotient from below.

The table gives mean / maximum $\operatorname{tr}(EHE^\top)/(8d)$ across the 120 cases per arm. Rotating and permuting preserve the block penalty spectrum. Shuffling its coordinate diagonal preserves the trace.

| Penalty or rounding method | Weight codes | Replay codes |
|---|---:|---:|
| Independent nearest rounding | .087014 / .413664 | — |
| Zero ridge | .002203 / .031041 | .135509 / .676051 |
| Fixed ridge | .003565 / .021344 | .045588 / .434451 |
| Bit rule | .003373 / .022499 | .044130 / .435888 |
| Block | .003647 / .018026 | .046087 / .428740 |
| Random rotation | .003712 / .024205 | .047155 / .433949 |
| Permuted eigenvalues | .003791 / .022104 | .046707 / .435020 |
| Shuffled diagonal | .003546 / .018923 | .045819 / .434328 |

| Dimension | Bits | Mean block minus fixed, weights | Mean block minus fixed, replay |
|---:|---:|---:|---:|
| 32 | 2 | +.0001813 | +.0046877 |
| 32 | 3 | +.0001245 | −.0000898 |
| 32 | 4 | −.0000107 | −.0007125 |
| 64 | 2 | +.0001633 | +.0014547 |
| 64 | 3 | −.0000055 | −.0010325 |
| 64 | 4 | +.0000383 | −.0013156 |

Fixed ridge wins both two-bit replay cells. At $d=32$ the block penalty adds .00001448 to the quotient and .00467318 to the residual in the original metric. At four bits the quotient still rises by .00002063 while the residual falls by .00073313. The residual explains the reversal. Mean condition numbers are 285 for fixed ridge and 556 for the block penalty. Both leave the tube at $\rho=L/2048$ on every layer. All 40 undamped covariances lose strict positivity on entrywise binary16 storage, though their binary64 solves succeed.

The bit rule beats fixed ridge and the three original nulls in each replay cell. An exploratory cyclic reassignment of the same pressures beats it at $d=64,b=4$ (.034133 against .034212). A shuffled diagonal beats the block mean throughout weight rounding. The exact projection identity survives both tests. Neither grid supports a universal advantage for spectral alignment.
