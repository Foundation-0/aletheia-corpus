# The unstable index of every periodic De Gregorio excited state

**Candidate A · spectral certificate · provisional N2 · ESCALATE_TO_PROVER**

## What changes

The local Craik–Criminale audit eliminates variables to expose a sharp obstruction. The SignedTree audit cancels internal contributions before counting the signs left at the root.
Here a diagonal change of norm cancels every internal Fourier link. Two infinite skew tails leave one symmetric link.
A bound on its symmetric part alone cannot count growing eigenvalues. The decisive extra sign comes from representing the **squared tail amplitudes as moments of positive measures**.
This permits an exact count without truncating the operator or selecting a few favorable frequencies.

## One theorem

Take $\omega_t+u\omega_x=u_x\omega$, $u_x=H\omega$ on $\mathbb T$, both means zero, $H_k=-i\,\mathrm{sgn}(k)$.
Linearize at $-\sin(nx)$, $n\ge2$, on complex mean-zero $H^{3/2}$ with maximal domain $\{\eta:L\eta\in H^{3/2}\}$.
In each class $k\equiv r\bmod n$, $0<r<n$, put $x=r/n,\ y=1-x,\ p=xy,\ D=(2+p)/4$.

* The spectrum in this class is $i\mathbb R\cup\{-\lambda_x,\lambda_x\}$. Both isolated eigenvalues are simple, $\lambda_y=\lambda_x>0$, and $5p/4<\lambda_x^2<D$. As $x\downarrow0$, $\lambda_x^2=3x/2+O(x^{3/2})$.
* Class zero has no spectrum off the imaginary axis. Thus there are **exactly $n-1$ growing directions** counting multiplicities. The same dimension holds over the reals by conjugation.
* A growing eigenvector belongs to $H^s$ exactly for $s<3/2+\lambda_x$. Hence the dimension spanned by growing eigenvectors in $H^2$ is **$n-1-2\lfloor n\theta_*\rfloor$**. Precisely $\theta_*<r/n<1-\theta_*$ qualify, where
$$222056183900900592/10^{18}<\theta_*<222056183900900593/10^{18}.$$

This is an eigenmode threshold. It gives no nonlinear blowup or global regularity conclusion, and the $H^2$ count concerns point spectrum only.

## Reduction to two scalar tails

Write $S=\sin(nx),\,C_0=\cos(nx)$. Then $L\eta=C_0\eta-SH\eta-S\eta_x/n+nC_0\partial_x^{-1}H\eta$.
From $s=|k|/n$, the coefficients toward $k\pm n\,\mathrm{sgn}(k)$ are respectively $o_s=-(s-1)^2/(2s)$ and $b_s=(s^2-1)/(2s)$.
The two rays start at $x,y$ and increase by one. Put
$$w_s=(s-1)^2(s+1),\quad f_s=w_s/(2s^2),\quad C(s)=(s-1)^2(s+2)/(s+1),\quad c_s=C(s)/4.$$
Then $w_{s+1}o_s+w_sb_{s+1}=0$ and $-o_sb_{s+1}=c_s=f_sf_{s+1}$.
Multiply coefficients by $\sqrt{w_s}$, an isomorphism onto $\ell^2$ on each nonzero class. Rescale the two rays by constants so the central entries both equal $-\sqrt D$ since $b_xb_y=f_xf_y=D$.
Each disconnected ray $K_s$ has superdiagonal $\sqrt{c_{s+j}}$, subdiagonal its negative. It is skew-adjoint on the maximal domain by the Jacobi Carleman criterion ($\sqrt{c_{s+j}}\sim j/2$).
Indeed a deficiency vector at $\pm1$ would have partial squared norm bounded by $\sqrt{c_{s+j}}|v_jv_{j+1}|$, impossible by summing after division by the link.
In class zero, $s=1$ has zero outgoing column and only receives from $s=2$, giving a triangular extension of two skew rays by zero.

For $\Re z>0$ define $m_s^{-1}=\langle e_0,(z-K_s)^{-1}e_0\rangle$ (inner product linear in the second slot), $R_s=f_s/m_s$.
Schur elimination gives $\Re R_s>0$, $m_s=z+c_s/m_{s+1}$ and $R_s=1/(z/f_s+R_{s+1})$.
The only spectral obstruction is $m_xm_y=D$. Analytic invertible block elimination leaves the two-by-two matrix with these diagonal entries and off-diagonal $\sqrt D$.

## The infinite-tail sign

For $s>1$ set $v_j=1/f_{s+j}$. On a homogeneous tail write $u_j=(-1)^j\sqrt{f_{s+j}}$ times the weighted coefficient.
Then $u_{j-1}=zv_j u_j+u_{j+1}$, and the decaying solution has $u_0/u_{-1}=R_s$ (unit forcing at site zero gives $u_{-1}=1/\sqrt{f_s}$).

Here are details justifying boundary values. At $t=s+j$ use the trial ratio $r_t=1-z/t+(z^2-3z)/(2t^2)$.
Uniformly on compact subsets of $\Re z>-1/4$, $r_t(z/f_t+r_{t+1})=1+O(t^{-3})$ and the denominator is $1+z/t+O(t^{-2})$.
For a sufficiently large fixed $M$, backward inversion $q\mapsto1/(z/f_t+q)$ maps the disk of radius $M/(t+1)^2$ about $r_{t+1}$ into the corresponding disk at $t$ for all sufficiently large $t$.
Indeed the Lipschitz factor is at most $1+1/t$ there and $t^{-2}-(1+1/t)/(t+1)^2\sim t^{-3}$.
Starting at distant trial values gives a locally uniform analytic limit since the product of Lipschitz factors to level $N$ is $O(N)$ against $O(N^{-2})$ terminal uncertainty.
Its ratios give $u_j\sim c\,j^{-z}$, $c\ne0$, by the summable log remainder. For $\Re z>0$ this is the square-summable weighted solution after division by $\sqrt f$, unique by skew-adjointness.
At $z=i\tau$ normalize $|c|=1$. The conserved $\Re(u_{j-1}\bar u_j)=1$ prevents any zero in finite backward continuation. Thus $R_s$ extends analytically across each finite axis point and $R_s(0)=1$.

For $\tau\ge0$ put $V_j=|u_j|^2,\ J_j=\Im(u_{j-1}\bar u_j)$. With $E$ the forward shift,
$$(1+E)J=\tau vV,\qquad V_{j-1}-V_{j+1}=\tau v_j(J_j-J_{j+1}).$$
We construct this solution by positive moments. The sequence $v_j$ is a moment sequence on $[0,1]$ since
$$1/f_t=(t-1)^{-2}+3/[2(t-1)]+1/[2(t+1)]$$
and $1/(j+d)$ is the $j$th moment of $r^{d-1}\,dr$. Products use the law of the product of the moment variables.
For moment sequences $W$ define $Y=(1+E)^{-1}(vW)$ by multiplying the representing measure by $1/(1+r)$, and
$$(TW)_{j-1}=\sum_{k=j,j+2,\ldots}v_k(Y_k-Y_{k+1}),\qquad j\ge0.$$
The difference uses $1-r$ and the even sum uses $1/(1-r^2)$ after multiplication by $v$. Both preserve positivity. The sum converges since $0\le Y_k\le v_kW_k$ and $\sum v_k^2<\infty$.
Thus $TW$ is a moment sequence starting at $-1$. Iterate using its restriction to nonnegative indices.
The bound $(TW)_{j-1}\le\sum_{k\ge j}v_k^2W_k$ gives $(T^m1)_{j-1}\le(\sum_{k\ge j}v_k^2)^m/m!$ by strictly increasing indices.
Hence $V=\sum_{m\ge0}\tau^{2m}T^m1$, $J=\tau Y(V)$ solve the two equations with $V\downarrow1,\ J\to0$.
Indeed $V_{j-1}V_j-J_j^2$ is constant, hence one. The ratios $u_{j-1}/u_j=(1+iJ_j)/V_j$ reconstruct a solution with these moduli.
It agrees up to phase with the boundary solution since their Wronskian has constant modulus and tends to zero (bounded solutions with ratios tending to one).
Consequently $R_s(i\tau)=(1-iJ_0)/V_{-1}$, so
$$\Re R_s>0,\quad |R_s|\le1,\quad 0\le-\Im R_s\le\tau/f_s.$$
Conjugation covers negative $\tau$. The modulus bound holds in the whole right half-plane because $(1-R_s)/(1+R_s)$ is bounded there with nonnegative real part on the axis. Apply the disk Poisson formula, ignoring the single point at infinity.

## Counting all complex roots

Put $a=c_x,\ b=c_y,\ A=f_{x+1},\ B=f_{y+1},\ X=R_{x+2},\ Y=R_{y+2}$, $U=z+AX,\ V=z+BY$.
Clear the determinant to $Q=(zU+a)(zV+b)-DUV$. As $ab=DAB$, $Q/z$ is regular at zero.
At $z=i\tau,\ \tau>0$, direct expansion gives
$$\Re(Q/z)=-(\tau^2+D-b)A\Re X-(\tau^2+D-a)B\Re Y+AB(\tau+D/\tau)(-\Im(XY)).$$
Use $-\Im(XY)\le\tau(\Re X/f_{y+2}+\Re Y/f_{x+2})$ and the strict rational inequalities
$$A/f_{x+2}<x<1-a/D,\qquad B/f_{y+2}<y<1-b/D.$$
Both resulting coefficients are strictly negative even at $\tau=0$ by continuity. Thus $Q/z$ stays in the open left half-plane along the entire axis.
Uniformly on the large right semicircle $Q/z=z^3+O(|z|^2)$. Traversing the arc upwards and axis downwards gives limiting argument increments $3\pi,-\pi$.
The argument principle gives exactly one simple zero in $\Re z>0$. No factors $U,V$ vanish there. Reality forces a real root and the simple determinant gives a simple resolvent pole of rank one.
Alternating signs on the full chain negate $L$. Every $i\tau$ is in the spectrum by cutting off a tail solution with a nonzero smooth bump in $\log j/\log N$ supported in $(1,2)$.
The weighted norm is comparable to $\sqrt{\log N}$ and the relative error is $O(1/\log N)$ by the link size and adjacent cutoff differences.
For the growing mode neither center vanishes. Its original coefficients on each ray have modulus comparable to $j^{-2-\lambda_x}$, proving the strict Sobolev cutoff.

For real $z>0$, $z<m_x\le z+a/z$ and similarly for $y$. At $h=z^2=5p/4$ the slack $D-h-a-b-ab/h=p(4-11p)/(20(2+p))>0$. At $z^2=D$ the determinant is positive.
As $x\downarrow0$, $A,b=O(x^2)$, $B\to3/8$ and $Y\ge1/(1+z/f_{y+2})$ at the root. Expanding $D=(z+a/U)(z+b/V)$ gives $D=z^2+a+O(x^{3/2})$ and $D-a=3x/2+O(x^2)$.

## Sharp $H^2$ transition

At $z=1/2$ set $h(s)=2m_s=1+C(s)/h(s+1)$ and $F(x)=h(x)h(1-x)-2-p$. Then $\lambda_x>1/2$ iff $F(x)<0$.
On $[3/10,1/2]$ this follows from the lower root bound. For smaller $x$ use finite recursions $h_0=1,\ h_{k+1}=1+C/h_k(\cdot+1)$.
They converge pointwise by strong resolvent convergence of the finite skew sections extended by zero (agreement on the finite core and uniform resolvent bound). The same core argument gives continuity in the starting index.
For $s>1$, $(\log C)'$ is positive decreasing. Log differentiation gives $0\le(\log h_k)'\le(\log C)'$ inductively and then $0\le h_k'\le C'$.
For $0<s<1,\ k\ge1$, differentiation gives $C'(s)-C(s)C'(1+s)\le h_k'(s)\le C'(s)/(1+C(1+s))<0$.
Thus for the corresponding $F_k$ on $(0,3/10]$,
$$F_k'\le C'(x)/(1+C(1+x))+(1+C(x))[-C'(y)+C(y)C'(1+y)]-(1-2x)<0.$$
The oracle checks the last continuous upper bound strictly through both endpoints. Integration passes strict decrease to the limit.

To enclose the unique crossing, let $P$ have descending coefficients
$(32768,-16384,-20480,45056,21248,-18176,-71776,-18400,321907,359461)$.
For $s\ge4$, $H_\pm=P(s)/(32768s^8)\pm32/s^8$ satisfy $H_->1$ and $\pm[(H_\pm(s)-1)H_\mp(s+1)-C(s)]>0$.
These intervals trap $h$ since inversion is nonexpansive in log distance and $h(s)/s,H_\pm(s)/s\to1$ along the ray.
Propagating back 128 times gives $10^{21}F$ in $[319,324]$ and $[-2756,-2751]$ at the two claimed rational endpoints, respectively. Reflection and strict counting give the floor formula.

## Verification and novelty

Run `python3 -I -B verify_pde_barrier.py` here. SHA-256 of the standalone source is `3716ea3b8fbd3afb0f52e6fc0bdaee9672e9f290ce248e6062ead2280ccbdebf`.
The clean-room oracle checks the algebra and enclosures over integers and fractions. Interval signs use coefficient positivity after $s=L+t$ or $s=(L+Ht)/(1+t)$, clearing denominators. The analytic proof above is on paper.
Tests include $10^{-32}$, both cutoff endpoints and reflections. At $2/9$ a one-step truncation gives the wrong sign, a two-step truncation and the certified tail give the opposite sign. Perturbed weight, central product, imaginary cross sign and zero-width barrier all fail their certificates.

**N0** includes [Guo–Jiu](https://arxiv.org/abs/2506.02800) at $n=2$ and [Pascual-Caballo, Prop. 2.9 and Fig. 1](https://arxiv.org/pdf/2610.03287#page=9) for selected fibers, a numerical branch and nonlinear instability for all $n$. [Méndez](https://doi.org/10.1515/ot-2026-0039) uses Schur reduction at the ground state.
[Elgindi–Jeong](https://arxiv.org/abs/1701.04050), [Chen–Hou–Huang](https://arxiv.org/abs/1905.06387) and [Lushnikov–Silantyev–Siegel](https://arxiv.org/abs/2010.01201) treat singularity formation and profiles. [Buckmaster–Cao-Labora–Gómez-Serrano](https://arxiv.org/abs/2208.09445) study compressible implosion and [Castro–Córdoba](https://doi.org/10.1016/j.aim.2008.07.015) a nonlocal flux.
**N1** covers the verifier. **N2 candidate** is the full unstable index with the sharp regularity boundary. No matching theorem surfaced in this search. Priority and the infinite-tail argument warrant independent review.
