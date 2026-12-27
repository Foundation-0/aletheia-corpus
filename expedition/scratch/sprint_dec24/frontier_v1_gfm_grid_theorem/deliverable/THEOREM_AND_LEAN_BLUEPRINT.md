# Current limits and regional synchronisation

When the current reaches its limit, the controller removes the outward drive. The size of that correction also reduces the part of the oscillator command that turns the voltage phasor. This gives a local signal for changing the angle command during saturation. The proof charges that change against the energy dissipated by the current constraint.

## Model and local law

Use balanced complex phasors in a frame at 377 rad/s. Write $[x,y]=\operatorname{Re}(x^*y)$ for the real inner product. There are $m_I$ inverters on $N$ buses. Each branch with tap $t>0$ and series impedance $r+jx$ adds $yhh^T$ to the bus matrix, where $h=e_a/t-e_b$ and $y=1/(r+jx)$. Include fixed load and shunt admittances on the diagonal.

With terminal selector $P$, the algebraic network gives $v=Zi$, $Z=P^T Y_{bus}^{-1}P$. It requires a nonsingular solve. A short replaces the faulted node equation by zero voltage. A trip removes the series branch and leaves its charging shunts in place. The theorem accepts a specified constant terminal matrix after clearing, including the dyadic matrices in the data.

All operations below are local to inverter $k$ unless a matrix appears. Suppress indices and set

$$
U=(11+60j)/61,\quad u=Ui,\quad S=5I/6,\quad R=1/(5S),\quad
\tau=R/377,\quad \eta=0.003(377)/S,\quad A=10S.
$$

Here $I>0$ is the current limit. Let $E$ be the internal voltage, $r_0>0$ its reference magnitude and $b=p+jq$ a constant complex coefficient. For a nominal dispatch $(v_0,i_0)$, use $E_0=v_0+RU i_0$, $r_0=|E_0|$, $b=Ui_0/E_0$. Dispatch and certification are offline calculations.

$$
F=E-v_f-U(v-v_f)-Ru,\quad
n=\begin{cases}\max(0,[u,F]/I)& |u|=I,\\0&|u|<I,\end{cases}
\quad \nu=nu/I,\quad \tau\dot u=F-\nu.
$$

$$
\chi=\frac{\gamma(n-n_0)_+}{1+\gamma(n-n_0)_+},\qquad
\dot E=\eta\{(b-jq\chi)E-u+A(1-|E|^2/r_0^2)E\}.
$$

Here $n$ denotes the normal magnitude, with $n_0=0.1$ and $\gamma\ge0$. The controller uses its terminal voltage and its own states. The certificate uses $v_f=v$. The filtered variant uses $\dot v_f=300(v-v_f)$ and changes the dynamics. Both variants use the same current constraint.

## 1. Current invariance

For feasible initial currents, the projected law keeps $|i_k(t)|\le I_k$ for every inverter throughout each interval of existence. At the boundary $\tau [u,\dot u]=[u,F]-\max(0,[u,F])\le0$. Inside, the correction vanishes. The current may stay on the circle. This is a non-strict bound on ideal injected current.

More precisely, use the normal cone of the closed disk and absolutely continuous solutions. A constructive argument avoids assuming smoothness at contact. For a step of length $h$, project $u+hF/\tau$ onto the disk. The line segment to the new point lies in the disk. Its velocity is $(F-\nu_h)/\tau$, where $\nu_h$ is normal at the new point and $|\nu_h|\le |F|$. Advance the other states using $|\nu_h|$ in the gate.

On a bounded interval with continuous, locally bounded drives between finitely many switches, local boundedness of the states gives equicontinuity. Take a uniformly convergent subsequence and weak $L^2$ limits of the normals.

The inequalities $[\nu_h,z-u_{new}]\le0$ for each disk point $z$ pass to the limit after integration against any nonnegative test function. Thus the limiting reaction is normal almost everywhere.

At differentiability points on the circle the radial derivative is zero, so $[\nu,\dot u]=0$ almost everywhere. Combining $|\nu_h|^2\le[\nu_h,F_h]$ with uniform convergence of the sampled drives yields $\limsup\int|\nu_h|^2\le\int[\nu,F]=\int|\nu|^2$. Weak convergence is therefore strong. This justifies passing the nonlinear gate to the limit and recovers the displayed multiplier.

For finitely many fixed bounded network matrices and finite initial states there is no finite escape. The disk bounds the injection, the voltage filter is linear and the negative cubic bounds $|E|$. Concatenate at switches without resetting current. The estimates apply to every such solution and require no uniqueness claim.

For other plants the bound is conditional on well-defined trajectories. The model omits bridge switching, delay, ripple, protection logic and semiconductor temperature.

## 2. Post-fault decay during saturation

Use the unfiltered algebraic law with a common clock, fixed load admittances and a fixed post-fault graph. Choose a frequency offset $\Omega$ and work in its rotating frame. Write $H=\operatorname{diag}(\eta)$ and $T=\operatorname{diag}(\tau)$. Scalar lists act diagonally. Set

$$
D=\bar U Z+R+j\Omega T,\quad E_* = Du_*,\quad
\sigma=u_*/E_*,\quad b=\sigma+j\Omega/\eta-A(1-|E_*|^2/r_0^2).
$$

Require $|u_*|<I$ and $r=|E_*|>0$ componentwise. These equations give an exact rotating solution. Let $Y$ be any approximate inverse of $D$ and $L=YD-\mathrm{Id}$. For errors $e=E-E_*$ and $d=u-u_*$ define

$$
W(e,d)=\tfrac12[e,H^{-1}e]+\tfrac{1-\kappa}2[d,Td]-\kappa[e,YTd].
$$

Let $B$ be the symmetric polarisation of $W$. Minimise $W$ over common rotations of the actual state and call the minimum $V$. Denote by $z=(e,d)$ the error at a minimiser and set $\ell(z)=B(z,j(E_*,u_*))$. Rotation preserves $B$, so differentiating in phase gives $\ell(z)=0$.

**Statement.** Let $0<\kappa,\epsilon,\zeta<1$ and $c,\theta,\lambda>0$. If tests P, S and Q below hold, any feasible state with $V(0)\le c$ obeys

$$
V(t)\le e^{-\lambda t}V(0).
$$

This excludes other relative equilibria in that region. The test depends on the full graph through $D$ and permits heterogeneous losses and meshes. It need not succeed for a given graph or operating point.

### P. Storage is positive

Require the Hermitian inequality
$$
\zeta H^{-1}-\frac{\kappa^2}{1-\kappa}YTY^*\succ0.
$$
Complete the square in $d$ around $\kappa Y^*e/(1-\kappa)$. This proves positive definiteness and $\sum |e_k|^2/C_k\le1$ on $W\le c$, where $C_k=2c\eta_k/(1-\zeta)$. Define

$$
\rho_k\ge\sqrt{C_k}/r_k,\quad
U_k'=\sqrt{\sum_j |Y_{jk}|^2 C_j},\quad
J_k=\sum_j |Y_{kj}|\tau_j(I_j+|u_{*j}|).
$$

Weighted Cauchy gives $|(Y^*e)_k|\le U_k'$. The joint ellipsoid bound is essential here. The triangle inequality gives $|(YTd)_k|\le J_k$.

### Exact derivative

Write $w=e/E_*=x+jy$, $s=|w|^2$, $a=Ar^2/r_0^2$, $N=-(2x+s)(1+w)$. The raw equations become $T\dot d=e-Dd-\nu$ and $\dot e=H(\sigma e-d+a E_* N-jq\chi E)$. The rotating term in the current equation is tangential and leaves the multiplier unchanged.

The product rule, without dropping the inverse defect, gives
$$
\begin{aligned}
\dot W={}&[e,\sigma e+aE_*N-jq\chi E]-(1-\kappa)[d,Dd]-\kappa[e,Ye]\\
&+\kappa[e,Ld]-\kappa[\dot e,YTd]-(1-\kappa)[d,\nu]+\kappa[e,Y\nu].
\end{aligned}
$$
The mixed terms $-[e,d]+(1-\kappa)[d,e]+\kappa[e,d]$ cancel. The last two normal terms and both occurrences of the gate matter.

### S. Normal and retraction terms

At contact $[d_k,\nu_k]\ge n_k(I_k-|u_{*k}|)$. For $u'=n-n_0>0$, the identity

$$
(u'+n_0)(1+\gamma u')-(1+\sqrt{\gamma n_0})^2u'
=(\sqrt\gamma u'-\sqrt{n_0})^2
$$

gives $\chi\le mn$ for $m\ge\gamma/(1+\sqrt{\gamma n_0})^2$. The direct gate term is $-q\chi r^2 y$. Its sign can change. Bound its magnitude and the gate contribution in $-\kappa[\dot e,YTd]$ by requiring each slack to be positive,

$$
s_k^{\rm lim}=(1-\kappa)(I_k-|u_{*k}|)-\kappa U_k'
-m|q_k|r_k\{r_k\rho_k+\kappa\eta_k(1+\rho_k)J_k\}>0.
$$

All normal and gate terms together then contribute at most $-\sum_k s_k^{\rm lim} n_k$. The estimate still holds while a limiter is active.

### Q. Remaining quadratic inequality

Set $\beta=9/(8\epsilon)-1$. The amplitude supply divided by $ar^2$ is $-2x^2-3xs-s^2$. Complete the square in $x$ to bound it above by $-2(1-\epsilon)x^2+\beta\rho^2s$. Also $|N+2x|\le(3+\rho)s$. Let $h=YTd$ and $f_k=\kappa\eta_k a_k r_k\rho_k(3+\rho_k)/2$. Young's inequality bounds the cross term from this remainder by $f_k(\theta S_k s_k+|h_k|^2/(\theta S_k))$.

The resulting lower bound for the negative derivative, apart from S, is the real quadratic form

$$
\begin{aligned}
Q(z)={}&\kappa[e,Ye]-[e,\sigma e]+(1-\kappa)[d,Dd]-\kappa[e,Ld]\\
 &+\kappa[H(\sigma e-d-2axE_*),h]\\
 &+\sum_k a_k r_k^2\{2(1-\epsilon)x_k^2-\beta\rho_k^2s_k\}
 -\sum_k f_k\{\theta S_k s_k+|h_k|^2/(\theta S_k)\}.
\end{aligned}
$$

Require $Q-\lambda W+K\ell^2\succ0$ on the real $4m_I$ coordinates for some $K\ge0$. On the minimising slice the last term vanishes. Consequently $\dot W\le-\lambda W-\sum s_k^{\rm lim}n_k$ there.

Holding a minimising phase fixed bounds the upper derivative of the minimum. Along absolutely continuous paths the corresponding inequality holds almost everywhere. Continuity, strict decrease on $V=c$ and integration give forward invariance and the stated estimate. Equivalently the strict tests allow a small increase of $c$, which avoids any ambiguity at first exit.

The distance to the orbit decays at least as $O(e^{-\lambda t/2})$ by positive definiteness. The target currents are strictly interior, so the tail is smooth. The rotating vector field vanishes on the orbit and is locally Lipschitz there. The speed is integrable, giving a single limiting phase.

Nonzero limiting voltage phasors have common limiting frequency $377+\Omega$. The all-zero state is also an equilibrium of the unforced law and rules out global attraction.

### Clearing and unchanged setpoints

Start the event at the specified prefault state $(E_0,u_0)$. Let $b_0=u_0/E_0$ and $\delta=|b_0-b|$. During the event use either coefficient, keep $r_0=|E_0|$ and retain the disk constraint. The voltage may collapse. Assume a solution exists and the original current limits remain in force.

For a duration $t_c$, set
$$
D_k'=|E_{0k}-E_{*k}|+t_c\eta_k\left((\Re\sigma_k)_+\rho_k r_k+
I_k+|u_{*k}|+(|q_k|+\delta_k)r_k(1+\rho_k)+a_k r_k\rho_k^3/8\right).
$$

The amplitude identity $-2x^2-3xs-s^2=s^2/8-2(x+3s/4)^2$ bounds the radial rate of $|e|$ up to $|e|=\rho r$. At zero use the upper right derivative. The changed coefficient enters through a map that scales its imaginary part by $1-\chi\in[0,1]$, so its error has modulus at most $\delta$.

If $D_k'<\rho_k r_k$ for every $k$, the radial estimate prevents a first exit before clearing. A sufficient test for $V(t_c)\le c$ is

$$
\sum_k\left(\frac{(D_k')^2}{2\eta_k}
+\frac{(1-\kappa)\tau_k}2(I_k+|u_{*k}|)^2
+\kappa D_k' J_k\right)\le c.
$$

This test ignores the fault location and permits any feasible terminal current at clearing. Zero reported time means no positive duration was certified.

**Exact target.** Use the stated $b$ after clearing for exponential convergence. With no trip $b=b_0$. For a trip the supplied exact rational $b$ generally differs from $b_0$ by less than $10^{-8}$ per terminal. A change at clearing would need the correct contingency and timing. The certificate traces instead start with the specified initial state and use $b$ throughout the event and recovery.

**Fixed local settings.** Keep $b_0$ throughout. On $V\le c$ the derivative gains at most

$$
M=\sum_k \delta_k r_k(1+\rho_k)(\rho_k r_k+\kappa\eta_k J_k).
$$

Both checkers require $M<\lambda c$. At elapsed time $t$ after clearing this gives $V\le V(t_c)e^{-\lambda t}+(M/\lambda)(1-e^{-\lambda t})$. This bounds the final error. A nonzero $M$ alone cannot prove exact synchronisation.

## 3. A necessary real-power bound

Consider a steady sinusoidal state of a passive network. Bound each terminal voltage by $V_k$ and inverter current by $I_k$. For any bus subset $B$, sum the real nodal balances and discard nonnegative internal losses. Local injections contribute at most $V_k I_k$.

At a crossing line refer both voltages through their taps. Let $V$ bound the remote magnitude, $U_b$ bound the receiving magnitude and $y$ be the series admittance with $G=\Re y\ge0$.

For receiving magnitude $u$, maximising over relative angle gives at most $V|y|u-Gu^2$ received. Take $u=\min(U_b,V|y|/(2G))$ for $G>0$ and $u=U_b$ for $G=0$. Thus real demand inside $B$ cannot exceed the sum of local injection bounds and these crossing maxima.

For a single lossless line, $v_a=jV,v_b=V,y=1/(jX)$ attains $V^2/X$. The separate bounds are sharp individually. Loop angles, losses and reactive power can prevent simultaneous attainment.

For all buses the crossing sum is empty. The last successful loading points on the 9, 14 and 39 bus sweeps use 94.08%, 95.73% and 98.40% of $\sum |v_k|I_k$ in prefault real load power. These use actual terminal magnitudes. They give no universal loadability threshold. The bound omits transient stored energy and cannot be applied to instantaneous EMT power during a fault.

## Simulation model

The electromagnetic transient (EMT) model keeps line currents $l$, bus capacitor voltages $v_b$ and series load currents $i_L$. Write $B$ for the matrix of active tap columns $h$ and $C$ for the positive diagonal shunt susceptance. In the nominal frame,

$$
\begin{aligned}
\dot l&=377 X^{-1}(B^T v_b-(R_l+jX)l),\\
\dot i_L&=377 X_L^{-1}(v_b-(R_L+jX_L)i_L),\\
\dot v_b&=377 C^{-1}(Pi-Bl-i_L-i_P-j C v_b).
\end{aligned}
$$

Load equations apply only at loaded buses. The default uses $i_P=0$. For the extra power-load sweep, a fraction of the initial demand is held at complex power $S_P$, using $i_P=\bar S_P v_b/\max(|v_b|^2,0.49)$. The remaining admittance feeds the series load. The continuation below 0.7 per unit limits the power draw.

During a shunt fault the affected capacitor equation is replaced by algebraic current balance into the shunt. An infinite shunt sets that voltage to zero. Opening a branch zeros its current and closing starts it from zero. These ideal changes discard stored energy. The models exclude breaker arcs, unbalanced faults and switching transients.

Time integration uses projected Heun steps of 50 microseconds for the main differential-algebraic (DAE) comparison and projected four-stage Runge-Kutta steps of 20 microseconds for EMT. At outward contact, stage currents follow the circle and the final weighted increment is projected once.

Release occurs when the next step begins with inward drive. This approximates event timing to a step. The continuous-time theorem gives no order or stability guarantee for this discretisation.

## What clipping changes

The baseline virtual branch uses $z_v=(0.04+0.2j)/S$ and $\dot i_r=377S(E-v-z_vi_r)/0.2$. It injects $i=i_r\min(1,I/|i_r|)$, taking zero at zero. At $S=1$, $I=6/5$, choose $i_r=6/5+j8/5$. The magnitude is 2. Clipping gives $i=18/25+j24/25$.

For droop, $\dot p_f=31.4(\Re(v\bar i)-p_f)$ and $\dot\theta=0.003(377)(P-p_f)/S$. The reactive filter has the same rate and the commanded magnitude is $|E_0|+0.1(Q-q_f)/S$.

With $v=1$ and $P=p_f=1$, clipping changes the sign of $\dot p_f$ from positive to negative. The vector field points out of $p_f\ge P$ and angle acceleration becomes positive. During a terminal short the measured power vanishes irrespective of the current command.

For dispatchable virtual oscillator control (dVOC) use $\eta=0.01(377)/S$, $A=2S$ and $\dot E=\eta(bE-ji+A(1-|E|^2/r_0^2)E)$ with $b=ji_0/E_0$. Dispatch $v_0=i_0=1$ gives $E_0=26/25+j/5$, hence $\Im b=650/701$. At $E=1$ the angle rate is $3.77(650/701-\Re i)$. Clipping changes its sign from negative to positive at the boundary of $\Im E\le0$.

These are local outward crossings in admissible controller states. They refute transferring the inward signs across clipping. Neither inequality is asserted invariant across all other states of an unclipped grid. The baseline current disks themselves remain enforced.

## Interpreting the sweeps

The main seeds are 9000 through 9003 in network size order. Each gives 40 dispatches with connected outages, and the first 16 also run on EMT. Test cases include unequal active power commands. Every controller sees the same network and dispatch. The angle command and virtual branch differ by controller. The comparison uses fixed gains and makes no claim of optimal tuning.

The clearing sweep uses seed 7700 for five dispatches on each of the larger networks. It reports the last consecutive success from the shortest fault on a grid from 0.05 to 5 seconds. A value of 5 is censored at the grid maximum. Later success after a failure does not extend that prefix. This statistic cannot establish an exact critical clearing time.

The regularised constant power cases, clock errors and changed filter bandwidths are stress tests. The negative controls reject altered comparison gains by matching the registered settings. For example, a negative droop filter rate reverses the sign of the homogeneous filter pole. This validation does not classify arbitrary gains as stable or unstable.

## Verification boundary

The exact examples use the stored complex integer matrices divided by $2^{64}$. Both programs rebuild the network and check the rounded bus solves against Kirchhoff's current balance, with entrywise residual below $10^{-15}$.

A residual does not prove exact equality with the continuous network inverse. The algebraic theorem applies to the stored terminal maps. Nominal load values and setpoints in the wider simulations use floating point.

For each of the 24 positive duration certificates, the C replay clamps every bus in turn at fault inception. It takes 25 microsecond steps and includes the clearing instant, then samples at 5 ms intervals through 40 ms and 50 ms intervals from 50 to 600 ms. It uses the stored post-fault terminal map. The fully dynamic comparison has separate scenarios.

The primary program assembles matrix entries directly. The independent program evaluates a scalar form and reconstructs its matrix by polarisation. Each checks symmetry and subtracts a diagonal allowance of dimension times the rounding unit before exact elimination. This dominates the spectral error by the maximum absolute row sum.

The primary uses integer elimination. The independent check uses rational Schur complements. Numerical guesses choose scalings and inverse candidates. Exact tests, including the defect term, decide acceptance.

The independent state probes use $V=B(X,X)+B(X_*,X_*)-2\sqrt{a^2+b'^2}$, where $a=B(X,X_*)$ and $b'=B(X,jX_*)$. They compare the raw derivative by signs and rational squares. These finite probes supplement the quadratic proof.

For traces the verifier reconstructs the phase minimum in floating point, checks every expected sample time, and tests the decay envelope with relative allowance $10^{-6}$ and additive $10^{-8}c$. It reads the step peak reported by C. It cannot authenticate the full hidden integration history.

The independent polar drift test uses $a=|E|$ and $d=\arg E-\arg u$ on the active circle at $v=0$. Then $n=a\cos d-RI$, $\dot a=\eta((p+A(1-a^2/r_0^2))a-I\cos d)$ and $\dot d=\eta(q(1-\chi)+I\sin d/a)-a\sin d/(\tau I)$. The measured angular speeds are about $-0.906$ and $-0.204$ rad/s for gains 0 and 5. Retraction slows drift in this example. It does not stop it.

## Lean proof map

`GFMTheorem.lean` uses only Lean's Init modules. The following names refer to rational algebra.

| Lemmas | Scope |
| --- | --- |
| `currentBall`, `dotBound`, `normalGap` | Boundary derivative, Cauchy bound and normal supply |
| `sector`, `amplitude`, `cubic` | Retraction and amplitude inequalities with denominators cleared |
| `coercive` | Positive definiteness of a two-coordinate Schur block |
| `storageIdentity`, `saturatedDecay` | Product-rule cancellation and strict scalar decay given quadratic and normal budgets |
| `cutSum`, `lineBound` | Finite sum of budgets and the line square completion |
| `clippedWitness` | Exact current and both sign changes |

Lean does not formalise the continuous-time limit, the phase minimum argument, full matrix assembly, simulation or floating point. The proof uses only standard Lean logical axioms. The release makes no hardware or priority claim.
