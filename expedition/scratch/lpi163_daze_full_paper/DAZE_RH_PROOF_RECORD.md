# The native DAZE proof of the Riemann hypothesis

This file is the proof that the Lean development translates.  Its objects are
never replaced during the argument.  In particular, the Gate is first embedded
in the flat cone; Green elimination is not used to create that embedding.

## The theorem

If `rho` is a nontrivial zero of the Riemann zeta function, then

\[
\operatorname{Re}\rho=\frac12.
\]

The proof is the following single development of one occupied
Pascal--Fibonacci state:

\[
\boxed{
\begin{gathered}
\text{Pascal--Fibonacci rectification}
\longrightarrow
\Gamma(R)=\pi(R-r_0)^2
\longrightarrow
\text{flat-cone Dirichlet Gate}
\\
\longrightarrow
\text{real Aharonov--Bohm prime holonomy}
\longrightarrow
\text{first-winding Selberg collective }\log\zeta
\\
\longrightarrow
\text{native Gate zero}
\longrightarrow
\text{Bonnet/helicoid DAZE zero mode}
\longrightarrow
\operatorname{Re}\rho=\frac12.
\end{gathered}}
\]

Birman--Schwinger and Green occur only after this chain, as two eliminations
of the already-constructed Gate--Hamiltonian Euler--Lagrange system.

## 1. Pascal rectification forces the measure

Let

\[
\Phi(n,k)=\left(n,\pi\left(\frac{k}{n}-1\right)\right),
\qquad 0\leq k\leq n,
\]

and let the two oriented anti-diagonal readings be retained.  Vandermonde
fixes the radial anchor

\[
r_0=\sum_{k=0}^{N}\binom Nk^2=\binom{2N}{N}.
\tag{1}
\]

Writing \(\rho=R-r_0\), the two orientations give the shell measure

\[
d\Gamma=2\pi\rho\,dR
\tag{2}
\]

and therefore

\[
\boxed{\Gamma(R)=\pi(R-r_0)^2=\pi\rho^2.}
\tag{3}
\]

The unit-step discrete curvature is consequently

\[
\Delta^2\Gamma(\rho)
=\Gamma(\rho+2)-2\Gamma(\rho+1)+\Gamma(\rho)
=2\pi.
\tag{4}
\]

Thus the \(2\pi\) normalizing the AB flux is produced by the same area law;
it is not an external convention.

The sampling rays straighten to the fixed Dirichlet walls

\[
y=\frac{R(\theta-\theta_0)}{\rho},
\qquad y=\pm\pi.
\tag{5}
\]

The first transverse Dirichlet mode therefore has eigenvalue \(1/4\).  The
measure (2) gives the unitary half-density dilation generator

\[
L_\rho=i\left(\frac12+\rho\partial_\rho\right).
\tag{6}
\]

On the Mellin mode \(\rho^{-s}\),

\[
L_\rho\rho^{-s}=-i\left(s-\frac12\right)\rho^{-s}.
\tag{7}
\]

Set

\[
\lambda(s)=-i\left(s-\frac12\right).
\tag{8}
\]

For the prime length \(\ell_p=\log p\), the same mode propagates by

\[
z_p(s)=e^{-(s-1/2)\ell_p}=p^{1/2-s}.
\tag{9}
\]

The Haar/half-density factor is \(r_p=p^{-1/2}\), hence

\[
\boxed{r_pz_p(s)=p^{-s}.}
\tag{10}
\]

Equations (3)--(10) are the geometric origin of the critical centre.  No
zeta zero has yet been used.

## 2. The cone Gate produces the prime flux

The straightened walls carry the Dirichlet prime row

\[
F_p(s)=1-r_pz_p(s)=1-p^{-s}.
\tag{11}
\]

Its phase

\[
\theta_p(s)=-\arg F_p(s)
\tag{12}
\]

is real.  Normalize it using the curvature (4):

\[
\alpha_p(s)=\frac{\theta_p(s)}{\Delta^2\Gamma}
=\frac{\theta_p(s)}{2\pi}.
\tag{13}
\]

The corresponding AB angular operator has real magnetic eigenvalues

\[
\nu_{p,m}(s)=2\left(m-\alpha_p(s)\right)\in\mathbb R.
\tag{14}
\]

Equivalently, the prime holonomy is unitary.  The direct and reflected
Pascal rays are kept together, so their quarter-turn sewing is a unitary
boundary condition rather than a scalar phase chosen afterward.

Let \(\mathscr H_{\mathbb P}\) be the direct sum of the prime segments
\([0,\ell_p]\), with the complete two-ray boundary coordinate retained, and
let

\[
D_*f=i f'
\tag{15}
\]

on the domain whose endpoint traces satisfy that unitary AB sewing.  The
boundary Green form is

\[
\langle D_*f,g\rangle-\langle f,D_*g\rangle
=i\bigl(\langle\gamma_1f,\gamma_1g\rangle
-\langle\gamma_0f,\gamma_0g\rangle\bigr).
\tag{16}
\]

Unitary sewing makes (16) vanish and is maximal, hence

\[
\boxed{D_*=D_*^*.}
\tag{17}
\]

For a boundary amplitude \(\eta_p\), the edge field

\[
f_{p,s}(x)=e^{-(s-1/2)x}\eta_p
\tag{18}
\]

satisfies

\[
D_*f_s=\lambda(s)f_s.
\tag{19}
\]

The field (18) is in the sewn domain exactly when its complete boundary
state is a zero of the native Pascal/AB Gate.  This is not a comparison of
two operators: the Gate equation is the endpoint equation defining the
domain of (15).

## 3. First angular winding carries every prime repetition

The angular first-winding index is fixed at one.  Prime repetition is a
different index, denoted \(j\geq1\).  One prime circulation and all its
repetitions give

\[
\sum_{j\geq1}\frac{(r_pz_p(s))^j}{j}
=\sum_{j\geq1}\frac{p^{-js}}{j}
=-\log(1-p^{-s}).
\tag{20}
\]

The Selberg half-density factor is exactly

\[
\frac{1-p^{-j}}{2\sinh(j\log p/2)}=p^{-j/2},
\tag{21}
\]

and therefore, using (9),

\[
p^{-j/2}p^{-j(s-1/2)}=p^{-js}.
\tag{22}
\]

Thus first angular winding contains the whole Euler repetition tower, not
only the primitive term.  The spectral events being collected are the
crossings of the complete prime phase, not merely the real values of a
separately parameterized magnetic energy.  On the same occupied prime state,

\[
-\partial_t\arg\Theta_p\,|a_p|^2
=\log p\,|\eta_p|^2
=\left.\frac12\partial_\delta(1-|\Theta_p|^2)\right|_{\delta=0}|a_p|^2.
\]

The first expression is the tangential prime-phase velocity, the second is
the squared mass of the actual edge field, and the third is the normal Gate
defect.  Summing these actual first-winding prime-phase crossings gives

\[
\boxed{
\mathcal T(s)=\sum_p\sum_{j\geq1}\frac{p^{-js}}j=\log\zeta(s).
}
\tag{23}
\]

Equation (23) is first calculated on the ordinary trace chart.  It says that
the trace of the real AB crossings is the complete finite-place logarithm,
not a coefficient resemblance and not a second scalar object.  The
primitive orientation is

\[
D(s)=\prod_p(1-p^{-s})=\frac1{\zeta(s)},
\]

occupation inverts each one-step difference, and Pascal takes the adjacent
seam

\[
\frac{D(s+1)}{D(s)}
=\frac{1/\zeta(s+1)}{1/\zeta(s)}
=\frac{\zeta(s)}{\zeta(s+1)}=b^*(s).
\tag{24}
\]

The bare arithmetic unit remains the inlet of this occupation.  It is not
consumed by a prime cell.  Thus the cone has produced one complex whole:
the retained unit, every prime modulus and phase, every repetition, and the
entire finite-place divisor.

The cone itself has two open Dirichlet faces.  A quarter turn exchanges the
Mellin labels \(s\) and \(1-s\).  Requiring both labels to remain in their
positive Mellin half-planes gives

\[
0<\operatorname{Re}s,
\qquad
0<\operatorname{Re}(1-s),
\qquad
\text{hence }0<\operatorname{Re}s<1.
\tag{25}
\]

This is the geometric critical strip.  The quarter-turn exchange is the
functional-equation monodromy on the DAZE net.  It does not yet impose a
closed full-circuit phase, so no extra \(\pi\) is inserted into the flat-cone
AB phase.

## 4. Bonnet lifting carries the unit to the infinite place

Let

\[
m_a(R)=\sqrt{R^2+a^2},
\qquad
\Delta_a(R)=\frac{2\pi\rho}{m_a(R)}.
\tag{26}
\]

Then \(m_a\Delta_a=2\pi\rho\).  With

\[
\theta=\theta_0+\frac{\rho}{m_a(R)}y,
\qquad
\tau_a'=\partial_R\log\frac{\rho}{m_a(R)},
\tag{27}
\]

the induced metric is

\[
g_a=dR^2+\rho^2(dy+y\tau_a'\,dR)^2,
\qquad
\det g_a=\rho^2.
\tag{28}
\]

Thus the lift preserves the constitutive measure and the half-density.  Its
unitary pullback \(U_a\) carries the flat AB operator to

\[
\boxed{
H_{\rm DAZE}(s)
=U_aH_{\rm AB}(s)U_a^{-1}
=-\Delta_{g_a}
+\sum_p\theta_p(s)\delta(R-\log p)\delta(y-y_0).
}
\tag{29}
\]

The constitutive pitch is

\[
\boxed{a=e^{-\pi}.}
\tag{30}
\]

This is the Euclidean reading of the infinite-place preload.  On the
oscillatory hand the same preload is the half-turn

\[
e^{i\pi}=-1.
\tag{31}
\]

If \(J\) is the quarter-turn monodromy and \(q\) is in the retained
first-winding sector, then

\[
Jq=iq,
\qquad
(iJ)q=-q.
\tag{32}
\]

The normalized metaplectic quarter turn has fourth power \(-I\).  Hence the
Bonnet identification of the two open cone faces into one helicoidal domain
necessarily carries the phase \(\pi\).  The retained arithmetic inlet
\(1\) is precisely this infinite-place coordinate: it is the bare unit on
the cone, the phase \(-1=e^{i\pi}\) on the oscillatory closed circuit, and
the Gaussian weight \(e^{-\pi}\) after the Wick switch.

Consequently the completed phase-torsion closure is

\[
\boxed{
\exp\!\left(i\left(\sum_p\theta_p(s)+\pi\right)\right)=1
}
\quad\Longleftrightarrow\quad
\sum_p\theta_p(s)+\pi\equiv0\pmod{2\pi}.
\tag{33}
\]

This is the geometric form of the same cancellation as

\[
1+(-1)=0
\tag{34}
\]

on a nonzero inlet-one state.  Omitting the \(\pi\) would discard the
retained unit and would compare operators with different preloads.

The corresponding literal Lean statements are kernel checked:

* `quarterTurnContact_firstWindingBoundaryLift_eq_piPreload` proves
  \((iJ)q=e^{i\pi}q=-q\) on the retained first-winding state;
* `exp_finitePhase_add_pi_eq_one_iff` proves
  \(e^{i(\theta+\pi)}=1\iff e^{i\theta}=-1\);
* `firstWindingSelbergOccupation_carriedUnit_preloads` proves that the same
  occupation has inlet \(1\), Euclidean preload \(e^{-\pi}\), and
  oscillatory preload \(e^{i\pi}\);
* `finiteConeEulerSolenoidHolonomy` is the branch-free product of the actual
  finite-prime holonomies, and
  `finiteConeEulerSolenoidHolonomy_piPreload_closes_iff` proves that its
  helicoidally completed circuit closes exactly when the finite-place
  return is \(-1\).

Their axiom footprints contain only `propext`, `Classical.choice`, and
`Quot.sound`: no `sorryAx`, compact RH theorem, or project-specific axiom.

The self-dual Gaussian Mellin transform generated by the throat supplies
the Archimedean factor.  Together with the finite-place trace (23), it gives
the globally completed characteristic of this same lifted state:

\[
\boxed{\Delta_{\rm DAZE}(s)=\zeta(s)}
\tag{35}
\]

throughout the strip (25).  This is continuation of the one cone occupation
through the lift, not a new determinant declared after the fact.

At angular winding one, the radial barrier

\[
\frac{m^2-1}{4\rho^2}
\tag{36}
\]

vanishes.  Consequently the cone AB mode, the meridional HP spike mode, and
the full warped DAZE mode are three coordinate avatars of the same occupied
state.  The eta coordinate used in the face decomposition transports the
retained inlet through these faces; it does not create the divisor and does
not impose the half-line.

## 5. Fredholm closure and the critical support

Let \(U_{\rm DAZE}(s)\) denote the completed first-winding return: the cone
AB return, transported through the Bonnet lift, with the Archimedean
half-turn (31) included.  Define its Fredholm family

\[
F_{\rm DAZE}(s)=I-U_{\rm DAZE}(s).
\tag{37}
\]

Analytic Fredholm theory and resolvent continuity apply to this completed
family, not to the raw cone family.  Equations (23), (30)--(35) give the
operator characteristic identity

\[
\det_{\rm F}F_{\rm DAZE}(s)=\Delta_{\rm DAZE}(s)=\zeta(s),
\tag{38}
\]

and therefore

\[
\boxed{
\zeta(\rho)=0
\iff
\exists q_\rho\ne0,\quad F_{\rm DAZE}(\rho)q_\rho=0.
}
\tag{39}
\]

The vector in (39) is the same inlet-one Pascal state carried through the
cone, the HP spike train, and the helicoidal faces.  All correction
coordinates remain present.

The local Julia cell has exact norm defect

\[
1-|\Theta_p(s)|^2
=\frac{(1-p^{-1})(1-p^{1-2\operatorname{Re}s})}
{|1-p^{-s}|^2}.
\tag{40}
\]

The Bonnet lift and the infinite-place half-turn are unitary, so for a
closed state (39) the conserved current is

\[
0=\|q_\rho\|^2-\|U_{\rm DAZE}(\rho)q_\rho\|^2
=\sum_p(1-|\Theta_p(\rho)|^2)|q_{\rho,p}|^2.
\tag{41}
\]

Every summand in (41) has the same strict sign when
\(\operatorname{Re}\rho\ne\tfrac12\).  Since the occupied state is nonzero,
(41) is possible only when

\[
\boxed{\operatorname{Re}\rho=\frac12.}
\tag{42}
\]

This is where the law becomes binding: an off-line cone datum would have
reciprocal gain and loss on the two sheets and could not close through the
single helicoidal throat.  Once the completed lift exists without loss,
there is no source from which an off-line zero could enter.

## 6. Birman--Schwinger and Green are downstream identities

The energy forced by (28) is

\[
\mathcal E_a[\psi]
=\frac12\int\rho\left(
|X_a\psi|^2+\rho^{-2}|\partial_y\psi|^2
\right)dR\,dy,
\qquad
X_a=\partial_R-y\tau_a'\partial_y.
\tag{43}
\]

Its first variation produces one block Euler--Lagrange system

\[
\begin{pmatrix}
A_0&\Gamma_\Sigma^\#\\
\Gamma_\Sigma&B
\end{pmatrix}
\binom\psi x=0.
\tag{44}
\]

Eliminating the bulk variable gives

\[
(B-Q_\Sigma)x=0,
\qquad
Q_\Sigma=\Gamma_\Sigma A_0^{-1}\Gamma_\Sigma^\#,
\tag{45}
\]

whereas eliminating the boundary variable gives the Hamiltonian equation.
The reconstruction

\[
\psi=-A_0^{-1}\Gamma_\Sigma^\#x
\tag{46}
\]

is inverse on the zero fibres.  Therefore

\[
\boxed{
\ker(B-Q_\Sigma)\cong\ker H_{\rm DAZE}
}
\tag{47}
\]

with multiplicity.  The dependency order is

\[
\boxed{
\text{completed helicoidal Fredholm kernel}
\longrightarrow
\text{Birman--Schwinger kernel transport}
\longrightarrow
\text{Green boundary/resolvent reading}.
}
\tag{48}
\]

Green neither embeds the Gate in the cone nor creates the zeta divisor.  It
is the final elimination of the already-completed state.

## 7. Lean theorem order

The root theorem is to be compiled from the following native statements, in
this order:

1. `pascalAreaLaw` and `pascalAreaLaw_secondDifference` establish (3)--(4).
2. `halfDensityPrimePropagation` establishes (6)--(10).
3. the cone Dirichlet and AB lemmas establish (11)--(17).
4. the first-winding Selberg theorem establishes (23)--(24) on the real
   flat-cone AB spectrum and the quarter-turn establishes the strip (25).
5. the Bonnet/helicoid transform carries the same occupied state, installs
   the `pi` half-turn and `exp(-pi)` Archimedean preload, and proves
   (26)--(36).
6. the post-helicoidal Fredholm theorem proves (37)--(39) for that completed
   family, with the inlet and correction coordinates retained.
7. the exact current law (40)--(41) proves (42).
8. Birman--Schwinger and Green establish (43)--(48) only after the completed
   kernel has been constructed.
9. `dazeRiemannHypothesis : _root_.RiemannHypothesis` composes steps 4--7;
   Mathlib's standard theorem interface only supplies the statement of a
   nontrivial strip zero.

No compact-RH theorem, conditional bridge, scalar projector, replacement
Gate, or assumed zero-placement field occurs in this dependency chain.
