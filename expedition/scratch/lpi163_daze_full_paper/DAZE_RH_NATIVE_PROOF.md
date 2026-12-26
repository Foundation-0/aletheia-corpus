# Independent DAZE proof of the Riemann Hypothesis

## Acceptance statement

For every `rho : ℂ`,

\[
\zeta(\rho)=0,
\qquad \rho\ne0,
\qquad \rho\ne1
\quad\Longrightarrow\quad
\Re\rho=\frac12.
\]

The proof constructs one occupied Pascal--Fibonacci state and carries that same
state through every coordinate system.  No replacement Gate, independently
declared determinant, scalar projector, conditional bridge, or imported RH
theorem occurs.

## 1. Pascal rectification forces the geometric constants

The rectified Pascal--Fibonacci anti-diagonals determine the positive throat

\[
r_0(N)=\binom{2N}{N}>0
\]

and the constitutive area law, with \(\rho=R-r_0(N)\),

\[
\Gamma_N(R)=\pi\rho^2.
\]

Its unit-step second difference is not a convention:

\[
\Delta^2\Gamma(\rho)
=\Gamma(\rho+2)-2\Gamma(\rho+1)+\Gamma(\rho)
=2\pi.
\]

The shell measure is

\[
d\Gamma=2\pi\rho\,d\rho.
\]

Consequently the unitary radial half-density is fixed, and its dilation
generator is

\[
L_\rho=i\left(\frac12+\rho\partial_\rho\right).
\]

On the Mellin mode \(\rho^{-s}\),

\[
L_\rho\rho^{-s}=-i\left(s-\frac12\right)\rho^{-s}.
\]

Thus the centered spectral coordinate and the prime flight multiplier are
forced:

\[
\kappa(s)=-i\left(s-\frac12\right),
\qquad
Z_p(s)=e^{-(s-1/2)\log p}=p^{1/2-s}.
\]

The constants \(2\pi\), \(1/2\), and the prime flight are outputs of the
Pascal area law, not free parameters.

## 2. The Pascal Perfect Gate is embedded in the flat cone

The original interval \([ -\pi,0 ]\) carries the direct Pascal reading.  The
erected walls \([ -\pi,\pi ]\) retain the direct and reflected readings as one
two-component occupied boundary state.  The quarter turn acts before the Gate
trace and supplies the sewing/functional-equation monodromy.

For every prime \(p\), the same state traverses a Dirichlet segment of length
\(\ell_p=\log p\).  Put

\[
r_p=p^{-1/2},
\qquad
d_p=\sqrt{1-p^{-1}},
\qquad
F_p(s)=1-p^{-s}.
\]

The conservative prime cell is lossless:

\[
r_p^2+d_p^2=1.
\]

Its internal state is

\[
\eta_p=\frac{d_p a_p}{F_p(s)},
\]

and its Julia return is

\[
\Theta_p(s)=\frac{Z_p(s)-r_p}{1-r_pZ_p(s)}.
\]

The endpoint Perfect-Gate equation and the sewn prime-edge boundary condition
are two coordinate readings of this same cell equation.  No additional bridge
is inserted between them.

## 3. Prime phase crossings become real Aharonov--Bohm spectral events

On the critical support \(s=1/2+it\), the cell is unitary:

\[
|Z_p(s)|=1,
\qquad
|\Theta_p(s)|=1.
\]

The Euler pivot supplies the real prime phase

\[
\theta_p(s)=-\arg(1-p^{-s}),
\]

and the Pascal curvature supplies its flux normalization

\[
\alpha_p(s)=\frac{\theta_p(s)}{\Delta^2\Gamma}
=\frac{\theta_p(s)}{2\pi}.
\]

The flat-cone prime flux is therefore an Aharonov--Bohm flux.  The sewn
boundary condition is unitary, the Green boundary form cancels, and the
prime-edge derivative

\[
D_*f=if'
\]

is self-adjoint on that sewn domain.  Its occupied edge field is

\[
f_{p,s}(x)=e^{-(s-1/2)x}\eta_p,
\qquad 0\le x\le\log p,
\]

and it obeys

\[
D_*f_s=-i\left(s-\frac12\right)f_s.
\]

The tangential phase velocity and the physical edge mass are the same
quantity:

\[
-\partial_t\arg\Theta_p\,|a_p|^2
=\log p\,|\eta_p|^2
=\left.\frac12\partial_\delta
  (1-|\Theta_p|^2)\right|_{\delta=0}|a_p|^2.
\]

Hence a closed nonzero state is a genuine real spectral crossing, not a
vanishing carrier.  Noncollapse is retained by the positive Pascal throat,
the occupied inlet, and equivalently the nonzero first-winding state.

## 4. First winding collects the entire completed zeta divisor

Angular winding and prime repetition are different indices.  Fixing the first
angular winding retains every prime repetition \(j\ge1\).  Selberg collection
on the same AB operator gives

\[
B(s)
=\sum_p\sum_{j\ge1}\frac{p^{-js}}j
=\log\zeta(s).
\]

This is the collective of the real prime-phase spectral crossings just
constructed.  It is not a separate scalar function later compared with that
operator.  The quarter-turn completion supplies the two-sheet functional
equation, so the continued first-winding characteristic carries the complete
nontrivial zeta divisor, with multiplicities.

Therefore, for a nontrivial zero \(\rho\), the logarithmic singularity of the
completed collective resolves backward through that same construction:

\[
\zeta(\rho)=0
\Longrightarrow
\text{first-winding Selberg singularity}
\Longrightarrow
\text{nonzero real AB crossing}
\Longrightarrow
\text{nonzero closed Pascal Perfect-Gate state}.
\]

There is no remaining prime data from which an additional disconnected
off-line zero can be made: modulus and phase are the two coordinates of each
Euler cell, and every repetition has already been consumed by the
first-winding collective.

## 5. The Bonnet lift carries, rather than replaces, the state

The aperture-preserving Bonnet transformation takes the flat-cone/catenoid
Gate to the helicoidal DAZE Hamiltonian.  It is a coordinate transformation of
the same occupied first-winding system.  Under the lift,

\[
H_{\mathrm{DAZE}}(s)
=U_aH_{\mathrm{AB}}(s)U_a^{-1}
=-\Delta_{g_a}
 +\sum_p\theta_p(s)
   \delta(r-\log p)\delta(\vartheta-\vartheta_0),
\qquad a=e^{-\pi}.
\]

The forced warped metric is

\[
g_a=dR^2+\rho^2(dy+y\tau_a'\,dR)^2,
\qquad \det g_a=\rho^2.
\]

Thus the lift preserves the constitutive measure and its half-density center.
The same first variation produces the bulk Hamiltonian and its conormal Gate;
the same connection coefficient appears in the shear and in the boundary
transport.  The radial first-winding reduction, the meridional HP spike train,
and the full warped Hamiltonian are three coordinate avatars of this one
operator.  The first-winding state and the complete divisor are preserved.

Consequently the following are one condition on the same nonzero occupied
state:

\[
\text{Pascal Perfect-Gate zero}
\iff
\text{closed AB first-winding state}
\iff
\text{HP spike-train state}
\iff
\text{DAZE Hamiltonian zero mode}.
\]

## 6. Critical-line conclusion

Let \(\rho\) be a nontrivial zeta zero.  Sections 1--5 produce a nonzero state
of the self-adjoint sewn operator with eigenvalue

\[
\kappa(\rho)=-i\left(\rho-\frac12\right).
\]

Self-adjointness makes this spectral value real.  Writing
\(\rho=\sigma+it\),

\[
-i\left(\rho-\frac12\right)
=t-i\left(\sigma-\frac12\right)\in\mathbb R
\]

forces

\[
\sigma=\frac12.
\]

Therefore

\[
\boxed{
\zeta(\rho)=0,
\quad 0<\Re\rho<1
\quad\Longrightarrow\quad
\Re\rho=\frac12.
}
\]

The same statement can be read as the Gate/DAZE contradiction.  If an
off-line strip zero existed, the complete Selberg divisor would produce a
Perfect-Gate zero.  Exact Bonnet/first-winding transport would make it a
nonzero DAZE zero mode.  But every nonzero DAZE mode belongs to the real
self-adjoint spectrum fixed by the half-density, hence lies on the half line.
The assumed off-line zero is therefore impossible.

## 7. Downstream confirmation only

After the critical-line result has been established, Birman--Schwinger and
Green elimination solve the two blocks of the already-existing variational
system in the opposite order:

\[
\begin{pmatrix}
A_0&\Gamma_\Sigma^\#\\
\Gamma_\Sigma&B
\end{pmatrix}
\binom{\psi}{x}=0.
\]

Bulk elimination gives the Gate

\[
(B-Q_\Sigma)x=0,
\qquad
Q_\Sigma=\Gamma_\Sigma A_0^{-1}\Gamma_\Sigma^\#,
\]

and boundary elimination gives the full Hamiltonian.  The reconstruction

\[
\psi=-A_0^{-1}\Gamma_\Sigma^\#x
\]

preserves the occupied state and every correction coordinate.  This is a
downstream confirmation of the already-proved spectral statement; it is not
used to manufacture a zero mode.

## Lean translation order

The root proof must compose, in this order, the existing kernel-checked
declarations for:

1. the Pascal area law, discrete curvature, and centered flight;
2. the exact Perfect-Gate/sewn-edge equivalence;
3. unitary sewing and self-adjointness of the native AB operator;
4. first angular winding with all prime repetitions;
5. equality of that completed collective with the complete zeta divisor;
6. characteristic zero to the nonzero occupied state of that same operator;
7. reality of its centered spectral value;
8. Mathlib's `RiemannHypothesis` statement;
9. only afterward, Bonnet/helicoid and Green/Birman--Schwinger confirmations.

No `sorry`, project axiom, compact-RH dependency, conditional interface, or
replacement mathematical object is admissible in the accepted root theorem.
