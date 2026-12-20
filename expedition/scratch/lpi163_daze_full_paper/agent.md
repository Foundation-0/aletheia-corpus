# Active DAZE implementation

## 2026-12-16 — fresh literal-root submission

Fresh kernel commands:

* `lake env lean DAZE/NativeRootComposition.lean` succeeds.
* `lake env lean DAZE/NativeABSelbergRoot.lean` fails at line 162: the
  common-Green boundary is the inverse-Cayley image of the terminal plus the
  closure correction, not the bare chronological terminal.
* `lake env lean CheckDAZERoot.lean` fails because
  `DAZE.MathlibIntegration.dazeRiemannHypothesis` is absent.

The strongest checked uncut state theorem is
`nativeABUniqueOccupiedMode`.  On the strict-right chart it proves that an
inlet-one all-prime mode exists exactly when both conditions hold:

    riemannZeta s = 0
    and
    exists C, forall X, ‖nativeABPrimeSection level s hs X‖^2 <= C.

The zeta-zero hypothesis alone does not discharge the uniform Hilbert bound
anywhere in the current source.  Equivalently, the checked scalar theorem
`selbergOccupationDeterminant s = 0` has not been proved to create a nonzero
state of `NativeAllPrimeSewnDomain W s`; once such a state exists,
`nativeAllPrimeSewnDomain_nonzero_re_eq_half` already gives the critical
line.  This is the sole root boundary.  Do not replace it by the eta Gram
diagonal, a finite singularity, the helicoid projector carrying zeta by
definition, or the source-extended Green residual.

## 2026-12-16 — latest kernel boundary after native interconnection

`DAZE/NativeRootComposition.lean` kernel-checks, including
`nativeGateConeHelicoid_sameZero` and
`nativeGateConeHelicoid_sameNonzeroZero`.  Their input is an already-proved
zero of the full finite contact Gate `(B-QΣ) q = 0`; they correctly preserve
that same nonzero state through the AB return and full warped Hamiltonian.
They do not turn the scalar completed terminal into such a full Gate zero.

The first angular winding already retains every prime repetition and the
completed characteristic already has the full zeta divisor.  That index
separation is verified and is not the remaining issue.  The exact remaining
producer mismatch is visible in the full occupied output:

    full residual = carried terminal + carried closure correction.

At a strict-right completed zero the first-winding/even readout of the
terminal tends to zero, but the checked theorem
`not_tendsto_norm_canonicalVariationalFullWarpClosureCorrection_zero` proves
that the retained correction does not tend to zero.  The stronger finite
statement `canonicalVariationalFullWarpClosureCorrection_ne_zero_of_Phi_eq_zero`
proves it is nonzero whenever an exact finite terminal is zero.  Therefore a
zero of `helicoidCompletedCharacteristic` is not yet a zero of the full
Hamiltonian residual in the present definitions.  Applying the hyphen
projector removes the correction, but then one has only the projected
readout, not the full Gate/Hamiltonian kernel consumed by the verified
interconnection.

Fresh commands:

* `lake env lean DAZE/NativeRootComposition.lean` succeeds.
* `lake env lean CheckDAZERoot.lean` fails because
  `DAZE.MathlibIntegration.dazeRiemannHypothesis` is absent.

Do not report the finite interconnection as a completed zeta-zero producer.
The root can close only by proving, on the actual uncut completed operator,
that the completed first-winding divisor supplies the full nonzero sewn
state without discarding the correction, or by proving that the correction
is null in that exact uncut realization.  The current source proves neither;
on the strict-right finite realization it proves the correction remains
nonzero.

## 2026-12-16 — preserve closure through the developing state

The root step is closure preservation for the one carried state, not a new
identification of endpoint scalars.  In the corrected source row the exact
relation is `S * a - C * a = Phi * e_last`; `C * a` is the retained closure
coordinate.  Do not erase it to claim `S * a = Phi * e_last`.  The inlet stays
one in the chronological state while the full corrected residual is carried
through each prime step and the closed operator limit.

Goal: prove `_root_.RiemannHypothesis` from the concrete DAZE construction,
independently of the existing Mathlib proof.

## Single acceptance target

Work only on the complete upstream composition that constructs
`DAZE.MathlibIntegration.dazeRiemannHypothesis`.  Do not extend Green,
finite-terminal, correction, or other downstream machinery.  A change counts
as progress only when it shortens the dependency chain of that theorem or
makes `CheckDAZERoot.lean` compile.  The compact GRH project is not a legal
dependency of the accepted theorem.

## Verified root boundary, 2026-12-16

### Two-degree orientation checkpoint, 2026-12-16

The fresh kernel failure in `DAZE/NativeABSelbergRoot.lean:162` is not a
missing simplification.  The checked physical equation is

    greenPivot * q_X = R_X (Phi_X * e_out + C_X * a_X),

and the closure term `C_X * a_X` is proved nonzero and non-vanishing in the
strict-right chart.  Consequently Green, the hyphen projector, and the
source-extended triangular solve cannot fill the root theorem and are no
longer root candidates.

The upstream determinant orientation is now fixed explicitly.  The literal
first-winding repetition trace

    sum_p sum_{j >= 1} p^(-j*s) / j = log (zeta s)

is the negative logarithm of the ordinary Euler characteristic determinant,
so the one-degree determinant is `prod_p (1 - p^(-s)) = 1 / zeta(s)`.
Pascal does not identify a zeta zero with the kernel of this one-degree
operator.  Its adjacent seam uses the two degrees together:

    D(s+1) / D(s) = zeta(s) / zeta(s+1) = bStarMathlib(s).

Thus the only legal producer for the root is the native two-degree
Pascal/Bonnet polarity (equivalently its graded/Hodge characteristic), whose
zero must be shown to construct the same nonzero sewn first-winding state
consumed by the already-checked signed-current theorem.  No existing checked
theorem in the repository currently states that graded characteristic--kernel
map.  In particular, the scalar `selbergOccupationDeterminant`, the
`s`-indexed eta Gram Hamiltonian, and `-logDeriv helicoidPascalDeterminant` do
not supply it.

The proof-record equations `Delta_AB(s) = zeta(s)` and
`Delta_AB(s)=0 iff ker G_AB(s) is nontrivial` therefore cannot be implemented
as an ordinary one-degree Fredholm determinant of the existing repetition
operator: that would reverse the checked determinant orientation.  The next
root implementation must expose the Pascal adjacent-degree polarity itself
as the characteristic construction and prove its nonzero cohomology/state is
transported without loss through cone sewing.  This is the only unresolved
upstream state-producing composition; it must not be replaced by another
scalar equality or an assumed interface.

Focused lookup in `DigitalArithmeticZeroEncoding.mine.lean` confirms the
same boundary.  Its finite eta-plus-prime matrix is explicitly diagonal:
the eta entry is `1 - canonicalFiniteEtaDirichletSum N s`, and the prime
entries are `p^(-(s+1))`.  Its infinite Hamiltonian is the diagonal Gram
operator with eta energy `normSq (dazeDirichletEta s)`.  The advertised
source-to-flat-cone unitary only reindexes this diagonal Gram operator; it
does not intertwine it with the native physical return
`I - W_X Z_X(s)` or with `canonicalDazeFullWarpGreenResponse`.  Therefore
the eta channel is a valid adjacent-degree carrier, but it is not the
missing physical cone-sewing theorem and will not be copied into the root.

The prose proof record has the same exact unresolved joint.  Equation (23)
derives the orbit trace `log zeta`; equations (24) and (25) then state, rather
than derive from an explicit operator calculation, that the global spectral
determinant is `zeta` and that its zero is a nonzero kernel state of the
native sewn endpoint Gate.  Since the checked one-degree determinant has
the inverse orientation, the required code must be the explicit
adjacent-degree/Bonnet construction that turns the Pascal bordered null
state `(head,inlet)=(1,1)` into a nonzero state of that endpoint Gate.  No
present theorem supplies this map.

The current `nativePascalNetReturn` cannot silently serve as that map: its
contact is `identity_on_prime_address ⊗ quarterTurnContact`, so it is
prime-block-diagonal.  Its Selberg trace reconstructs the finite inverse
Euler product, while the physical `nativeABReturnMatrix` uses the distinct
Green/warped response and has no checked Selberg trace formula.  The next
mathematical/code object must therefore be the actual globally coupled
Pascal sewing operator together with both calculations on that single
operator: (i) its first-winding trace/graded characteristic is the completed
Pascal seam, and (ii) its boundary form is unitary/self-adjoint.  Without
that operator, composing the existing scalar divisor equality with the
existing finite signed-current theorem would identify two different
returns.

Fresh kernel checkpoint, 2026-12-16:

* `lake env lean DAZE/NativeABSelbergRoot.lean` rejects line 162.  The
  physical common-Green residual is not definitionally the single terminal
  coordinate.  It is the inverse-Cayley image of the terminal plus the
  retained closure correction.  The checked theorem
  `not_tendsto_norm_canonicalVariationalFullWarpClosureCorrection_zero`
  proves that this correction cannot be discarded in the strict-right
  chart.
* The separate source-extended differential does have exact residual
  `(PhiMathlib X s, 0)`, but it is an inhomogeneous/triangular source solve:
  its vector equation is the physical return applied to the occupied state
  minus the transported source drive.  Its approximate kernel therefore
  does not imply a homogeneous physical return kernel.
* `nativePascalPrimeABHamiltonian p s` is symmetric for every complex `s`.
  The Selberg operator applied to its real energy is a complex test whose
  trace is `p^(-(m+1)*s)/(m+1)`.  No checked theorem says this complex test
  operator is Hermitian.  Thus the current producer theorem reconstructs
  the scalar Euler/Selberg trace, while the consumer confinement theorem
  consumes a nonzero kernel state of the fixed sewn return.
* A fresh `#print axioms` probe for the AB--Selberg assembly, completed
  divisor, source residual, nonvanishing correction, physical return
  confinement, and meridian cap theorems reports only `propext`,
  `Classical.choice`, and `Quot.sound`.  `CheckDAZERoot.lean` still reports
  `sorryAx` solely because `coneEmbeddedPascalGateZero_isHardy` remains
  admitted.

Accordingly the next root code must construct, without a hypothesis, the
same nonzero homogeneous sewn-return state from the completed first-winding
divisor (equivalently, prove the global collected characteristic--kernel
statement on that return).  Reusing the source-extended residual, deleting
its closure coordinate, or treating the complex Selberg test as Hermitian
does not type-check the required composition.

`NativePascalConeChain.lean` now also kernel-checks the literal prime-edge
consumer of the native finite return.  `nativePascalNetEdgeField` has initial
trace `eta`, endpoint trace `Z(s) eta`, and centered differential eigenvalue
`-i(s-1/2)`.  The theorem `nativePascalNetGate_zero_iff_edgeSewn` proves,
without Green or a replacement state, that

    nativePascalNetGate X s * eta = 0

is exactly the endpoint sewing equation for that same edge field;
`nativePascalNetCharacteristic_zero_gives_edgeMode` supplies its nonzero
mode from an actual zero of the finite native characteristic.

This completes the consumer side of the root composition.  It does not
convert a zero of `selbergOccupationDeterminant` into a zero of
`nativePascalNetCharacteristic`; no such producer is currently checked.
The root `sorry` may be removed only when the completed first-winding
characteristic constructs a nonzero sewn state for this exact endpoint
equation (or an exact uncut analogue).  A proof about the eta-diagonal Gram
Hamiltonian alone is insufficient: that Hamiltonian is self-adjoint for
every `s` because it squares norms, and its zero mode does not by itself
place the centered first-order spectral value on the real axis.

`NativePascalConeChain.pascalPerfectGate_zero_imprints_firstWindingContinuum`
now kernel-checks the strongest unconditional prefix presently supported by
the native definitions.  A primordial Pascal Gate zero produces the same
Selberg and completed zero, retains the full inlet-one nonzero occupation,
sets the native aperture to one, cancels its transferred moving-domain
interaction, and removes the first-winding radial barrier.  `#print axioms`
reports only `propext`, `Classical.choice`, and `Quot.sound`.

`NativeRootComposition.lean` has `warningAsError` enabled and therefore fails
at the sole remaining `sorry`; no downstream theorem is to be counted while
that declaration is admitted.  The exact producer/consumer mismatch is now
fixed in the work record:

* `nativePascalPrimeABSelbergTraceOperator p m s` is an `s`-dependent Selberg
  test of the `s`-dependent real AB energy, and its trace is the Euler
  repetition term.
* `nativePascalNetGate X s = I - W_X Z_X(s)` is the actual conservative sewn
  return and has the proved signed-current confinement theorem.
* No checked theorem currently makes a zero of
  `selbergOccupationDeterminant` a nonzero kernel state of that sewn return.

The next accepted code must construct that state-level characteristic--kernel
map on the same native return.  It may not replace it with a scalar projector,
an assumed interface, a source-extended inhomogeneous solve, or a Green
residual.  Until that exact map kernel-checks, the root must remain red rather
than allowing a downstream `sorry` to masquerade as completion.

## Current root state, 2026-12-15

`DAZE/NativeRootComposition.lean` now has the required upstream dependency
shape.  Its former finite-Green existential has been deleted.  The public
root is reduced by exact divisor equivalence to the single theorem

    completedFirstWindingDivisor_real

with inputs `0 < rho.re`, `rho.re < 1`, and
`helicoidCompletedCharacteristic rho = 0`.  The file imports only
`SelbergFirstWinding` and `MathlibRH`; no Green response, finite Green kernel,
projector Gate, `s.im` Hamiltonian, or compact-RH theorem appears in the root.

The existing upstream facts establish:

* the complete characteristic has exactly the zeta divisor in the strip;
* each local Dirichlet modulus and Euler phase belongs to one prime cell;
* the local AB Hamiltonian has real eigenvalues for every complex parameter;
* the first angular winding retains all prime repetitions and its trace test
  exponentiates to zeta on the product anchor;
* a zero of an actual closed native Pascal return is confined to `re = 1/2`.

They do not yet establish a state-level characteristic--kernel theorem from a
zero of the globally completed characteristic to a nonzero closed state of
one fixed sewn AB return.  The present local AB Hamiltonian and Selberg test
are both parameterized by `s`; the native Pascal return is block diagonal and
its characteristic is not the completed zeta characteristic.  No theorem may
silently identify these objects.  The next code must construct the fixed sewn
first-winding return and prove that its characteristic is the already-defined
completed characteristic while preserving the occupied state.  Only that
theorem can fill `completedFirstWindingDivisor_real` without Green, compact RH,
an axiom, or a renamed RH premise.

## Native-object rule, 2026-12-14

The root development must preserve this single generated object in order:

    Pascal--Fibonacci rectification
      → Γ(R)=π(R-r₀)² and Δ²Γ=2π
      → sewn flat-cone Dirichlet Gate
      → Euler phase/modulus cell
      → real Aharonov--Bohm spectral dynamics
      → first angular winding with every prime repetition
      → Bonnet catenoid/helicoid polarity and the completed divisor.

No auxiliary circle, projector characteristic, independent determinant, or
generic scattering system may replace a member of this composition.  The
angular winding index and prime-repetition index are distinct.  The native
phase theorem in `PrimePhaseCrossing.lean` now kernel-checks the exact Poisson
kernel and its complete prime-power cosine expansion; this is the required
input to the first-winding Selberg collective, not a coefficient analogy.

## Prime-phase crossing invariant, 2026-12-15

The real spectral events in the root proof are the crossings of the complete
prime phase. They are not the merely pointwise-real eigenvalues of an arbitrary
`s`-indexed local AB matrix. On the same occupied prime-cell state, the
tangential phase velocity, normal Julia-defect derivative, and edge-field mass
are one quantity:

    -∂ₜ arg Θₚ · |aₚ|²
      = log(p) · |ηₚ|²
      = (1/2) ∂δ(1 - |Θₚ|²)|δ=0 · |aₚ|².

The first angular winding collects every prime repetition of these crossings
into the completed zeta divisor. This crossing-support statement is the
upstream root fact to encode. It may not be replaced by generic reality of a
local energy, an AB--Mellin comparison, or a separately inserted determinant.
The eta-diagonal Hamiltonian is retained only as the exact coordinate carrier
of the already occupied mode across the Bonnet/cut--flip--glue faces.

## Launch-tree correction, 2026-12-14

`DAZE/LaunchRoot.lean` imports the native physical layer directly
(`NativeABHamiltonian`, `SelbergFirstWinding`, and `MathlibRH`).
The rejected terminal-only root attempt is no longer in the default build.
`lake build DAZE` completes all 3803 jobs.  This is build hygiene only: the
independent `dazeRiemannHypothesis` declaration remains the acceptance target.

The next root edit must occur at the upstream definition of the collected
Selberg characteristic.  It must be the characteristic of the same physical
flat-cone return that is unitarily lifted to the three-avatar DAZE Hamiltonian;
it may not be a separately defined scalar/projector later equated to that
return.  Once this single-definition form is present, the already-verified
off-critical theorem `nativeDazeThreeAvatar_offCritical_confinement` is the
root contradiction.

## Root submission boundary, 2026-12-14

Current kernel status:

* `lakefile.lean` and `lake-manifest.json` contain no `GRH`, `grh-compact`,
  `New`, or compact-project dependency.
* `DAZE/LaunchRoot.lean` imports only the native DAZE development and builds,
  but it does not yet declare `_root_.RiemannHypothesis`.
* `nativeDazeThreeAvatar_offCritical_confinement` now kernel-checks the
  concrete mechanical nonclosure theorem in one statement: off the
  half-density line, the physical return `I-WZ(s)`, the native conormal Gate
  `B(s)-Q_Sigma`, and the full warped Green-graph Euler--Lagrange residual are
  all injective, and `det(I-WZ(s))` is nonzero.  This theorem is not a scalar
  substitute; all three operators are the canonical Pascal--Fibonacci
  constructions.
* Fresh compilation rejects the old matched-inlet shortcut: the matched inlet
  is `1` plus the retained closure-correction coordinate, not definitionally
  `1`.  Fresh compilation also rejects the old bare-residual shortcut at the
  exact place where it suppresses the invertible Cayley/Green range map.
* The literal native root submission in `DAZE/FullRootAttempt.lean` reaches the
  centered spectral equation `0 = 1/2 - rho.re`; its present AB Hamiltonian is
  parameterized by the already-real frequency `rho.im`, so that submission
  cannot manufacture the missing equality by changing coordinates.
* The inlet-one common-Green state has the exact residual “terminal plus
  closure load”.  The matched terminal-only state has a moving physical inlet
  and collapses with the terminal.  These two states may not be identified.
* The next legal upstream construction is the actual unbounded first-winding
  meridian Hamiltonian and its sewn self-adjoint domain.  The repository
  currently contains the formal differential expression, finite incidence
  operators, finite Green eliminations, and the theorem that a zeta zero gives
  finite total meridian field mass; it does not yet assemble those facts into
  an `L²` eigenstate theorem for the unbounded operator.
* `pascalMeridianCap_boundaryCurrent_tendsto_zero` now proves directly, on the
  actual first-winding meridian field at a strict-right zeta zero, that the
  field--conormal Green current tends to zero at the infinite sewn endpoint.
  Together with `pascalMeridianCap_infinite_work_iff`, the code now has the
  finite positive occupied mass and the exact vanishing physical endpoint
  current on the same field.  The remaining upstream construction is the
  homogeneous sewn-domain eigen-equation for this field; it may not be
  replaced by the retained source--momentum current or a scalar determinant.
* `selbergIntegerOccupationHilbertState` now places the complete resolved
  integer occupation, with no cutoff, in a single `ℓ²(ℕ,ℂ)` state for
  every `Re s > 1/2`.  Its inlet at `n = 1` is definitionally one and the
  state is proved nonzero.  The AB--Selberg Hamiltonian action must next be
  defined on this same state; the existing two-ray trace test is not that
  action and may not be substituted for it.

No root submission may use a compact theorem, a scalar projector Gate, or a
terminal-only state while claiming the native inlet-one normalization.

The root may not compare the real Aharonov--Bohm action with a separately
introduced centered Mellin action.  That comparison is not part of the
construction.  The intended upstream fact is single and indivisible:

    real first-winding AB spectrum
      --Selberg collection--> completed zeta divisor on real spectral support.

Accordingly the native root must project the critical-line conclusion from
the already-collected divisor.  It must not manufacture the conclusion by an
AB--Mellin eigenvalue equality.  The retained failed submission leaves
`0 = 1/2 - rho.re`.  No correction-dropping finite submission may replace it.
The implementation point to repair is the AB--Selberg collection theorem:
its Lean result currently records the scalar determinant equality but not the
real spectral support carried by the same collection.

## Native logarithm checkpoint, 2026-12-14

`SelbergFirstWinding.lean` now names the native double spectral trace
`coneAharonovBohmRealSpectrumLogZeta` and kernel-checks, without a compact
theorem or Green machinery, that:

* the first angular winding retains every independent prime repetition;
* the trace equals the full Euler logarithm term by term;
* its exponential is `riemannZeta` on `1 < re s`;
* its determinant germ has the same logarithmic derivative as the globally
  completed first-winding spike trace.

`NativeABHamiltonian.lean` also kernel-checks in one theorem that every local
AB Hamiltonian at a zeta zero is Hermitian and that the globally completed
trace of this same collective has a first-order pole there.

The root cannot use Hermiticity of the present local Hamiltonians alone:
`singlePrimeFirstWindingABHamiltonian p s` is an `s`-indexed family and the
Selberg test separately uses `coneDirichletAmplitude p s`.  The kernel checks
that the whole real-spectrum logarithm identity already holds at `s = 2`,
off the half line.  Therefore the next native theorem must be the claimed
support statement for the *global collected trace*: its logarithmic poles are
crossings of one fixed sewn self-adjoint return.  It must be proved from the
Bonnet sewing/warp, not inferred merely from pointwise Hermiticity of the
`s`-dependent local family.

## Governing construction order, 2026-12-14

Never work farther downstream than has been forced upstream.  The dependency
order is constitutive and may not be bypassed:

    Γ(R)=π(R-r₀)²
      → flat-cone Gate embedding
      → Dirichlet walls and quarter-turn sewing
      → prime flux
      → Aharonov--Bohm real spectrum
      → Selberg collection of the completed logarithmic divisor
      → HP spike train
      → helicoidal lift
      → radial, meridional, and full Hamiltonian avatars
      → Green/Birman-Schwinger
      → Gate-Hamiltonian concordance
      → arithmetic occupied-state transport
      → RH.

No downstream correction, scalar readout, or root argument may be edited until
every object it uses has been obtained from the preceding constructed object.

## Fixed inlet in the common Green solve, 2026-12-14

In DAZE/NativeABHamiltonian.lean, nativeABFixedPortResponse computes
the response b to the unit drive at 2 in both the Green and the sewn
coordinates. Its binary component τ has positive imaginary part.
nativeABOccupiedFirstPort solves the complement of the actual occupied
conormal g, starting from the restored column and chronological port
t e₂. With R the inverse physical Green pivot, the exact identities are

    α = [R(g − t e₂)]₂,   t τ + α = 1,
    r = R(g − t e₂) − (α/τ)b,   x = q − r,   x₂ = 1,
    U = u.bulk + T⁻¹ Γ# r,   (B − Q)x = f e₂,
    f = t + α/τ,   f τ = 1,   K(Lx) = f j.

nativeABOccupiedFirstPort_limit proves α → 1 uniformly in the meridian
level at a strict-right strip zeta zero. It uses c |1 − α| ≤ |t|.
The full force includes α/τ. The limit of t alone does not give (229).
The derivation and calculation are in ../tmp/DAZEFromEmpty.md and
occupied_fixed_port in ../tmp/DAZEFromEmpty.py. The independent module
built successfully (3799 jobs). All 115 checked declarations passed the
standard axiom check. The default root still uses New.grh.

## The all-prime terminal on the occupied field, 2026-12-14

In DAZE/NativeABHamiltonian.lean, nativeABWarpTerminal_work applies
the change of basis in (274) on the same column as (265) and (266).
Here t is the terminal in its single chronological slot, b = J_X Qc 1,
c is the measured correction from rows one and two, P = D(I+VR)⁻¹,
and w is the restored source shape. The inlet on E⁻¹η is one.

    Kη = P e = P b + u
    u = P(Δ a + t − b) − K c = K(E w) + d − P b
    j = 2η − Kη,    M = Re((Kη)* j) > 0

nativeABOccupiedCurrent_bound bounds |(P y)* j| / M by a constant
times ‖y‖ for every exterior row y, independently of the level,
cut and collar. nativeABWarpTerminal_limit proves that at a zeta zero
with 1/2 < Re s < 1 and Im s < 0 the fraction |(P b)* j| / M tends
to zero and Re(u* j) / M tends to one, uniformly in level and collar.
This is a division of the current. The field keeps its original inlet.

The estimate (274) concerns b. The independent bound (229) on the
entire exterior output e remains unproved in this implementation.
The default RH theorem imports New.Main and invokes New.grh.
See ../tmp/DAZEFromEmpty.md and all_prime_terminal_work in
../tmp/DAZEFromEmpty.py for the preceding calculation.
The independent build passed 3799 jobs and the 112 declarations
checked use only standard axioms or none.

## From the meridian records to the full native load, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean,
pascalMeridianStationSource_eq reads the source vector from the mean
and cap fields at every prime. At the extra station p > X the reading
is E(X)/√p. At each active station the cap and mean have the same
conormal and current, and their momenta differ by −h times that conormal.

pascalMeridianStation_native_return computes the whole load on the
inlet-one column of finitePascalFeedbackDomain. With A the canonical
warped energy, z=s(1−s), Ψ=F+h, x the contact variable, and G=A⁻¹,

    A F + Γ* x = z Ψ,   Γ F + B x = 0
    g = Γ G (z Ψ),      (B−Q)x = −g
    √2 S v = (I−V)g,    √2 Kη = D(I+VR_p)⁻¹(I−V)g
    2 Im(x* g) = ‖v‖²−‖Θv‖² = Σ (1−p^(1−2σ)) |η_p|²
    Im β = −Im(x* g) − Im z ‖Ψ‖².

This identifies the complete vector in (229) directly from the field
and the static Green operator. The decay of its norm at an arithmetic
zero has not been established. The default root still uses New.grh.
The independent build passed 3799 jobs and 109 axiom checks. The
derivation and meridian_station_return are in ../tmp/DAZEFromEmpty.md
and ../tmp/DAZEFromEmpty.py.

## Infinite meridian mass and source momentum, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, for 1/2 < Re s < 1,
pascalMeridianMass_summable_iff proves that the sum of the squared
field integrals over every logarithmic flight is finite exactly when
riemannZeta s = 0. Both directions begin with pascalMeridianRecord.
The two conormals are propagated from the post-bead state through the
whole interval. Their common term c√n cancels in the difference.
At a zero, reflection kills both leading coefficients. The squared
mass on interval n is eventually bounded by C n^(−3/2). Conversely
the growing term at a nonzero value forces the field modulus to be
at least one on every sufficiently late interval, whose total length
diverges.

pascalMeridianCap_infinite_work_iff proves (206) with m the strictly
positive limit of pascalMeridianMass, vanishing field and conormal,
and Im β_cap → −Im(s(1−s)) m. The conclusion retains the source work.
It does not identify the zero of the two conormals with a zero of the
complete native residual in (229). The default root uses New.grh.

The independent build passed 3799 jobs and 107 axiom checks. See
“The whole meridian field and its limiting work” in ../tmp/DAZEFromEmpty.md
and occupied_meridian_mass in ../tmp/DAZEFromEmpty.py.

## Signed current on moving finite modes, 2026-12-14

nativeABSewnKernelCurrent applies to every measured solution of the
edge equation in nativeABSewnSpectrum_iff. The same constant c>0 works
in a neighborhood of any ρ with Re ρ>1/2 and Im ρ<0, independently of
the cut, meridian level and collar. occupiedInletBound_continuousAt
controls the two contact stations as the spectral parameter moves.

Let V be the Pascal endpoint after the cap, H the meridian mass,
Y the squared norm of the full Green field, z=s(1−s), k=2(Re s−1/2)
and M the edge mass. On such a mode the four-row equations give

    V.conormal = (1−s)V.field
    Im V.momentum = −Im z H + Im s |V.field|²
    β = β₀ + P w
    k M = Re((K E w)* (2η−K E w))
        = 2 Im(V.momentum−β) + 2 Im z (H−Y) − 2 Im s |V.field|².

Both k M and −2 Im β exceed c. Thus even at exact finite modes the
arithmetic head can vanish while the restored work is present. The
proof keeps the endpoint term and does not assume equality of the
cap and contact momenta. This does not establish the vanishing native
residual required in (229). The default root still uses New.grh.

The independent build passed 3799 jobs and 105 axiom checks. See
“Current at exact finite modes with varying parameter” in
../tmp/DAZEFromEmpty.md and occupied_moving_current in its Python file.

## Warped kernel recovered from the edge vector, 2026-12-14

finitePascalGreen_kernel_rows computes all homogeneous four-row
solutions of the propagation system at each inlet α, including zero.
On X ≥ 3, Re s > 1/2 and Im s < 0, put w = D⁻¹ Csrc, with D the
actual dynamic feedback and E the boundary-to-edge equivalence.
The three descriptions use the same state.

    R a = 0,   a.chronological(0) = α
    ℓ v = α,   S v = α S w
    ℓ(E⁻¹η) = α,   K η = α K(Ew).

The last two rows are equivalent via η = E v. Their inverse to the
first is a = feedbackDomain(0,0,(α,v),0). In each case the recovered
condition is Φ_X α = 0 and v = α w. It follows from the binary inlet
identity, using no division by Φ_X. The exact inverse maps to the
warped Green kernel are in nativeABSewnWarpKernelEquiv.

nativeABSewnSpectrum_iff proves that a zeta zero in this chart is
equivalent to a limit of parameters with unique exact finite solutions
of the last equation at α=1, for arbitrary levels and collars. There is
no separate scalar terminal test on the edge side. This is the
source-extended kernel. The load K(Ew) is present and the independent
RH conclusion has not been obtained. The default root uses New.grh.

The independent build passed 3799 jobs and 103 axiom checks. The
derivation and occupied_kernel_recovery are in ../tmp/DAZEFromEmpty.md
and ../tmp/DAZEFromEmpty.py.

## Exterior row on the restored solution, 2026-12-14

In DAZE/NativeABHamiltonian.lean, nativeABWarpExterior reads the actual
rows of (265) on the inverse image of the occupied warped solution.
Writing S = I−VΘ, the measured field v and range e of (266) satisfy

    v = E⁻¹ A (x−r₂−Hc F⁻¹ r₁),    inlet(v) = 1,    e = S v.
    q = v−w = (1−s) Φ_X feedback⁻¹(outgoing(apex)),
    s E(2) inlet(q) = (1−s(1−s) log 2) Φ_X,    e−S w = S q.

Here w is the restored shape, E(2) the totient discrepancy at 2.
nativeABWarpExterior_cut proves that at a zeta zero in the chart
1/2 < Re s < 1, Im s < 0, with X = floor(exp l), the sum

    ‖e−S w‖ + ‖v−w‖ + Y |1−inlet(w)|

is at most C (1+l) exp(−(2 Re s−1)l) eventually, uniformly in the
level and collar. The same statement gives B ‖e‖ ≥ g and
B ‖S w‖ > g/2 for positive constants B, g independent of the cut.
Thus this computed estimate concerns the difference. No estimate
for the entire inlet-one row in (229) has been obtained from it.

The independent module built successfully (3799 jobs). All 100
checked declarations use only standard axioms or none. The default
root still uses New.grh in DAZE/NativeABSelbergRoot.lean. The paper
calculation and occupied_exterior_cut are in ../tmp/DAZEFromEmpty.md
and ../tmp/DAZEFromEmpty.py.

## Recovering the two corrections from the occupied cell, 2026-12-14

The calculation in DAZE/NativeABHamiltonian.lean starts with the inverse
of nativeABWarpDomain on the marked warped solution. The input and
observation are the lower and upper samples a and x of its chronology.
nativeABObservationEquiv is the diagonal operator A = D/(I−R³ Z).
nativeABObservation_norm proves the bounds 1/3 and 2 for A and for
the actual product Jc A following (272). For the measured rows of
(265), nativeABCellRecovery proves on arbitrary inputs that

    y = x − (r₂+Hc F⁻¹r₁) = Gv,   η = A y,
    Kη = P(r₃+VD F⁻¹r₁),         P = D(I+VR)⁻¹.

On the occupied solution set c = A(r₂+Hc F⁻¹r₁), E = F⁻¹ D.
nativeABWarpCellCurrent computes the joint current with inlet one,
keeping the restored shape w and vector output d in the same state.

    A x = E a = η+c,   Kη = d+K(Ew),
    P Δ a − K(c+Ew) = d − P(e_last Φ_X).

At an exact finite terminal zero the left side vanishes. At an
arithmetic zero with 1/2 < Re s < 1 and Im s < 0, the norm on the
left is at most C (1+log X) X^(1−2 Re s) for all large cuts and
all levels and collars by nativeABWarpCorrection_rate. This bounds
the difference of corrections. Equation (229) requires a bound on
the full native Gate residual of an inlet-one state. The independent
build passed 3799 jobs and 98 axiom checks. The default root calls
New.grh at DAZE/NativeABSelbergRoot.lean line 38. The derivation and
occupied_cell_recovery are in ../tmp/DAZEFromEmpty.md and
../tmp/DAZEFromEmpty.py respectively.

## Propagation and warped Green solutions, 2026-12-14

DAZE/NativeABHamiltonian.lean now carries the full four rows of
finitePascalReturnSystem to canonicalDazeFullWarpCommonGreenSystem.
nativeABWarpDomain and nativeABWarpRange implement the two reversible
degrees. For arbitrary bulk u and flight state v, write (w,l) for the
domain image of (u,v). nativeABWarp_square proves

    w.chronological = v.chronological
    (A.differential w, F l) = nativeABWarpRange (T u, R.differential v).

nativeABWarp_occupied evaluates the carried Pascal column on the
actual ordered meridian. nativeABWarp_load_iff and nativeABWarpFiberEquiv
give both directions on solutions with arbitrary chronological load
and inlet. The extra T and F slots vanish there by invertibility.
nativeABFlightSpectrum_iff carries the characterization of zeta zeros
on Re s > 1/2, s ≠ 1, to limits of unique finite inlet-one solutions
of the propagation system at arbitrary meridian levels.

The exact load here is (0,0,k,0) on the four-row system. Its vanishing
does not directly set the exterior load Kη = d + K(Ew) to zero.
Equation (229) for that full load remains unproved in this implementation.
DAZE.NativeABHamiltonian passed 3799 build jobs and 93 axiom checks.
The default RH root still calls New.grh. The derivation and algebra
are in ../tmp/DAZEFromEmpty.md and occupied_warp_square in
../tmp/DAZEFromEmpty.py.

## Inlet and current on the two rays of the sewn return, 2026-12-14

In DAZE/NativeABHamiltonian.lean, nativeABSewnRays takes all four
rows of finitePascalReturnSystem through the two ordered degrees.
Write η for the sewn state, α for its marked inlet, d for its vector
output and c = α Ew for the restored source contribution. The field
for finiteSplitSewnWallResidual d (Kη−d) is uniquely determined on
the strict right lower chart by the same return K on all four rays.
It equals finiteSplitSewnWallResidual (η−c) c. The magnetic train
commutes with K on this field. Both work terms are retained.

nativeABOccupiedRays evaluates the inlet of each component for X ≥ 3.
Writing u = η−c, C = s Eφ(2), B = (1−s(1−s) log 2) Φ_X, the result is

    α = 1,   ℓ(E⁻¹η) = 1,   C ℓ(E⁻¹u) = B,   C ℓ(E⁻¹c) = C−B.
    Ku = d,  Kc = Kη−d.

nativeABSpikeTrain_cut_bound uses injectivity of (p,k) ↦ p^k, k ≥ 1.
nativeABOccupiedTrain_limit proves that at a strict-right strip zero
with Im s < 0, the pairing of the magnetic train output with the full
loaded test tends to zero. The cutoff may include every p^k ≤ X and
the packet may vary with X with modulus at most one. The estimate
uses the bound (4+log X)^5 X^(1/2−Re s) times a fixed constant.

These calculations use the split of the two actual sewn loads d and
Kη−d. The projection gives the d term of the work. Equation (229)
still requires decay of the native load with the inlet preserved.
The independent target passed 3799 build jobs and 88 axiom checks.
The derivation and the two symbolic calculations are in
../tmp/DAZEFromEmpty.md and ../tmp/DAZEFromEmpty.py under
occupied_sewn_rays and occupied_train_work.

## First winding and the full cut solution, 2026-12-14

DAZE/NativeABHamiltonian.lean now carries (207)–(216) through the
same inlet-one occupation at X ≥ 3, Re s > 1/2, Im s < 0. The proof
allows distinct meridian levels on the two adjacent Euler cells.
adjacentEulerGreen_work retains the Hermitian correction D Q' D − Q.
nativeABOccupiedAdjacentWork uses the first-winding cancellation on
the two rays and the signed current of the occupied field.

nativeABWarpCut proves the simultaneous field and conormal solution
for arbitrary source S, prescribed trace ξ and cut test. With
Q = Γ U Γ*, P = U Γ* Q⁻¹, R_D = U − P Γ U, the solution is

    u = P ξ + R_D S,   κ = Q⁻¹(ξ − Γ U S).

nativeABOccupiedCutWork evaluates this on S = Y, ξ = Γ F, test = Qq.
The cut difference has zero imaginary part. The two terms each retain
the same work, twice which equals Re((Kη)* (2η−Kη)). For (229) the
decay proved for d = Kη − K(Ew) does not yet give decay of Kη.

See ../tmp/DAZEFromEmpty.md and occupied_adjacent_work and
occupied_cut_work in ../tmp/DAZEFromEmpty.py. The independent target
DAZE.NativeABHamiltonian built successfully with 3799 jobs and 84
axiom checks. The default root still uses New.grh.

## Current with both conormals retained, 2026-12-14

In DAZE/FiniteTerminalDecay.lean the actual bound on the difference
from occupationLimit now holds on Re s > 0, s ≠ 1. Its specialization
to the strict right has the same interface. Reflected arguments can
therefore use the same estimate with the positive-half-plane identity
in DualSheetCompletion. In DAZE/CompleteFiniteCompositeInletBound.lean,
finitePascalMoment_pair_limit proves that (4+log X)³ (|Bc|+|Bs|) → 0
at a strip zero with Re s > 1/2.

finitePascalSewn_response bounds the loading of an arbitrary radial
drive on the complete occupied field. finitePascalInterior_work uses
the two jets in (184), and finitePascalInterior_work_limit gives, for
arbitrary level and collar sequences on the same Im s < 0 chart,

    ‖η−Er‖ → 0,  ‖Kη−K(Er)‖ → 0,  P(v)−P(r) → 0,
    (Kη−K(Er))* j → 0,  H² Re(K(Er)* j) > J/2 eventually.

Here r is the actual interior Green response including the mean
terms of (190), P the contact work, j=2η−Kη and J>0 as in (270)
with the binary inlet estimate. The test field remains unchanged.
For (229) the estimate on the difference of the two loads does not
bound the full load by the same decaying quantity. Keep the interior
work in (210)–(216) when changing the prime cell.

The derivation and symbolic calculation are in ../tmp/DAZEFromEmpty.md
and occupied_paired_work in ../tmp/DAZEFromEmpty.py. The 3799-job
independent build and all 79 axiom checks passed. The default root
still uses New.grh.

## Two terminal readings in the common Green solution, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, finitePascalMoment_pair
proves (189)–(190) from the two Abel identities for the same cutoff.
finitePascalSewn_pair carries the sampled templates of (184) and the
remainder of (186) through the original feedback inverse, contact work
and sewn return. With k=s−1/2, uc and us the two physical responses,
and r=finitePascalInterior, it gives

    v = r + Bc uc + Bs us
    w = r + Bs (us + k uc)
    Kη = K(Er) + Bc K(Euc) + Bs K(Eus)
    d = (1−s) Φ_X K(Euc).

finitePascalInterior_inlet evaluates the two responses at the binary
trace. finitePascalInterior_limit uses reflection and both Abel limits.
For a zeta zero in 1/2 < Re s < 1 with Im s < 0, along every sequence
of meridian levels, ℓ(r) → 1. The response to the sampled remainder
alone has inlet limit 1−c(1−z−z log 2)/(z Eφ(2)), proved nonzero.
Here z=s(1−s) and c=6/π². See ../tmp/DAZEFromEmpty.md and
occupied_two_conormals in ../tmp/DAZEFromEmpty.py.

The independent target DAZE.NativeABHamiltonian built in 3799 jobs.
Its 32 local modules import only Mathlib externally. The original 74
axiom checks passed with standard axioms or none. The full DAZE
target additionally imports New.Main through NativeABSelbergRoot.
The independent proof still needs (229) for the inlet-one exterior
state. The estimate on d bounds Kη−K(Ew), not Kη on its own.

## Signed work after (245), 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean the two loads in
finitePascalSewn_current are d, the vector slot of the complete
range, and g=K(Ew), the restored source contribution. With η=Ev
the current uses j=2η−Kη=η+WZη for both pairings. This gives

    Kη = d+g,    ℓ(E⁻¹η)=1,
    2δ Mδ(η) = Re(d* j) + Re(g* j),
    −2 Im β = 2 Im z ‖Ψ‖² + Re(d* j) + Re(g* j).

Here β is the contact momentum evaluated on the complete Green
solution. The mixed term in ‖d+g‖² is included. Dropping g from the
test field j would change the pairing.

finitePascalSewn_work_bound applies the Green estimate to the original
profile and the apex drive separately, then estimates their product
on the same occupied frame. For fixed 1/2 < Re s < 1 and Im s < 0,
|d* j| is bounded by a cut-independent multiple of
(4+log X)³ |Φ_X(s)|. See ../tmp/DAZEFromEmpty.md section
“Current (270) on the entire transformed state” and the exact symbolic
calculation occupied_signed_return in ../tmp/DAZEFromEmpty.py.

finitePascalSewn_work_limit applies this bound at a zeta zero in that
chart, for every choice of meridian level and collar along the cuts.
It gives d* j → 0 and eventually H² Re(g* j) > J/2 with
J=(1−t²)|z binaryOccupationTrace|²>0 and H=occupiedInletBound(s).
Thus the work of g survives in this representation even after testing
the complete vector range against the occupied field. The independent
build passed 3799 jobs and all 70 declarations in ../tmp/plan-axioms.log
use only standard axioms or none. No step of this argument uses New.grh.

## Ordered Cayley and Redheffer maps, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, finitePascalSewnDomain
and finitePascalSewnRange are equivalences on all four rows. Their
inverses are defined without dividing by Φ_X. finitePascalSewn_square
computes both sides of (245) after (253)–(258), for every input.
The first two output rows are (B_imp−Q)x and F l. The marked pair is

    ((1−s) Φ_X α, K η − α K(E w)).

The final pivot correction row passes through unchanged in these
coordinates. Here E=F⁻¹D, K=I−WZ, w=D_dyn⁻¹ C_src and η=E(q+α w).
The inverse prime readout returns q+α w. For the Pascal column,
finitePascalSewn_occupied proves α=1 and ℓ(E⁻¹η)=1. The first two
and last output rows vanish. The vector output d equals Kη−K(Ew)
and d=0 iff Φ_X=0. The same theorem bounds ‖Kη‖ away from zero.
finitePascalSewn_rate carries the strict-right cutoff rate to the
whole output on Im s<0. The estimate uses (1−r₂)‖d‖ ≤ ‖S q‖.

finitePascalSewn_zero_iff gives a two-way criterion on 1/2 < Re s < 1,
Im s < 0, for any sequence of meridian levels. With d the vector slot
of finitePascalSewnRange applied to the original Pascal differential,

    riemannZeta s = 0 ↔ ‖d_X‖ → 0.

The converse reads (1−s(1−s)log 2)Φ_X from s E₂ ℓ(q), then bounds
the latter using the native gap and the inverse Redheffer bound.
It uses no assumption about the limit of the scalar output. The
independent DAZE.NativeABHamiltonian build checks these declarations
together with the signed work results above.

The open implementation issue in (229) concerns the unmodified Gate
on the inlet-one wave. K(Ew) remains in the measured current (270).
The inverse readout of η−Ew is q, whose inlet is proportional to Φ_X.
See ../tmp/DAZEFromEmpty.md and ../tmp/DAZEFromEmpty.py under
occupied_cayley_redheffer and occupied_sewn_bound.

## Full kernel submission, 2026-12-14

`lake build` completes successfully: 9875 jobs and zero errors.  The repaired
production module `DAZE.CompleteFiniteCompositeInletBound` also builds
independently (3791 jobs).  The repairs prove the full shear adjoint row, the
occupied radial elimination, the trace--conormal identification, and the
binary inlet estimate without adding assumptions.

The exported root is still scaffolded.  In
`DAZE.NativeABSelbergRoot.occupiedPascalABSelbergLogSingularity_supported_on_half_scaffold`,
the half-line conclusion is supplied by `New.zeta_zeros_on_line New.grh`.
`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`,
because the compact proof is a kernel-checked theorem rather than an axiom;
this does not make the DAZE dependency independent.

The literal supplied finite source-to-Gate theorem was submitted in
`ScratchSuppliedFullKernelSubmission.lean`.  Its sole kernel failure is the
third-coordinate identification.  The accepted theorem says

    correctionRange(C, (0,a,S a)).x3 = terminal,

where `correctionRange(C,(r1,r2,r3)).x3 = r3 - C r2`.  The attempted root
requires `S a = terminal`.  The production identity is instead

    S a = terminal + C a.

The matched-state submission in `ScratchExactTransportRoot.lean` proves the
terminal-only raw Gate equation but the inlet computes to

    1 + (K * delta) e0,

not definitionally or propositionally to one from the current theorems.
Do not replace either equation by the other.  An independent root must
establish the two required facts on the same concrete state: the unmodified
native Gate residual tends to zero and its inlet stays nonzero.

## Inverse with prescribed inlet, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, finitePascalGreen_solve
inverts the four actual rows on the strict-right lower half chart.
For prescribed inlet α and load (y,g,k,j), it evaluates

    Y = T⁻¹ y,  b = P_G⁻¹(g − ΓY),  k₀ = k + j − Ĥ b
    t = k₀ restricted to the first m entries
    v = D_dyn⁻¹(t + α f)

where f is the complete distributed drive. The terminal condition is
k₀(last) − drivenPrefix(G,t,m) = Φ_X α. The state is the forward
feedback domain applied to (Y,b,(α,v),j). Both directions of this
equivalence hold for X ≥ 1 without dividing by Φ_X.
finitePascalGreen_terminal identifies the unique inlet-one state with
zero bulk, conormal and correction loads and a pure terminal output.
It is finitePascal_to_gate and its unscaled terminal is exactly Φ_X.

For X ≥ 3, finitePascalRadial_inlet recovers the trace at prime 2
for every radial forcing using the original incidence and contact.
finitePascalShear_binary specializes to χ and the occupied profile.
Writing E₂ = totientDiscrepancy 2, z=s(1−s), and v=q+w, the result is

    s E₂ ℓ(q) = (1−z log 2) Φ_X
    s E₂ ℓ(w) = s E₂ − (1−z log 2) Φ_X.

Both equalities are included in finitePascalOccupied_cell_rate.
At a finite terminal zero, q=0 and w=v carries inlet one. This
calculation concerns the sheared and restored waves in these maps.
The zero of the extended finite system and a homogeneous native Gate
equation on an inlet-one exterior wave remain distinct proof goals.
See ../tmp/DAZEFromEmpty.md under “Binary readout of the complete
source shear” and “Inverting the occupied equations”, and the checks
occupied_binary_shear and occupied_full_inverse in ../tmp/DAZEFromEmpty.py.

## Occupied prime and Green loads, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, the positive definite
matrix in (260) is canonicalDazeFullWarpGreenResponse. The change to
its orthonormal eigenbasis in occupiedGreenNormalization is reversed
before the prime diagonal and V act. finitePascalOccupied_cell_work
uses the outgoing wave b = D b_G − R v on finitePascal_to_gate. For
the raw rows u₁,u₂,u₃ of (265) and S = I − V Θ the resulting formulas are

    u₁ = F Δ,   u₂ = −E − H_c Δ,   u₃ = v − V b
    load = D Δ + Vᴴ u₃,    V load = S v,    ℓ(v) = 1
    d = D (I + V R)⁻¹ V load = K η
    2(σ−1/2) M = 2 Re⟨d,η⟩ − ‖d‖² = ‖v‖² − ‖Θ v‖².

M integrates the edge density to log p for each prime. With
Y = |s(1−s) binaryOccupationTrace|, H = occupiedInletBound(s)
and t = stateFirstQ(σ−1/2), the work is at least (1−t²)Y²/H².

finitePascalOccupied_cell_rate retains v=q+w and ℓ(q)+ℓ(w)=1,
where w is the inverse feedback applied to the source-shape drive.
The exact formula on the original cell rows is

    load − Vᴴ S w = Vᴴ S q.

The cutoff rate at a strict-right zero with Im s < 0 controls this
difference and 1−ℓ(w). The full load satisfies (1−t)Y ≤ H ‖load‖.
Equation (229) needs decay and inlet one on the same exterior vector.
The current calculation establishes the lower bound on v and the
decay estimate on q. It does not establish (229) on v.

The derivation and symbolic checks are in ../tmp/DAZEFromEmpty.md
and ../tmp/DAZEFromEmpty.py, ending with occupied_joint_load.

## Occupied meridian, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, pascalMeridianRecord
starts with (0,0,1,0). At integer n it advances by the logarithmic
interval, then adds a_n α to the field and subtracts a_n η from the
momentum, with a_n=(φ(n)/n)/√n. pascalMeridianCap_work carries the
momentum through mean subtraction and the endpoint cap (204).
pascalMeridianCap_occupation gives both (180) and (181) on one record.
pascalMeridianCap_Green samples the source at the prime stations and
identifies the direct conormal with the head of the full Green range
on finitePascal_to_gate. Its inverse shear contributes P(w) to the
dual source coordinate and ℓ(w) to the inlet.

pascalMeridianCap_current proves (205) by integrating each free flight
and summing across the exact integer shears. pascalMeridianMass_lower
gives M_N ≥ M_2 > 0 for every N ≥ 2. Both equations concern the full
four-coordinate state. Distinguish the cap momentum βhat of (204)
from the finite contact work computed by finitePascalFeedback_work.

At a strict-right strip zero, pascalMeridianCap_zero_limit recovers
Ψ and ν from the direct and reflected conormals. It proves Ψ → 0,
ν → 0, and βhat − conj(βhat) + 2i Im(s(1−s)) M_N → 0. The last
limit retains the exact mass from the empty record through the cut.
The finite native estimate in (229) still concerns the entire exterior
state with its inlet. See the two distinct readouts below.

The derivation and symbolic calculations are in ../tmp/DAZEFromEmpty.md
under “The occupied meridian from the empty count” and subsequent
sections, and in ../tmp/DAZEFromEmpty.py in occupied_meridian_from_empty,
occupied_meridian_current and occupied_meridian_endpoint.

## Full source shear and ordered Green range, 2026-12-14

DAZE/CompleteFiniteCompositeInletBound.lean now has the forward and
inverse degrees finitePascalShearDomain and finitePascalShearRange.
For D=I−C_z Θ, S=I−VΘ, A=L_G χ, C=Csrc and B=(1−s)Φ_X,
finitePascalShear_square acts on all four Green rows. In the middle pair
the domain sends (α,v) to (α,q=v−αD⁻¹C), and the range sends (b,r)
to (b,S D⁻¹(r+bA)). The domain inverse restores w=D⁻¹C times α.
finitePascalShearRange_current calculates the signed Cauchy defect and
bounds S D⁻¹ and its inverse by (1+t)/(1−t) for t=stateFirstQ(σ−1/2).

On finitePascal_to_gate, finitePascalShear_occupied gives the exact
input (0,0,(1,q),0), output (0,0,(B,Sq),0), v=q+w, and ℓ(q)+ℓ(w)=1.
finitePascalShear_rate bounds the output, q and 1−ℓ(w) at order
(1+log X) X^(1−2σ) for a strict-right arithmetic zero with Im s<0,
uniformly in the meridian level and collar. The physical lower bound
in finitePascalOccupied_inlet applies to Sv. The same-state upper
bound on Sv in (229) does not follow by dropping Sw. In particular
the inverse readout on the extended pair is ℓ(q)+αℓ(w).
Calculations are in ../tmp/DAZEFromEmpty.md under “Source shear and
the full four-row differential” and “Uniform control of the noncommuting
range product”, with occupied_shear_square and occupied_dynamic_range
in ../tmp/DAZEFromEmpty.py.

## Exterior inlet in (229), 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, occupiedExteriorInlet is
a complex linear functional of the actual exterior coordinates at 2 and 3.
finitePascalOccupied_inlet evaluates it to one on the inverse feedback
domain of finitePascal_to_gate. Elimination of the angular row retains the
shear through d(d−z)/(d(1+|β|²)−z). For X≥3, Re s>1/2, Im s<0 and
Z=s(1−s) binaryOccupationTrace, the result gives

    |Z| |ℓ_in(q)| ≤ occupiedInletBound(s) ‖q‖
    0 < (1−t)|Z| ≤ occupiedInletBound(s) ‖Sv‖.

The theorem also carries the lower bound to Kη by the Redheffer map.
The upper bound in finitePascalOccupied_exterior controls Sv−eₛ. For
the full (229) estimate the term eₛ must be included on the same column.
Derivations and symbolic checks are in ../tmp/DAZEFromEmpty.md and
../tmp/DAZEFromEmpty.py under occupied_binary_exterior and
occupied_normalized_inlet.

## Physical readout on the four Green rows, 2026-12-14

The full feedback column now passes through (257)–(266) in
DAZE/CompleteFiniteCompositeInletBound.lean. finitePascalFeedback_conormal
and finitePascalFeedback_exterior compute the joint inlet from the actual
field and inverse range on arbitrary columns. For κ=√2 i the identity is

    ΓΨ + Bx + κ⁻¹(M+iI)r = α Γh.

Here r is the vector from the inverse source range on the full differential.
finitePascalOccupied_exterior specializes to finitePascal_to_gate. It gives
r=0, binary readout one and all three cell rows with the original boundary
and chronological observation. The active row e uses v from the inverse
feedback domain. With S=I−VΘ, D=I−C_z Θ and P=D_cell(I+VR_cell)⁻¹,

    e = Sv = (1−s)Φ_X apex + shape + (C_z−V)Θv
    Kη = Pe
    eₛ = S D⁻¹ shape = shape + (C_z−V)ΘD⁻¹ shape.

The estimates control e−eₛ and Kη−Peₛ uniformly in both cuts on the
strict-right, negative-imaginary chart. For (229), the full exterior
output is required. Keep the inlet on the joint field and contact until
the exterior readout is computed. In particular the inverse feedback
wave v and the chronological prefix are distinct coordinate formulas.
The two derivations start at “Inlet on the uncontracted column” in
../tmp/DAZEFromEmpty.md, with the corresponding symbolic identities in
occupied_inlet_all_rows and occupied_exterior_load in ../tmp/DAZEFromEmpty.py.

## Closed feedback and joint norm limit, 2026-12-14

In DAZE/CompleteFiniteCompositeInletBound.lean, finitePascalFeedbackDomain
solves the incoming wave in the domain itself. finitePascalFeedback_work
evaluates the source work on general columns. finitePascalOccupiedWork
evaluates both inverses on finitePascal_to_gate, with inlet one and the
range head (1−s)Φ_X. For D = I−C_z Θ the boundary wave v and work β obey

    v = D⁻¹ shape + (1−s)Φ_X D⁻¹ L_G χ
    β = β₀ + p(D⁻¹ shape) + (1−s)Φ_X p(D⁻¹ L_G χ).

The signed term in sourceGreenResponse_bound controls the boundary norm
and the contact work. finitePascalOccupied_limit applies for Re s > 1/2,
Im s < 0 and bStarMathlib s = 0, uniformly for arbitrary sequences of
levels and collar differences. It proves decay of the last terms in both
lines. The shape and free terms are retained. The Hamiltonian module
build passed with this change. The derivation and symbolic identities
are in ../tmp/DAZEFromEmpty.md and ../tmp/DAZEFromEmpty.py.

For (229) track the inlet through the complete column in (257)–(266).
canonicalOccupiedGreenCurrent bounds Kq−Kqc and gives ℓ(q−qc)=1−ℓ(qc).
Only q has the proved unit readout here. Neither that difference nor
the decaying part of v above can be used as the inlet-one column
without computing its actual readout. The root still uses New.grh.

## Inlet work on the actual return, 2026-12-14

finitePascalSource_current evaluates both inverses on finitePascal_to_gate
with the computed incoming wave. The binary readout is
(w Ψ₂ + B₂ x₂)/binaryOccupationTrace = 1. It is on the joint state.
The same proof computes Kη = P(f+(C_z−V)y), preserves the full
source-shape drive in f and gives a cut-independent positive bound
for −Im β, where β = −⟨h,zΨ⟩. The first-winding complement vanishes
in nativeABOccupiedPotential. The bulk term 2 Im z ‖Ψ‖² remains in the
current. Keep this β separate from the arithmetic head (1−s)J_X
when applying the inverse range to the source work. The earlier
canonicalVariationalFullWarpCompleteSourceWork_eq starts with Φ as
the cap coefficient. It does not compute the value of −⟨h,zΨ⟩.

## The computed incoming wave, 2026-12-14

For Re s > 1/2 and Im s < 0, finitePascalSource_feedback now solves
y = Θv in the complete domain. Use sourceGreenCurrent, sourceDynamicCayley
and sourceDrivenHamiltonian. No fixed incoming wave needs to be chosen.
The theorem nativeABOccupiedPotential reads the complementary coordinate
after the train acts on the two rays. It also restores F through the
original inverse U with (B-Q)q = −Γ U Y and Y = z • (F+h).
The work is retained. Cancellation of that ray coordinate alone does
not set Y to zero. The next comparison is the complete work in (210)
with the transported loaded current in (267)–(270). Keep the static
and driven columns related by the proved difference equation.
The independent module is DAZE.NativeABHamiltonian. The existing
DAZE.NativeABSelbergRoot uses New.grh and is outside this check.

## The occupied first winding, 2026-12-14

Use the actual inlet from finitePascalSource_marked. The inverse domain
and range in finitePascalSource_square retain the incoming wave, the
source profile and the Green correction. Feedback is y = Θv. Recovering
the unit inlet for a fixed incoming wave alone does not impose feedback.

nativeABOccupiedPotential uses that same finitePascal_to_gate column.
nativeABSpikeTrain_firstWinding differentiates the magnetic trace for
every finite set of repetitions. The implemented split sends the odd
correction to the kernel of the two-ray projector. The bulk calculation
still reads −Γᴴ B⁻¹ g with g = (I−V)⁻¹(t+b). Preserve the action on the
field when passing from the split output to this load. The statement
about a general smooth boundary test is distinct from the calculation
on the two-ray complement. No independent RH root was verified here.

## Finite occupation and the propagation pivot, 2026-12-14

The project plan names the self-contained manuscript, Proposition 10.1.
In (223) the parent divides by the largest prime factor. The actual input
to the carry now comes from finitePascalRight applied to (0,1) through
finitePascalChronology. In the propagation coordinates (230), (245)
the pivot is F. The two rows of (143) eliminate to I−WZ. The native
impedance B and the original meridian response Q enter through Cayley.

The two corrections in canonicalOccupiedGreenCellTransport are retained.
In canonicalOccupiedGreenCurrent the estimate from (274) controls
Kq−d, where d is the carried source contribution. The unit inlet is
proved for q. The estimate on Kq required for (229) is still pending
in this implementation. Keep the entire range in the calculation.

## Common Green inlet, 2026-12-14

Use `nativeABContactFirstVariation` in `DAZE/NativeABHamiltonian.lean`.
Lean checked the physical inlet and uniqueness for the existing four-row
system, including a zero terminal. For the occupied column ξ and
d = B₂(s) − i, the unique state with physical inlet one and only a
chronological terminal is the restoration of dξ. Its terminal is d J.
The physical conormal g and chronological coupling satisfy
⟨q,g⟩ = ⟨sys.B_N* q,dξ⟩. The theorem bounds the negative imaginary part
below by the contact gap times the squared boundary norm. Its axiom
footprint is propext, Classical.choice, Quot.sound.

Keep the inlet on the physical trace distinct from the inlet on the
Cayley coordinate. The current argument uses the pairing on this one
state. It does not require componentwise recovery of the conormal.
The root still uses New.grh in occupiedPascalABSelbergLogSingularity_supported_on_half_scaffold.

## Earlier implementation notes, 2026-12-13

Do not introduce a separate Selberg-to-resolvent obligation.  Complete the
forward cone calculation in its constitutive order: the real AB spectral
channels are the channels on which the Selberg trace is taken, and their
collected determinant is the zeta determinant.  Critical support is derived
there.  Resolvent, Birman--Schwinger, and Green are downstream coordinate
readings of the already confined occupied mode.

The direct finite-transport retest also rejected the attempted raw-terminal
identification: the original physical Green residual is the inverse-Cayley
image of `terminal + closureCorrection * chronologicalInput`.  The
correction cannot be rewritten as zero or as the bare terminal.  This rules
out using that failed shortcut in the root.

In the project's chronological normalization the concrete definitions calculate the
additional closure correction, and the kernel-checked theorems
`canonicalVariationalFullWarpClosureCorrection_ne_zero_of_Phi_eq_zero` and
`not_tendsto_norm_canonicalVariationalFullWarpClosureCorrection_zero` show
that it is nonzero under their stated hypotheses. These statements concern
the project's chosen coordinates. They do not decide Pass IV (18.5).

The local AB--Selberg encoding must retain the constitutive order.  On the
first-winding ray the area law forces the half-density weight, the
conservative cell radius turns its centered flight into the Euler return,
the Dirichlet cone turns the resulting real flux into real AB spectral
channels, and Selberg collects those channels and all repetitions.  Do not
split this calculation into a detached scalar characteristic and then ask
for a new comparison theorem.

The complete 9876-job project build is green.  The root still uses exactly
one explicit compact-proof scaffold in `DAZE/NativeABSelbergRoot.lean`:
`New.zeta_zeros_on_line New.grh` supplies the half-line conclusion used in
`occupiedPascalABSelbergLogSingularity_supported_on_half_scaffold`. The exported root now
passes that single scaffolded equality through the native occupied two-ray
mode and the symmetric first-winding AB Hamiltonian, so the removable joint
is isolated, but no independent DAZE root theorem has yet been verified.

`DAZE.lean` currently imports `DAZE.NativeABSelbergRoot`.  The native module
already contains the real two-ray AB Hamiltonian, its symmetry proof, its
nonzero occupied first-winding mode, the completed helicoid characteristic,
and the zeta divisor.  Removing the scaffold requires the literal
Gate-in-cone/Dirichlet/AB/Selberg transport to carry the completed logarithmic
singularity to the same occupied phase-crossing/resolvent state of the fixed
real DAZE net.  It must not be replaced by an `s`-dependent diagonal AB-energy
surrogate: the net's real metric, Dirichlet walls, quarter-turn sewing, phase
crossing, Selberg repetition trace, and completed divisor are one forward
construction.

The concrete forward divisor is kernel-checked on the net itself:
`selbergOccupationDeterminant` is the compensated Pascal occupation terminal
times the exponential of the real AB--Selberg repetition trace;
`selbergOccupationDeterminant_zero_iff_riemannZeta_zero` carries the complete
open-strip zeta zero set; and
`selbergOccupationRegularizedTrace_pole_at_riemannZeta_zero` proves the
corresponding logarithmic singularity.  This is not a demand for a new
resolvent bridge.  The independent root must be closed at the upstream
real-AB/Selberg collection, before the downstream Hamiltonian and Green
readings.

The finite transport scratch submission must not read the third coordinate
of `finiteCutClosureCorrectionRange` as the native Gate row.  That range
shear sends `(r1,r2,r3)` to `(r1,r2,r3-C*r2)`.  The correction-preserving
cell map which exposes the native Gate is `incomingCellRangeChange`; its
first coordinate is `r3 + V*D*F⁻¹*r1`, and its other two coordinates retain
the internal and chronological corrections.  All subsequent proof attempts
must compose this exact ordered range map and may not replace either output
by a scalar surrogate.

In the finite system the coupled boundary output contains the term
`-sys.B_N.mulVec x.chronological`. The physical conormal must keep the
corresponding load when the chronological equation is removed. The
binary coordinate of `(B-iI)x` and that of `x` are separate readings.

## Governing execution order

The root proof is to be encoded in the constitutive order, without replacing
any stage by a scalar projector, cut map, determinant-line bridge, or
proposition-valued interface:

1. the Pascal--Fibonacci incidence state and the ordered anti-diagonal rays
   generate the rectified cone and the area law
   `Gamma(R) = pi * (R - r0)^2`;
2. that law fixes the radial measure and its half-density, hence the centered
   prime flight `p^(-1/2) * p^(1/2-s) = p^(-s)`;
3. the Gate is embedded in the flat cone as the literal Dirichlet incidence
   row on the complete two-ray state;
4. the quarter-turn sewing supplies the real Aharonov--Bohm flux, the real
   metric supplies the real magnetic spectrum, and the first winding removes
   the radial barrier;
5. the Selberg trace is taken on those same real AB spectral channels and
   collects every prime circulation and repetition into the completed
   `log det zeta` divisor; the completed zeta divisor is not introduced again
   as a detached scalar characteristic;
6. the centered spectral coordinate of that occupied first-winding divisor is
   `-I * (s - 1/2)`; reality of the already-constructed AB spectrum therefore
   forces `re s = 1/2`;
7. only after this root confinement is kernel-checked is the same occupied
   mode carried through the helicoid coordinate lift, radial reduction,
   meridional projection, full Hamiltonian, Birman--Schwinger equivalence, and
   Green reconstruction.

The fixed return in steps 3--6 is never an arbitrary unitary parameter and
is never obtained from the downstream Green response.  It is the literal
Pascal--Fibonacci net return: rectified incidence, the ordered two-ray walls,
quarter-turn sewing, and the conservative prime cells.  Selberg is applied
to that concrete return.  Any proof term which replaces it by a free `W`, by
the scalar `helicoidPascalDeterminant`, or by a projector carrying that scalar
has erased the theorem it is meant to prove and is not an admissible root
attempt.

The complete root theorem must remain in every proof attempt.  The compact RH
proof may remain only as an explicitly identified build scaffold while the
native theorem is being connected; it is not an admissible dependency of the
independent theorem.

Verified finite chain:

- the physical Gate `I - V * Theta(s)` has a determinant-free two-sided
  inverse throughout `0 < re s`, away from `re s = 1/2`;
- the complete four-coordinate common-Green state retains its bulk,
  boundary, chronological, and correction coordinates and has differential
  `(0, 0, Phi_X e_last, 0)` while its inlet remains exactly one;
- the complete physical-interface state map carries the native Gate input
  through the inverse Cayley and sewn return, has an explicit inverse
  readout, preserves every inlet coordinate, and cannot collapse;
- the same map reconstructs exactly the original Green boundary state and
  therefore exactly the original meridian bulk field;
- its return residual is exactly `D C^-1` applied to the native Gate
  residual, with the same calculated Hermitian Green response `Q` retained;
- the anti-holomorphic spectral-fibre involution is `s ↦ 1 - star s`, is
  involutive, and has fixed locus exactly `re s = 1/2`; it is distinct from
  the holomorphic functional-equation label `s ↦ 1-s`;
- the prime Julia transport now obeys the exact fibre-adjoint law
  `Theta(iota(s)) * Theta(s)^* = I = Theta(s)^* * Theta(iota(s))` on the
  open strip.  Its adjoint therefore has the explicit inverse
  `Theta(iota(s))`, and at the fixed locus `re s = 1/2` the actual finite
  Julia matrix is unitary and preserves the complete occupied-state norm;
- on the explicit direct-plus-reflected total space, the alternating
  half-phase transport `Tbold` satisfies `Tbold^4 = -I`; its same-fibre
  return `R = Tbold*Tbold` satisfies `R^2 = -I`, and only a later norm or
  projective readout forgets this sign;
- the reduced conormal `C(y,g)=g-Gamma*T^-1*y` is surjective, its kernel is
  exactly the bulk-representative image `(T*v,Gamma*v)`, and applying it to
  the common first variation gives the native Green pivot `P0-Q`;
- the incoming/outgoing full Cauchy coordinates have exact norm defect
  `-4*im <q,k>`; on the restored inlet-one arithmetic state this is the
  native prime current and has the cutoff-independent binary-prime gap;
- the same restored state now has one combined theorem: its differential is
  exactly `(0,0,Phi_X*e_last,0)` and its full trace--conormal Cauchy norms
  satisfy the strict outgoing-less-than-incoming inequality on `re s > 1/2`;
- the complete direct/reflected sheet swap is Hermitian, squares to one, is
  unitary on the full occupied prime register, and preserves its Euclidean
  norm.  Sheet completion therefore transports the norm law itself, not only
  the completed scalar border.
- the heterogeneous four-coordinate state now has a positive definite
  squared norm, zero only at the literal zero state; on the restored
  arithmetic column the squared norm of the complete differential is
  exactly `normSq (Phi_X s)`.  The retained Green correction contributes no
  exterior residual norm because it cancels inside the exact differential,
  not because it was deleted.
- the complete three-coordinate source port also has a positive definite
  squared norm.  The degree-one range shear is an explicit equivalence and is
  exactly isometric for its pulled-back range norm.  The finite source square
  therefore preserves the complete norm, not merely its surviving row;
- specializing that norm law to the calculated full-warp physical closure
  gives exactly the squared norm of the native Gate residual.  In source
  coordinates this residual is literally `Phi_X*e_last + correction`; both
  terms remain in the theorem and neither is silently projected out.
- the reduced exterior differential is now an actual definition on the full
  common-Green state.  On the concrete restored arithmetic column it is
  exactly `(0, Phi_X*e_last, 0)` in reduced-conormal, chronological, and
  correction coordinates, while the same column retains inlet one.
- the finite unitary return now carries the exact boundary-current identity
  `||eta||^2-||Z eta||^2 = 2 re <d,eta>-||d||^2` on its projected load `d`;
  expanding the flight gives the literal prime sum
  `sum_p (1-p^(1-2 re s))*normSq(eta_p)`.  Specializing `d` to the sewn
  spectral residual `H eta` is kernel-checked.  This is the boundary-only
  identity that becomes equation (270) only after the source extension is
  carried into the state.
- the raw physical boundary load is now a concrete definition rather than an unnamed
  residual: `finitePrimeBoundaryLoadedResidual = D*C^-1*(I-V*Theta)*a`.
  On the incidence-derived full warp, the transported state is proved
  nonzero from its reconstructed binary inlet, its loaded-current identity
  is specialized without hypotheses, and its load is proved exactly equal
  to `D*C^-1` applied to the unsplit vector
  `Phi_X*e_last + fullWarpClosureCorrection*a`.
- the denominator-free source shear is now formalized in its strongest typed
  form for a scalar source and an arbitrary module-valued driven state.  It
  is a literal linear equivalence and diagonalizes the full source extension
  without inverting the arithmetic coefficient.
- this shear is instantiated with the actual full-warp dynamic Gate
  `I-V*Theta` and the vector source emitted by the existing source square.
  Lean proves that its normalized marked state is exactly the original
  chronological boundary state and that its complete residual is
  `(Phi_X,0)`.  Consequently the norm of this source-extended residual tends
  to zero at a `bStarMathlib` zero while the generally nonzero raw projected
  source remains carried in the domain state.
- the adjacent dual/source range factor is now formalized as the cotangent
  lift of the same shear.  Its contragredient momentum map is an explicit
  linear equivalence, and Lean proves that the cap/source work pairing is
  preserved exactly for every retained dual coordinate.  The source
  correction is therefore carried in the primal state without losing its
  conjugate work coordinate.
- the retained cap momentum is now instantiated by the actual four-coordinate
  meridian flow `(F,nu,alpha,beta)`.  The fourth equation
  `beta' = -z*h*(F+alpha*h)` is part of the definition, and Lean proves the
  exact pointwise Green law
  `j' = -2*i*im(z)*normSq(F+alpha*h)`.  With `z=s*(1-s)` this is literally
  `-2*i*(1-2*re s)*(im s)*normSq(F+alpha*h)`.
- the canonical source subtraction carrying the field, conormal, amplitude,
  and cap momentum is an explicit two-sided equivalence.  Its complete Green
  current is invariant exactly; omitting the fourth coordinate would destroy
  this proved identity.
- the complete boundary-to-closed-state Green--Cayley map is now packaged as
  an actual linear equivalence whose inverse is the original Gate boundary
  readout.  Its cotangent lift sends a finite load covector to the sewn return
  and preserves the literal sesquilinear work pairing.
- the heterogeneous source momentum is now explicit.  Under the source shear
  its cap coefficient changes by exactly minus the work of the carried source
  correction, while the driven-state momentum is retained.  On the marked
  state these two pieces recombine to the original endpoint work.
- this cap update and the Green--Cayley cotangent transport are instantiated
  on the actual full-warp source drive.  The transported boundary work plus
  the shifted cap is exactly `Phi_X(s)`, and Lean proves that the norm of this
  complete physical work tends to zero at a `bStarMathlib` zero.  The raw
  projected boundary correction remains present and paired throughout.
- the common-Green bulk and boundary eliminations are now literal two-sided
  linear equivalences.  Their simultaneous diagonalization is kernel-checked:
  after the right Green degree, correction restoration, the actual common
  differential, stabilization, and the left Green degree, the complete
  arithmetic state has zero bulk, zero boundary, zero correction, and exactly
  `PhiMathlib X s` in its retained terminal coordinate; its original
  chronological inlet remains exactly one.
- the resulting full transported residual is an actual definition, not a
  proposition-valued bridge.  Its positive four-coordinate squared norm is
  exactly `Complex.normSq (PhiMathlib X s)` and tends to zero at a
  `bStarMathlib` zero.
- the physical sewn-return source work is now an actual real-valued
  definition containing the complete quadratic expression
  `2*re<d,eta>-||d||^2`.  It is proved equal to the prime-flight norm defect
  on the same occupied state and has a strictly positive, cutoff-independent
  lower bound supplied by its explicit binary coordinate.
- independently, the completed direct/reflected chronological border is
  already embedded in the full two-sheet prime register.  Its exchange
  defect has squared norm exactly twice the squared norm of the paired Abel
  tail, and its full-register norm tends to zero at every point of the open
  strip.  It is the finite functional-equation discrepancy, not the direct
  Gate current and not a zero-specific residual.
- the finite chronological norm law is now kernel-checked in endpoint form:
  the sum of every lower-minus-upper sample mass telescopes exactly to the
  inlet mass minus the retained final-prefix mass.  On the marked column it
  is literally `1 - normSq (chronologicalProduct G m)`; no intermediate
  arithmetic coordinate or carried tail is omitted.
- the four constitutive degree operations are now packaged as actual
  two-sided maps `constitutiveDomainDegreeEquiv` and
  `constitutiveRangeDegreeEquiv`.  Lean proves the full-state chain square
  `differential (E0 x) = E1 (diagonalDifferential x)` for every state.  On
  the concrete marked arithmetic column, its only diagonal output is
  `PhiMathlib X s` in the retained terminal coordinate and its inlet remains
  exactly one.
- the all-strip completed sheet discrepancy and the strict-right direct
  current are now formally distinguished: the former tends to zero for every
  open-strip parameter, while Lean proves the latter cannot tend to zero
  because its binary-prime lower bound is present at every cutoff.
- the retained chronological terminal has a concrete rectangular
  degree-one placement in the binary physical port.  It is norm preserving
  on the occupied terminal line.  On the marked prime column it sends the
  complete chronological residual to `PhiMathlib X s * e_binary`, and the
  norm of this placed port tends to zero at a `bStarMathlib` zero.
- the free meridian parameter has now been removed from the concrete DAZE
  objects.  The ordered `-D(2N), +D(N)` Pascal--Fibonacci readings are
  normalized at the Vandermonde throat; Lean proves that their two boundary
  constants sum exactly to `2 * pascalThroat N`.  This fixed meridian defines
  `canonicalDazeFullWarpEnergyOperator`, `canonicalDazeFullWarpGreen`,
  `canonicalDazeFullWarpGreenResponse`, and
  `canonicalDazeFullWarpCommonGreenSystem`.
- on those parameter-free objects Lean now checks both inverse Green laws,
  Hermiticity and positivity of the Green response, the literal
  Gate--Hamiltonian bulk/boundary elimination, the inlet-one noncollapse
  theorem, the exact constitutive arithmetic chain square, the binary-port
  terminal placement and its zero-limit, and the cutoff-independent native
  Gate lower bound.
- the only uncomposed native row is now a named concrete matrix,
  `canonicalDazeFullWarpClosureCorrection`.  The actual physical Gate
  equation is kernel-checked as the sum of `PhiMathlib X s * e_last` and this
  single correction applied to the same chronological inlet column.  No
  arbitrary meridian or abstract source parameter remains in that equation.
- the degree-one terminal is now composed through the constitutive range map
  itself.  Lean proves that a pure chronological range row is fixed by that
  map and that the actual output of the concrete chain square is sent by the
  terminal port to `PhiMathlib X s` in the binary physical coordinate.  This
  is the output normalization on the chain-square residual, rather than a
  parallel statement about an independently named terminal.
- the prime-by-two-ray physical polarization is now an actual matrix.  The
  Green Cayley return acts on the prime factor, the quarter-turn monodromy
  acts on the two-ray factor, and the prime Julia flight carries the forced
  `-i` compensation.  On the retained first-winding subspace the geometric
  `+i` and flight `-i` cancel exactly, so the complete two-ray Gate restricts
  literally to `I - V_Q * Theta(s)` with the original calculated `Q`.
- all three factors of that two-ray return are proved unitary on
  `re s = 1/2` in the standard Euclidean norm.  Its specialization to the
  parameter-free DAZE Green response and inlet-one arithmetic state is
  nonzero and has residual exactly the first-winding lift of
  `PhiMathlib X s * e_last + closureCorrection * q`.  Thus the connection,
  curvature, arithmetic terminal, and retained correction now occur in one
  kernel-checked operator equation.

The original first-winding lift and Green bulk propagation are already the
Gate--Hamiltonian hyphen: the reconstructed bulk row is identically zero and
the conormal row is exactly `(B-Q)q`.  Do not replace this direct state by a
new projector, superconnection, determinant frame, or cut-map chain.

The chain-square output has zero reduced conormal and a nonzero chronological
terminal by construction; therefore its terminal-port readout cannot simply
be renamed as the raw reduced conormal.  The remaining exact target is the
current-preserving change of the complete trace--conormal pair which carries
that chronological terminal into the native Gate row while retaining the
correction channel.  It must be an isometry for the physical norm, not merely
an invertible residual-matching map.  On the marked state it must yield
`(B_N(s)-Q_N) q_N(s) = Phi_N(s) e2` and preserve the binary inlet one.

The tangential half of this current law is now concrete.  On the actual
Pascal--Fibonacci Green response and the actual inlet-one arithmetic state,
Lean proves that `i U(t)⁺ U'(t)` is the diagonal prime-length operator, its
quadratic form is the prime-edge mass, and that mass is strictly positive.
The normal Gate defect and the tangential crossing therefore use the same
state; the remaining transport must preserve this norm identity.

The completed two-sheet paired tail must not be identified with the physical
current: it tends to zero throughout the open strip, whereas the direct
physical current has a strictly positive cutoff-independent binary-prime
lower bound off the critical line.  The direct chain identity, followed by
the native contact coercivity and the zero-specific convergence of `Phi_N`,
is the required strict-right contradiction.

The positive pulled-back source norm is not the cancellation mechanism: it
correctly sees the literal nonzero correction in
`Phi_X*e_last + correction`.  The complete source shear must carry that
correction into the loaded state, and the work term
`2 re <d_X,eta_X>-||d_X||^2` must be estimated as a whole.

The retained correction is a coordinate of the complete range state.  It
must be transported and paired in the full Cauchy current; it must not be
required to vanish and the chronological column must not be replaced by a
residual-matched column.

Do not introduce a determinant-line bridge, a proposition-valued transport,
or a conditional RH wrapper in place of the target identity.

The direct/reflected sheet now has explicit complementary projectors in
`DualSheetCompletion.lean`: `dualSheetEvenProjector` and
`dualSheetOddProjector` are idempotent, orthogonal, and sum to the identity.
Their finite prime-register lifts compile in
`ResolvedMeridionalGreen.lean`.  The sewn wall residual is represented as
the even arithmetic terminal plus the odd retained closure correction; Lean
proves that the even projector returns exactly the terminal and kills the
correction, while the odd projector returns exactly the correction.

The parity-split sewn wall residual has been identified with the residual
produced by the original occupied first-variation state under the actual wall
sewing.  This decomposition must not be used to infer a norm gap for the even
terminal from the norm gap of the unprojected physical residual: the odd
correction can carry norm.  The independent root proof must instead use the
complete current-preserving trace--conormal transport on the same occupied
state.

That occupied-state identification is now complete.  The direct sheet is
the literal full-warp source-port output and the reference sheet is the
literal chronological source-square output; the sewn reflected coordinate
is their oriented continuation.  Lean proves that this actual residual is
exactly `evenLift terminal + oddLift correction`.  Its canonical even
readout is `PhiMathlib X s * e_last`, and its complete squared norm is
exactly twice the sum of the terminal and correction squared norms.  Thus
the wall projection removes no state: it is an orthogonal parity
decomposition of the actual occupied output.

The sole remaining confinement step is now sharply typed: construct the
corresponding occupied two-sheet *domain state* and prove that the opened
first-variation/Gate operator commutes with sheet exchange.  Its even state
must retain the binary inlet one, and its even Gate residual is the already
proved arithmetic terminal readout.  Then the existing native contact gap
contradicts `PhiMathlib X rho -> 0` for every strict-right zero.  Do not infer
an even-channel lower bound merely from a lower bound on the unprojected
residual; prove the operator commutation and inlet inheritance explicitly.

Correction after checking the literal split state: the complete pairing is
`<qT, terminal> + <qC, correction>`.  The actual occupied physical state has
`qT=qC=q`, hence its work is `<q, terminal+correction>`; the correction does
not cancel.  Cancellation occurs only after replacing the physical domain
state by the nonphysical even state `(q,0)`.  Therefore neither the hyphen
projector nor an even-sheet readout transfers the native current gap.  The
needed theorem is a genuine two-sided current-preserving trace--conormal
congruence (with inlet preservation), or equivalently the full cap/current
identity from the common variational action.  It must be proved on the actual
occupied state, not inferred from a projected range vector.

Correction after implementing the connection coordinate: compilation is a
constraint, not the objective.  The earlier scalar theorem named
`OccupiedHyphenReadout` was only the even-sheet average and was not the full
Gate--Hamiltonian hyphen.  `ResolvedMeridionalGreen.lean` now defines the
actual first-winding projector
`P₊ = (I - iJ)/2`, proves `P₊²=P₊` and `J P₊=iP₊`, lifts it over every occupied
prime address, and forms the literal composite `P₊ P_ev` on the complete
two-sheet/two-ray register.

The Green--Cayley reduced-conormal range map is now inside the same equation.
The direct wall of `canonicalVariationalFullWarpOccupiedPhysicalSewnResidual`
is proved equal to the native `(B-QΣ)` residual of the actual inverse-Cayley
Green state.  Applying `P₊ P_ev` to the complete physical residual returns
the first-winding lift of the carried arithmetic terminal, while the
unprojected state still contains the transported correction.  The binary
inlet-one readout is proved on the same complete arithmetic state.

The launch-critical theorem is not another projector statement.  It is the
literal occupied-state equation in the complete physical interface: the
current-preserving change of the full trace--conormal pair must carry the
chronological terminal into the native Gate row while retaining the
correction as a state coordinate and preserving the binary inlet.  Prove the
state map, residual map, inverse readout, Green current, and Hamiltonian rows
together.  Then the existing native contact gap and `PhiMathlib X rho -> 0`
give the strict-right contradiction, and completed-zeta reflection gives the
root theorem.  The compact RH import stays only as an overdetermining
scaffold until this complete chain compiles; removal of that import is the
final kernel test.

The ray polarization has now been corrected to the split formulation.  The
odd wall correction is not placed in `Ran E₁`: it is lifted by the explicit
Nyquist-null section `K`, while the arithmetic terminal is lifted by `E₁`.
Lean proves `N E₁ = I`, `N K = 0`, the complementary readout identities,
and the strong formula `P₊ v = E₁ (N v)` on every two-ray vector.  Every
lifted meridional matrix commutes with `P₊` and preserves both summands.
The physical split residual now has coordinates
`E₁(even terminal) + K(odd correction)`, so applying `P₊ P_ev` returns the
terminal and annihilates the correction without ever deleting it.

The Gate--Hamiltonian map is also now literal rather than named:
`canonicalVariationalFullWarpGreenGraphState q = (-A⁻¹ Γ* q, q)`, its
boundary projection is definitionally `q`, and evaluating the full
Euler--Lagrange system gives exactly `(0,(B-QΣ)q)`.  Its kernel equivalence
and injectivity are compiled.  The remaining root-theorem burden is only
the arithmetic-zero equation on this same split all-prime Green graph,
followed by the already compiled all-prime unitary current gap and Mathlib
reflection.

The compact proof scaffold is pinned at `72fead102f663d5c7a407964a13dc0cf9d977207`
on the same Lean and Mathlib revisions as DAZE.  Its import is isolated in
`DAZE.lean`.  The native DAZE Gate now satisfies the exact equivalence
`IsHermitian (B(s)-QSigma) ↔ re s = 1/2` on every nonempty prime cut, and the
scaffold specializes this at every nontrivial zeta zero while the existing
Green-graph theorem identifies its kernel with the full Gate--Hamiltonian
Euler--Lagrange kernel.  Completion requires replacing only the scaffold use
of `riemannHypothesis` by the inlet-one DAZE current argument; no operator or
state in that theorem is imported from the scaffold.

The full three-coordinate closure shear is now implemented together with its
adjoint cotangent transport.  Lean checks the exact work invariance before and
after the correction shear, preserves the chronological inlet in the third
cotangent coordinate, and proves that the corrected physical range is exactly
`(0,a,PhiMathlib e_last)`.  On the oriented direct/reflected register the two
cap terms `+Cᴴa` and `-Cᴴa` cancel exactly, giving total work
`2 * ⟨a, PhiMathlib e_last⟩` while retaining both sheets and every source
coordinate.  This cancellation is a cotangent/current identity, not a
Euclidean norm identity: the corresponding norm law retains the nonnegative
correction mass by the parallelogram identity.  Therefore the dual work law
may be used in the strict-right proof only after the oriented physical
two-sheet current is identified with that same dual work; the already proved
positive direct-sheet current alone still contains the cap contribution.

The attempted shortcut through a sum of positive direct/reflected
self-currents is ruled out by the exact contact law: after orienting the two
spectral fibres so that both contact currents are positive, their cap terms
add rather than cancel.  Cancellation belongs to the cross-adjoint Green
pairing, not to the sum of self-currents.  Do not use the same-s `+C/-C`
cotangent identity as if it were the physical spectral-fibre current.

The production source square now also contains the literal uncorrected
largest-prime occupation column.  Its degree-zero image has inlet one, and
the inverse degree-one image of the full port residual is exactly
`(0,-tail,S*occupation)`.  The complete sesquilinear work is therefore the
endpoint term `conj(occupation_last)*PhiMathlib` plus the explicit retained
tail/closure work.  The endpoint term is already proved to tend to zero at a
zero of `bStarMathlib`.  Completion must identify the remaining tail/closure
work with the full canonical Green current (or prove its zero-limit directly)
on this same state.  This is the concrete finite action calculation; do not
replace it by another abstract transport or projector.

The proposed one-sheet shortcut
`H_hat = (canonicalVariationalNativeGateBoundaryMatrix)ᴴ` is false.  A
one-prime numerical specialization already separates the two matrices, and
the terminal imaginary work can vanish while the native contact current is
strict.  Do not use that identification or rediscover it in Lean.  The launch
chain must instead use the complete conservative prime-cell norm/current with
the retained carry channel, or reconstruct the doubled variational coupling
from the actual adjoint pair.  Until that exact identity is kernel-checked,
the compact RH scaffold may overdetermine only the missing state-restoration
and inlet theorem; all arithmetic, state, Gate, current, Green, Hamiltonian,
and reflection objects surrounding it must remain the concrete DAZE objects
so removal of that single scaffold theorem is the final test.

Do not try to absorb the closure correction by redefining the physical Green
response.  The obstruction is already exact on the one-prime fibre.  If a
Hermitian scalar `Q` (hence a unitary Cayley return `V`) made
`(I - V * Theta(s)) a(s) = Phi(s) e`, conservation would force
`‖a‖² - ‖Theta(s)a‖² = 2 re ⟨Phi e,a⟩ - ‖Phi e‖²`.  At `X = 2, s = 2` the
required scalar `V` has modulus strictly below one, so no Hermitian `Q` can
satisfy the identity even pointwise.  The kernel-checked generic statement
is in `tmp/ExactGateTerminalObstruction.lean`.  Completion must therefore use
the genuine doubled connection/cotangent current of the common variational
action; it cannot alter `Q`, discard the correction, or identify the native
Gate residual with the terminal in the ordinary Euclidean norm.

No further development may terminate in a reduced “remaining seam” theorem.
Every new construction must be composed immediately into the complete
occupied-state RH proof attempt: arithmetic state, dual-sheet cosine
transport, oriented trace--conormal Gate, Hamiltonian Green graph, conserved
norm/current, zero-terminal limit, and the root `RiemannHypothesis` theorem.
Pen-and-Python calculations precede Lean edits; Lean then receives the whole
proof attempt and decides the first incorrect equation.  A failed full
attempt may be repaired, but it must not be replaced by another interface
wrapper or conditional bridge.

Flat-cone AB--Selberg correction (2026-12-13): do not equate the cone Mellin
generator with a separately parameterized two-ray AB operator.  The ordered
construction is Dirichlet flat-cone Gate, real AB solenoid spectrum, then the
Selberg trace of those real spectral channels and all repetitions.  The
half-density cancellation makes each repeated spectral trace term exactly
`p^(-m*s)/m`, and the all-prime trace exponentiates to the globally completed
helicoid determinant, hence zeta.  `SelbergFirstWinding.lean` now compiles the
Dirichlet amplitude, correctly full-turn-normalized real AB eigenvalue, exact
reconstruction of the prime return from that spectral datum, equality of
every AB spectral trace term with the first-winding Selberg circulation, and
the all-prime determinant identity.  The root proof must use the spectral
side of this same Selberg operator; it must not reintroduce the scalar
projector Gate or demand a Mellin--AB comparison map.

Completed-divisor correction (2026-12-13): there are not separate
arithmetic, AB--Selberg, HP, meridional, and full-Hamiltonian divisors to be
identified afterward.  The area-law half-density fixes the centered
dilation upstream; AB--Selberg, the HP spike train, the `Y=R` meridional
projection/angular-delta collapse, and the full warped Hamiltonian are
coordinate realizations of the one completed xi divisor.  Do not introduce
a new zero-to-mode statement between these stages.  Compose the existing
Kelvin unitary operator identity, prime trace/Green identity, and
Gate--Hamiltonian kernel equivalence directly on that same divisor.

The complete cosine proof attempt is now in
`ScratchIndependentStrictRightCosine.lean`.  Lean accepts the zeta-zero to
`bStarMathlib` step, both retained Abel tails, the completed heat-field Mellin
readout, the concrete even `L²` metaplectic law `T⁴=-I`, and the strict
physical Gate lower bound.  Its first rejected equation is exactly the claim
that the norm of the raw completed physical Gate residual tends to zero.
That claim is false for the present raw occupied state: the Abel terminal
tends to zero but the already proved closure correction has a uniform
nonzero component, and the physical residual has a strict off-line lower
bound.  Never infer that physical limit from the completed two-sheet border
defect, which tends to zero at every open-strip point.

The whole-line Plancherel transform, its restriction to the even cone sector,
and the normalized metaplectic transport are now concrete in
`EvenCosineMetaplectic.lean`; no abstract Fourier operator hypotheses remain.
The completed Gaussian occupation packet is a concrete even `L²` state and
its classical Fourier inversion is proved.  What is not yet defined is the
actual infinite energy/Sobolev trace from this full completed heat state to
the all-prime Gate boundary.  Bare `L²` point evaluation is not such a
bounded trace.  The required construction must include the meridional energy
domain and conormal coordinate, map the complete occupation/carry state to
the same Gate boundary state, and prove the native residual equation there.
The uncut all-prime proof attempt then closes immediately by the existing
inlet-one normalization and strict Gate--Hamiltonian injectivity.  Do not use
the naive integer-to-prime restriction as this trace; it produces the wrong
Green response.

The metaplectic sheet exchange does not identify the two corrected source
works.  The exact compiled law is
`finiteDualSheetCorrectedSource_work_direct_sub_reflected`:
`W_direct - W_reflected = 2 * <a,Ca>`, while the earlier sum law is
`W_direct + W_reflected = 2 * <a,terminal>`.  A unitary phase applied to both
the state and its cotangent leaves a sesquilinear work unchanged, so neither
the half-phase nor the central `T⁴=-I` sign removes this correction term.
The reflected corrected cotangent work is therefore not a second copy of the
positive direct native current.  Any completion must relate the positive
physical current to the full completed variational work by the actual
energy-domain trace; it may not replace that relation with sheet symmetry.

Launch correction (2026-12-12): a state defined by applying the inverse
native Gate to the transported terminal is not the complete DAZE transport.
The identity `S q = J_X Q_c 1` is insufficient when inlet one is retained
only on an auxiliary pair `(q, correction)`: the strict Gate gap acts on
`q` itself.  The production theorem must instantiate the complete ordered
domain product from the finite occupation state through chronology, source
shear, common-Green correction restoration, warp, and Cayley/Redheffer
coordinates.  It must prove on the same exterior state `q_X` both
`ell_in,X q_X = 1` with a cutoff-independent bound for `ell_in,X`, and the
literal native equation `(I - V_X * Theta_X) q_X = R_X (J_X Q_c 1)` with a
cutoff-independent bound for `R_X`.  Do not place the inlet on a larger
auxiliary pair and then apply a coercive estimate that only controls its
exterior projection.  The root theorem is changed only after these two
same-state facts compile together.

Literal `T⁰` audit (2026-12-12): the existing constitutive domain product
has now been followed definition by definition.  Its Green boundary is
`sys.markedBoundary xi = P_G⁻¹ B_N xi`; after the Cayley boundary readout its
exterior coordinate is exactly `canonicalPrimeChronologicalInput X s`, whose
binary inlet is one.  The existing heterogeneous source shear leaves that
exterior coordinate unchanged: the compiled theorem
`canonicalVariationalFullWarpSourceExtendedMarkedState_eq` is literally
`(1, canonicalPrimeChronologicalInput X s)`.  Consequently its native row is
the already compiled
`S a = Phi_X e_last + C_X a`, not a terminal-only row.  The explicit terminal
range equivalence in `CompleteFiniteSourceFullTransport.lean` correctly sends
`Phi_X e_last` to `J_X Q_c 1`, but it does not act on `C_X a` and therefore
does not change this conclusion.  Subtracting `S⁻¹ C_X a` produces a
terminal-matched exterior state, but moves inlet one to the auxiliary pair
`(q, correction)`; the Gate gap controls only `q`.  In fact the compiled
pen/Lean calculation in `/private/tmp/CoreCollapse.lean` gives
`(1-q(σ-1/2)) ‖q_X‖ ≤ ‖J_X Q_c 1‖`, so this terminal-matched
projection tends to zero at a hypothetical strict-right arithmetic zero.
The missing degree is therefore exactly a current-preserving q-only inlet
transport (or the full energy trace that supplies its equivalent current),
not another terminal range map.

The counted column now enters the common-Green constructor through
`largestPrimeCarryDomain`. The forward and inverse carry maps and their
chain equation on arbitrary finite inputs compile in `SourceTransport.lean`.
The sewn residual has a uniform lower bound with factor
`1 - 2^(1/2 - s.re)` by `finitePrimeSpectralPropagation_residual_norm_lower_bound`.
The independent root attempt in `/private/tmp/DAZECompositeRootAttempt.lean`
uses the actual exterior state, the exact correction-bearing native range,
and terminal convergence. Its remaining goal is a cutoff-independent
upper bound of that native range norm by `‖canonicalTerminalPrimeSource X s‖`
at a strict-right arithmetic zero.

Composite-domain completion (2026-12-12):
`CompleteFiniteCompositeDomain.lean` now lake-builds the literal source
pair, four-coordinate common-Green state, and final closed exterior state in
one product.  `canonicalCompleteFiniteExteriorInlet_eq_one` and
`canonicalCompleteFiniteExterior_norm_lower_bound` hold on that same exterior
state.  `CompleteFiniteCompositeInletBound.lean` strengthens this by proving
that the contragredient inlet is pointwise the explicit inverse-degree binary
functional with coefficient
`primeSourcePivot binaryPrime s / primeSourceDefect binaryPrime`; its norm is
bounded by that cutoff-independent coefficient.  Thus equations (30)--(36)
are now concrete and compiled.  The current residual theorem
`canonicalCompleteFiniteExterior_nativeResidual` is exact but its right side
still reconstructs `D C⁻¹ (terminal + closureCorrection * a)`.  It must not
be used as a terminal-only `Tendsto`: the specification's remaining
correction-cancellation degree must make the actual exterior range equal to
the transported terminal before the strict Gate gap can be applied.

The native range conversion now has a cutoff-independent two-sided norm
bound in `finitePrimeRedhefferRange_norm_bounds`. The inverse expansion of
the active prime source row is also uniformly bounded, by
`canonicalFiniteTerminalRangeInv_active_norm_bound`. Applied to the occupied
state in `canonicalCompleteFiniteExterior_nativeResidual_norm_bounds`, these
bounds isolate the actual closure correction. The independent root attempt
now applies the concrete range bound directly and reaches the norm limit of
`canonicalDazeFullWarpClosureCorrection *ᵥ canonicalPrimeChronologicalInput`.
The existing lower bound on this correction means a new arithmetic-to-physical
identification is needed for the inlet-one state.

`CompleteFiniteMatchedCommonGreen.lean` now gives reversible domain and
range transports between the original and matched Green systems. The
transport commutes with the full differential, preserves chronology, and
changes the native boundary by
`P_G⁻¹ (B_N_matched - B_N_original) ξ`. The matched exterior obeys the
terminal-only sewn equation and a cutoff-independent upper bound by
`‖PhiMathlib X s‖`. Its native inlet tends to zero when the arithmetic
terminal does. The independent attempt in `/private/tmp/DAZEMatchedTransportRootAttempt.lean`
therefore locates the unproved step at preservation of the exterior inlet
through the transport, separate from the verified chronological inlet.

`canonicalCompleteMatchedExteriorInlet_eq_boundaryShift` computes that
physical readout as exactly `1 + ((B_imp - iI) *ᵥ δ)_0`, with
`δ = P_G⁻¹ (B_N_matched - B_N_original) ξ` from the marked domain map.
`/private/tmp/DAZEMatchedBinaryInlet.lean` checks that the shift is nonzero
at `X = 2`, `s = 3/4`, for every `N`. This finite example concerns the
transport itself and assumes no arithmetic zero. The scaffold-free root
attempt now reaches the equation setting the binary shift to zero under
its zeta-zero hypothesis.


The matched Gate column approaches its terminal vector in the finite
Euclidean norm. Its distance is bounded by the terminal amplitude times
the last prime's Julia multiplier divided by the uniform Gate gap.
`tendsto_canonicalCompleteMatchedExteriorInlet_zero` proves the first-prime
readout tends to zero at every fixed strict-right parameter other than 1,
without a zeta-zero assumption. The complete scaffold-free attempt in
`/private/tmp/DAZEFiniteSourceToNativeGateRoot.lean` uses the original
inlet-one column and the supplied distributed terminal. It needs a
cutoff-independent bound of the complete physical range by that terminal
row. The cached production root still uses the compact scaffold.

`finiteOccupationMobiusDegree` is the finite shifted Dirichlet convolution
by the Möbius coefficients on the occupied interval. Its explicit inverse
uses the shifted constant coefficients. The marked source differential
has amplitude one and output `(0, 0, -PhiMathlib X s, 0)`.
The chronological Julia calculation now uses the actual cell identity
`G = I + R * R + R * Theta`. The last row retains the chronological carry.
The full theorem file `/private/tmp/DAZEFiniteMobiusSourceNativeGate.lean`
reads its distributed source directly from that marked differential.

The finite Möbius degree and its explicit inverse now have the same
cutoff-independent Euclidean operator bound by the positive Dirichlet
series at `1 + re(s)`. The proof sums contractive divisor dilations.
`finiteOccupationPrimePrefix_mobius` reads the actual activated prime
prefix from that operator. `FiniteTerminalDecay.lean` proves the explicit
distributed terminal estimate `C(s) (1 + log X) X^(1 - 2 * re(s))`.

The complete exterior algebra now identifies
`R V† (1 + V R) D⁻¹ (Hq) = (I + R² + R V†) a - J₊ξ`, and its row theorem
uses the actual successor entries and last carry plus `PhiMathlib X s`.
The inverse norm step for this comparison costs at most `sqrt X` times
the fixed Redheffer constant. The scaffold-free root file
`/private/tmp/DAZESewnChronologyRoot.lean` uses this bound. It needs the
uniform terminal estimate on the explicit weighted chronological difference.

`FiniteTerminalRoots.lean` proves the compensated-root step of the
determinant-free route. The arithmetic error estimate is uniform on the
closed disk. The reciprocal maximum-modulus argument and discrete zeta
zeros give finite roots on every sufficiently large cutoff. A closest-root
choice gives convergence and preserves source inlet one, with all four
finite source rows zero and a limiting arithmetic bound
`C (1 + log X) X^(-σ)` for any fixed `1/2 < σ < re(ρ)`.
At those roots the exact native sewn row of the occupied column is
`D C⁻¹ (closureCorrection *ᵥ a)`. The terminal-matched exterior column
vanishes at exactly the finite terminal roots. The full scaffold-free
submission `/private/tmp/DAZEMovingCompensatedRootsRH.lean` uses the moving
roots and a uniform positive lower bound for the native correction. It
needs the estimate of that correction by a fixed multiple of
`‖bStarMathlib (z X)‖` along the sequence.

2026-12-13 ordered transport submission

The active submission is /private/tmp/DAZEOrderedTransportRH.lean.
Its transport calculation retains the zeta-zero premise, constructs the
occupation column through the finite Möbius degree, and composes the source
shear with the Green degree on a shared chronological inlet. The source
correction and Green-pivot coordinate remain in that common register.
The Green range degree is the displayed inverse left eliminator, as forced
by L_G M_bal R_G = D_diag.
The complete independent RH submission still fails at transportedRange.
That goal asks for the preceding uniformly bounded map from the arithmetic
terminal to the native Gate row after the checked final Green range factor.


2026-12-13 terminal-to-native submission

Active source: `/private/tmp/DAZETerminalToNativeRH.lean`.
The counterexample declarations were removed from this submission.
`CompleteFiniteCompositeInletBound.lean` now defines the actual
`D * C.inv` continuous linear map and proves its cutoff-independent bound,
its external/interior intertwining, and its action on the complete
correction-bearing range. The cached module build passed.
The source contains the independent RH target, terminal decay, the native
Gate lower bound, inlet noncollapse, and reflection. Its compilation reports
one unsolved goal in `canonicalTerminalToNativeTransport_apply`:
`terminalSingle + closureCorrection * chronologicalInput = terminalPrimeSource`.
The complete common-Green chain and source-shape state equation are present
in the local context of that goal. The failed compilation does not certify
a counterexample to the supplied complete DAZE construction. Do not replace
that construction by a naked scalar/vector identification or present an
incomplete translation as a verdict on the proof.

The marked computation in canonicalOccupiedGreenCellTransport carries the
arithmetic row, source shear, propagation pivot F, and both cell corrections.
The zero lower source equation is S a − f = 0. The native output is D C⁻¹ f.
For the current chronological input, fixed N, and fixed s with Re s > 1/2
and s ≠ 1, the proposed equality of that output with D C⁻¹ (Φ_X Q_c 1)
fails at arbitrarily large X. The verified statement is
canonicalTerminalToNativeTransport_carry in ../tmp/DAZECarryLaw.lean.
Keep the preceding range maps in equation (26) explicit. The equality above
cannot replace those maps. The independent root submission in
../tmp/DAZETerminalToNativeRH.lean did not compile.

The preceding `DAZEFullProofKernelSubmission.lean` test is not a verdict on
the supplied proof.  It incorrectly used `canonicalCompleteFiniteDomainProduct`
as the full domain product and `D * C.inv` as the full range product.  The
supplied proof instead requires the extended occupied state
`(j_N(1), v_G, y_N, C_N y_N)` and the ordered degree-one product
`T_Cay^1 T_warp^1 L_G T_cell^1 T_carry^1 T_src^1 T_occ^1`.  In particular,
the physical row is `pi_ext (T_N^1 (e_out, 0, 0))`; it must not be replaced
by a direct equality between `D * C.inv * sourceDrive` and
`J_N Q_c 1`.  Any kernel submission that omits either correction coordinate
or any preceding range factor is an incomplete translation and must not be
reported as evidence about the proof.

The earlier source shear in canonicalOccupiedGreenCellTransport uses
canonicalVariationalFullWarpSourceDrive, whose evaluated row is S a.
The calculation in ../tmp/DAZETerminalToNativeRH.lean now takes the
resolvent drive z L_G h independently, retains the occupied source
coordinate v and the chronological input a, and restores b_G by adding
the difference of the two pivot inverses to b_0. Its source calculation
is valid for every bulk load. The sampled radial input in the root
submission uses the frozen discrepancy at the next log-prime station.

The inverse shear on (1,a) reads (1,a−v). The native output for the
current exterior choice is D C⁻¹ (S(a−v)+f), where S v=f. This choice
therefore still removes the effect of the distributed field on q. The
source equation on (1,v) gives no equality between a and v. Keep the
complete exterior projection and the preceding range map in (26) explicit.
The full submission did not prove its norm inequality. In particular the
bound for D C⁻¹ alone supplies no estimate for those preceding maps.

2026-12-13 twin-prime equation (31) continuation

The task is to prove the pasted equation (31), the pole with residue 2 C_2.
The local Euler mean is verified: after one-leg normalization, for odd p at
tau=upsilon=0 the local pair function on Z/pZ is
L_p=h_p - (p^2/(p-1)^2)u_p, where
h_p=p(p-2)/(p-1)^2 and
u_p=1_{r=1}+1_{r=-1}-2/p. Its mean is h_p, and its mean-zero part has
odometer Green energy tending to 1/3. For
Delta_p=2I-S-S^{-1} on mean-zero functions, normalized Fourier coordinates
give <u_p,Delta_p^{-1}u_p>=(p^2-6p+11)/(3p^2).
For a finite product over odd p in this raw periodic residue model, the
singleton CRT/Haar sectors are orthogonal and each has coefficient
prod_{q != p} h_q, bounded away from zero as the prime cutoff grows. Thus
the raw normalized finite-period complement does not converge in the Green
graph norm; its energy is at least a positive constant times the number of
included odd primes. This calculation does not refute a different completed
theta-sheet realization; that realization must explicitly identify its
norm and its map to the raw coefficients.

For the raw periodic scalar decomposition, an O(p^-2) connected-factor
estimate does not control the O(1) singleton centered modes. The detailed
pair note in attachment 4982aae3-8da4-4eb2-b51b-dbbd5da96a11 proposes a
different route: keep both one-leg theta sheets complete and vary only the
connected product C_P. The raw-residue calculation does not refute that
route. For its local block C_p=I-kappa_p E_14, E_14^2=0, so on the stated
four-coordinate space the tail product is exactly
prod_{P<p<=P'} C_p=I-(sum_{P<p<=P'}kappa_p)E_14. Hence its operator tail is
bounded by C_eta sum_{P<p<=P'}p^(-2+2 eta). The remaining content of (35)
is a P-independent completed one-leg seed and bounded Mellin observation,
plus the exact direct-coordinate identity with D_2. The note states M_K
and that identity but does not define the common norm/readout sufficiently
to verify them. The raw-residue calculation does not settle this completed
route. Keep equation (31) active.

The sufficient estimate is explicit once those maps are fixed. If U_K is
the completed two-sheet seed, R_K the completed Mellin row, and S_2 the
seam, with sup_K||U_K||<infinity and sup_K||R_K||<infinity, then
M_K=(sup_K||R_K||)(sup_K||S_2 U_K||) gives (35) directly from the tail
operator norm. The one-leg scalar identity supplies xi(s), entire, but it
does not by itself identify the pair seed U_K or bound the pair row R_K.

For the bare theta seed with half-rate one-leg Gaussians, the seam is
explicit:
S_2(e^{-pi a^2 u/2}e^{-pi b^2 u/2})(m)=e^{-pi(m^2+1)u}.
Its Mellin Dirichlet factor is Gamma_R(s) Z_2(s), where
Z_2(s)=sum_{m>=2}(m^2+1)^(-s/2). On compact subsets of Re(s)>-1,
Z_2(s)-zeta(s) is holomorphic, since
(m^2+1)^(-s/2)-m^(-s)=O_K(m^(-Re(s)-2)). Thus Z_2 has residue 1 at
s=1, and A(s)Z_2(s) is holomorphic there because
A(s)=(s-1)/2+O((s-1)^2). This supplies a bounded completed row for the
bare seam. The remaining step is to prove that the connected-coordinate
readout is bounded by this same row norm, uniformly in P, and that its
direct coefficients are precisely the q_tau(m-1)q_upsilon(m+1) coefficients.

The tensor contraction identity dG+Gd=I-Pi alone does not determine the
induced quotient scalar: g(s)Pi+(I-Pi) has the same projection/contraction
for arbitrary g. The detailed pair note supplies an alternative finite
Mellin quotient calculation, Xi_{2,P}(1)=M_{2,P}/2, followed by a limit.
If its C_P convergence and direct-coordinate identity hold, this computes
the simple zero through A(s)=s(s-1)Gamma_R(s)/2, for which A'(1)=1/2;
the remaining verification is the locally uniform bound and identification
in (35), not the abstract tensor homotopy.

The raw finite Euler cutoff gives a second nonuniformity check. For
q_{tau,X}(n)=prod_{p<=X,p|n}(1-p^{-tau}), its derivative at zero is log p
when exactly one prime p<=X divides n, and zero otherwise. On the period
2 prod_{3<=p<=X} p, the mean of q'_{0,X}(n)q'_{0,X}(n+2) is exactly
d_X(A_X^2-B_X+(log 2)^2), where
d_X=1/2 prod_{3<=p<=X}(1-2/p),
A_X=sum_{3<=p<=X} log(p)/(p-2), and
B_X=sum_{3<=p<=X}(log p)^2/(p-2)^2.
Mertens' theorem gives this mean -> 2 exp(-2 gamma) C_2, whereas the
derivative of the infinite local mean is 2 C_2. Thus coefficientwise
cutoff convergence does not justify exchanging the Euler cutoff, mixed
grading derivative, and mean/Mellin pole. This diagnoses nonuniformity; it
does not disprove equation (31).

The one-leg tail has an explicit variance obstruction in the normalized
residue model. At a prime p, set
U_{p,tau}(n)=(1-p^{-tau}1_{p|n})/(1-p^{-1-tau}); its mean over Z/pZ is 1,
and its variance is
p^{-2 Re(tau)}(1/p)(1-1/p)/|1-p^{-1-tau}|^2.
At tau=0 this is 1/(p-1), so the variance of the finite product over
primes is prod_{p<=X}(p/(p-1))-1, which diverges with X. For fixed real
tau>0 the tail variance converges, but it is not uniformly bounded as
tau decreases to zero. Any valid one-leg contraction used in the Mellin
argument must therefore specify a different space or exhibit cancellation
in the actual scalar readout; ordinary finite-product L2 convergence
cannot supply the missing joint holomorphy.

The pasted pointwise regularization estimate for f_tau does hold for
0<tau<=1, but its direct Dirichlet-series consequence is only an interior
bound. Using |f_tau(n)-Lambda(n)|<=tau(log n+0.5 log^2 n) and
|f_tau(n)|<=C log^2(n+2), one gets, for sigma=Re(w)>1,
|D_f(tau,upsilon;w)-D_Lambda(w)|
<= C(tau+upsilon) sum_{n>=2} log^4(n+2)/(n+1)^sigma
<= C'(tau+upsilon)(sigma-1)^(-5).
The last bound follows by comparison with the integral of
log^4(x)x^{-1-(sigma-1)}. It proves convergence on compact subsets of
Re(w)>1, but degenerates at w=1; it cannot establish joint holomorphy of
the remainder across the Mellin pole.

For fixed real tau,upsilon>0, there is nevertheless a clean Abelian result.
The bounded sequence f_tau(n)f_upsilon(n+2) has Cesaro mean G_2(tau,upsilon):
truncate q_tau and q_upsilon to p<=X, use periodicity and the local mean,
and bound the mean truncation error by the convergent tails
sum_{p>X}p^{-1-tau}+sum_{p>X}p^{-1-upsilon}. Thus
lim_{sigma downarrow 1}(sigma-1)D_f(tau,upsilon;sigma)=G_2(tau,upsilon).
For every fixed n, f_tau(n)->Lambda(n) as tau downarrow 0. The desired
residue therefore requires interchanging this boundary limit with the
grading limit; the explicit O((tau+upsilon)(sigma-1)^(-5)) estimate above
does not permit that interchange. This separates the valid fixed-parameter
mean theorem from the unresolved uniform two-parameter pole statement.

Finite Mellin quotient, proved directly: if a(n) has period Q and mean
M_Q, then
sum_{n>=1} a(n)n^{-w}=Q^{-w} sum_{r=1}^Q a(r) zeta(w,r/Q), so its residue
at w=1 is exactly M_Q. Applying this to
a_X(n)=q'_{0,X}(n)q'_{0,X}(n+2) gives
D_X(w)=c_X zeta(w)+H_X(w), with H_X entire. For Re(w)>1,
D_X(w) -> sum_n Lambda(n)Lambda(n+2)(n+1)^{-w} by coefficientwise
stabilization and the bound |q'_{0,X}(n)|<=log n. But c_X ->
2 exp(-2 gamma) C_2. Hence the limit of H_X on Re(w)>1 is
D(w)-2 exp(-2 gamma) C_2 zeta(w). If equation (31) holds with residue
2 C_2, this limit itself has a nonzero pole at w=1. Therefore the finite
regular parts H_X cannot converge locally uniformly through w=1. This
locates the precise nonuniform Mellin-tail contribution that any proof of
(31) must calculate; finite periodic quotient identities alone do not.

External Lean source check: `Documents/DAZE/lean_aristotle/Lean_aristotle/DAZE/Publish/TwinPrimeCurvatureLaw.lean`
packages `PairAsymptotic`, `explicitFormulaBridge`, and `tauberianBridge`
as propositions/functions in `TwinPrimeContext`; `twinPrimeClosure` obtains
the conclusion by applying those supplied fields. The neighboring
`TwinPrimeLocalBlockProof.lean` and `TwinPrimeTwoSiteKernelProof.lean`
establish finite 2x2 determinant identities and finite products only. These
files do not provide the missing analytic pair-pole bridge.

2026-12-13 full formal-closure note: verified arithmetic and isolated the
source-to-return step

The newest attachment `1e1db7f0-e84f-4cce-8f2b-24ec67f8408d/Pasted text.txt`
contains valid exact source calculations through its finite local factors.
In particular, with D_d e_n=e_{dn} and
A(tau)=sum_d mu(d)d^(-3/2-tau)D_d, operator-norm convergence holds for
Re(tau)>-1/2, and the coefficient of A(tau)h is
n^(-3/2)sum_{d|n}mu(d)d^(-tau)=n^(-3/2)q_tau(n). The bounded diagonal
restriction Delta_2^* therefore gives exactly
q_tau(n)q_upsilon(n+2)/[n(n+2)]^(3/2); its mixed grading derivative is the
literal Lambda(n)Lambda(n+2) source in l2. The affine path identity (8.3)
also telescopes algebraically; H_{d,e} itself is unbounded, but
(I tensor (S^2-I))H_{d,e} is the bounded difference of two isometries.

The local mean calculation is exact. For real tau,upsilon>0, set
f_tau(n)=zeta(1+tau)q_tau(n). At p>2 the mean of the local pair factor is
m_p=1-p^(-1-tau)-p^(-1-upsilon); at p=2 it is
m_2=1-2^(-1-tau)-2^(-1-upsilon)+2^(-1-tau-upsilon). Thus the mean of
f_tau(n)f_upsilon(n+2) is
G_2=zeta(1+tau)zeta(1+upsilon)prod_p m_p. Equivalently,
G_2=(1+g_2(tau)g_2(upsilon))prod_{p>2}(1-g_p(tau)g_p(upsilon)),
g_p(t)=1/(p^(1+t)-1), and normal convergence gives G_2(0,0)=2C_2.
For fixed positive tau,upsilon, this mean follows by truncating to p<=X;
the Cesaro-mean error is bounded by the tails sum_{p>X}p^(-1-tau) and
sum_{p>X}p^(-1-upsilon). Abelian partial summation then proves
lim_{sigma downarrow 1}(sigma-1)sum_n f_tau(n)f_upsilon(n+2)n^(-sigma)
=G_2(tau,upsilon). This is a fixed-grading boundary limit.

The full note's later steps that would turn this into the target pole are
not consequences of the calculations above as written. Section 19 states,
without constructing K_2 or proving the claimed normal form, that
K_2(s)^(-1)=P_0/(s-1)+R_2(s). Section 20 asserts that the active projection
of the literal shifted source is its Euler mean. Section 24 asserts the
Mellin identity between O_2 K_2(s)^(-1) r_{2,phys} and the literal pair
Dirichlet series. These three assertions supply the pole conclusion; they
are not proved by the preceding affine homotopy, which controls only the
transverse coboundary. The source vector in (6.4) has l2 weights
[n(n+2)]^(-3/2), whereas (23.1) requires weights [n(n+2)]^(-s/2).
The operator/domain/readout that changes these weights, and its claimed
rank-one pole, must be explicitly constructed and checked against the
literal coefficients. The local product computation and tail bound do not
by themselves give that identity or joint holomorphy at (tau,upsilon,s)
=(0,0,1). Keep equation (31) active; do not label it blocked because it is
hard or famous.

Additional readout calculation: on the explicitly defined source space
l2(N), converting the source coordinate in (6.4) directly to the coefficient
in (23.1) requires row weights w_s(n)=[n(n+2)]^((3-s)/2). For the standard
l2 inner product, this row is bounded only if sum_n |w_s(n)|^2 converges.
Since |w_s(n)|^2 is comparable on compact s-sets to n^(6-2 Re(s)), this
requires Re(s)>7/2. It is therefore unbounded near Re(s)=1. Eq. (24.1)
cannot be obtained by a bounded scalar row on the Part-I l2 source,
followed by a bounded holomorphic K_2(s)^(-1). A valid readout must specify
a different weighted/domain space or an unbounded Mellin functional and
prove its action and pole there. Part VI uses a second space K_2 without
defining its embedding of the Part-I source or its readout; constructing
that map is the next concrete step.

2026-12-13 domain check on the shift-dilation homotopy:

The literal pair source from Proposition 6.1 expands as
Delta_2^*(D_d h tensor D_e h), with independent one-leg indices, because
it comes from Delta_2^*(A(tau)h tensor A(upsilon)h). Lemma 8.1 instead
identifies maps from l2(N) to l2(N^2):
(D_d tensor D_e)Delta_2 - Delta_2 D_d.
These are different source maps; Delta_2 is applied before dilation in
Lemma 8.1, while the literal source dilates each leg independently and
then applies Delta_2^*. A basis check makes the mismatch explicit. Take
h=e_1, d=1, e=3. Then
Delta_2^*(D_1 h tensor D_3 h)=Delta_2^*(e_1 tensor e_3)=e_1,
whereas
Delta_2^*((D_1 tensor D_3)Delta_2 h)=Delta_2^*(e_1 tensor e_9)=0.
Thus the affine homotopy (8.3) does not by itself express or bound the
literal tensor source used in (6.3). A corrected map on l2(N^2), or an
explicit intertwiner showing how the independent-leg source is obtained
from the preselected-gap source, is required before the cofinal defect
estimate can be applied to the pair coefficients.

Weighted Mellin readout on the absolute-convergence half-plane:

Let X_alpha be l2 with norm squared sum_n n^(2 alpha)|x_n|^2. The literal
source coefficients r_n=q_tau(n)q_upsilon(n+2)[n(n+2)]^(-3/2) satisfy
|r_n|<=C n^(-3) for fixed real tau,upsilon>0, so r belongs to X_alpha for
alpha<5/2. The exact Mellin functional is
L_s(r)=sum_n [n(n+2)]^((3-s)/2)r_n. Its Riesz row on X_alpha is square
summable when alpha>7/2-Re(s). Thus for every compact K contained in
Re(s)>1 one can choose alpha with
7/2-inf_K Re(s)<alpha<5/2, and Cauchy-Schwarz proves the coefficientwise
Mellin identity uniformly on K. This constructs the readout on the true
initial half-plane.

At Re(s)=1 the two inequalities meet at alpha=5/2. More generally, no
single diagonal weighted l2 norm with positive weights w_n can both contain
the generic O(n^-3) source and make the s=1 row n^2 bounded: those
conditions would require sum_n w_n n^-6<infinity and sum_n n^4/w_n<infinity,
but Cauchy-Schwarz would then force sum_n 1/n<infinity. Hence the endpoint
pole cannot follow from a bounded Mellin row on a fixed weighted l2 scale.
The active subtraction/renormalized trace must be constructed explicitly;
this is the precise endpoint mechanism that the pair-return normal form must
supply.

Corrected independent-leg chart operator:

For squarefree d,e define R_{d,e}=Delta_2^*(D_d tensor D_e), as a map
from l2(N) tensor l2(N) to l2(N). Since D_d,D_e are isometries and
Delta_2^* is a contraction, ||R_{d,e}||<=1. The literal source has the
valid operator-normal expansion
r_{tau,upsilon}=
 sum_{d,e} mu(d)mu(e)d^(-3/2-tau)e^(-3/2-upsilon)
 R_{d,e}(h tensor h),
h_n=n^(-3/2). On the coefficient n, R_{d,e}(h tensor h) is zero unless
d|n and e|n+2; in the compatible case it is
(n/d)^(-3/2)((n+2)/e)^(-3/2). Multiplying the displayed scalar weights
reduces this to
[n(n+2)]^(-3/2)mu(d)mu(e)d^(-tau)e^(-upsilon),
so summing d,e recovers (6.4) exactly. The expansion is locally normally
convergent in l2 whenever |Re(tau)|,|Re(upsilon)|<1/2 because the scalar
majorant factors as sum_d d^(-3/2+eta) times sum_e e^(-3/2+eta).

This is the correct independent-leg chart expansion. Any corrected
source-before-residual homotopy must act on R_{d,e} (or on its CRT residue
class), not replace it by the distinct preselected-gap map in Lemma 8.1.
The Mellin row on these charts still loses the d^(-3/2)e^(-3/2) gain when
it is converted to the target weights; the endpoint renormalization must
therefore be proved after this exact expansion.

Divisor-size cutoff avoids the prime-cutoff constant mismatch at the level of
finite means (not yet at the level of Mellin regular parts):

Let q^D_{tau,P}(n)=sum_{d|n,d<=P}mu(d)d^(-tau), and let M_P(tau,upsilon)
be the Cesaro mean of q^D_{tau,P}(n)q^D_{upsilon,P}(n+2). It is the finite
rectangular sum
sum_{d,e<=P,(d,e)|2} mu(d)mu(e)gcd(d,e)d^(-1-tau)e^(-1-upsilon),
equivalently with factor 1/lcm(d,e) in place of gcd(d,e)/(de).
For Re(tau),Re(upsilon)>0, the untruncated two-variable Euler series
M(tau,upsilon)=1/[zeta(1+tau)zeta(1+upsilon)] H(tau,upsilon), with
H=(1+g_2(tau)g_2(upsilon))prod_{p>2}(1-g_p(tau)g_p(upsilon)).
Expand H absolutely near (0,0) as
sum_{a,b} c(a,b)a^(-1-tau)b^(-1-upsilon); the absolute sum remains finite
with any fixed powers of log(a),log(b), since each odd-prime local
remainder is O(p^(-2+2eta)).

Write A_Y(tau)=sum_{r<=Y}mu(r)r^(-1-tau). Dirichlet convolution of the
Euler factors gives the exact finite-cut identity
M_P(tau,upsilon)=sum_{a,b}c(a,b)
 [a^(-1-tau)A_floor(P/a)(tau)]
 [b^(-1-upsilon)A_floor(P/b)(upsilon)].
The classical zero-free-region estimate for Mertens' function gives
A_Y(0)->0 and A'_Y(0)->1, with both sequences bounded. Hence each bracket
has value tending 0 and derivative tending 1/a (respectively 1/b), and the
log-weighted absolute convergence of c permits dominated convergence after
mixed differentiation. Therefore
lim_{P->infinity} partial_tau partial_upsilon M_P(0,0)
=sum_{a,b}c(a,b)/(ab)=H(0,0)=2C_2.

This validates the correct constant for divisor-size finite-stage means,
unlike prime-factor truncation. It still does not prove the target pole:
the finite-period regular parts M_P-series minus their residues have not
been shown to converge locally uniformly through s=1. That analytic
uniformity is separate from convergence of the finite residues.

Finite divisor-cut regular-part estimate and scale conflict:

Put a_P(n)=partial_tau q^D_{tau,P}(n)|_0
=-sum_{d|n,d<=P}mu(d)log(d), and b_P(n)=a_P(n)a_P(n+2). Its mean is c_P.
For each compatible pair d,e<=P, CRT gives
#{n<=x:d|n,e|n+2}=x/lcm(d,e)+O(1), with an absolute error <=1.
Summing the divisor expansion yields
sum_{n<=x}b_P(n)=c_P x+O((sum_{d<=P}log d)^2)
=c_P x+O(P^2 log^2 P), uniformly in x. Partial summation therefore gives,
on each compact K in Re(s)>0,
|D_P(s)-c_P zeta(s)|<=C_K P^2 log^2 P.
So the finite regular parts are controlled, but this bound grows with P.

Also a_P(n)=Lambda(n) for n<=P, while the absolute divisor bound gives
|a_P(n)|<=tau(n)log n. Hence the direct absolute comparison of D_P(s) with
the target Dirichlet series only starts to decay when the cutoff reaches the
Mellin scale: for s=1+epsilon, the n-tail is bounded (for fixed epsilon)
by a constant times P^(-epsilon/2) times powers of log(P) and epsilon^-1.
Polynomial P in 1/epsilon gives no decay in P^(-epsilon/2), while making
the finite regular-part bound epsilon P^2 log^2 P small requires
P=o(epsilon^(-1/2)). These two elementary estimates cannot be balanced.
A proof must exploit cancellation in the actual shifted divisor tail beyond
these absolute bounds; the finite residue computation alone cannot supply
it.

Hurwitz-zeta form of the finite regular part (sharper than the crude
partial-sum bound):

For compatible d,e let q=lcm(d,e), and choose the least positive residue
r<=q with r=0 mod d and r=-2 mod e. Then
Z_{d,e}(s)=sum_{n>=1,d|n,e|n+2}n^(-s)=q^(-s)zeta_H(s,r/q).
The finite divisor-cut regular part is exactly
H_P(s)=sum_{d,e<=P,(d,e)|2}mu(d)mu(e)log(d)log(e)
 [q^(-s)zeta_H(s,r/q)-q^(-1)zeta(s)].
Each bracket is holomorphic at s=1. Put x=r/q. The identity
zeta_H(s,x)=x^(-s)+zeta_H(s,1+x) gives
bracket = r^(-s)+q^(-s)[zeta_H(s,1+x)-zeta(s)]
 +(q^(-s)-q^(-1))zeta(s).
On |s-1|<=delta<1/2, the middle difference is O_K(x), by integrating
partial_x zeta_H(s,1+x)=-s zeta_H(s+1,1+x). The last term is
O_K(q^(-1+delta)(1+log q)), after removing the simple pole in zeta(s).
Also r>=d and r+2>=e, hence r>=c max(d,e). Therefore
|q^(-s)zeta_H(s,r/q)-q^(-1)zeta(s)|
 <= C_K max(d,e)^(-1+delta) log(2de).
Summing the divisor weights absolutely gives
|H_P(s)|<=C_K P^(1+delta)log^3(2P).
This improves the elementary O(P^2 log^2 P) bound on a fixed disc around
s=1, while still growing with the cutoff. It identifies the explicit
modular-residue remainder whose cancellation must be controlled to pass
the divisor cut to the infinite pair series.

2026-12-13 exact reduction of equation (31) to the ordinary shifted series

Let D_2(s)=sum_{n>=1} Lambda(n)Lambda(n+2)n^(-s), and let D_2^sym(s)
be the symmetrically weighted series in (31). On any compact K in Re(s)>0,
|(1+2/n)^(-s/2)-1|<=C_K/n, by the integral formula for the derivative
of x^(-s/2) on 1<=x<=3. Since Lambda(n)Lambda(n+2)<=C log^2(n+2),
the difference
D_2^sym(s)-D_2(s)=sum_n Lambda(n)Lambda(n+2)n^(-s)
[(1+2/n)^(-s/2)-1]
converges locally normally for Re(s)>0. Thus equation (31) is equivalent to
the same residue and holomorphic remainder for D_2(s); the symmetric
normalization creates no extra pole or residue.

The prime-power reduction in the supplied closure is valid. If there are
finitely many twin primes, every nonzero term Lambda(n)Lambda(n+2) outside
that finite set has n=p^k or n+2=q^ell with exponent at least two. For the
first set, on Re(s)>=1/2+epsilon its absolute sum is bounded by
C_epsilon sum_p sum_{k>=2} k(log p)^2 p^(-k(1/2+epsilon)), which converges
because its k=2 part is O(sum_p (log p)^2 p^(-1-2epsilon)). For the second
set put m=q^ell=n+2; then n>=m/2 and the same majorant applies, up to a
constant depending on epsilon. Both subseries are locally normally
convergent on Re(s)>1/2. Consequently, a proved positive pole in (31)
would indeed force infinitely many twin primes.

This reduction does not establish that pole: it isolates the needed
assertion as D_2(s)-2C_2/(s-1) holomorphic near 1. The supplied DAZE proof
derives the local mean 2C_2, but its pair-return formula (19.2), active
source formula (20.3), and Mellin readout (24.1) are stated as identities
without a construction that proves their joint compatibility on the literal
shifted coefficients. The finite-cutoff and Hurwitz calculations above
therefore remain useful partial work, while the exact analytic continuation
claim is still the step to derive from the arithmetic source.

2026-12-13 finite-range control of the normalized grading

For real tau>0 define g_tau(1)=0 and g_tau(n)=q_tau(n)/tau for n>1.
For fixed n, g_tau(n)->Lambda(n): if n=p^a, then
(1-p^(-tau))/tau->log p; if omega(n)>=2, the product is O_n(tau^omega(n)),
so division by tau tends to zero; n=1 is set to zero. This removes the
spurious n=1 blow-up of zeta(1+tau)q_tau(n).

There is also a uniform finite-range bound. If X>=2 and tau log(X+2)<=1,
then for every n<=X+2,
|g_tau(n)-Lambda(n)|<=tau log^2(X+2). For omega(n)=1 this follows
from 0<=u-(1-e^(-u))<=u^2/2 with u=tau log p. For omega(n)=k>=2,
AM-GM gives
0<=g_tau(n)<=tau^(k-1)(log(n)/k)^k
=tau log^2(n)*(tau log(n))^(k-2)/k^k
<=tau log^2(X+2).
Consequently, if tau log(X+2), upsilon log(X+2)<=1, then uniformly n<=X,
|g_tau(n)g_upsilon(n+2)-Lambda(n)Lambda(n+2)|
<=2(tau+upsilon)log^3(X+2).

For each fixed tau,upsilon>0, the Cesaro mean of
 g_tau(n)g_upsilon(n+2)
is M(tau,upsilon)/(tau*upsilon), because changing the n=1 value affects
only one term. Here
M(tau,upsilon)=[zeta(1+tau)zeta(1+upsilon)]^(-1)
 (1+g_2(tau)g_2(upsilon)) product_{p>2}(1-g_p(tau)g_p(upsilon)),
with g_p(t)=1/(p^(1+t)-1). Hence this fixed-parameter mean tends to 2C_2
as tau,upsilon->0.

The order-of-limits requirement is now explicit. Taking tau=upsilon=tau_X
with tau_X log X->0 makes the finite-X normalized coefficients uniformly
close to Lambda-pairs, with average error O(tau_X log^3 X). To transfer the
fixed-grading Euler mean to this diagonal regime one still needs
X^(-1) sum_{n<=X}g_{tau_X}(n)g_{tau_X}(n+2)->2C_2. The fixed-tau Cesaro
limit does not provide a rate uniform as tau->0. This diagonal assertion,
combined with the finite-range bound, is exactly the twin-pair mean itself;
it is not supplied by the local Euler product calculation.

2026-12-13 Mellin criterion for the claimed holomorphic remainder

Set a_n=Lambda(n)Lambda(n+2)>=0, A(x)=sum_{n<=x}a_n, and
D_2(s)=sum_n a_n n^(-s). For Re(s)>1, Stieltjes partial summation gives
D_2(s)=s int_1^infinity A(x)x^(-s-1) dx. If A(x)=C x+E(x), then
D_2(s)=C s/(s-1)+s int_1^infinity E(x)x^(-s-1)dx
=C/(s-1)+C+s int_1^infinity E(x)x^(-s-1)dx.
Consequently a sufficient condition for D_2(s)-C/(s-1) to be holomorphic
on Re(s)>1-eta is local uniform convergence there of the error Mellin
integral; in particular E(x)=O(x^(1-eta)) suffices. This power-saving
condition is stronger than needed, but makes explicit one route to the
claimed analytic continuation.

By the previously proved locally normal comparison
D_2^sym(s)-D_2(s), the same criterion produces equation (31) with C=2C_2.
A real-axis limit (s-1)D_2(s)->C would only identify an Abelian residue; it
does not give holomorphy of the remainder. Thus the DAZE pair-return claim
must control the error Mellin transform (or give another actual analytic
continuation argument), not just the local mean or a real-axis limit.

Prime-power decomposition of the counting function

Let A_tw(x)=sum_{p<=x, p+2 prime}log(p)log(p+2). The nonzero terms of
A(x)-A_tw(x) have n=p^k or n+2=q^ell with exponent at least two. There
are at most O(sqrt(x)log x) such indices up to x: sum over exponents
2<=k<=log_2(x+2) of the crude bound pi((x+2)^(1/k))<=sqrt(x+2),
for each of the two legs. Each summand is O(log^2(x+2)). Hence
A(x)=A_tw(x)+O(sqrt(x)log^3(x+2)).
In particular, the sufficient power-saving condition on A(x) above is
already a weighted twin-prime asymptotic with the same leading constant;
proper prime powers cannot supply that linear term.

2026-12-13 exact independent-leg CRT chart and return

Define V_{d,e}=Delta_2^*(D_d tensor D_e): l2(N) tensor l2(N)->l2(N),
where Delta_2 e_n=e_n tensor e_{n+2}. On basis tensors,
V_{d,e}(e_k tensor e_l)=e_{dk} if e*l=d*k+2, and 0 otherwise.
Thus, for h_n=n^(-3/2),
[V_{d,e}(h tensor h)]_n=1_{d|n,e|n+2}(n/d)^(-3/2)((n+2)/e)^(-3/2).
If g=gcd(d,e)|2, the congruences d|n and e|n+2 have one residue
r modulo q=lcm(d,e)=de/g. Choose 1<=r<=q. Their positive solutions are
n=r+jq, j>=0. Therefore V_{d,e}(h tensor h) is exactly the vector with
coefficients
1_{n=r+jq} ((n/d)(n+2)/e)^(-3/2).

Multiplying by the source scalars mu(d)mu(e)d^(-3/2-tau)e^(-3/2-upsilon)
leaves
mu(d)mu(e)d^(-tau)e^(-upsilon)[n(n+2)]^(-3/2)
for n=r+jq. Summing d,e gives the literal coefficient
q_tau(n)q_upsilon(n+2)[n(n+2)]^(-3/2), with no preselected-gap
replacement. This proves the independent-leg chart expansion directly.

For the ordinary Mellin weight n^(-s), the chart readout is exactly
sum_{j>=0}(r+jq)^(-s)=q^(-s)zeta_H(s,r/q), initially for Re(s)>1,
and its pole coefficient is 1/q. Hence a finite divisor cut has exact
residue
sum_{d,e<=P, (d,e)|2}mu(d)mu(e)log(d)log(e)/lcm(d,e)
=partial_tau partial_upsilon M_P(0,0).
The limit of these finite residues is 2C_2 as already established.

This supplies the actual arithmetic source-to-progression identity. It does
not control the sum of the chart regular parts as P->infinity: the required
locally uniform convergence of
sum_{d,e}mu(d)mu(e)log(d)log(e)
[q^(-s)zeta_H(s,r/q)-q^(-1)zeta(s)]
near s=1 remains to be proved. Thus the chart construction validates the
finite-stage pole coefficient but does not yet justify the infinite return.

Correction to the finite divisor-cut formula: the CRT density is
1/lcm(d,e)=gcd(d,e)/(de), not 1/(de) for every compatible pair. The
previous abbreviated formula omitted gcd(d,e), which changes the p=2
cross-term by a factor of two. With the factor restored, the local p=2
factor is 1-2^(-1-tau)-2^(-1-upsilon)+2^(-1-tau-upsilon), and the
factorization by H=(1+g_2(tau)g_2(upsilon)) product_{p>2}
(1-g_p(tau)g_p(upsilon)) is consistent. The finite convolution formula and
its limit 2C_2 use this corrected CRT mean.
At the first nontrivial cutoff P=2 this is visible directly:
q^D_{tau,2}(n)q^D_{upsilon,2}(n+2) has mean
1-2^(-1-tau)-2^(-1-upsilon)+2^(-1-tau-upsilon),
so its mixed derivative at (0,0) is (log 2)^2/2. The omitted-gcd formula
would instead give (log 2)^2/4, confirming the factor correction without
any limiting argument.

2026-12-13 finite complement gap does not control the Mellin observation

There is a concrete uniformity test for the implication claimed after (17.3).
Take one prime p and the normalized residue space l2(Z/pZ). Let P0 be the
constant projection, Q_p=I-P0, and N_p=Q_p. Then N_p has complement gap
exactly one. The unit vector v_p(r)=exp(2*pi*i*r/p) is mean zero, so
N_p v_p=v_p. But its Dirichlet Mellin observation is
O_s(v_p)=sum_{n>=1}exp(2*pi*i*n/p)n^(-s), initially for Re(s)>1.
At s=1 the conditionally convergent value is
-log(1-exp(2*pi*i/p)); its real part is
-log(2 sin(pi/p))=log p-log(2*pi)+o(1).
Thus unit transverse norm and a uniform spectral gap coexist with an
observation growing like log p. A complement gap alone cannot yield the
P-independent transverse Mellin bound in (22.1); the specific DAZE source
and observation must supply additional cancellation. This example does not
rule out such a specific estimate, but it isolates the estimate that must
be proved rather than inferred from (17.3).

2026-12-13 CRT Fourier bound for connected carry sectors

A useful direct bound avoids assuming that the inverse-Laplacian energy of a
CRT tensor is the sum of its one-prime energies. For p>2 define the centered
two-root mode
u_p(r)=1_{r=1}+1_{r=-1}-2/p on Z/pZ, with normalized counting measure.
Then
||u_p||_2^2=2(p-2)/p^2,
and for every nonzero additive frequency k,
|u_hat_p(k)|=(2/p)|cos(2*pi*k/p)|.
Thus the unit mode U_p=u_p/||u_p||_2 satisfies
|U_hat_p(k)|^2<=2/(p-2)<=6/p.

For a finite prime set S, let M=product_{p in S}p and identify
product_{p in S} Z/pZ with Z/MZ by CRT. The Fourier coefficient of the
product mode U_S=product_{p in S}U_p at frequency r mod M is the product
of the local coefficients, so |U_hat_S(r)|^2<=6^|S|/M. With
rho(r)=min(r,M-r), the cyclic Laplacian eigenvalue obeys
4 sin^2(pi*r/M)>=16 rho(r)^2/M^2. Therefore
<E_S> := sum_{r=1}^{M-1}|U_hat_S(r)|^2/[4 sin^2(pi*r/M)]
<= C 6^|S| M,
where C is absolute, since sum_{r=1}^{M-1}rho(r)^(-2) is bounded.

Consequently, if the connected local coefficient is lambda_p with
|partial_tau^a partial_upsilon^b lambda_p|
<=C (log p)^(a+b) p^(-2+2eta), then the squared Green norm of a sector,
including any fixed parameter derivatives, is dominated by a product of
local factors O((log p)^N p^(-3+4eta)). The subset sum converges as an Euler
product for every eta<1/2. Its tail over sectors meeting p>P tends to zero.
This supplies a route to the uniform connected-state Green bound even when
CRT frequency addition creates small global frequencies; the extra factor M
from the worst small frequency is absorbed by |lambda_p|^2.

Normalization check for the carry estimate in the supplied note: (6.4) is
for the unnormalized tooth w=c_l-p^(-1)c_(l-1), whose squared L2 norm is
(p-1)/(m p^2). The unit-L2 vector w/||w|| instead has Green energy
m(p+1)/12. Thus (7.1)'s use of E_p<=1/12 is valid only if W_p retains the
unnormalized tooth scale, or if the coefficient lambda_p is rescaled
accordingly. The CRT Fourier estimate above is a separate explicit bound
for the unit two-root mode U_p; the exact identification of this mode with
the source's W_p must be made in the seam map.

2026-12-13 period factor in the reflected Mellin row, and sectorwise repair

For a mean-zero h on Z/MZ with normalized Fourier coefficients, the lower
Mellin row has the form R_w(h)=sum_{k=1}^{M-1} h_hat(k) I_w(k/M). If the
Green norm is the normalized-counting norm
||h||_E^2=sum_{k=1}^{M-1}|h_hat(k)|^2/lambda_k,
then its exact dual norm is
(sum_{k=1}^{M-1}lambda_k|I_w(k/M)|^2)^(1/2),
not a modulus-independent constant. At w=1,
I_1(a)=int_0^1 u^(-1)exp(-pi*a^2/u)du is positive and bounded below
on 1/4<=a<=1/2, while lambda(2*pi*a) is bounded below there. Hence the
dual norm is at least c*sqrt(M). More explicitly, choosing
h_hat(k)=lambda_k I_1(k/M)/sqrt(S_M),
S_M=sum_k lambda_k I_1(k/M)^2,
gives ||h||_E=1 and R_1(h)=sqrt(S_M)>=c*sqrt(M). Thus (8.3), with a
constant independent of M for every periodic h, misses a factor of order
sqrt(M) in the stated normalized Green norm.

For the actual connected sectors, that period loss can be absorbed by the
Euler coefficient. The explicit local centered two-root mode is
u_p(r)=1_{r=1}+1_{r=-1}-2/p; its unit L2 normalization has
|U_hat_p(k)|<=sqrt(6/p). Under CRT, a connected sector indexed by S has
period M_S=product_{p in S}p and Fourier coefficients bounded by
6^(|S|/2)/sqrt(M_S). On a compact w-set with |Re(w)-1|<=delta<1,
the integral defining I_w gives |I_w(a)|<=C_K a^(-delta), so
sum_{k=1}^{M-1}|I_w(k/M)|<=C_K M. Consequently
|R_w(U_S)|<=C_K 6^(|S|/2) sqrt(M_S).
If the seam realization identifies W_p with this unit centered mode and
its coefficient obeys lambda_p=O(p^(-2+2eta)), then
|lambda_S R_w(U_S)|<=C_K product_{p in S} C p^(-3/2+2eta).
The sum over S converges for eta<1/4, with all fixed grading derivatives
(they add only log powers). Its cofinal tail tends to zero locally
uniformly. This sectorwise estimate is a valid replacement for a uniform
operator bound on the Mellin row, subject to verifying that exact W_p/seam
identification and coefficient normalization.

The local mode identification used in the sectorwise bound is forced by the
centered two-root algebra. For x_p=1_{r=1}-1/p and y_p=1_{r=-1}-1/p,
one has E[x_py_p]=-1/p^2 and
x_py_p-E[x_py_p]=x_py_p+1/p^2=-(x_p+y_p)/p=-u_p/p.
Thus the mean-zero seam image of the formal cross coordinate is exactly
u_p up to a scalar; its unit direction is U_p. This verifies the Fourier
shape of the local connected carry after seam. The remaining normalization
check is that the scalar multiplying this unit direction in v_p is the
stated lambda_p=\kappa_p/h_p (rather than lambda_p times an extra norm of
u_p/p); the finite MXD coordinate map must retain that scale explicitly.

2026-12-13 scalar seam normalization of the centered cross mode

The scalar check can be made directly before any tensor estimate. For odd p,
write e_+=1_{r=1}, e_-=1_{r=-1}, x=e_+-1/p, y=e_--1/p,
A=1-a/p, B=1-b/p, where a=p^{-tau}, b=p^{-upsilon}. The normalized
local pair multiplier is exactly

  F_p=(1-ae_+)(1-be_-)/(AB)
     = h_p - (a/A)x - (b/B)y + (ab/(AB)) z_p,

where h_p=1-kappa_p and

  z_p=xy-E[xy]=xy+1/p^2=-(x+y)/p=-u_p/p.

The mean is h_p because E[xy]=-1/p^2; in this scalar-function basis the
coefficient of z_p is ab/(AB), not kappa_p/h_p. At the grading corner this
coefficient tends to 1. This fixes the scalar-basis scale; the four-coordinate
MXD transform may move this component into the two one-leg shears and a
reduced E_14 coordinate.

The exact normalized-counting norms are

  ||u_p||_2^2=2(p-2)/p^2,
  ||z_p||_2^2=2(p-2)/p^4.

If W_p is identified with the unit-L2 scalar direction z_p, the coefficient
of W_p in F_p has size

  (ab/(AB))||z_p||_2 ~ sqrt(2) p^{-3/2}.

The displayed reduced state h_p(Ω_p+lambda_p W_p), with
lambda_p=kappa_p/h_p, would instead give coefficient kappa_p~p^{-2}.
These scales differ by sqrt(p) under this particular identification. The
exact four-coordinate MXD change can alter which vector is called W_p, so
this is a required seam-map check rather than a contradiction until that
map is specified. The quotient covariance kappa_p is the constant
coordinate; it is not the scalar z_p amplitude.

This scale also matters for the Mellin observation. The full Dirichlet
observation of u_p at w=1 is

  sum_{n>=1} u_p(n)/n
    = -(1/p)[psi(1/p)+psi(1-1/p)+2 gamma+2 log p]
    = 1 - 2 log(p)/p + O(p^{-3}).

Consequently the observation of z_p=-u_p/p is -1/p+O(log(p)/p^2), which
is not absolutely summable over primes. Green-energy summability of the
local carries alone therefore does not prove convergence of their Mellin
observations; a specific cancellation across sectors would still have to
be established. The uniform all-periodic-row bound (8.3) is false as
previously recorded, so it cannot provide that cancellation.

2026-12-13 Green-Cauchy counterexample in the scalar residue space

The scalar seam modes give a stronger obstruction than the arbitrary-period
Riesz example. On the cyclic p-mode, with
u_p=1_{r=1}+1_{r=-1}-2/p and z_p=-u_p/p, normalized Fourier coefficients
satisfy u_hat_p(k)=(2/p)cos(2*pi*k/p), 1<=k<p. Thus

  <u_p,L^{-1}u_p>
    =p^(-2) sum_{k=1}^{p-1} cos^2(2*pi*k/p)/sin^2(pi*k/p)
    =(p^2-6p+11)/(3p^2),

and

  <z_p,L^{-1}z_p>=(p^2-6p+11)/(3p^4) ~ 1/(3p^2).

When these modes are lifted to the common period M=product_{p<=P}p,
their Fourier supports are the disjoint nonzero fractions k/p. Hence the
Green energy of h_P=sum_{3<=p<=P}z_p is the sum of the local energies and
is bounded uniformly in P; (h_P) is Cauchy in the Green norm.

For the full Dirichlet observation, put
S_p=sum_{n>=1}u_p(n)/n. Periodic Hurwitz-zeta expansion and the digamma
multiplication identity give

  S_p=-(1/p)[psi(1/p)+psi(1-1/p)+2 gamma+2 log p]
     =1-2 log(p)/p+O(p^(-3)).

Therefore the observed value of z_p is -S_p/p=-1/p+O(log(p)/p^2), and

  sum_{3<=p<=P} sum_{n>=1} z_p(n)/n -> -infinity.

Thus the literal w=1 Dirichlet observation is unbounded on the Green
completion of the scalar residue space. This rules out (8.3) as a bounded
functional on that space. The completed two-sheet construction may use a
different state space/readout; identifying its W_p and proving its relation
to this scalar seam are necessary before transferring this counterexample
or the proposed lambda_p estimate to that construction.

2026-12-13 correction after tracing the exact finite MXD basis change

The previous scale comparison is conditional on W_p being the scalar seam
image z_p. The earlier local MXD attachment 2a463159-ea27-4ce2-9404-026e973a9b27
specifies a four-coordinate basis change that must be accounted for first.
With E_ij the elementary matrices,

  T_p=(I-p^(-1)E_24)(I-p^(-1)E_34)(I-p^(-2)E_14)
     =I-p^(-1)E_24-p^(-1)E_34-p^(-2)E_14.

On v_p=(AB,-aB,-bA,ab)^T this gives

  T_p v_p=(m_p,-a,-b,ab)^T,
  m_p=AB-ab/p^2.

The first two shears carry the p^(-1) changes into the two one-leg
coordinates; the reduced pair-specific block is only
I-kappa_p E_14, with kappa_p=ab/(p^2AB). This is consistent with a
summable connected operator after the complete one-leg states have been
retained. In the scalar residue realization, however, the four functions
(1,x_p,y_p,x_py_p) are linearly dependent, since
x_py_p+(x_p+y_p)/p+1/p^2=0. Thus the scalar centered mode z_p cannot be
identified with the reduced E_14 coordinate without the explicit intervening
basis/readout map.

Accordingly, the preceding z_p Green-Cauchy construction disproves a
bounded Mellin row on the scalar periodic Green space. It does not by itself
disprove a different completed two-sheet readout after the two one-leg
shears. The earlier claim that it directly contradicts the stated lambda_p
is withdrawn absent that map. The remaining concrete task is to derive the
completed readout on this four-coordinate state, show that it agrees with
the literal coefficients for Re(s)>1, and prove its P-uniform bound near
s=1. The left-inverse identity N E_1=I preserves the boundary state but
alone supplies no such Mellin bound.

2026-12-13 profinite product shows why the grading limit needs a new bound

There is an exact probability-space formulation of the mass-escape issue.
Let X be Haar-uniform in the profinite integers, so the residues X mod p
are independent and uniform. For real t>0, define the normalized local pair
factor

  V_{p,t}(X)=(1-p^(-t)1_{X=1 mod p})(1-p^(-t)1_{X=-1 mod p})
            /[(1-p^(-1-t))^2]                         (p>2),

with the coincident-root p=2 factor

  V_{2,t}(X)=(1-2^(-t)1_{X=1 mod 2})^2/(1-2^(-1-t))^2.

Then the factors are independent, E V_{p,t}=h_p(t,t), and
Z_t=product_p V_{p,t} has mean G_2(t,t). The product is well-defined for
fixed t>0; its local second-moment excess is O_t(p^(-1-2t)).

For each fixed finite prime set, V_{p,t} tends to zero on either forbidden
odd residue as t down to zero, and V_{2,t} tends to zero on the odd center
class. The probability of avoiding all these roots through P is

  (1/2) product_{3<=p<=P}(1-2/p) -> 0.

The tail product over p>P is nonnegative and has expectation
product_{p>P}h_p(t,t)<=1. Markov's inequality therefore gives, for any
R>0, P(tail>R)<=1/R. First choosing P and R large, then letting t down
to zero on the finite set, proves Z_t->0 in probability. But
E Z_t=G_2(t,t)->2C_2>0. Hence (Z_t) is not uniformly integrable.

This is a rigorous obstruction to passing the positive-grading Haar mean to
the corner by ordinary dominated convergence. A DAZE completion could retain
the escaping state in a larger two-sheet space, but it must exhibit that
embedding and its readout; the local Euler product and the one-leg left
inverse do not supply uniform integrability on the scalar profinite space.

2026-12-13 current external formalization inventory for equation (31)

I inspected the current files under Documents/DAZE. The only twin-prime Lean
closure is `DAZE/Publish/TwinPrimeCurvatureLaw.lean`: `TwinPrimeContext`
contains `explicitFormulaBridge : NoPairZerosRightOfCritical -> PairAsymptotic`
and `tauberianBridge : PairAsymptotic -> TwinAsymptotic` as fields;
`TwinDAZEAdmissible` assumes both bridges, and `twinPrimeClosure` applies
those fields. The supplied `flux` field is not used by that proof. It does
not derive either bridge.

`TwinPrimeLocalBlockProof.lean` verifies the finite 2x2 determinant and
finite Euler product. `TwinPrimeTwoSiteKernelProof.lean` verifies the finite
local kernel determinant and its finite product. `DAZEUserSuppliedCorpus.lean`
records `conditionalTwinTheoremViaAxioms : Prop` and related bridge claims
as fields. These files verify the local algebra, but supply no construction
of the pair return, no Mellin readout, and no proof of the analytic bridge
needed for (31). The next derivation must build that bridge from the literal
shifted source; none of these existing theorems can be used as its proof.

2026-12-13 exact finite-cut grading calculation for the attached twin-pole closure

For the source q_tau(n)=product_{p|n}(1-p^(-tau)), its finite Euler cutoff is
q_{tau,P}(n)=product_{p<=P, p|n}(1-p^(-tau)). Its normalized CRT pair mean is

  M_{2,P}(tau,upsilon)
    = m_2(tau,upsilon) product_{2<p<=P}
        (1-p^(-1-tau)-p^(-1-upsilon)),
  m_2(tau,upsilon)
    = (1+(1-2^(-tau))(1-2^(-upsilon)))/2.

For odd p the two forbidden roots n=0,-2 mod p are disjoint; modulo 2 the
two legs have the same parity. On Re(tau),Re(upsilon)>0, the infinite mean
M_2 is this product over all odd p. Factoring the two one-leg Euler products
gives

  M_2(tau,upsilon)
    = [1/(zeta(1+tau) zeta(1+upsilon))] A_2(tau,upsilon),
  A_2(0,0)=2 C_2.

Here the p=2 quotient contributes 2 and each odd-prime quotient contributes
1-1/(p-1)^2. Since 1/zeta(1+tau)=tau+O(tau^2), this proves the *analytic
continuation of the fixed-grade mean*

  M_2(tau,upsilon)=2 C_2 tau upsilon
                  +O(|tau upsilon|(|tau|+|upsilon|)).

This calculation does not justify differentiating the finite Euler-cut
means at the grading corner. In fact the two orders of operations can be
seen explicitly. Put G_P=product_{3<=p<=P}(1-2/p),
A_P=sum_{3<=p<=P} log(p)/(p-2), and
B_P=sum_{3<=p<=P}(log(p)/(p-2))^2. Direct differentiation of the finite
product gives

  partial_tau partial_upsilon M_{2,P}(0,0)
    = (G_P/2) [A_P^2-B_P+(log 2)^2].

Mertens' product theorem and sum_{p<=P} log(p)/p ~ log P give
G_P ~ 4 exp(-2 gamma) C_2/(log P)^2 and A_P ~ log P, while B_P stays
bounded. Consequently

  lim_{P->infinity} partial_tau partial_upsilon M_{2,P}(0,0)
    = 2 exp(-2 gamma) C_2,

which is not 2 C_2. By contrast, taking the infinite Euler product first in
the positive grading quadrant and then analytically continuing it to the
corner gives 2 C_2. Thus finite-cut differentiation and analytic continuation
of the infinite fixed-grade mean do not commute. This is an exact boundary
layer calculation, not evidence that either constant is the actual von
Mangoldt pair residue; identifying the latter requires the missing uniform
source/readout limit.

For fixed real tau,upsilon>0 the CRT mean itself is valid: truncate q by
primes p<=P, compute the finite residue average, and control the tail in
mean by sum_{p>P} p^(-1-tau)+sum_{p>P}p^(-1-upsilon). This tail tends to zero
for fixed positive grades but is not uniform as either grade decreases to
zero. The derivative at tau=0 of q_{tau,P}(n) is log p if n has exactly one
prime divisor p<=P, and zero otherwise; for each fixed n this eventually
equals Lambda(n), but the convergence is not uniform in n. Therefore the
attached §§20-25 still need a bound that exchanges the Euler-cut/mean limit,
the mixed grading derivative, and the s->1 Mellin boundary. The claimed
transverse affine-tail estimate (22.1) controls only C_{>M}; it does not
control this active tensor-source boundary layer or establish the asserted
joint holomorphy of the literal readout at (s,tau,upsilon)=(1,0,0).

Finite-cut periodicity makes the same obstruction concrete. For fixed P,
q'_{0,P}(n) is log p when exactly one prime p<=P divides n, and zero when
zero or at least two such primes divide n. Thus
q'_{0,P}(n) q'_{0,P}(n+2) is Q_P-periodic and bounded by (log P)^2. Its
mean over 1<=n<=X differs from its exact CRT mean by at most
Q_P (log P)^2/X. To make q'_{0,P}(n)=Lambda(n) for every n<=X requires
P>=X, in which case Q_P=product_{p<=P}p is much larger than X and the
period-averaging bound gives no information. With fixed P, CRT averaging is
valid as X->infinity, but the truncated derivative omits primes p>P and
does not equal the literal von Mangoldt source. The chart calculation alone
therefore has no range in which it both captures the literal pair source and
approximates its mean. Any proof of (31) needs a new estimate for this
active source/readout, not just the finite CRT mean or the transverse
homotopy bound.

There is also a Dirichlet-series version of this cutoff check. Define
lambda_P(n)=partial_tau q_{tau,P}(n)|_{tau=0} and

  D_P(s)=sum_{n>=1} lambda_P(n)lambda_P(n+2)/[n(n+2)]^(s/2).

For fixed P, the coefficient is Q_P-periodic. Its symmetric weight differs
from n^(-s) by O_K(n^(-Re(s)-1)), so D_P has a simple pole at s=1 whose
residue is exactly the CRT mean partial_tau partial_upsilon M_{2,P}(0,0).
For every fixed n, lambda_P(n)=Lambda(n) once P contains every prime
factor of n; moreover 0<=lambda_P(n)<=log n. Dominated convergence therefore
gives D_P -> D_2^sym locally uniformly on Re(s)>1. But the finite-cut
residues tend to 2 exp(-2 gamma) C_2, while equation (31) asserts residue
2 C_2 for the limit series. Thus local uniform convergence on Re(s)>1
does not pass the pole residue to the limit. This gives a concrete test case
for the missing source/readout bound: it must control the joint P->infinity,
s->1 limit and cannot follow from coefficientwise convergence plus the
finite CRT identities.

Details for this last statement: if c_r is the periodic sequence
lambda_P(n)lambda_P(n+2), then

  sum_{n>=1} c_n n^(-s)
    = Q_P^(-s) sum_{r=1}^{Q_P} c_r zeta(s,r/Q_P).

Each Hurwitz zeta factor has residue 1 at s=1, so the residue is
Q_P^(-1) sum_r c_r. Also, uniformly on compact K in Re(s)>0,

  [n(n+2)]^(-s/2)-n^(-s)=O_K(n^(-Re(s)-1)).

Since c_n is bounded for fixed P, the symmetric-weight correction is
holomorphic in Re(s)>0 and leaves that residue unchanged. For convergence
of D_P to the literal series on Re(s)>1, note that for every n, lambda_P(n)
eventually equals Lambda(n), and 0<=lambda_P(n)<=log(n) for n>=2. On
Re(s)>=1+epsilon the summands are dominated by
log(n)log(n+2)n^(-1-epsilon), a summable sequence. These arguments verify
both sides of the boundary nonuniformity claim without assuming any pair
asymptotic.

The fixed-positive-grade CRT mean can be justified directly, with the
quantifier order explicit. For real tau,upsilon>0, the factors lie in [0,1]
and

  0 <= q_{tau,P}(n)-q_tau(n)
       <= sum_{p>P, p|n} p^(-tau).

Consequently

  (1/X) sum_{n<=X}|q_{tau,P}(n)-q_tau(n)|
       <= sum_{p>P} p^(-1-tau),

uniformly in X; the analogous estimate holds for the shifted upsilon leg.
For fixed P, the truncated pair sequence is Q_P-periodic, so its Cesaro
mean is its finite CRT average M_{2,P}. Let X->infinity first, then P->infinity;
the tail bounds and the absolutely convergent positive-grade Euler product
give

  lim_{X->infinity} (1/X) sum_{n<=X}q_tau(n)q_upsilon(n+2)
       = M_2(tau,upsilon).

This establishes the graded mean exactly on the positive real quadrant. The
identity partial_tau q_tau(n)|_{tau=0}=Lambda(n) is pointwise in n; the
unproved operation needed for (31) is moving its mixed derivative through
the X->infinity / s->1 limit to the boundary tau=upsilon=0. The cutoff
Dirichlet family above quantifies why the positive-grade mean theorem alone
does not give that interchange.

An Abelian consequence is also rigorous at every fixed positive grade. If
F_2(s;tau,upsilon)=sum_n q_tau(n)q_upsilon(n+2)/[n(n+2)]^(s/2), then the
bounded-coefficient Cesaro mean just proved and partial summation imply

  lim_{sigma downarrow 1} (sigma-1)F_2(sigma;tau,upsilon)
       = M_2(tau,upsilon)       (tau,upsilon>0 real).

Indeed, replacing the symmetric weight by n^(-sigma) changes the series by
a function bounded near sigma=1; for the latter series, if
A(x)=sum_{n<=x}q_tau(n)q_upsilon(n+2)=M_2 x+o(x), then
sum a_n n^(-sigma)=sigma int_1^infinity A(x)x^(-sigma-1)dx, and multiplication
by sigma-1 gives M_2. The precise missing boundary step is therefore

  lim_{sigma downarrow 1}(sigma-1) partial_tau partial_upsilon
       F_2(sigma;0,0) ?= partial_tau partial_upsilon M_2(0,0).

The left side is the residue sought in (31); the right side is 2 C_2. The
fixed-positive-grade Abelian theorem proves neither the interchange nor the
holomorphic remainder claimed in (31).

The grading derivative can be realized by a positive finite-difference
family on the literal coefficients. Since q_tau(1)=1, define

  g_{tau,upsilon}(n)
    = [(q_tau(n)-1_{n=1})/tau] [q_upsilon(n+2)/upsilon].

For n>=2, if omega(n) is the number of distinct prime divisors, then
q_tau(n)=tau^omega(n) product_{p|n}log(p)+O_n(tau^(omega(n)+1)). Hence
q_tau(n)/tau -> Lambda(n); the n=1 subtraction makes the same pointwise
limit valid for all n. Therefore g_{tau,upsilon}(n)->Lambda(n)Lambda(n+2).
For every compact K in Re(s)>1 this convergence also passes through the
Dirichlet series locally uniformly: for any epsilon>0,

  q_tau(n)/tau <= C_epsilon n^epsilon

for all sufficiently small positive tau, because
product_{p|n}log(p) <= C_epsilon^omega(n)n^epsilon and
tau C_epsilon<=1 can be enforced. Choosing 2 epsilon < min_{s in K}Re(s)-1
provides a summable majorant. Thus

  D_2^sym(s)=lim_{tau,upsilon downarrow 0}
    [F_2(s;tau,upsilon)-q_upsilon(3)3^(-s/2)]/(tau upsilon)

locally uniformly for Re(s)>1. At fixed positive grades, the s-boundary
coefficient of this quotient is M_2(tau,upsilon)/(tau upsilon)->2C_2.
This pins down both iterated limits exactly; (31) requires their interchange
at the boundary s=1.

The finite-cut derivative mass escape also has a direct Haar-space proof.
Let X be Haar-uniform in the profinite integers and let
lambda_P(X)=partial_tau q_{tau,P}(X)|_{tau=0}. It is nonzero exactly when
one prime p<=P divides X, in which case it equals log p. Independence of
the p-adic divisibility indicators gives

  Prob(lambda_P(X)!=0)
    = (product_{p<=P}(1-1/p)) sum_{p<=P}1/(p-1)
    = O(loglog(P)/log(P)) -> 0.

Hence lambda_P(X) -> 0 in probability. But

  E[lambda_P(X)lambda_P(X+2)]
    = partial_tau partial_upsilon M_{2,P}(0,0)
    -> 2 exp(-2 gamma) C_2 > 0.

Since the pair product is nonnegative and is nonzero only when
lambda_P(X)!=0, it too tends to zero in probability while its expectation
stays positive. Thus these finite-cut active pair sources are not uniformly
integrable on the profinite residue space. The finite CRT mean carries
escaping mass; a valid DAZE pair completion must specify the larger state
and prove that its scalar Mellin readout retains precisely the literal
integer-source mass at the joint boundary.

This also rules out a tempting cofinal argument. Each M_{2,P}(tau,upsilon)
is holomorphic on C^2 and M_{2,P}->M_2 on the positive grading quadrant.
If this convergence were locally uniform on any neighborhood of (0,0),
Weierstrass' theorem would force convergence of the mixed derivatives there.
But their limits are respectively 2 exp(-2 gamma) C_2 and 2 C_2, which are
different. Hence the finite CRT active means cannot converge normally at the
grading corner to the analytic continuation M_2. A proof may use a separate
completed active state, but it must exhibit the correction between that
state and the finite CRT means; the transverse affine defect alone has zero
active projection and cannot be that correction.

The active tail has an explicit crossover profile. For tau,upsilon>0 write

  T_P(tau,upsilon)=product_{p>P}(1-p^(-1-tau)-p^(-1-upsilon)),
  M_2=M_{2,P} T_P.

Put L=log P and tau=z_1/L, upsilon=z_2/L with fixed z_1,z_2>0. Expanding
the logarithm of the tail gives total quadratic error O(1/P), while the
prime number theorem and partial summation give

  sum_{p>P}p^(-1-z/L) -> integral_1^infinity exp(-zu)du/u = E_1(z).

Therefore

  T_P(z_1/L,z_2/L)
       -> exp(-E_1(z_1)-E_1(z_2)),
  M_{2,P}(z_1/L,z_2/L)
       ~ (2 C_2 z_1 z_2/L^2) exp(E_1(z_1)+E_1(z_2)).

As z_j->infinity the tail ratio tends 1, recovering the infinite-grade
product. As z_j->0, z exp(E_1(z))->exp(-gamma), recovering
M_{2,P}(0,0)~2 exp(-2 gamma)C_2/L^2. This computes the active boundary
layer for the CRT means; it still has to be linked to the integer Mellin
readout uniformly in s.

The source-space norm itself exposes why that link needs an explicit domain.
The literal source in Part II has coordinates

  r_2(tau,upsilon)_n
    = q_tau(n)q_upsilon(n+2)/[n(n+2)]^(3/2) in ell^2.

To obtain the stated Mellin series from this vector, the readout must apply
the diagonal multiplier

  w_n(s)=[n(n+2)]^((3-s)/2),

whose size is asymptotic to n^(3-Re(s)). This row is not in ell^2 unless
Re(s)>7/2; at s=1 its entries grow quadratically. Thus the literal Mellin
readout is unbounded on the stated ell^2 source space near the target
boundary. A completed pair space could change the norm and close this
operator, but the pair closure must give that space, the domain of the
readout, and a bound uniform as s->1. The finite chart estimate for
transverse corrections does not establish any of these active readout
properties.

## Review of the 2026-12-12 formal twin-prime closure

The submitted closure makes the arithmetic portion precise:

* The Möbius-dilation source is locally holomorphic in `ell^2` near both
  grading origins, and its literal shift-two pullback has coefficients
  `q_tau(n) q_upsilon(n+2) / [n(n+2)]^(3/2)`.
* The local CRT mean factors as
  `M_2(tau,upsilon)=H_2(tau,upsilon)/(zeta(1+tau)zeta(1+upsilon))`, with
  `H_2(0,0)=2 C_2`; hence its mixed derivative is `2 C_2`.
* If the claimed joint source-to-return identity near `(s,tau,upsilon)=(1,0,0)`
  is proved, mixed differentiation gives equation (31). The finite-twin
  contradiction after that is valid: proper prime powers contribute a series
  holomorphic for `Re(s)>1/2`.

The unresolved step is still the source-to-return identity, now stated in
Sections 19, 21, and 24 of `Formal DAZE Twin-Prime Closure`. In Section 19 the
normalized pair-return block
`(s-1)P_0 \oplus K_{2,perp}(s)` is asserted. The finite commuting-projection
gap only describes `N_P` on the complement; the text gives no construction
showing that the actual analytic family `K_2(s)` has that complement block,
that its active Schur complement vanishes at 1, or that its derivative is
normalized to 1. Those are precisely the hypotheses needed by the Schur
lemma, not consequences of the finite gap alone.

Section 24 likewise asserts the Mellin readout identity with the literal
Dirichlet series but supplies no operator/domain formula for that readout.
From the displayed `ell^2` source, coefficientwise Mellin conversion uses
the row `w_n(s)=[n(n+2)]^((3-s)/2)`, of size about `n^(3-Re(s))`. As a scalar
functional on `ell^2`, this row is square-summable only for `Re(s)>7/2`, so
the claimed readout near 1 requires a different completed space or a
specified restricted domain and a uniform bound there.

The affine homotopy identity is a valid finite algebraic identity. Its stated
cofinal estimate would need the normalized chart maps and their connection
to the completed active projection specified. The separate finite-CRT
calculation remains a warning about this passage: the finite-cut mixed
residues tend to `2 exp(-2 gamma) C_2`, whereas the analytic infinite local
product has mixed derivative `2 C_2`. Thus normal convergence of finite
active means at the grading corner is unavailable; any completed-state
argument must explicitly account for the escaping active mass.

Consequently the latest file contains a valid conditional deduction of (31),
but its central analytic operator identity is stated rather than derived.

2026-12-13 exact effect of the Mellin row on the correct CRT charts

The correct independent-leg chart from the literal source is
V_{d,e}=Delta_2^*(D_d tensor D_e), with input h tensor h. If d|n and
e|n+2, its coefficient is
((n/d)((n+2)/e))^(-3/2). Multiplication by the source scalars
d^(-3/2-tau)e^(-3/2-upsilon) gives exactly
d^(-tau)e^(-upsilon)[n(n+2)]^(-3/2). Therefore the Mellin row required by
the target series gives the exact chart identity

  L_s[mu(d)mu(e)d^(-3/2-tau)e^(-3/2-upsilon)V_{d,e}(h tensor h)]
    =mu(d)mu(e)d^(-tau)e^(-upsilon)
       sum_{n=r+jq, j>=0}[n(n+2)]^(-s/2),

where q=lcm(d,e) and r is the CRT residue. After mixed differentiation
at tau=upsilon=0, the chart carries log(d)log(e), with no d^(-3/2)e^(-3/2)
decay. Thus the half-density makes the source charts summable in ell^2,
but the specified Mellin conversion cancels that decay exactly. A source-space
majorant of order m^(-3/2+eta), such as (10.2), does not establish the
post-readout tail estimate (22.1); that estimate needs an additional explicit
cancellation bound for the aggregate signed progression remainders.

For the ordinary n^(-s) normalization, each chart is
q^(-s) zeta_H(s,r/q), with residue 1/q. Consequently the missing analytic
step can be stated without any DAZE terminology: prove local uniform
convergence near s=1, after subtraction of the total residue, of

  sum_{(d,e)|2} mu(d)mu(e)log(d)log(e)
    [q^(-s)zeta_H(s,r/q)-1/(q(s-1))].

The symmetrically weighted series differs from this normalization by a
Dirichlet series holomorphic for Re(s)>0, so this does not alter (31). This
is the exact cofinal regular-part estimate the supplied operator argument
must provide; the finite CRT residue calculation only identifies the
candidate residue.

2026-12-13 explicit obstruction to the claimed absolute chart tail

The ordinary Mellin chart finite part at s=1 is
R_{q,r}(1)=-(log(q)+psi(r/q))/q, by the Laurent expansion of the Hurwitz
zeta function. Consider a prime p>2 and group all compatible squarefree
divisor pairs with lcm q=2p. The only pairs with log(d)log(e) nonzero are
(2,p), (p,2), (2,2p), and (2p,2). Their CRT residues are respectively
2p-2, 2p, 2p-2, and 2p. Their signed Mobius-log weights are respectively
+log(2)log(p), +log(2)log(p), -log(2)log(2p), and
-log(2)log(2p). Therefore their total regular-part block is exactly

  B_{2p}(1) = (log(2))^2/(2p) *
      [2 log(2p) + psi(1-1/p) + psi(1)].

Since psi(1)=-gamma and psi(1-1/p)=-gamma+O(1/p),
B_{2p}(1)=(log(2))^2 log(p)/p + O(1/p). It is positive for all
sufficiently large p, and sum_p B_{2p}(1) diverges. Thus the actual CRT
regular-part blocks are not absolutely summable by lcm. In particular they
cannot satisfy the claimed summable majorant
O(4^{omega(m)} log^2(m) m^(-3/2+eta)) for any fixed eta<1/2.

This does not rule out cancellation between different lcm blocks under some
specific ordering, so it is not a disproof of (31). It does disprove the
absolute/normal-convergence route stated in the supplied closure for the
actual independent-leg readout. A proof would need a new estimate exhibiting
cross-modulus cancellation of these regular parts.

Clarification on the preceding block computation: B_{2p} is the block of the
raw independent-leg CRT regular-part expansion, not automatically the
operator-theoretic affine correction C_m in Sections 20–22. The supplied
text does not identify those objects after readout; its proposed homotopy
uses a different source map. Thus the calculation rules out applying the
claimed absolute majorant directly to the raw CRT blocks, and shows that any
replacement cancellation must be written down explicitly. It does not rule
out a separately defined tensor subtraction with a proved summable
remainder.

2026-12-13 grading/cutoff boundary layer in the lcm=2p regular blocks

For equal positive grades tau=upsilon=t, retaining the same four pairs before
grading differentiation gives the exact lcm-2p regular block

  B_{2p}(1;t,t)
    = 2^(-t) p^(-t) (1-2^(-t))
        [R_{2p,2p-2}(1)+R_{2p,2p}(1)].

As p tends to infinity, the bracket is
-(log(p)+log(2)-gamma)/p+O(p^(-2)). Hence, for P tending to infinity and
 t=z/log(P) with fixed z>0, the prime number theorem and partial summation
give

  sum_{p>P} B_{2p}(1;t,t) -> -log(2) exp(-z).

Indeed, the leading term is
-t log(2) sum_{p>P}(log p)/p^(1+t), and the latter prime sum is
(1+o(1))P^(-t)/t; all lower-order terms vanish after multiplication by t.
At t=0 every individual block is zero, but this cofinal tail has a nonzero
boundary-layer limit. Thus the raw lcm=2p subseries is not locally normally
convergent at the grading corner. Any completed proof must identify the
cross-modulus terms that cancel this explicit layer, with a uniform estimate.

2026-12-13 Wigner probe inspection

Re-read the current `[REDACTED_SECRET:macos_users_path]/Downloads/daze_mxd_wigner_probe.py`. Its
`native_parent_trace(X,s)` constructs a finite matrix and checks equality to
the literal finite twin-prime current with the extra factors
`(1-1/p)(1-1/(p+2))`; these factors change the associated Dirichlet series
only by a locally normally convergent correction for Re(s)>0. The function
`source_jet_check` separately computes a finite CRT mean and explicitly
multiplies it by `exp(2*EulerGamma)`. `connected_product` separately computes
the finite Euler product tending to `2*C_2`. There is no identity in the
probe equating the finite trace to that product, nor a trace-norm/uniform
Mellin estimate passing the trace to s=1. Thus the probe confirms useful
finite identities but supplies no cross-modulus cancellation for the
boundary layer above; the e^(2 gamma) normalization is present as a code
factor, not derived from the trace identity.

Additional complex-parameter check on the Wigner trace

The current probe's direct finite trace term is
  (1-1/p)(1-1/(p+2)) log(p)log(p+2) p^(-s)(p+2)^(-conj(s)).
The prime contribution to the target symmetric Dirichlet series is
  log(p)log(p+2) [p(p+2)]^(-w/2).
For real parameters these can be matched by w=2s, up to the harmless
prefactors; for complex parameters they cannot, because one Wigner leg is
anti-holomorphic. The finite trace therefore verifies a sesquilinear current,
not the holomorphic Dirichlet family in (31). The probe's symbolic
contragredient check cancels arbitrary matrix jets but does not transform
conj(s) into s or prove a holomorphic continuation. The exact DAZE pairing
that would do this must be supplied before the trace can yield (31).

Holomorphic polarization candidate for the finite Wigner parent trace

For a finite parent matrix T_z, whose p-edge coefficient is
eta_p log(p) p^(-z), the sesquilinear cross-pairing with the first leg at
z=conj(s)/2 and the second at z=s/2 produces, after conjugating the first
leg, the holomorphic prime-pair factor
eta_p eta_(p+2) log(p)log(p+2)[p(p+2)]^(-s/2). The current probe instead
uses the same z=s on both legs and hence produces p^(-s)(p+2)^(-conj(s));
that is not the target holomorphic family. This two-state polarization
repairs the finite complex-parameter mismatch, but it is only a candidate
finite identity. Passing its parent trace to an infinite holomorphic family
with a pole at 1 still requires the missing uniform trace/readout estimate;
it does not establish (31) by itself.

2026-12-13 finite parent-shift trace identity (algebraic proof)

Write T_z(mp,m)=eta_{m,p} log(p) p^(-z)/sqrt(m) for prime p with
m p<=X+2 and p at least the largest prime factor of m, and zero otherwise.
For the holomorphic polarization
W_X(s)=Tr(T_(conj(s)/2)^* (S_2-S_1) T_(s/2)), a summand indexed by
parent m and primes p<q is nonzero exactly when m(q-p)=2 or m(q-p)=1,
respectively. For the shift 2, the only possibilities are m=1,q-p=2 and
m=2,q-p=1; the latter forces (p,q)=(2,3). For the shift 1, m=1 and
q-p=1, again only (2,3). When X>=4, the two exceptional terms cancel:

  m=1, shift 1: eta_(1,2)eta_(1,3)= (1/2)(2/3)=1/3;
  m=2, shift 2: eta_(2,2)eta_(2,3)/2 = 1*(2/3)/2=1/3.

Their logarithmic and holomorphic Mellin factors agree, and their signs in
S_2-S_1 are opposite. Hence the finite identity is

  W_X(s)=sum_{p<=X, p,p+2 prime}
    (1-1/p)(1-1/(p+2)) log(p)log(p+2)[p(p+2)]^(-s/2).

This proves the exact finite parent cancellation and produces the holomorphic
prime-pair family (unlike the same-s parameter used in the current probe).
The omitted local factors change this series by an absolutely convergent
Dirichlet series on Re(s)>0. Proper prime powers likewise contribute a
series holomorphic on Re(s)>1/2. Thus (31) is reduced to proving that the
infinite holomorphic parent trace has residue 2*C_2 and a holomorphic
remainder at 1. The finite identity supplies neither that continuation nor
the necessary uniform trace bound.

2026-12-13 latest formal closure: exact Mellin-row obstruction

The attached "Formal DAZE Twin-Prime Closure" has a valid arithmetic
calculation of the candidate local crossing coefficient, but Sections 17--24
do not construct the pair-return operator/readout claimed there. In
particular, (19.1) is stated from a finite complement gap without defining a
cofinal K_2(s) or proving convergence/invertibility of its transverse block;
(21.2), (22.1), and (24.1) then assert the needed resolvent/readout
regularity and coefficientwise identification.

There is a concrete mismatch between the source-space estimate and the target
readout. Section 6 gives

  r_2(tau,upsilon)_n
    = q_tau(n)q_upsilon(n+2)[n(n+2)]^(-3/2).

Thus the linear row which would turn r_2 into the series in Section 23 must
have coefficients

  ell_s(n)=[n(n+2)]^((3-s)/2) ~ n^(3-s).

At s=1 this is ~n^2, and ell_s is not in ell^2 unless Re(s)>7/2. Hence it
does not define a bounded scalar readout on the stated source Hilbert space
near s=1. A different graph/domain space could support it, but the attachment
does not define such a space or prove a bound for the readout on it. The
source-before-readout majorant (10.2) therefore cannot by itself imply the
post-readout collar estimate (22.1). Applying the Mellin row cancels the
n^(-3/2) half-density in each source coefficient, leaving divisor-chart
weights d^(-tau)e^(-upsilon), exactly as computed in the earlier CRT notes.

The exact finite local calculation remains:

  M_2(tau,upsilon)=m_2(tau,upsilon) prod_{p>2}m_p(tau,upsilon)
    = H_2(tau,upsilon)/[zeta(1+tau)zeta(1+upsilon)],
  partial_tau partial_upsilon M_2(0,0)=2 C_2.

This identifies the candidate residue, not the analytic continuation of the
literal pair Dirichlet series. The unresolved step is now pinpointed as a
uniform bound for the actual Mellin readout (or an explicit cross-modulus
cancellation proving the same bound), after the half-density has been
cancelled. Without it, differentiating a jointly holomorphic continuation
at (tau,upsilon)=(0,0) is not justified; that differentiation would yield
the claimed twin-prime pole.

2026-12-13 exact positive-grading mean (arithmetic progress)

For fixed real tau,upsilon>0, the local mean claimed in Sections 13--15 can be
proved directly, without a spectral model. Since 0<=q_tau(n)<=1, truncate
q_tau to primes p<=Y. The error obeys

  |q_tau(n)-q_(tau,Y)(n)| <= sum_{p>Y, p|n} p^(-tau),

so its Cesaro mean is at most sum_{p>Y}p^(-1-tau). The corresponding shifted
bound for n+2 has limsup at most sum_{p>Y}p^(-1-upsilon). These tails tend to
zero for fixed positive grades. The truncated product is periodic modulo
prod_{p<=Y}p, and CRT gives its exact mean as the finite product of local
means m_p(tau,upsilon):

  m_2 = 1-2^(-1-tau)-2^(-1-upsilon)+2^(-1-tau-upsilon),
  m_p = 1-p^(-1-tau)-p^(-1-upsilon)  (p>2).

Letting Y increase proves

  lim_{X->infinity} X^(-1) sum_{n<=X}q_tau(n)q_upsilon(n+2)
    = M_2(tau,upsilon)=prod_p m_p(tau,upsilon).

For real s>1, bounded coefficients and partial summation then give the
Abelian residue limit

  lim_{s downarrow 1}(s-1) F_2(s;tau,upsilon)=M_2(tau,upsilon).

The symmetric weight has the same limit because
[n(n+2)]^(-s/2)-n^(-s)=O_K(n^(-Re(s)-1)) locally for Re(s)>0.

The Euler quotient H_2 is normally convergent near (0,0), and
M_2=H_2/[zeta(1+tau)zeta(1+upsilon)] with H_2(0,0)=2C_2. Hence the
fixed-positive-grade candidate has
M_2(tau,upsilon)=2C_2 tau upsilon+O(tau upsilon(|tau|+|upsilon|)).
This proves the candidate local mean and the real-axis residue limit at
strictly positive grades. It does not justify differentiating that limit at
tau=upsilon=0: the truncation error bounds use sums p^(-1-tau), whose
uniformity is lost as a grade tends to zero. That is precisely the missing
joint collar estimate required for (31).

2026-12-13 direct CRT decomposition of the regular part

For the ordinary weight (which differs from the symmetric weight by a series
locally normally convergent for Re(s)>0), divisor expansion gives, for
Re(s)>1 and Re(tau),Re(upsilon)>0,

  F_ord(s;tau,upsilon)
    = sum_{(d,e)|2} mu(d)mu(e)d^(-tau)e^(-upsilon)
        q^(-s) zeta(s,r/q),
  q=lcm(d,e),

where r in {1,...,q} is the CRT class n=0 (mod d), n=-2 (mod e).
The residue sum is absolutely convergent in this positive-grade region and
its Euler factors are exactly m_2 and m_p from the local calculation. Thus
its residue is M_2(tau,upsilon).

The remaining term in this exact expansion is

  sum_{(d,e)|2} mu(d)mu(e)d^(-tau)e^(-upsilon)
    [q^(-s)zeta(s,r/q)-1/(q(s-1))].

At s=1 the bracket equals
R_{q,r}=-(log(q)+psi(r/q))/q. After mixed grading differentiation, the
aggregate lcm=q=2p block (p>2 prime) is

  B_(2p)(1)=(log(2))^2/(2p) *
      [2 log(2p)+psi(1-1/p)+psi(1)]
    =(log(2))^2 log(p)/p+O(1/p).

This follows from the four compatible pairs (2,p),(p,2),(2,2p),(2p,2),
whose signed log weights are +,+,-,- and whose CRT residues are
2p-2,2p,2p-2,2p. Since sum_p log(p)/p diverges, the canonical lcm-grouped
regular-part expansion is not absolutely summable at the grading corner.
This does not exclude cancellation with other lcm blocks; it proves that the
residue Euler product alone and an absolute chart majorant cannot justify the
regular remainder. A successful proof needs an explicit reorganization and a
uniform estimate showing that cross-modulus cancellation after readout.

2026-12-13 Haar-space non-uniform-integrability calculation

This gives an exact mechanism for why the connected Euler mean does not by
itself identify the mixed derivative of the integer coefficients. Let N be a
uniform Haar-random profinite integer. For real tau>0 define the one-leg
normalized local product

  f_tau(N)=zeta(1+tau) product_{p|N}(1-p^(-tau))
         = product_p X_{p,tau}(N),
  X_{p,tau}(N)=(1-p^(-tau) 1_{p|N})/(1-p^(-1-tau)).

Each X has mean 1. Its variance is O(p^(-1-2tau)) as p grows, so for every
fixed tau>0 the product converges in L2. For the shifted pair, set
Z_{p,tau,ups}(N)=X_{p,tau}(N)X_{p,ups}(N+2). The variables are independent
across p. For odd p their mean is

  E Z_p = (1-p^(-1-tau)-p^(-1-ups)) /
          ((1-p^(-1-tau))(1-p^(-1-ups)))
        = 1-g_p(tau)g_p(ups),
  g_p(t)=1/(p^(1+t)-1),

and p=2 gives 1+g_2(tau)g_2(ups). Their variances are
O(p^(-1-2tau)+p^(-1-2ups)), hence summable for fixed positive grades.
Therefore the pair product is L2 for each fixed tau,ups>0 and

  E[f_tau(N) f_ups(N+2)] = G_2(tau,ups) -> 2 C_2
  as tau,ups -> 0+.

But a Haar-generic profinite integer N is divisible by at least two distinct
primes (indeed infinitely many), since the divisibility events are independent
and sum_p 1/p diverges. For any two such fixed divisors p,q,

  0 <= f_tau(N)
     <= zeta(1+tau)(1-p^(-tau))(1-q^(-tau))
     = O_{N}(tau) -> 0,

using zeta(1+tau)<=1+1/tau and 1-p^(-tau)<=tau log p. The same holds for
N+2, so f_tau(N)f_ups(N+2)->0 almost surely as both grades go to zero.
Its expectation nevertheless tends to 2C_2>0. Thus these normalized local
fields are not uniformly integrable at the grading corner: the positive
Euler mean is mass escaping to increasingly fine residue conditions, not the
expectation of the pointwise limiting arithmetic field.

For each fixed integer n>=2, by contrast, f_tau(n)->Lambda(n). The mismatch
between fixed-integer convergence and Haar-generic profinite convergence is
the exact order-of-limits issue. A valid pair-return proof must specify a
completion/readout that captures this escaping mass and prove its continuity;
normal convergence of the connected means h_p alone cannot do so. This
calculation does not disprove (31); it identifies the uniform-integrability
step the DAZE return must replace with a concrete spectral mechanism.

The iterated Cesaro limits expose the order directly. For n>=2,
 f_tau(n)=zeta(1+tau)q_tau(n)->Lambda(n) at every fixed integer, while for
each fixed tau,ups>0 the Cesaro mean of f_tau(n)f_ups(n+2) is G_2(tau,ups).
Therefore

  lim_{tau,ups->0+} lim_{X->infinity}
      X^(-1) sum_{2<=n<=X} f_tau(n)f_ups(n+2) = 2 C_2,

whereas reversing the limits gives

  lim_{X->infinity} X^(-1) sum_{2<=n<=X} Lambda(n)Lambda(n+2),

if that latter limit exists. Showing the two iterated limits agree is a
substantive uniformity assertion; it is exactly the passage not supplied by
the local Euler product. A joint Mellin continuation could be an alternate
way to establish the needed regularized limit, but it must be proved for the
literal coefficient family.

2026-12-13 check of the earlier constitutive pair-pole passage

The older constitutive write-up (attachment 6e12...) gives the finite-period
residue formula (90), then in (91)--(92) asserts that the quotient products
M_P converge normally to M_2 and the exact complements converge in a graph
norm. In that write-up X_P and M_P have no separate definition; the natural
finite CRT field supplied in Sections 11 and 16 is the product of the local
multipliers ell_p, whose finite quotient is

  M_P(tau,upsilon)=m_2(tau,upsilon) product_{2<p<=P}m_p(tau,upsilon).

For this raw finite quotient, normal convergence through (0,0) is false. Put
c_p=log(p)/(p-2) for odd p. Direct differentiation gives

  partial_tau partial_upsilon M_P(0,0)
    = M_P(0,0) * [ (sum_{2<p<=P} c_p)^2
                   - sum_{2<p<=P} c_p^2 + (log 2)^2 ].

By Mertens' product theorem,

  M_P(0,0) ~ 2 e^(-2 gamma) C_2/(log P)^2,
  sum_{2<p<=P}c_p ~ log P,

while sum c_p^2 converges. Thus

  partial_tau partial_upsilon M_P(0,0)
       -> 2 e^(-2 gamma) C_2,

whereas the analytic continuation of the infinite quotient
M_2=H_2/[zeta(1+tau)zeta(1+upsilon)] has
partial_tau partial_upsilon M_2(0,0)=2C_2. Since e^(-2 gamma) != 1,
M_P cannot converge locally normally to that analytic continuation at the
grading corner. If the intended M_P in (91) is instead a one-leg-renormalized
finite quotient, the write-up must define that normalization and show that its
finite source still tends coefficientwise to the literal q_tau(n)q_ups(n+2)
source with the claimed Mellin readout; this is not specified there.

This is stronger than merely lacking a bound: the raw finite-mean passage
used to obtain (92) has a demonstrably wrong derivative limit. Any successful
completion must account explicitly for the missing e^(2 gamma) normalization
and the associated escaping terminal before differentiating the cofinal
limit.

2026-12-13 scope of the supplied Nyquist left inverse for the pair readout

The left-inverse claim in attachment 09cc... is valid at the two-ray level.
The workspace realization is explicit in
`daze/DAZE/ResolvedMeridionalGreen.lean`: for

  E(z)=(z/2,-i z/2),   N(x,y)=x+i y,

one has N E=I and the first-winding projector is E N. Tensoring gives
(N tensor N)(E tensor E)=I on pair data. This proves that the pair lift loses
no boundary vector or inlet.

It does not bound the target Mellin row. In the literal source coordinate
r_n=q_tau(n)q_ups(n+2)[n(n+2)]^(-3/2), coefficientwise recovery of the target
series requires L_s with coefficients

  ell_s(n)=[n(n+2)]^((3-s)/2) ~ n^(3-Re(s)).

If a bounded lifted functional Ltilde_s agreed with L_s on every finite
support source, then L_s=Ltilde_s(E tensor E) would be bounded on l2, because
both the lift and Ltilde_s are bounded. But the row is in l2 only when
Re(s)>7/2. Hence the Nyquist left inverse rigorously preserves the source,
but cannot by itself turn its coefficientwise Mellin row into a bounded
functional near s=1. A completed return can still supply additional
regularization or a meromorphic subtraction; that mechanism must be given
separately and checked on the actual shifted pair coefficients.

2026-12-13 finite-CRT lower bound against the claimed carry convergence

Use the natural finite field dictated by Sections 11 and 16 of attachment
6e12...:

  X_P(n;tau,ups)=prod_{p<=P}(1-p^(-tau)1_{p|n})
                              (1-p^(-ups)1_{p|n+2}),

on Z/Q_P with normalized counting measure, Q_P=prod_{p<=P}p. Its harmonic
quotient is the product of the displayed local means M_P=prod_{p<=P}m_p.
Its mixed derivative at (0,0) is

  Y_P(n)=A_P(n) B_P(n+2),

where A_P(n)=log p if exactly one prime p<=P divides n and A_P(n)=0
otherwise; B_P is the same rule for n+2. Let mu_P=E Y_P=partial_tau
partial_ups M_P(0,0). The previous calculation gives
mu_P -> 2 e^(-2 gamma) C_2 > 0.

The support density of Y_P is exactly

  pi_P = (1/2) M_P^odd *
       [1 + sum_{p != q, odd<=P} 1/((p-2)(q-2))],
  M_P^odd = prod_{2<p<=P}(1-2/p).

Indeed, if n is even then both endpoints have the unique small divisor 2;
if n is odd, their unique small divisors must be distinct odd p,q. CRT gives
the displayed probabilities. Mertens' theorem and the prime harmonic sum give

  M_P^odd ~ 4 e^(-2 gamma) C_2/(log P)^2,
  sum_{3<=p<=P}1/(p-2) ~ log log P,
  pi_P = O((log log P)^2/(log P)^2) -> 0.

Cauchy--Schwarz now forces

  E|Y_P|^2 >= |E Y_P|^2/pi_P
             >> (log P)^2/(log log P)^2.

The mean-zero part Y_P-mu_P has the same divergent L2 norm. On the finite
odometer cycle, the nonzero eigenvalues of L=2I-S-S^{-1} are at most 4, so
on mean-zero fields

  <h,L^(-1)h> >= (1/4)||h||_2^2.

Therefore the mixed-derivative exact complement of this raw finite CRT
source cannot converge in the stated odometer Green graph norm. This
contradicts the Section 17 cofinal-complement claim under the natural X_P
forced by the preceding local multiplier construction. If a different
renormalized X_P is intended, the required normalization and its relation to
the literal coefficient source must be given; this escape-density estimate
then identifies the mass that normalization has to control.

2026-12-13 normalized finite cutoff tradeoff

The other natural choice for the undefined finite pair source is to normalize
both one-leg means:

  Z_P(n;tau,ups)=A_P(tau)A_P(ups)X_P(n;tau,ups),
  A_P(t)=prod_{p<=P}(1-p^(-1-t))^(-1).

Its finite harmonic quotient is the connected product
H_{2,P}=A_P(tau)A_P(ups)M_P(tau,ups), which does converge normally near
(0,0) and has H_{2,P}(0,0)->2C_2. But this normalization loses uniform
source control. At (tau,ups)=(0,0), for n>=2,

  Z_P(n;0,0)=A_P(0)^2 1_{(n(n+2),Q_P)=1}.

Mertens gives A_P(0)~e^gamma log P, while the indicator has mean
M_P(0,0)~2e^(-2gamma)C_2/(log P)^2. Thus

  E Z_P -> 2C_2,
  E|Z_P|^2=A_P(0)^4 M_P(0,0)
       ~2 e^(2gamma) C_2 (log P)^2.

The centered finite fields therefore diverge in L2 and in the finite
odometer Green norm (which dominates one quarter the L2 norm on mean-zero
fields). Pointwise, however, Z_P(n;0,0) is eventually zero for each fixed
n>=2. So the one-leg-normalized cutoff has the correct quotient constant
but no cofinal graph-norm convergence to the literal coefficients.

This makes the finite-cutoff dichotomy explicit: the raw source has the
coefficientwise arithmetic limit but its quotient mixed derivative is
2e^(-2gamma)C_2; one-leg normalization restores 2C_2 but its finite source
has an unbounded exact component and the coefficientwise limit fails at the
grade corner. The missing return must implement a third, explicitly defined
renormalized completion that retains the escaped terminal while identifying
the literal Mellin current. Neither finite choice by itself supplies it.

2026-12-13 scalar Mellin contradiction for the one-leg-normalized finite source

There is also a direct scalar check, beyond its Green-norm blowup. At grade
zero the normalized finite source is

  Z_P(n;0,0)=A_P(0)^2 1_{(n(n+2),Q_P)=1},
  A_P(0)=prod_{p<=P}(1-1/p)^(-1).

Its finite-period residue is

  Mtilde_P=A_P(0)^2 M_P(0,0)
          =2 prod_{2<p<=P}(1-1/(p-1)^2) -> 2C_2.

But for every n with 2<=n<=P, the indicator vanishes, so the periodic
Mellin series

  Dtilde_P(s)=sum_{n>=2} Z_P(n;0,0)/(n+1)^s

is supported only on n>P. For each fixed real sigma>1,

  0<=Dtilde_P(sigma)
     <= A_P(0)^2 sum_{n>P}(n+1)^(-sigma)
     << (log P)^2 P^(1-sigma) ->0.

The finite-period decomposition has
Dtilde_P(s)=Mtilde_P/(s-1)+Htilde_P(s), with Htilde_P holomorphic. Thus
for each fixed sigma>1,

  Htilde_P(sigma) -> -2C_2/(sigma-1).

So the finite regular parts cannot converge locally normally to a function
holomorphic near 1. In this normalized cutoff the exact complement must
cancel the active pole on the direct half-plane; it cannot be declared
holomorphic by the finite quotient decomposition. This independently
confirms that the scalar Mellin/cap estimate is the essential analytic step.

2026-12-13 explicit weak limit of the normalized CRT terminal

Let Haar measure on Zhat be the product of uniform measures modulo each
prime. For P the primes <=P, define

  S_2={1} in Z/2Z,
  S_p=(Z/pZ)\\{0,-2} for p>2,
  Z_P(n)=A_P(0)^2 1_{n mod p in S_p for every p<=P}.

The finite measure nu_P=Z_P dHaar factors locally. Its local mass is 2 at
p=2 and, for p>2,

  ((1-1/p)^(-2)) * ((p-2)/p)
     = 1-1/(p-1)^2.

Thus nu_P(Zhat)=2 product_{2<p<=P}(1-1/(p-1)^2)->2C_2. After dividing
by this mass, nu_P is the product probability whose p-coordinate is uniform
on S_p for p<=P and Haar for p>P. On every cylinder function this converges
to the product probability omega with each coordinate uniform on S_p.
Consequently

  nu_P weak-* -> 2 C_2 omega.

This makes the escaped terminal concrete: it is a nonzero measure supported
on profinite residues for which both n and n+2 are units at every prime.
Every fixed positive integer n is eventually outside its support, since n
has a prime divisor (or n+2 does). Thus the weak terminal has mass 2C_2 but
its pointwise coefficients on positive integers are zero. It is not yet the
von Mangoldt pair current. A DAZE completion would need an explicit map from
this profinite boundary measure to the arithmetic Mellin current; the
finite CRT mass and the Nyquist left inverse alone do not supply that map.

2026-12-13 exact two-leg shifted Mellin kernel for equation (31)

Set a_n=Lambda(n)Lambda(n+2), alpha=s/2, and define the literal shifted
Laplace field

  A(w)=sum_{n>=1} a_n exp(-n w),  w>0.

The symmetric target is D_2^sym(s)=sum a_n n^(-alpha)(n+2)^(-alpha).
For Re(s)>1, applying the ordinary Gamma integral separately to both legs
and changing variables w=u+v gives the exact identity

  D_2^sym(s) = integral_0^infinity A(w) K_s(w) dw,

  K_s(w) = w^(s-1)/Gamma(alpha)^2 *
      integral_0^1 x^(alpha-1)(1-x)^(alpha-1)
                    exp(-2w(1-x)) dx.

Indeed the two-leg field before the change of variables is

  A_2(u,v)=sum_n a_n exp(-un-v(n+2))=exp(-2v) A(u+v),

so the shift by 2 is retained exactly in the factor exp(-2v); it is not
discarded in the diagonalization. The beta integral gives, uniformly for s
in compact subsets of Re(s)>0,

  K_s(w)=w^(s-1)/Gamma(s) + O_K(w^Re(s))  as w downarrow 0.

Also A(w)=O(w^(-1) log^2(1/w)) at zero, from a_n<=log(n)log(n+2), and A
decays exponentially at infinity. Consequently

  E(s):=integral_0^infinity A(w)
        [K_s(w)-w^(s-1)/Gamma(s)] dw

is holomorphic on Re(s)>0. On Re(s)>1 this proves

  D_2^sym(s) = D_2^ord(s)+E(s),
  D_2^ord(s) = (1/Gamma(s)) integral_0^infinity w^(s-1)A(w) dw
              = sum_n a_n n^(-s).

Thus the symmetric n(n+2) weight and the ordinary n weight have exactly the
same singularity at s=1; their difference is an explicitly holomorphic
function throughout Re(s)>0.

The residue normalization is now explicit. If one proves for some delta>0
the pair-field estimate

  A(w)=2 C_2/w + O(w^(-1+delta)),

then splitting the ordinary Mellin integral at w=1 yields

  D_2^ord(s)=2 C_2/[Gamma(s)(s-1)] + a function holomorphic
              on Re(s)>1-delta.

Since Gamma(1)=1, the residue is exactly 2 C_2, and adding E(s) proves
equation (31). More generally, the precise remaining term is the Mellin
transform of A(w)-2C_2/w on (0,1); its holomorphy near s=1 is the needed
analytic assertion. The one-leg completed theta theorem supplies no such
estimate for A, whose coefficients are the shifted prime-pair products.

For comparison with the positive-grade CRT calculation, define

  A_{tau,ups}(w)=sum_{n>=2} f_tau(n) f_ups(n+2) exp(-n w),
  f_tau(n)=zeta(1+tau) q_tau(n).

For each fixed tau,ups>0, the proven Cesaro mean G_2(tau,ups) implies by
partial summation

  w A_{tau,ups}(w) -> G_2(tau,ups) as w downarrow 0,
  G_2(tau,ups) -> 2 C_2 as tau,ups downarrow 0.

For each fixed w>0, f_tau(n)->Lambda(n) for every n>=2 and
f_tau(n)<=2 log n for 0<tau<=1, so dominated convergence also gives
A_{tau,ups}(w)->A(w) as the grades decrease to zero. These are the two
correct iterated limits. They do not establish

  lim_{w downarrow 0} w A(w)=2 C_2,

because the grade-to-zero convergence has only been proved at fixed w, not
uniformly as w downarrow 0. The required DAZE pair return must provide that
uniform two-leg heat-tail estimate (or directly the holomorphy of the
subtracted Mellin tail). This identifies the exact analytic statement left
to prove, while preserving the target equation unchanged.

2026-12-13 finite-range uniform approximation of the graded von Mangoldt
source

There is a useful quantitative version of the fixed-integer grade limit.
For 0<tau<=1 and n>=2 put f_tau(n)=zeta(1+tau)q_tau(n). Then

  sup_{2<=n<=X} |f_tau(n)-Lambda(n)|
       <= C tau (1+log^2 X),

with an absolute constant C. To see this, if n=p^k, then
f_tau(n)=zeta(1+tau)(1-exp(-tau log p)); the integral-test bound
zeta(1+tau)=1/tau+O(1) and
1-exp(-y)=y+O(y^2) give error O(tau(log p+log^2 p)) uniformly when
tau log X<=1. If n has at least two distinct prime divisors p,q, then
Lambda(n)=0 and

  0<=f_tau(n)<=zeta(1+tau)(1-p^(-tau))(1-q^(-tau))
                 <= C tau log p log q
                 <= C tau log^2 X.

For tau log X>1 the displayed bound follows after enlarging C from
f_tau(n)<=2 log n and tau log^2 X>=log X. Thus the claim holds for all
0<tau<=1. Applying it to n and n+2 shows that grades tau_X,ups_X with
max(tau_X,ups_X) log^3 X ->0 make
f_tau_X(n)f_ups_X(n+2) uniformly close to
Lambda(n)Lambda(n+2) for 2<=n<=X.

This gives a precise finite-range diagonal regime that captures the literal
target coefficients. The already computed CRT mean regime is the opposite
order: first let X tend to infinity at fixed positive grades, then send the
grades to zero. The needed estimate is now sharply located: one must
compare the finite interval average of the graded pair at grades as small
as o(log^(-3) X) with its infinite-interval CRT mean. The fixed-grade
periodic/Cesaro argument has no uniformity on that scale. This finite-range
lemma therefore does not close (31), but it identifies a concrete
two-parameter bound that would close the passage from the local Euler
factors to the literal pair field.

2026-12-13 removal of higher prime powers from the pole target

For n>=2, Lambda(n) is nonzero exactly when n=p^k for a prime p and k>=1.
Split the symmetric series into the prime-pair part

  P_2(s)=sum_{p prime, p+2 prime}
           log(p)log(p+2)/[p(p+2)]^(s/2)

and the remainder R_2(s), where at least one of n,n+2 is a proper prime
power. The remainder is absolutely and locally uniformly convergent on
Re(s)>1/2. Indeed its terms are covered by the union of n=p^k, k>=2, and
n+2=q^ell, ell>=2. On a compact subset of Re(s)>1/2, the first family is
bounded by a constant times

  sum_p sum_{k>=2} k^2(log p)^2 p^(-k sigma),

and the second family has the same bound after n=q^ell-2, since
q^ell-2 >= q^ell/2 apart from finitely many small cases. Both sums
converge because 2 sigma>1. Thus R_2 is holomorphic on that half-plane and

  D_2^sym(s)=P_2(s)+R_2(s).

Consequently equation (31) is equivalent to

  P_2(s)=2 C_2/(s-1)+ a function holomorphic near s=1.

The predicted pole is therefore carried entirely by actual twin-prime
terms; prime powers cannot supply or adjust its residue. In particular,
the positive residue would force infinitely many twin primes. This gives a
sharp source identity for any DAZE pair return: its Mellin readout must
produce this prime-pair Dirichlet series up to the explicitly holomorphic
higher-power remainder.

The corresponding summatory route is also explicit. Let

  A_2(x)=sum_{n<=x} Lambda(n)Lambda(n+2).

If a DAZE estimate supplies A_2(x)=2C_2 x+O(x^(1-delta)) for some
delta>0, then partial summation gives

  sum_n Lambda(n)Lambda(n+2)n^(-s)
    = 2C_2*s/(s-1)
      + s integral_1^infinity
          [A_2(x)-2C_2 x] x^(-s-1) dx.

The integral is holomorphic for Re(s)>1-delta. Since the symmetric
n(n+2) weight differs by a function holomorphic for Re(s)>0, this proves
(31) in a neighborhood of 1. This is a sufficient quantitative target for
the pair return; a direct holomorphic continuation of the compensated
Mellin tail would be another route.

2026-12-13 exact finite-interval CRT discrepancy for the graded pair

The required comparison can be written without an implicit period limit.
For tau,upsilon>0, use

  f_tau(n)=zeta(1+tau) sum_{d|n} mu(d)d^(-tau)

and define

  N_N(d,e)=#{2<=n<=N : d|n and e|n+2}.

Then the finite interval mean is exactly

  (1/N)sum_{2<=n<=N} f_tau(n)f_ups(n+2)
   = zeta(1+tau)zeta(1+ups) *
     sum_{d<=N,e<=N+2,(d,e)|2}
       mu(d)mu(e)d^(-tau)e^(-ups) N_N(d,e)/N.

The corresponding infinite CRT mean is the absolutely convergent series

  G_2(tau,ups)=zeta(1+tau)zeta(1+ups) *
     sum_{(d,e)|2} mu(d)mu(e)d^(-tau)e^(-ups)/[d,e].

For compatible d,e the two congruences give one class modulo [d,e], so
|N_N(d,e)/N-1/[d,e]|<=2/N. Subtracting the two displayed formulas gives
an exact decomposition into the finite floor-discrepancy sum plus the
Euler tail d>N or e>N+2. The direct absolute estimate on the former is only

  O(zeta(1+tau)zeta(1+ups) N^(1-tau-ups)),

which is much too large on the finite-range diagonal tau,ups=o(log^(-3)N).
Thus the comparison specifically needs signed cancellation in the joint
CRT floor errors and the matching tail. The local product computes the
1/[d,e] terms exactly; the finite arithmetic interval contributes the
explicit N_N(d,e)/N-1/[d,e] term. This is the concrete two-parameter sum
that a pair-return estimate has to control to complete the grade-to-source
passage.

2026-12-13 quantitative CRT mean estimate and its grade scale

The finite-interval discrepancy above admits a useful explicit bound. Let
0<tau,ups<=1/2, delta=min(tau,ups), and

  S_N(tau,ups)=(1/N)sum_{2<=n<=N}f_tau(n)f_ups(n+2),
  Z(tau,ups)=zeta(1+tau)zeta(1+ups).

Cut the divisor expansion at q=[d,e]<=N. For such q, the CRT count error
is at most 2/N. There are at most 3*2^omega(q) compatible squarefree
divisor pairs with lcm q, and d^(-tau)e^(-ups)<=q^(-delta). Hence the
small-modulus discrepancy is

  O(Z/N * sum_{q<=N} d(q)q^(-delta))
       = O(Z N^(-delta) log(2N)),

using d(q)=sum_{ab=q}1 and the elementary bound
sum_{q<=N}d(q)q^(-delta)<=C N^(1-delta)log(2N).

For the infinite CRT tail q>N, use 2^omega(q)<=d(q) and

  sum_{q>N}d(q)q^(-1-delta)
    <= N^(-delta/2) zeta(1+delta/2)^2
    <= C delta^(-2)N^(-delta/2).

For the finite-interval contribution with q>N, each n has at most
d(n)d(n+2) divisor pairs, each weighted by at most N^(-delta). Cauchy--
Schwarz and sum_{n<=X}d(n)^2=O(X log^3(2X)) give the bound
O(Z N^(-delta)log^3(2N)). Combining these terms proves

  |S_N(tau,ups)-G_2(tau,ups)|
    <= C Z(tau,ups)*[
          N^(-delta)log^3(2N)+delta^(-2)N^(-delta/2)].

This is a genuine diagonal estimate. For tau=ups=A loglog(N)/log(N),
zeta(1+tau)zeta(1+ups)<=C tau^(-2); the right side tends to zero
whenever A>8. Since G_2(tau,ups)->2C_2, it follows that

  S_N(A loglog(N)/log(N), A loglog(N)/log(N)) -> 2C_2

for any fixed A>8.

This grade scale does not approximate each literal leg uniformly. Put
X=N^(1/4), choose p_N in [X/2,X] and q_N in [X/8,X/4] by two applications
of Bertrand's postulate, and set n_N=p_N^2q_N^2<=N. The primes are distinct,
so Lambda(n_N)=0, while tau log p_N and tau log q_N are both comparable to
(A/4)loglog(N). Thus q_tau(n_N)=(1-o(1))^2 and

  f_tau(n_N)=(1+o(1))zeta(1+tau)
             ~ log(N)/(A loglog(N)) -> infinity.

Thus the proven CRT-mean regime is quantitatively controlled, but its
one-leg weights retain large values on composite inputs. The finite-range
regime where f_tau(n) uniformly approaches Lambda(n) required
tau log^2(N)->0. The two regimes remain disjoint. This calculation pins
down the extra DAZE step: it needs a two-leg estimate that removes the
composite-source contribution while retaining the CRT residue, not merely
convergence of the graded averages.

The composite mass can be isolated from the true twin-prime terms without
any twin-prime estimate. Take the same grade on both legs,

  tau_N=(log N)^(-1/3).

The quantitative CRT bound above still gives

  (1/N)sum_{2<=n<=N}f_tau_N(n)f_tau_N(n+2) -> 2C_2,

since N^(-tau_N/2) decays faster than every power of log N. The sub-sum
over actual twin primes is at most

  zeta(1+tau_N)^2*pi(N)/N
       <= C (log N)^(2/3)/log N -> 0,

using only the standard bound pi(N)=O(N/log N). All summands are
nonnegative. Hence the complementary indices, where at least one endpoint
is not prime, contribute the full limit 2C_2 in this graded regime. In q
coordinates this says

  (1/(N tau_N^2)) sum_{2<=n<=N}q_tau_N(n)q_tau_N(n+2) -> 2C_2,

while the portion with both endpoints prime tends to zero. The local CRT
constant at a grade scale where finite averaging is controlled is therefore
carried by non-prime inputs. The mixed derivative at tau=ups=0 selects the
prime-power pair coefficients instead; moving that derivative through the
cofinal finite-interval limit is precisely the operation still requiring
the DAZE return estimate.

Equivalently set g_tau(n)=q_tau(n)/tau. For every fixed n>=2,
g_tau(n)->Lambda(n), and tau*zeta(1+tau)->1. Thus the preceding display
gives

  (1/N)sum_{2<=n<=N}g_tau_N(n)g_tau_N(n+2)->2C_2,

even though its both-prime sub-sum is at most
pi(N)/(N tau_N^2)=O((log N)^(-1/3))->0. This is the same graded family
whose pointwise boundary is Lambda(n)Lambda(n+2); it explicitly exhibits
the nonuniformity of passing from that pointwise boundary to its natural
mean.

2026-12-13 additive Fourier form and rational-frequency residue

For 0<r<1 define the absolutely convergent prime-power exponential sum

  P_r(theta)=sum_{n>=1}Lambda(n) r^n exp(i n theta).

Orthogonality of Fourier modes gives the exact identity

  (1/(2pi)) integral_0^(2pi) |P_r(theta)|^2 exp(-2i theta) dtheta
    = sum_{n>=1}Lambda(n)Lambda(n+2) r^(2n+2).

With r=exp(-w/2), the right side is r^2 A(w), so

  A(w)=exp(w)/(2pi) integral_0^(2pi)
          |P_exp(-w/2)(theta)|^2 exp(-2i theta) dtheta.

This identifies the target pair heat as the second Fourier coefficient of
the prime-power intensity. It puts the additive shift into the angular
frequency 2 exactly.

For a fixed reduced fraction a/q, the prime number theorem in the fixed
arithmetic progressions modulo q gives

  sum_{n<=x}Lambda(n)exp(2pi i a n/q)
      ~ (mu(q)/phi(q)) x.

Abel summation then gives the local scaling limit, for bounded real y,

  (w/2) P_exp(-w/2)(2pi a/q + (w/2)y)
       -> (mu(q)/phi(q))/(1-i y).

Consequently, for each fixed T>0, the contribution of a shrinking
rational-frequency window has the precise limit

  lim_{w downarrow 0} w/(2pi) *
    integral_{|theta-2pi a/q|<=Tw/2}
      |P_exp(-w/2)(theta)|^2 exp(-2i theta) dtheta
   = (2/pi)arctan(T) *
       (mu(q)^2/phi(q)^2) exp(-4pi i a/q).

Summing over reduced a modulo q replaces the
phase by the Ramanujan sum c_q(2). The complete fixed-rational-frequency
series is absolutely convergent and factors as

  sum_{q>=1} mu(q)^2 c_q(2)/phi(q)^2
    = product_p (1+mu(p)^2 c_p(2)/phi(p)^2)
    = 2 product_{p>2}(1-1/(p-1)^2)
    = 2C_2.

Here c_2(2)=1 and c_p(2)=-1 for odd primes p. Thus the DAZE local
constant is exactly the sum of the fixed rational-frequency contributions
to the shifted pair correlation.

This computation evaluates those rational contributions, not the whole
integral: frequencies outside any fixed finite collection of rational
windows remain. A proof of (31) via this representation must show that the
remaining angular contribution has a Mellin transform holomorphic near
s=1 (or prove a sufficiently strong small-w estimate for it). The
Fourier identity supplies a concrete observable for the DAZE pair return:
it must control that remaining angular component while preserving the
computed Ramanujan coefficient.

2026-12-13 self-adjoint shift-two realization of the pair heat

There is a bounded self-adjoint operator behind the same Fourier
coefficient. On H=ell^2(N), let U e_n=e_(n+1) be the unilateral shift and

  T_2=(U^2+U^{*2})/2.

Then T_2=T_2^* and ||T_2||<=1. For 0<r<1 the vector

  v_r=sum_{n>=1}Lambda(n)r^n e_n

belongs to H, and direct multiplication gives

  <v_r,T_2 v_r>
    =sum_{n>=1}Lambda(n)Lambda(n+2)r^(2n+2).

Thus A(w)=exp(w)<v_exp(-w/2),T_2 v_exp(-w/2)>. Under the Hardy-space
Fourier transform, T_2 is the Toeplitz compression of multiplication by
cos(2theta), and its quadratic form is the angular integral above with
cos(2theta) in place of exp(-2i theta). The rational-frequency calculation
gives local contributions to this quadratic form.
Equation (31) asks for the boundary asymptotic of this self-adjoint
quadratic form after the vector norm grows as r tends to 1. Self-adjointness
fixes the reality and the spectral interval of T_2, while the desired
residue requires the specific limiting spectral measure of v_r. This
operator identity supplies the concrete shift-two observable for the DAZE
return; its boundary spectral estimate is the part that has to be derived.

The available norm bound alone loses a logarithm. The prime number theorem
and partial summation give

  ||v_exp(-w/2)||^2=sum_n Lambda(n)^2 exp(-w n)
       ~ w^(-1) log(1/w).

Indeed sum_{n<=x}Lambda(n)^2~x log x, with higher prime powers lower order,
and its Laplace transform has the displayed asymptotic. The heat estimate
needed for the residue route is instead A(w)~2C_2/w. Thus the normalized
self-adjoint matrix element would have to be of order 1/log(1/w), whereas
the operator norm inequality only bounds it by 1. A DAZE estimate must
recover the additional logarithmic cancellation in this particular state;
the bare spectral interval [-1,1] does not provide it.

2026-12-13 DAZE ordered cell and Green maps

Run lake env lean -t0 ../tmp/DAZEOrderedCellGreen.lean from daze.
The theorem orderedCellGreenMarkedRows checks the shared prime coordinate
of R_G R_ch in the finite transport text. For the carried inlet-one column,
the set of prime inputs to R_G giving the prescribed chronological terminal
and zero pivot output is {0}. R_ch supplies b₀ on this coordinate, producing
an extra Hhat b₀ there. Both the source equation and pivot equation were
retained. The displayed marked state R_G(0,0,ξ) uses the diagonal input.
Do not conflate these two inputs or infer any conclusion about a separate
prime register. No independent RH proof was constructed in this check.

2026-12-13 DAZE propagation and conormal reading

From daze, python3 -B ../tmp/DAZEOrderedCellGreen.py --verify reproduces
the calculations in ../tmp/DAZEOrderedCellGreen.md sections 9–11.
On the graph with the same reconstructed field and load, the first row
of (F-Q)b_G = Q_c J_- xi gives a bounded inlet directly. The physical
contact mismatch is (B_imp-F)b_G + Q_c J_- xi. Keep this separate from
the chronological terminal and from the matched impedance coupling.
No estimate of that mismatch by the decaying terminal at a zeta zero
has been established. Do not modify Lean before the full pen and Python
calculation closes per the user's direction.

2026-12-13 DAZE occupied exterior row

Sections 12–14 of ../tmp/DAZEOrderedCellGreen.md and the same Python
command cover both occupation signs, both correction channels and the
trace–conormal pair. CompleteFiniteCompositeDomain.lean lines 220–241
take (0,a,Phi Qc 1) as range input. At a composite increment the prime
list and the code's carried a stay fixed. The frozen drive changes,
with S delta v = delta f. Thus the native row stays fixed while the
proposed DC^-1 (Phi Qc 1) changes at every p^j with p >= 5 and j >= 2.
This applies to the current exterior projection and that specific
terminal equality.

The isolated independent root is now ../tmp/DAZEIndependentRoot.lean.
Run lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean from daze.
The log in ../tmp/DAZEIndependentRoot.log records the checked declarations
and the unsolved projected equality in noStrictRightZero. The domain and
range calculation, occupiedTerminalPrimePower and occupiedPrimePowerRange
check with propext, Classical.choice and Quot.sound. The last result is
specific to canonicalCompleteFiniteDomainProduct.exterior paired with
canonicalTerminalToNativeTransport on canonicalTerminalPrimeSource.
The project entry point switched to the scaffold during the run. The
independent calculation used DAZE/FullRootAttempt.lean and no scaffold.

2026-12-13 launch root with isolated compact scaffold

DAZE/LaunchRoot.lean now compiles and DAZE.lean imports it. The complete
root argument uses the concrete canonicalCompleteFiniteDomainProduct
exterior state, its exact binary inlet lower bound, the strict-right Julia
Gate norm gap, canonicalTerminalPrimeSource, the quantitative Abel decay,
and the completed-zeta reflection. New.zeta_zeros_on_line occurs only in
scaffolded_complete_source_to_nativeGate, whose exact statement is

  E.symm (H q) = canonicalTerminalToNativeTransport N X
    (E.symm (canonicalTerminalPrimeSource X rho)).

The full target therefore builds without changing the final DAZE state or
the root contradiction. The independent proof must replace only the proof
of that displayed equality by the ordered occupation/carry/source-shear/
common-Green/cell-range composition. Do not weaken, wrap, project, or
replace its state. `lake build DAZE.LaunchRoot` and `lake env lean
DAZE.lean` both completed successfully.


### Independent root, 2026-12-13

Run `lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean` here.
The checked declarations `solenoidTrace_preload` and `zetaHelicoidLift`
connect the prime repetitions, the analytic orders of ζ and b*, the
compensated occupation, and the rise at pitch exp(−π). The integer m
comes from the full circuit. The phase plus π reaches a multiple of
2π at regular points on that circuit. Keep the circuit and the point
distinct. The root uses the local factorization at its center.
Lean reports one unsolved equality in `noStrictRightZero` at `hrow`,
namely (I − V) forcing = Φ_X Q_c 1. The independent root has no closed
proof term. The calculation and log are in `../tmp/DAZEPrimeWinding.md`
and `../tmp/DAZEIndependentRoot.log`.

In the independent root file, firstWindingPhaseTrace expands the actual
Julia velocity minus log p in the real parts of selbergPrimeReturn.
pascalOccupiedSeam_limit retains both readings and pascalSeamResponse_moebius
computes the reciprocal in the convergence half-plane. For the even test
of order two, helicoidSecondMoment_primeSum computes the signed Pascal
sum including the archimedean and endpoint correction. zetaHelicoidLift
computes its double-pole coefficient m/(2(ρ−1/2)^2) for ρ ≠ 1/2.
This calculation concerns the completed scalar. A trace identity for
a fixed magnetic operator must account for the free length subtracted
in firstWindingPhaseTrace. The finite root still requires hrow.

In ../tmp/DAZEIndependentRoot.lean, firstWindingGreenTrace computes the
entrywise derivative of the two returns U = WZ and J = VΘ with the
canonical warped Green response. The diagonal of iU*U′ − iJ*J′
is −2 Re W_p, where magneticOrbitTrace computes W_p directly from
the first magnetic energy. The trace has cosine coefficients
−2 log(p) r_p^m for m ≥ 1. Unitarity removes the constant matrices
from these derivatives. Closure still uses W in I − WZ.

selbergEvenWeight_transform calculates the even test of order two.
helicoidSecondMoment_primeSum proves convergence of firstWindingMoment
in the actual order of canonicalPrimeCut for Re s > 1. At Re ρ > 0,
ρ ≠ 1, ρ ≠ 1/2, firstWindingMoment_at sums all repetitions and proves
continuity for each X. zetaHelicoidLift proves that subtracting this
finite contribution leaves the double-pole coefficient m/(2(ρ−1/2)^2).
An identity with the resolvent trace of the fixed sewn operator
has not been derived from the signed trace. The finite exterior row
hrow is an additional equality in the existing root code.
The full command lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean
exited 1 at hrow, line 2500. See ../tmp/DAZEIndependentRoot.log.

Sections 17 and 18 of ../tmp/DAZEOrderedCellGreen.md record the
calculation for the coupled source. ../tmp/DAZEOrderedCellGreen.py
now computes both shear orders on every integer input column. The
finite profile samples the normalized totient discrepancy at the
prime stations, with the count stopped at X at the last station.
Its second frame coordinate is zero. The resolvent uses the full frame.

DAZE/CompleteFiniteCompositeInletBound.lean defines the profile,
fullWarpOutgoing and fullWarpDistributedDrive. The theorem
canonicalOccupiedGreenCurrent uses both source coordinates. Write
σ for the shear of the distributed drive f and τ for that of f−t,
where t is canonicalTerminalPrimeSource. On the original domain
state u the field qc is U applied to the second coordinate of
τ (σ.symm u.source). The theorem gives K q − K qc = P t,
P = D C⁻¹, the full current on q, and a bound on |1−ℓ(qc)|.
The marked state q has inlet one. The target module built with
lake build DAZE.CompleteFiniteCompositeInletBound. Both this result
and occupiedGreenTransport printed only propext, Classical.choice
and Quot.sound in the independent file.

The same module now proves occupiedGreenTerminalCoefficient. For
each nonempty finite cut, (1−s) K qc tends at 1 to the nonzero
vector P Qc(1) 1 / ζ(2), using the continuation P(f−t) of the
correction. This concerns fixed X. It precludes replacing the
full exterior by the terminal as an identity throughout the strip.
It does not decide the estimate at a zero with X tending to infinity.
The final independent run printed the same standard axioms for this
coefficient. Its only diagnostic was the unsolved hrow at
../tmp/DAZEIndependentRoot.lean:2500, in the context of a strict-right
zero. See ../tmp/DAZEIndependentRoot.log:40 and :4889.

### Occupied current on successive integer cuts, 2026-12-13

The calculation in ../tmp/DAZEOrderedCellGreen.md §§19–20 and
../tmp/DAZEOrderedCellGreen.py --verify precedes the Lean implementation.
DAZE/CompleteFiniteCompositeInletBound.lean now proves
occupiedGreenColumn_limit and occupiedGreenPrimePower. The independent
source uses the former in noStrictRightZero. Both printed only propext,
Classical.choice and Quot.sound at ../tmp/DAZEIndependentRoot.log:40–41.

With P = D C⁻¹ and z = Qc 1, the correction K qc equals K q − P(Φ z).
For fixed s with bStarMathlib s = 0 in the strict-right strip, the Abel
estimate gives convergence to zero of q − qc, its physical image and
its inlet. The full inlet of q equals one. At Y = p^(j+2), p ≥ 5 prime,
the change of K qc from Y−1 to Y is P((Φ_(Y−1) − Φ_Y) z) ≠ 0.
This establishes that K q = P(Φ z) cannot hold at both cuts.
The independent file stops at the selected-cut equality hrow at
../tmp/DAZEIndependentRoot.lean:2498. The exact goal is in
../tmp/DAZEIndependentRoot.log:4940. The two-cut theorem by itself
does not decide hrow under that zero hypothesis.

### Gate-in-cone launch chain, 2026-12-13

The launch entry point builds on the project pin.  Its occupied state is
the actual two-ray first-winding vector, not a scalar proxy.  The compiled
chain now contains, on that same vector, the Pascal helicoid determinant
zero, the Bonnet reciprocal pole, the Gate zero, the symmetric
Aharonov--Bohm Hamiltonian, and the centered half-density spectral
coordinate.  `lake build DAZE` completes.

The independent edit must preserve this single state and prove the one
operator identity supplied by the construction: embedding the Pascal Gate
in the flat cone, applying the real AB holonomy, and collecting the
first-winding repetitions by the Selberg trace is the spectral determinant
of the same sewn Hamiltonian.  The helicoidal lift is only its Bonnet
coordinate realization.  Never replace this identity by a scalar
zero-to-mode interface, never simplify a source-extended residual into a
native residual, and never separate the determinant divisor from the
Hamiltonian divisor.  The half-density forced by
`Gamma(R) = pi (R-r0)^2` fixes the spectral parameter
`-i(s-1/2)`; symmetry then forces its reality and hence `re s = 1/2`.

### Prime trace calculation, 2026-12-13

Sections 22–23 of `../tmp/DAZEOrderedCellGreen.md` derive the phase
trace and ordinary spectral trace with the same fixed unitary sewing.
The Euler log derivative is the difference of the two log derivatives
for S and K. For the ordinary all-edge derivative trace the resolvent
test diverges. Even after removing the travel term, matching the given
prime term at log 2 and log 4 requires |W₂₂|² = 3/2 in the one-port
realization. Section 23 also gives the two-port coefficient calculation.
These conclusions apply to the specified traces and subtractions.
`python3 -B ../tmp/DAZEOrderedCellGreen.py --verify` checks the algebra
and finite matrices. The independent root was not submitted in this pass.

### Occupied terminal direction, 2026-12-13

Section 24 of `../tmp/DAZEOrderedCellGreen.md` calculates the exact
Abel pairing of the carried column and ZD1. For the N=0 Green response
and P = D(I+VR)⁻¹ the minimum of ‖Kq − γ PZD1‖ / ‖Kq‖ over all complex
γ tends to one at each fixed s with 1/2 < Re s < 1. This tests the
specific terminal map P on the marked input. The final subsection gives
separate lower bounds for the range norm on the full occupation and
chronological spaces. The Python checks include both corrections.

### Half-density transfer, 2026-12-13

The requested lift uses the occupied field and prime contacts.
Section 25 of `../tmp/DAZEOrderedCellGreen.md` calculates the
half-density, Kelvin prime locations, conormal, fixed-pitch resolvent
conjugation and the change in the induced kinetic form with pitch.
The ordinary all-edge trace in §23 is outside this transfer.

Section 25 retains the angular complement in the first-winding
Green inverse. Section 26 derives Euler–Mellin and Euler–Maclaurin
from the same Gaussian-weighted count, including the endpoint E(N).
The finite transform is Γℝ(s) J_N(s). The independent RH proof
has not been submitted in this pass. The derivations preceded any
Lean work as requested.

Section 27 uses x = log ρ for the translation coordinate. It gives
the occupied field, its unit inlet jump, the exact two-sheet current,
and the Bonnet Green transformation with point contacts. The
logarithmic diagonal shift belongs to both B and Q in the same
finite-part convention. This domain differs from the angular-average
sampler of §25. The full independent Lean theorem remains unsubmitted.

Section 28 derives the nonzero Mellin amplitude at arbitrary zero
multiplicity and restores the ordered prime cells. With the prescribed
prefix column and normalized first-winding sampler, the squared
relative sewn residual has limsup at least 2 on the critical line.
The bound uses the full warped form. It concerns the full exhaustion,
not a selected cutoff or a different point-contact domain.

### Magnetic first winding, 2026-12-13

From this directory, `lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean`
processed the source through `DAZE.dazeRiemannHypothesis` with errors.
The run exited with status 1. The output is in `../tmp/DAZEIndependentRoot.log`.
The previous source is in `../tmp/DAZEIndependentRoot.beforeSelberg.lean`.

`firstWindingResolvent_eq`, `magneticSelbergTrace` and
`occupiedWinding_frequency` use only `propext`, `Classical.choice` and
`Quot.sound`. The resolvent uses the projected two-ray matrix at frequency
t. The prime integral uses the same test and subtracts the free flight.
`OccupiedWinding` counts joint Gate and magnetic Mellin modes.
`magneticSelbergResolvent` has an unsolved HasSum goal at line 1887.
The sum over these modes with determinant multiplicities has yet to be
identified with the completed prime trace. Lean's error recovery introduces
`sorryAx` into the root. The independent source does not import `New.Main`.

### Integrated first winding, 2026-12-13

The current source in `../tmp/DAZEIndependentRoot.lean` integrates the
completed logarithmic derivative against `1 / ((s-z)*(s+z-1))^2`.
`occupiedWindingResidue_eq` evaluates this integral at each open-strip
label using the order of the Pascal Gate determinant. At a real frequency,
`occupiedWindingIntegral` gives the projected squared resolvent times that
order. `magneticSelbergPoles` computes the two test poles at s and 1-s
and the prime sum with the archimedean term removed for Re s > 1.

The open goal in `noStrictRightZero` is `htrace`. The contour sum indexed
by real frequencies must equal the negative sum of the two test residues.
The calculation at an arbitrary complex label retains that label.
The real-frequency sum in `occupiedWindingResolvent` uses only labels
of the form 1/2 + it. The full check exits with an unsolved `HasSum`.
The independent root still depends on error recovery.

### Ordered histories and the magnetic trace, 2026-12-13

The derivation and Python calculations are in `../tmp/DAZEFromEmpty.md`
and `../tmp/DAZEFromEmpty.py`. The previous independent source and log
are preserved under `../tmp/DAZEIndependentRoot.beforeABFirst.*`.

In `../tmp/DAZEIndependentRoot.lean` the empty word and mark generate the
blocks. The expanded duration and row give the incidence angle. The Gate
reads the complementary share and the logarithm of the gcd of the internal
Pascal multiplicities. The Dirichlet pair gives the flux. The covariant
angular operator gives the signed frequencies and real energies. The
first-winding energy and Dirichlet modulus recover the complex primitive
before the Selberg repetitions.

`magneticFluxDensity_inlet` calculates the density using the internal
field for inlet one. `magneticTraceIntegral_hasSum` proves integrability
and the repetition sum. `magneticSelbergTrace` sums those integrals for
Re s > 1. The source also evaluates the contour residue at every strip label.

The full local invocation was
`lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean`.
It exited 1 with one open goal at line 2376 in `hselberg`. The exact goal
is in `../tmp/DAZEIndependentRoot.log` lines 137–142. It asks for the sum
of the real-frequency winding residues to equal the integrated prime
contributions plus the archimedean moment. The real-frequency multiplicities
in this expression are evaluated from the Gate determinant. Their spectral
sum has yet to be derived from the magnetic fields. Lean reports `sorryAx`
through error recovery for `DAZE.dazeRiemannHypothesis`.


### Independent magnetic trace build, 2026-12-13

The full command from the daze directory was
`lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean`.
The run exited 1. The diagnosis is recorded in
`../tmp/DAZEIndependentRoot.log` lines 37 and 102–131. The root theorem at
line 2508 uses Mathlib's nontrivial zero arguments directly. It has no
compact proof import. Its reported `sorryAx` comes from Lean's error recovery.

The completed product in `../tmp/DAZEIndependentRoot.lean` is generated
from the first magnetic energies, Dirichlet amplitudes and Selberg repetitions.
Its Taylor expansion at 2 gives the entire continuation.
`continuedMagneticProduct_hasSum`, `occupiedWindingOrder` and
`magneticSelbergOperatorSum` checked with the standard axioms.
The ordered ray pair is retained through the operator integral.
The derivation and symbolic calculations are in
`../tmp/DAZEFromEmpty.md` and `../tmp/DAZEFromEmpty.py`.

In `hselberg` the real-frequency multiplicity is the order at 1/2 + it
of the continued product. The remaining goal at line 2350 asks for the
sum over these real-frequency residues to equal minus the two test pole
residues. The computed integral sums over primes. The proof does not yet
obtain the spectral summation from the fixed magnetic operator. An
unsolved elaboration goal is inconclusive about the truth of the claim.

### Completed magnetic norm calculation, 2026-12-13

The paired inlet, endpoint, Gamma, and prime contributions are in
../tmp/DAZEFromEmpty.md from line 283. The contour integral retains both
derivatives of the log norm. The reference mass at s = 3/2 from the Pascal
rows and the completed Gaussian integral agrees to 40 displayed digits.
The Python command python3 -B tmp/DAZEFromEmpty.py from APOLLO exited 0.
The mass difference at hselberg is the weighted interior count in the
same completed product. Its vanishing remains unproved. The user requires
closure on paper and in Python before a full independent Lean submission.
No Lean source was changed or submitted in this pass.

### DAZE magnetic trace, 2026-12-13

The independent file is ../tmp/DAZEIndependentRoot.lean. The full command from
daze was `lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean`.
The transcript is ../tmp/DAZEIndependentRoot.log. Lean checked the adjoint
graph for prime and angular Fourier modes, the finite magnetic incidence
spectrum and limit, the phase derivative, the locally finite spike measure,
its Pascal and Laplace identities, and the integrated prime trace.
The run exited 1. The local proof named hselberg uses magneticWindingCount,
a contour integral of the continued product centered at 1/2 + it.
The real-frequency sum in that local proof remains unproved. Its index t
is distinct from the length k log p in the prime-power measure. The root
axiom report includes sorryAx from Lean's error recovery. No compact RH
theorem or spectral equality was supplied as a premise.

### DAZE_Passes_I_XX.md and the independent root, 2026-12-13

I compared the 20 passes in the supplied file to the previous build and source.
The derivation and file references are in ../tmp/DAZEFromEmpty.md from line 920.
The exact symbolic calculation is finite_passes in ../tmp/DAZEFromEmpty.py.
Only that function was run for this comparison. The input document and Lean
files were left unchanged during this review. No new Lean result is implied.

The finite location argument in this document uses IV (18.5) and (18.6)
on the same conormal trace, then V (4.3), (5.3), (11.2) and (13.3).
The coordinate at 2 gives |(B_2-i)q_2|=|B_2-i| independently of the cut.
The earlier pulled triple at DAZE/ResolvedMeridionalGreen.lean:13674
contains the occupied input in its middle output. Reading just its last
coordinate does not establish IV (18.5). The separate trace route at
../tmp/DAZEIndependentRoot.lean:3182–3188 must not be reported as a
translation of Pass V. IX uses the arithmetic reducing sector after
confinement. XVIII explicitly distinguishes that sector from the full edge
space. The earlier scaffold uses New.grh in NativeABSelbergRoot.lean.
The independent working file has changed since its last build,
including a reference to hint for the integrability of the selected test.
The prior log does not certify the current source.

### Pass IV finite boundary output, 2026-12-13

The earlier line reference to FullRootAttempt.lean:34 is outdated. During
this review that file changed on disk. The separate NativeABSelbergRoot
uses New.grh at line 51. The 17:56:56 version of FullRootAttempt uses hAB
at line 38 and heigen at line 40. I left both files untouched.

In ../tmp/DAZEFromEmpty.md see the section "The occupied trace at the
transition from IV to V". I used the explicit domain and range inverses
of FiniteGreen.lean on all four inputs. The coupled second row is
M b - L ξ. The physical second row is M b. The degree-one map preserves
a pure chronological terminal in the chronological coordinate. The
Cayley inlet of CompleteFiniteCompositeDomain.lean is ((B-iI)b)_2.
Pass IV (18.6) fixes b_2 itself. I previously conflated those readouts.

The paper derives a lower bound on the difference in IV (18.5) using
the actual native contact and the unit output, uniformly in the cutoff
on a real interval inside the open strip. This addresses the unrestricted
finite family preceding the choice of a zero. It is separate from the
version with a holomorphic unit and from any statement only at zeros.
The reproducible symbolic command at the end of the paper ran with
exit code 0 for finite_passes, finite_boundary_output and finite_green_degrees.
No independent RH submission was made. No Lean verdict follows.

### Literal correction-range submission, 2026-12-13

The literal supplied finite submission was run with
`lake env lean ScratchSuppliedFullKernelSubmission.lean`.  It reached the
source-to-native-Gate row and exited 1 at line 69.  The exact checked range
identity is

`finiteCutClosureCorrectionRange C (0,a,S*a) = (0,a,J*e_last)`,

so projecting its third coordinate does not give `S*a = J*e_last`; it gives
`S*a - C*a = J*e_last`.  The separate direct submission
`lake env lean ScratchCompleteFiniteNativeGoal.lean` exited 1 with the
remaining goal

`J*e_last + C*a = canonicalFiniteTerminalRange (J*e_last)`.

No compact theorem occurs in either submitted statement.  The project root
`lake env lean DAZE.lean` still exits 0, with the explicitly marked compact
scaffold in `DAZE/NativeABSelbergRoot.lean:51`.  The independent magnetic
submission in `../tmp/DAZEIndependentRoot.lean` now passes its earlier
definitional integral mismatch and reaches the completed Selberg collection
goal at line 3184; its test-integrability identifier at line 3189 is also
still absent.

`DAZE/CompleteFiniteSourceFullTransport.lean` now contains
`canonicalCompleteNativeGate_correctedRange`.  It applies the already-defined
invertible Green-pivot range map to the complete native Gate row and proves
that the retained output is exactly `(0, a, Phi_X e_terminal)`.  The theorem
was submitted with `lake build DAZE.CompleteFiniteSourceFullTransport`; the
kernel accepted it with no `sorry`.

The earlier scratch statement equating the uncorrected native Gate row with
the corrected terminal row was removed.  Those are related by the explicit
range equivalence, not definitional equality.  The independent root must use
the complete domain/range chain square on this exact state; it must not revive
the rejected raw-row equality.
## 2026-12-13 native AB root correction

- `DAZE.NativeABSelbergRoot` must not import or construct
  `helicoidPascalGateMatrix`; that matrix is the forbidden scalar
  determinant/projector surrogate.
- The root now imports `DAZE.NativeABHamiltonian`, whose state is the actual
  ordered Pascal two-ray coordinate and whose AB Hamiltonian is Hermitian.
- The only scaffolded fact still used is the equality between the real AB
  frequency and the area-law centered Mellin parameter at a zeta zero.
- Replace that single scaffolded equality only by the literal prime-edge
  closure produced by the cone Dirichlet row, real AB holonomy, and Selberg
  collection.  Do not replace it by a determinant projector, a scalar Gate,
  or a source-matched inverse state.
- Keep `NativeABHamiltonian`, `NativeABSelbergRoot`, and the complete root
  target compiling after every edit.

## Independent source order, 2026-12-13

The finite Green calculation submitted in FullRootAttempt left a row
equality unsolved. Its edit was undone. In tmp/DAZEIndependentRoot.lean
the oriented frequency on the flat cone supplies the prime phase.
The phase derivative and Selberg repetitions precede the lifted measure.
Use the same address and atom in both readings. The physical Green
reconstruction is downstream of the completed trace in (7)–(11).
2026-12-13 native AB--Selberg root build status

`lake build DAZE` succeeds on the pinned project.  The compact result is
isolated in the explicitly named theorem
`completedABSelbergDivisor_supported_on_nativeSpectrum_scaffold`; the rest
of `occupiedFirstWindingABSelbergEvent_of_riemannZeta_zero` now follows the
native order: a completed divisor point is represented as
`criticalLineParameter 0 t`, the real AB Hamiltonian supplies eigenvalue
`t`, and the area-law identity identifies this with
`-i(s-1/2)`.  The independent replacement is exactly the proof of that
support theorem from the completed occupied AB--Selberg trace.  No scalar
parameter equality is used in the event theorem itself.

### Full native submission resumed, 2026-12-13

`lake env lean ../tmp/DAZEIndependentRoot.lean` was rerun as the complete
kernel submission, rather than extracting another interface theorem.  The
file includes the root `dazeRiemannHypothesis` and follows the occupied
Pascal state through the flat-cone magnetic trace, the lifted HP train, and
the common-Green realization.  Its first elementary failure in the
prime-speed domination estimate was repaired without changing the proof.

The root section then reaches two literal whole-chain obligations, not a
Gate/Green seam: the spectral zero sum must equal `completedNetTrace h`, and
the magnetic expression for that completed trace must be nonnegative for the
constructed even test.  These are the completed Selberg explicit-formula and
positivity equations used by the submitted contradiction.  They must be
proved inside the same full file; do not replace them by a conditional
wrapper, scalar projector, compact-RH invocation, or a newly defined trace.

Correction: that scratch root ends in a test-function positivity argument
which is not part of the user-governed DAZE proof.  It was resumed in error
and is not an admissible route.  Do not edit, import, or merge its root
argument.  The only legal root chain is the one already fixed above:
flat-cone Dirichlet Gate, real Aharonov--Bohm spectrum, Selberg collection of
that same completed divisor, and reality of the area-law centered spectral
coordinate.  Continue only in `SelbergFirstWinding.lean`,
`NativeABHamiltonian.lean`, and `NativeABSelbergRoot.lean` until the isolated
compact scaffold is replaced.

### 2026-12-13 19:56 AEDT — cone data in the independent file

The full file run from daze with
`lake env lean --tstack=400000 ../tmp/DAZEIndependentRoot.lean`
checked the coarea integral in `historyMeridianLength_eq`, the first
magnetic phase coefficient in `hpWeight_eq`, and the lifted state in
`helicoidHPPascalSeam_completed`. Each prints only propext,
Classical.choice and Quot.sound. The last theorem reads the chronological
terminal of the four-coordinate differential. Its conclusion does not
identify the bare exterior residual with that terminal. The independent
file exited 1 at the two existing trace goals in its final argument.
The log is in `tmp/DAZEIndependentRoot.cone.log` relative to APOLLO.
No production root or scaffold was replaced in this run.

### 2026-12-13 execution correction

- An unencoded step in the supplied proof is implementation work, not a
  reason to mark the project blocked.
- Do not split Selberg collection from the real Aharonov--Bohm operator and
  then request a bridge between them.  The determinant is to be defined and
  proved on that same occupied operator, so determinant singularity supplies
  its nonzero spectral state directly.
- Keep working until the literal operator-level collection has reached the
  kernel; do not convert incomplete implementation into a mathematical veto.

### 2026-12-13 — finite magnetic occupation and common Green

The sewn two-ray Dirichlet value now feeds both modulus and flux in
`DAZE/SelbergFirstWinding.lean`. Each solenoid trace uses the Hamiltonian
acting on its occupied vector. `DAZE/NativeABHamiltonian.lean` reconstructs
the integer coefficients at their actual valuations. The analytic germ
in `selbergOccupationDeterminant_germ` uses the finite occupation terminal
at s and the shifted solenoid trace at s+1. Only the shifted series uses
absolute convergence. `selbergOccupationDivisor` gives equality of orders,
logarithmic derivatives, determinants and completed characteristics in
the strip.

`nativeABOccupationGreenReturn` gives the common-Green differential,
inlet, lower norm bound and transported residual for that column.
`nativeABOccupationGreenLimit` permits any sequence of meridian levels.
It bounds the difference Kq − PΔa. The definition of Δ in
`ResolvedMeridionalGreen.lean` is native closure minus chronological
closure. The estimate cannot be quoted as a bound on Kq alone.
The trace and Green declarations above printed only propext,
Classical.choice and Quot.sound in the independent run. The file
`DAZE/NativeABSelbergRoot.lean` still uses its explicit compact scaffold.

The independent file now uses `historyMagneticReturn_trace` on the
whole field and its gradient before `selbergPrimeReturn_trace` reads
the empty record. The two winding proofs now take the order of the
occupation determinant in place of the old matrix determinant.
`lake lean ../tmp/DAZEIndependentRoot.lean -- --tstack=400000`
from daze printed only the standard axioms for these declarations.
The log `tmp/DAZEIndependentRoot.native.log` records exit 1 at lines
3676 and 3681 of the independent file. The outstanding goals in that
file's test-function argument are the completed trace sum and its
nonnegativity. Lean's error recovery prints sorryAx for the RH root.

### Pascal width and warped first winding, 2026-12-13

The calculations in ../tmp/DAZEFromEmpty.md starting at line 2189 and
../tmp/DAZEFromEmpty.py starting at line 1112 precede the implementation
in DAZE/NativeABHamiltonian.lean starting at line 500. Keep the arithmetic
width W separate from the unitary sewing matrix. The aperture is W times
the area-preserving aperture. Both derivatives of the full shear remain
in the moving Hamiltonian. The field and variation both scale by √W.

The first write command failed before it changed the source. The following
root invocation therefore read the earlier module. The subsequent edits
were checked on disk before running the independent target. The two edge
errors involving the zero load were fixed by reducing the image of the
zero vector under WithLp.equiv.symm explicitly.

The full run recorded in ../tmp/DAZEIndependentRoot.moving.log checked
nativeABPitch, nativeABPitchSelberg, nativeABProjectedDerivative,
nativeABCrossing_lower, nativeABCrossingResidue_range, nativeABWarpedEdge,
nativeABMovingForm, nativeABMovingHamiltonian and nativeABPerfectGate with
propext, Classical.choice and Quot.sound. The range calculation is for the
algebraic coefficient on a finite cut. It does not establish the Laurent
expansion of the infinite resolvent. The independent file still uses its
previous trace argument. Its two unsolved goals are not assertions in the
moving-domain calculation.

The final invocation in ../tmp/DAZEIndependentRoot.variation.log also
checks nativeABGateFirstVariation with the same three standard axioms.
This identifies the actions for every real variation parameter and the
HasDerivAt statements for the corresponding paths. It uses explicit
pointwise fields and a finite prime cut. The RH target exited 1 at
3676 and 3681. It prints sorryAx from Lean error recovery. No source
placeholder or compact-proof import was added to the independent file.

### 2026-12-13 — literal full-root residual submission

`lake env lean ScratchDirectRoot.lean` submitted the complete no-scaffold
root theorem, including reflection, rather than an isolated helper.  Its
first rejection is line 61.  The occupied common-Green boundary row is
definitionally `B_N * xi`, whereas the attempted rewrite treated it as the
bare chronological terminal row.  The exact compiled expansion contains
both `PhiMathlib X s * e_last` and the retained closure-correction row.
Consequently this failed rewrite is an ordering error in the translation:
it applies the Green pivot before the correction-bearing occupied state has
passed through the complete range transport.  Do not repair it by deleting
the correction, projecting it away, or replacing the occupied system by a
scalar characteristic.  The next full submission must use the ordered
moving-Gate/AB--Selberg/Hamiltonian operator and carry its complete state to
the fixed resolvent before taking the Green/Schur readout.

### 2026-12-13 — supplied full transport kernel result

`ScratchSuppliedFullKernelSubmission.lean` was submitted as a complete root
proof.  The kernel accepted the arithmetic limit, inlet, reflection, and
Gate-gap endgame.  It rejected the rewrite of the raw native row `S a` as
the corrected terminal: the exact compiled identity is
`S a - Δ a = terminal`.  The retained closure correction cannot be dropped.
Continue through the occupied AB--Selberg standing-wave event, where the
fixed real confinement already supplies the unitary return; do not reinsert
the rejected raw-row identification.

### 2026-12-13 — same occupied state on the common prime space

The derivation of equations (31)–(42) and the readback calculation are in
../tmp/DAZEFromEmpty.md from “Fixed arithmetic zero and the common prime
space”. The symbolic checks are fixed_prime_space, common_prime_row and
common_prime_readback in ../tmp/DAZEFromEmpty.py.

DAZE/NativeABHamiltonian.lean constructs nativeABPrimeSection by inserting
the exterior of canonicalCompleteFiniteDomainProduct at the active prime
addresses. Reading those coordinates gives the full finite exterior.
nativeABCommonPrimeRow and nativeABCommonPrimeLimit retain the actual
matrix Δ and the inverse cell coordinate. They calculate and bound
(A_X − C_X) q_X = J_X b_X with b_X the transported terminal column.
No estimate for the bare return A_X follows by dropping C_X.

nativeABPrimeSection_limit identifies (37) with the full logarithmic
sum for the chronological product coordinates. The weighted estimate
selbergOccupation_logSummable applies to the original integer vector.
It cannot simply be reused as (37) after the carry. nativeABFixedPrimeState
uses the supplied (37), proves exact agreement at all finite ports, and
identifies the arithmetic zero in both directions for any strong operator
limit of A_X − C_X. Neither convergence to the specific sewn return nor
(37) for these chronological coordinates was derived here. Keep both
distinct from the unconditionally proved decay of the corrected load.

The complete independent run in ../tmp/DAZEIndependentRoot.common.log
exited 1. The new module built. The printed dependencies through
nativeABFixedPrimeState are propext, Classical.choice and Quot.sound.
The old proof of dazeStateFirstOpenStripZeroRe in the independent root
still fails in hdiv and hmag. It does not invoke the new fixed-space
result to supply those goals. Error recovery adds sorryAx to the printed
root dependencies. No independent RH proof term was accepted.

### 2026-12-13 — recovering every prime from the same inlet

The calculations are recorded in ../tmp/DAZEFromEmpty.md at “Reading the
complete zero mode back to the inlet” and “Recovering the four physical
rows from a common field”. The symbolic checks common_prime_inlet_recovery
and common_green_boundary_readback in ../tmp/DAZEFromEmpty.py cover the
terminal, the one-prime cut and the order of the contact readout.

In DAZE/NativeABHamiltonian.lean, nativeABEveryRow now computes the
full corrected residual for arbitrary common fields and bounds each
chronological row by it. nativeABCompleteKernel_iff recovers the whole
exterior profile from the inlet when the corrected residual goes to zero.
nativeABUniqueOccupiedMode proves that existence and uniqueness with
inlet one are equivalent to a zeta zero and uniform boundedness of the
ordinary squared cut norms. No assumption of convergence of operators is
needed for this characterization. The full invocation recorded in
../tmp/DAZEIndependentRoot.recover.log checked these declarations using
propext, Classical.choice and Quot.sound.

The nativeABCommonGreenFamily theorem reads the same field from
U_X (B_X−iI) u.boundary at every cut. The four-row state u is forced by
the pure chronological border load and inlet one. The load is itself
forced to be PhiMathlib. The corrected output here is the difference
of nativeABSewnOperator and nativeABGreenCorrection. The binary inlet
and the internal propagation have not been renormalized.

The full run ../tmp/DAZEIndependentRoot.family.log checks
nativeABCommonGreenFamily with the same three standard axioms. The
independent root exited 1 in the earlier trace argument at 3676 and 3681.
It still prints sorryAx from error recovery. The new classification does
not by itself supply the trace identity or a bare unitary return.

### 2026-12-13 — native return characteristic, no surrogate

`DAZE/NativeABHamiltonian.lean` now defines
`nativeABReturnMatrix N X s` as the literal finite physical return
`I - W_X Z_X(s)` and `nativeABReturnCharacteristic` as its determinant.
The kernel checks both directions of
`nativeABReturnCharacteristic_zero_iff`: a characteristic zero is exactly
a nonzero closed state of that same return.  The theorem
`nativeABReturnCharacteristic_zero_re_eq_half` reconstructs the actual
exponential prime-edge field and applies `nativeABWarpedEdge`; hence every
zero of this native characteristic satisfies `re s = 1/2`.

`lake build DAZE.NativeABHamiltonian` succeeds.  This closes the native
confinement side in the exact operator coordinate.  The compact scaffold
in `NativeABSelbergRoot.lean` is still present: its independent removal
requires the completed Selberg/logarithmic singularity to be collected as
a zero of this same `I-WZ` characteristic, rather than the current separate
scalar `helicoidPascalDeterminant`.  Do not replace that collection with a
projector characteristic or erase the retained Green correction.

### 2026-12-13 — reconstructing the same physical matrix from collected traces

The derivation is “Recovering the flight directly from the collective
Selberg trace” in ../tmp/DAZEFromEmpty.md. collected_trace_flight in
../tmp/DAZEFromEmpty.py checks the repeated weight, the adjacent cut
difference and the load calculation.

nativeABCollected sums the matrix traces of all repetitions on each full
prime cut. In Re(s)>0 subtracting consecutive cuts at p and exponentiating
recovers the Euler pivot, hence the actual centered flight after division
by the nonzero prime radius. nativeABReturnMatrix_fromTrace reconstructs
the entire matrix with its existing Green sewing. nativeABCollectedReturn
gives the fields and the norm. nativeABCollectedCurrent gives the limit
on the full prime space, also retaining the Green correction on an
occupied field whose complete residual tends to zero. Recovering a matrix
from the ordered traces does not equate its determinant to the exponential
of the trace sum. The full-root file still invokes the earlier trace
argument for the last implication.

The run in ../tmp/DAZEIndependentRoot.collective2.log exited 1. The
four new printed theorems depend only on propext, Classical.choice
and Quot.sound. The independent root still reports sorryAx from
error recovery in the previous trace argument.

### Native finite response on the admitted primes

The derivation is in ../tmp/DAZEFromEmpty.md under “Solving every
occupied row”. The symbolic computation is occupied_load_response in
../tmp/DAZEFromEmpty.py. The corresponding direct theorem is
nativeABSewnResponse_iff in DAZE/NativeABHamiltonian.lean. For native
load b and occupied field v, the input to the inverse range matrix is
b minus the restriction of the Green correction on v. For a prescribed
complete load w it is w. The last chronological equation reads the
inlet times the compensated terminal even at a singular cut.

The first translation needed selbergOccupationRows to rewrite the
actual occupation terminal. The recurrence uses Nat.primeCounting X
as its bound, so convert the local abbreviation before simplifying
the dependent index. The response3 root invocation accepted the finite
identity using propext, Classical.choice and Quot.sound. It exited 1
on the two earlier goals in dazeStateFirstOpenStripZeroRe. A printed
root axiom list containing sorryAx after errors is not a proof.

The subsequent run in ../tmp/DAZEIndependentRoot.field.log verified
nativeABOccupiedField_iff and nativeABSewnResponse_iff with those same
three standard axioms. The constructed vector uses the actual Selberg
occupation column and the propagated interior loads. With unit inlet
and zero complete load the terminal equation is J_X=0 and the physical
field is I_X U ξ. The equation on that field reads A_X q=C_X q.
The root still exited 1 at the trace equality and positivity goals.
The two new theorems are checked in the imported module. The older
trace proof in the root does not yet use them.

### Four-row terminal response and the physical inlet

The derivations in ../tmp/DAZEFromEmpty.md start at “Terminal response
of the same four-row Green state”. The matching symbolic calculations
in ../tmp/DAZEFromEmpty.py are terminal_green_response and
marked_contact_variation. The run in ../tmp/DAZEIndependentRoot.unitresponse2.log
checked nativeABTerminalResponse and nativeABUnitResponse using only
propext, Classical.choice and Quot.sound. The independent root still had
the two existing unsolved goals at lines 3676 and 3681.

The driven equation is for A−C. For terminal load z and prescribed inlet α
the exact equation is α J_X=z. At unit forcing and nonzero terminal the
unique supported response is q_X/J_X. At a singular terminal there is
no such driven solution, and q_X is the normalized homogeneous field.
The quantitative growth statement quantifies over solutions. The
separate singular case matters when interpreting that quantifier.
For the physical trace inlet of IV (18.6), the multiplier B₂−i acts on
all four rows. Keep this normalization distinct from the unit incoming
Cayley coordinate when comparing forces.

The contactinlet root run verified nativeABContactFirstVariation with
the same three standard axioms. Its physical first-variation conormal
transports to (B₂−i)J_X b_X+C_X η_X. The independent root still exited
1 in the earlier trace calculation. It imports the finite results but
does not yet derive its conclusion from them. See the final lines of
../tmp/DAZEIndependentRoot.contactinlet.log.

### Physical output of the occupied column in Pass IV

The full derivation starts at “Norm of the physical conormal” in
../tmp/DAZEFromEmpty.md. The corresponding algebra is
conormal_occupation_norm in ../tmp/DAZEFromEmpty.py. The contactprefix
run verified nativeABContactPrefixNorm and nativeABPassIVPhysicalNorm
with propext, Classical.choice and Quot.sound. For the project’s
physical boundary inlet normalize the whole field by B₂−i. At every
retained slot (B_p−i)x_p=(B₂−i)ξ_p. Consequently the Euclidean norm
of the conormal controls the norm of the entire prefix vector. In
particular for 1/2<σ<1 real it grows at least as a positive constant
times the square root of the prime count. The compensated terminal
converges. This rules out an output family uniformly bounded in X
in (18.5) for this boundary trace throughout that interval.
The calculation is about the actual finite physical map. It makes
no inference of a zeta zero away from the line. The earlier root
argument in ../tmp/DAZEIndependentRoot.lean still failed to elaborate
at its trace equality and positivity steps.

### Pass IV current and the first winding

The calculation under “The current of the literal terminal row” in
../tmp/DAZEFromEmpty.md and terminal_contact_current in the accompanying
Python file give the algebra for nativeABPassIVTerminalCurrent.
The timeout at that declaration was implicit argument inference for
binaryContactImpedance_gap_pos. The profiler in terminalcurrent4 shows
Lean expanding Real.tanh while attempting to infer s from s.re.
Giving s explicitly let the full independent run terminalcurrent5
build DAZE.NativeABHamiltonian. Raising the limit alone did not work.

On the real half of the open strip to the right of the line, every
physical coordinate output J_X e_j pairs to zero imaginary part with
the normalized field. Its conormal has strictly negative imaginary
pairing. This distinction applies to the project's present physical
boundary trace. The four-row terminal in nativeABContactFirstVariation
is unchanged. Its boundary row subtracts the chronological drive.

The upstream calculation is in SelbergFirstWinding.lean at
singlePrimeAharonovBohmSelbergTraceOperator_trace. In the independent
file historyMagneticReturn_trace feeds selbergPrimeReturn_trace,
selbergPrimeTrace and solenoidTrace_exp. occupiedWindingOrder retains
the analytic multiplicity throughout the open strip. The integration
in magneticTraceIntegral is a later operation and must not be used
to describe how the earlier first-winding energy was obtained.

### First-winding order on the occupied Green output

See “Multiplicity directly on the occupied exterior vector” in
../tmp/DAZEFromEmpty.md and occupied_exterior_derivatives in
../tmp/DAZEFromEmpty.py. Keep the warp level fixed for each spectral
derivative. It may vary arbitrarily between cutoffs. The transported
unit terminal has a uniform lower bound by finitePrimeRedhefferRange_norm_bounds
and an upper bound by canonicalTerminalToNativeTransport_norm_le.
Consequently derivatives of the complete vector tend to zero exactly
when the corresponding derivatives of b* vanish. This works without a
bound on the norm of the occupied input or passage to a fixed vector.

In the first full run the derivative theorem passed. For the reflected
sheet the strict comparison needs lt_of_le_of_ne before linear arithmetic.
The windingorder2 run checked occupiedGreenOutput_derivatives and
occupiedWindingGreenOrder with only the standard axioms. The first is now
in DAZE/NativeABHamiltonian.lean and the second in the independent root.
The root uses the actual zeroth-load limit and the lower bound at the
first surviving order to prove positive multiplicity. The order is the
order of the corrected output (A−C)q. The equality and sign of the
completed spectral sum remain separate goals in the independent file.

## 2026-12-13 — From generated histories to the completed trace

I had used powerset cardinalities for the rows, fixed walls for the
Dirichlet frequency and the later Green derivative bound for the
multiplicity in the root. The independent translation in
tmp/DAZEIndependentRoot.patch counts the expanded words, derives the
walls at each prime from duration 2n, and reads multiplicity from the
Selberg occupation divisor. Its downstream Green calculation retains
both the lifted integer state and the corrected padded prime output.

The written calculation starts at tmp/DAZEFromEmpty.md line 2714.
The symbolic function from_empty_to_trace_pairing in tmp/DAZEFromEmpty.py
uses an unevaluated prime sum. The full relative density is
2 log(p) (1 - |η|²), while the speed is log(p) |η|². The two goals in
tmp/DAZEIndependentRoot.greenorder.log at 3742 and 3747 remain unsolved.
The patch passes git apply --check. It was neither applied nor submitted
to Lean, respecting the instruction to submit only a complete proof.
No running or successful kernel check is implied by the patch check.

## 2026-12-13 — Occupied first winding on the history net

The magnetic density had read a scalar phase separately from the
history projection. In tmp/DAZEIndependentRoot.patch it now reads the
limit of n² Re tr((G*G)P) on the occupied history and circle field,
then differentiates the recovered oriented phase. The same projector
and the two-ray projector enter the return trace. The integer factors
read that trace before the finite source and range maps. The lifted
Green expression retains the correction and the terminal column.

The derivation is in tmp/DAZEFromEmpty.md from line 2908. The Python
calculation beginning at from_empty_to_trace_pairing succeeded for the
symbolic local identities and four source rows. It leaves the sum over
primes unevaluated. The selected divisor value and the completed trace
are separate results in that calculation. Their equality and positivity
of the completed trace are still unresolved in my translation. The
unapplied patch passed git apply --check --whitespace=error only.
No new Lean invocation was made. The old greenorder log reports two
unsolved goals followed by sorryAx in the root's axiom report.

## 2026-12-13 — Current at successive prime cutoffs

The contact field now uses the same factor B₂−i on the whole occupied
column, including its terminal. The full drive retains the Green
correction in the norm difference. The change of the conormal current
between cuts uses the earlier product at each newly included prime.
Its normal derivative at the line, divided by the incident power, gives
twice the phase speed. Subtracting this from twice the free speed gives
the density used in the completed trace integral.

The derivation starts at tmp/DAZEFromEmpty.md line 3058. The symbolic
calculation in tmp/DAZEFromEmpty.py passed for the contact, full drive
expansion and varying prefix. It leaves the completed prime sum
unevaluated. The independent patch writes this calculation into
occupiedAdmissionDensity_eq, completedNetTrace_magnetic and
helicoidHPOccupation_commonGreen. It passed git apply --check
--whitespace=error and remains unapplied. The two final hdiv and hmag
goals still lack proofs. No Lean submission was made in this pass.

## 2026-12-13 — Full winding count on the selected even test

The independent patch reads the local integral of the logarithmic
derivative of the completion factor minus the regularized trace of
the compensated occupation determinant. The circle stays in the strip.
The proof text now carries analytic order through conjugation and
the turn, then sums four weighted indicators even at coincidences.
The symbolic result for the off-line test is −2m. At a real frequency
the same test reads 2n times a sum of two squares, zero for this test
at every real divisor point. Pass IX uses a sector already confined
in the earlier passes. Its positivity was not introduced as a premise.

The paper calculation is in tmp/DAZEFromEmpty.md from line 3152.
The symbolic entry from_empty_to_trace_pairing in tmp/DAZEFromEmpty.py
passed, including occupied_orbit_count and occupied_tested_winding.
The sum over all primes is still unevaluated. The root still needs
hdiv and hmag for the full endpoint, gamma and prime expression.
git apply --check --whitespace=error succeeded for the independent
patch. No patch application or Lean invocation was made in this pass.

## 2026-12-13 — Literal Pascal prime return

Do not replace the ordered two-ray contact by a scalar characteristic.
`DAZE/NativeABHamiltonian.lean` now calculates the actual conservative
prime cell with `Q = quarterTurnContact`.  Lean verifies

`W_p = (2 r_p/(1+r_p^2)) I + ((1-r_p^2)/(1+r_p^2)) J`,

where `J = quarterTurnMonodromy` and `J^2 = -I`.  It also verifies that
the first-winding lift is an eigenchannel with phase

`(2 r_p + i (1-r_p^2))/(1+r_p^2)`

and that this phase has norm-square one.  These theorems were checked by
`lake env lean DAZE/NativeABHamiltonian.lean`.  The next composition must
lift this exact block over the prime-address/two-ray net and take the
Selberg repetitions on that same return.  No Green response or detached
scalar determinant belongs between these steps.

### Finite winding and the separate Schanuel question

The unapplied tmp/DAZEIndependentRoot.patch adds the circle calculation
on occupiedGreenOutput to occupiedWindingGreenOrder. The proof on paper
and the symbolic derivation are in tmp/DAZEFromEmpty.md from the section
"Exact finite winding" and tmp/DAZEFromEmpty.py in occupied_green_circle.
The weighted extension is on paper and in Python only. The patch passes
git apply --check --whitespace=error. No Lean build was run for the patch.
The independent trace goals hdiv and hmag remain unresolved.

The separate conditional derivation starts at "Schanuel's conjecture and
the two finite spectra". It uses the PhiMathlib compensator, including
the possible iπ resonance, and the fixed finite nativeABReturnMatrix.
schanuel_terminal_algebra checked elimination, differentiation, and
reflection symbolically. Keep the conditional result out of the
independent root. It provides no uniform limiting current estimate.

## 2026-12-13 — Selberg trace on the complete Pascal net

The one-coordinate Selberg bookkeeping operator has been removed from the
active occupation determinant and finite collector.  Each local repeated
trace now acts on `firstWindingProjector` in the ordered two-ray Pascal
coordinate.  Lean proves that this projector has trace one and that its
trace is exactly `coneABSelbergRepeatedCirculation`.

`nativePascalNetABSelbergTraceOperator` is the literal block operator on
`Fin (primeCounting X) × PascalSamplingChannel`.  Lean proves its trace is
the sum of the real-flux repetitions at the actual prime addresses and its
full repetition sum is the finite collected logarithm.  `nativeABCollected`
now uses this operator, so `nativePascalNetGate_from_collected_trace` reads
the trace and the confined return on the same complete DAZE net.  The
occupation determinant likewise uses the two-ray operator and still has
the zeta germ.  `lake env lean DAZE/NativeABHamiltonian.lean` passes.

Do not reintroduce the `Fin 1` trace operator in the root chain.  The next
root step must turn the logarithmic pole into the occupied kernel of this
same unitary Pascal-net return and then invoke its already-verified signed
current confinement.

### Conditional reconstruction and the independent root

The section beginning at tmp/DAZEFromEmpty.md:3614 uses the actual
first-winding energy and its shifted reading. Under complex Schanuel,
at any fixed nonzero real algebraic frequency, equation (S4) uniquely
pairs even unlabelled readings and recovers each prime. It reconstructs
the occupation germ. The critical support calculation at line 3738 uses
the compact project's eventually_primeError_le_rpow and quadratic twist
selection. The original labelled net needs no Schanuel assumption for
that calculation. Keep this dependency explicit and separate from the
independent proof. The aperture coefficient at line 3808 records the
order of a zero. The symbolic checks schanuel_first_winding_pair and
schanuel_gate_contact_order passed. They check algebra, not SC.

The unapplied tmp/DAZEIndependentRoot.patch retains the measured
conormal through the winding integral and uses the two-ray first-winding
projector. git apply --check --whitespace=error passed. No Lean run
was made for the patch. The independent trace equality and positivity
are not proved by the conditional reconstruction.
2026-12-13 — Root-chain correction

- Do not use the projector-valued `helicoidPascalGateMatrix` in the independent root theorem.  It is a scalar characteristic placed on a two-ray projector, not the developed DAZE net.
- The proof order is fixed: occupied Pascal/Fibonacci development; constitutive area and half-density; flat-cone Dirichlet rows; real AB flux on the complete two-ray state; Selberg repetition on that same state; logarithmic singularity/standing return; only then the helicoid Hamiltonian and Green coordinates.
- The independent root must consume a nonzero occupied return state produced by the concrete Selberg trace.  It may not assume a separate determinant-to-mode bridge, import `New.grh`, or remove the retained source/Green correction by projection.
- Every kernel submission keeps the root theorem attached.  Algebraic compositions are calculated before Lean and then encoded literally.

### Independent Pascal Gate, whole occupation and the trace test

The derivation at tmp/DAZEFromEmpty.md:3834 uses W* (I-K) on the entire
finite two-ray net, followed by restriction to each prime block and
projection only after the prime power. In tmp/DAZEIndependentRoot.patch
netOccupation now reads those blocks. helicoidHPOccupation_commonGreen
feeds this state into the finite differential and identifies the full
HP state. The measured conormal has a uniform square-root scaled error
bound and a two-sided zero test in helicoidHPPascalSeam_completed.
The physical load still includes the correction.

At tmp/DAZEFromEmpty.md:3910 the exact test factors the logarithmic
integrand into F times its derivative times a meromorphic function with
only four possible marked addresses. The paper derives the vertical
shift, the endpoints, gamma integral and prime Fourier series for hdiv.
The patch implements the local factorization and support calculation.
The vertical integration for hdiv and the sign argument for hmag are
not finished in Lean. Do not infer a sign from the individual speeds.
Symbolic algebra passed for the occupation, measurement, local factors
and Fourier normalization. git apply --check --whitespace=error passed.
The patch remains unapplied. No live Lean edits or Lean run in this pass.

## 2026-12-13 — Launch root, exact remaining replacement

`DAZE/NativeABSelbergRoot.lean` now compiles without importing or using the
projector-valued helicoid Gate.  Its active chain uses the occupied Pascal
integer state, the two-ray real AB Hamiltonian, and the concrete Selberg
logarithmic pole.  One explicitly named compact scaffold remains: the step
from that pole to half-line support.

Do not route this replacement through the downstream Green correction.
`canonicalOccupiedGreenCellTransport` already proves the full invertible
cell range cancellation, while `canonicalOccupiedGreenCurrent` shows that
subtracting the remaining distributed Green load changes the exterior
inlet.  That is not the upstream AB--Selberg implication requested for the
root.

Replace the scaffold only by the fixed proof order: the logarithmic
singularity of the collected real AB trace is the pole of the resolvent of
the same confined Pascal-net return; its nonzero residue is a closed state;
`nativePascalNetCharacteristic_zero_re_eq_half` then confines that state.
Do not introduce another characteristic, scalar projector, conditional
hypothesis, or Green bridge.  Keep the root theorem in every build.

### Pass IV–V algebra on the labelled net

The recorded calculation at tmp/DAZEFromEmpty.md:4020 and :4074 starts
with the Pascal blocks, keeps the two chronological endpoints and both
corrections, and evaluates the current on the same field. At an admission
the outgoing Julia coordinate is the prefix increment divided by r minus
r times the incoming coordinate. The terminal prefix is J minus the cap
plus the last carry. The norm expansion includes all cross terms.
tmp/DAZEFromEmpty.py:1953 and :1979 check the identities symbolically.
The earlier proposed hmag inequality is withdrawn as a premise on paper.
Pass IX (17.1) computes a norm after constructing the arithmetic sector.
This entry records paper work only. No Lean or patch edits or builds in
this pass. Do not replace the upstream AB–Selberg step with this norm.

### 2026-12-14 — Full finite HP derivative and occupied inverse

tmp/DAZEFromEmpty.md:4184 records P1 through P4. The numerical cutoff
of the HP derivative keeps the cap at X / p^k, with its real endpoint.
The finite matrix order in P3 is F⁻¹ R W* K′. The integral of the
labelled column in the square norm and the integral of the complete
trace with its cap are computed separately. The trace comes first.

At :4332 P5 keeps the entire occupied vector under the contour. P6
uses the tail of IV (21.3) before integration. At :4465 P7 through P10
compute the inverse on every admitted port and its logarithmic trace
without determinants. At an order m event the residue on the moving
occupied vector is m q(w), with inlet m. The operator annihilating
this residue in that calculation is A − C + T_end b_X ι. The original
sewn operator gives m C q + m Φ_X b_X. Keep this distinction when
following the flat-cone first-winding equation.

The six symbolic checks from pascal_gate_full_occupation through
occupied_inverse_logarithmic_trace passed, including the ordered
inverse derivative, the endpoint of the divisor sum and the cap sign.
The analytic estimates are paper arguments. No Lean edits, patch
changes or Lean run in this pass. The independent root is unfinished.

### 2026-12-14 — Kernel boundary after the literal full submission

`lake env lean DAZE/NativeABSelbergRoot.lean` and `lake build DAZE` both
complete on the pinned project; the full build finishes all 9,875 jobs.
The launch root still contains exactly one named compact scaffold:
`occupiedPascalABSelbergLogSingularity_supported_on_half_scaffold`.

The literal finite source-to-Gate submission was sent to Lean.  Its first
rejection is the attempted replacement of the retained third coordinate by
the raw Gate row.  The production identity is

`S a = terminal + correction`,

and `finiteCutClosureCorrectionRange` carries the complete triple before
returning the terminal coordinate.  It does not prove `S a = terminal`.
Never revive that discarded-correction equality.  The independent launch
replacement must stay upstream of Green: identify the logarithmic pole of
the occupied AB--Selberg trace with the resolvent pole/nonzero closed state
of the same confined Pascal-net return, then apply
`nativePascalNetCharacteristic_zero_re_eq_half`.

### 2026-12-14 — Occupation and Green current in the original integer rows

In tmp/DAZEFromEmpty.md:4550–4920, N1–N11 evaluate the particular
identification of the contact input with the carried prime prefixes.
IV (13.1) controls the labelled occupations. N5 bounds the squared
predecessor norm by 673/720 in that metric. The unweighted prefix
identification in the implementation gives the load in N10–N11.
It cannot be used as the projected field of the printed (27).
N12 at :4921 pulls the printed terminal pairing back through (C)–(E).
The chronological and pivot-correction rows receive the same test w,
including when the latter row has value zero on the marked column.

tmp/DAZEFromEmpty.py:2121, :2164 and :2200 contain the symbolic
calculations. Those three and occupied_admission_to_green and
occupied_inverse_logarithmic_trace passed. The infinite estimates
are on paper. This work did not edit or run Lean. It does not
discharge the independent first-winding theorem.

### 2026-12-14 — Exact derivative field and the upstream launch junction

`occupiedGreenOutput_derivatives` already transports every derivative of
the compensated arithmetic terminal through the complete moving occupied
Green field, with two-sided norm control.  At an order-`m` zero the lower
jets tend to zero and the first surviving jet is nonzero; no scalar-state
substitution is needed for multiplicity or noncollapse.

`nativeABCompleteKernel_iff` and `nativeABUniqueOccupiedMode` likewise
classify the complete inlet-one prime field in the strict-right chart.
These theorems use the full corrected output `A_X - C_X`.  The exact
physical-current identity `nativeABCollectedCurrent` retains `C_X`; it does
not turn convergence of `(A_X-C_X)q` into closure of the uncorrected return.
The finite two-sheet hyphen identities confirm the same point: the terminal
and correction are orthogonal retained coordinates, and the physical
current is terminal work plus correction work.

Therefore do not replace the launch junction by a projected-residual gap or
by the false raw equality `S a = terminal`.  The single removable scaffold
remains upstream: the logarithmic pole of the occupied real AB--Selberg
trace must be the resolvent pole of the same fixed confined Pascal-net
return.  Its residue is then a nonzero closed state and
`nativePascalNetCharacteristic_zero_re_eq_half` finishes the confinement
without Green, a scalar projector, or an imported RH conclusion.

### 2026-12-14 — Pass XII on the full carried field and the fixed edge graph

tmp/DAZEFromEmpty.md:4980 G1–G7 apply the actual inverse Schur shear
to the calculated common Green state. G5 reads both the terminal and
the Green correction. G8–G13 give the finite Euler square and the
energy projection estimate for restrictions of the same bounded
coercive problem. G14–G20 start at :5219. Each reverse traversal moves
the cutoff to X/d in both the integer sum and its cap. The finite
Euler marking and the compensated marking have different evaluations
in G20. Keep the relative line map of XI.26 separate.

At :5392 G21–G26 compute the inverse Gate from the fixed return Weyl
function with factor 1/4 and a constant self-adjoint term. G26 recovers
the complete endpoint eigenspace from the strong boundary limit, with
factor 1/2 and exact rank at finite multiplicity. A single scalar
inlet can lose multiplicity. None of these identities assigns a
spectral atom to an arithmetic zero.

The five symbolic functions in tmp/DAZEFromEmpty.py starting at :2231
passed. Operator convergence and spectral limits are on paper. This
work did not change or run Lean. The independent root remains open.

### 2026-12-14 — No split at the upstream AB--Selberg junction

Do not introduce a second determinant, a scalar projector, a projected Gate,
an "unprojected" Gate, or a separate pole-to-return bridge.  The launch proof
has one physical object in this order: the flat-cone Dirichlet Gate supplies
the real AB spectral system; Selberg takes the trace of that same system; its
logarithmic singularity is therefore the same system's spectral crossing.
Formalize that single operator calculation directly, then apply the already
proved first-winding current confinement.  Green, Schur, Birman--Schwinger and
the helicoidal Hamiltonian are downstream coordinate realizations and do not
belong in the RH implication.

### 2026-12-14 — The occupied first winding and finite Pascal coefficients

In tmp/DAZEFromEmpty.md:5572, G27–G36 calculate the finite sewn
spectral measure from normalized edge fields. The complete matrix
reading precedes the prime trace. Grouping at each integer gives
the bound |a_X(n)| ≤ log n uniformly in the cut and sewing. At
:5849 G37–G41 identify the ordered P3 correction on every diagonal
prime block with the exterior Gate derivative. Its atomic weight
is the full projected edge mass, counted with multiplicity. The
same mass enters G36 with opposite signs. Preserve both terms.

At :5973 G42–G45 recover the finite compensated terminal from the
actual angular eigenvalue derivative, retaining the cap at X/p^k.
G45 starts at the unit inlet and generates all arithmetic weights.
The symbolic checks starting at tmp/DAZEFromEmpty.py:2390 passed,
including the ordered derivative, the period integral and arbitrary
valuation induction. The exact rational implementation also agreed
with primitive incidence counts through 128. The operator limits
are paper derivations. These calculations do not supply the
arithmetic spectral projection in VII or an independent Lean root.
No Lean files or builds were touched.


### 2026-12-14 — Bounds at the propagation pivot and the complete five rows

tmp/DAZEFromEmpty.md:6112 G46–G52 retain the angular dilation in the
warped reference energy. The normalized Kelvin sampler in section 5
of the supplied energy text gives tr Q < 1/27 and hence
‖(I-RZ-Q)⁻¹‖ < 4 even on the line. This bound is sampler specific.
At :6268 G53–G56 take the Green Cayley orientation (M-i)(M+i)⁻¹
and the stated exterior W. They solve the distributed correction on
the finite positive chart at nonreal Casimir and keep its weighted
energy. G57–G58 apply the stated Green normalization to L w in order.

At :6462 G59–G61 transport all five rows, with b the boundary of
the common bulk and both auxiliary coordinates retained. The prime
input of the static contact is Qc J_- xi. The chronologically
expanded terminal is J_X Qc 1. In the same prime coordinates the
first entry after undoing the physical factors differs by 1-J_X.
Shifting out the full carried column leaves the inlet in xi. Do
not promote this specific calculation to a verdict on another
mixing of the extended state or identify it with the sought (27).

The four new symbolic calculations in tmp/DAZEFromEmpty.py:2581–2715
passed together with the address induction. The coupled range and its
inverse were multiplied on arbitrary independent rows in both orders.
The analytic estimates remain on paper. No Lean edit or invocation.

### 2026-12-14 — Full inlet, including the coordinates outside the exterior

tmp/DAZEFromEmpty.md:6568–6789 and tmp/DAZEFromEmpty.py:2718 onward.
G62 applies the first angular moments of G42 and the repetition sum
to every parent via truncated dilations. G63 evaluates the raw terminal
and cap. G64–G67 keep the inverse of the entire domain map distinct
from its value on the exterior inclusion. With the range expression
(37), the two contributions to the unit inlet are J_X g and 1−J_X g.
The second expression is unevaluated for the full physical domain map.
G68–G70 compute the norm costs of recovery on all columns. They do
not estimate the range restricted to the marked column.

The Python calculation from magnetic_moment_on_pascal_terminal through
occupied_inlet_polynomial passed for 645 address pairs through 128 and
full formal input columns at X = 2, 6, 12, 18. It uses both ordered
words of the fourth row after Green elimination and leaves g symbolic.
This is pen and Python work only. No Lean edits, invocations or proof
of the completed spectral trace equality in this pass.

### 2026-12-14 — Evaluate G67 in the cell and on the full contact pair

tmp/DAZEFromEmpty.md:6791 G71–G73. Read the propagation component of
(7) inside (15) by subtracting the bulk contribution. For this exact
identification with (23) it gives Q_c a = Q_c J_- xi. After (24) the
exterior carries the whole inlet. The other slots contribute zero in
G64. G78 at :6990 evaluates the different inlet before the shear,
including the term involving the prime propagation error.

At :6880 G74–G77 sharpen N2 to all sufficiently large cutoffs by
local averaging on the logarithmic axis. On the literal incoming
column (37) would require growth faster than every polynomial on
the marked direction at every fixed strict-right strip parameter.
The all-parameter bound (36) cannot then hold for this identification.
G78–G82 keep the whole Cauchy pair. For the G48 sampler the unsheared
contact shift is small relative to the column. This conclusion
does not decide the location of zeros or identify a different
physical transformation with the one calculated here.

tmp/DAZEFromEmpty.py:2838–end. The ordered symbolic checks passed,
including the incoming column at each admission at X = 2, 6, 12,
18 and the exact unshifted conormal term. Growth is a paper estimate.
The independent Lean root has not been submitted. Preserve the
requirement to complete the specified derivation before using Lean.

### 2026-12-14 — Completed count on the same sewn fields

tmp/DAZEFromEmpty.md:7087–7454. G83–G86 apply the integer
recurrence to the fixed group of VII.24. The completed terminal
converges in operator norm and the real event projection in the
strong operator topology. G87 evaluates the T1 test there. G89–G92
compute both endpoint terms and isolate the effect of taking the
length cutoff inside the arithmetic pairing. G93–G96 retain E(N)
exactly and use its integrated error to take the same prime and
arithmetic cutoff. The refined disk uses extra finite information
and has the same limiting projection. It is not the unrefined
finite projection or a proof of the equality in (9).

tmp/DAZEFromEmpty.py:3007–3108. The three symbolic calculations
passed with integer columns through 128 and the full partial last
interval. The infinite estimates are on paper. No change to Lean
and no submission. Keep G36's signed terms distinct from the
positive projected sum. The identification in (9) has not been
derived independently from the first-winding calculation.

### 2026-12-14 — Preserve the one operator at the Selberg crossing

The supplied derivation fixes the required order more sharply than the
current root.  The local real AB spectrum is not itself the location
theorem.  Its phase velocity supplies the positive prime-length measure;
the Selberg stability factor turns the centered repetition into `p^(-m*s)`;
and the collective logarithmic singularity must then be the pole of the
resolvent of the same fixed return `K(s) = I - W Z(s)`.  Only after that
identity does the already-compiled return current (or the fixed edge lift)
force `Re s = 1/2`.

The current Lean code separates these objects.  `selbergOccupationDeterminant`
and `selbergFirstWindingRegularizedSpikeTrace` construct the scalar divisor,
while `nativePascalNetGate` / `nativeABReturnMatrix` construct the literal
unitary return.  `nativePascalNetGate_from_collected_trace` reconstructs only
the diagonal flight from consecutive geometric traces; it does not identify
the collective logarithmic pole with a nonzero kernel/resolvent pole of that
return.  `helicoidPascalGateMatrix = zeta * P + (I-P)` is not this identity
and must not be used in the independent root.

The production build is green (`lake build`, 9875 jobs), but the root still
uses `New.Main` exactly at this support statement.  The next legal Lean edit
is the operator-level Selberg crossing identity on the fixed return, followed
immediately by `nativePascalNetCharacteristic_zero_re_eq_half` or the fixed
edge self-adjointness theorem.  Green and Birman--Schwinger remain downstream.

### 2026-12-14 — Source order

The fixed-edge comparison G97–G105 and P2–P3 are auxiliary
calculations introduced by the assistant. Exclude that comparison
from the independent proof path. The source uses the angular
eigenvalue derivative in (14)–(15), (26)–(32) and (34)–(40)
directly in (7). No cancellation of a difference of two input
columns is requested there. The new Python functions checked
ordered edge algebra only. No Lean invocation.

### 2026-12-14 — Exact finite composition and fixed-return event

The source square already proves, without discarded coordinates,
`canonicalPrimeSourceSquareResidual = (0,0,Phi_X e_last)` and retains inlet one. The physical Green square already proves that its restored boundary is the literal prime Gate state and that the fixed physical return is unitary. These are not yet composed in the production definitions: the source-square theorem instantiates its survivor `S` with `canonicalPrimeChronologicalBoundaryGateMatrix`, whereas the physical Gate gap instantiates `S` with `finiteGateClosureMatrix p s V = I - V Theta`, where `V` is the Cayley transform of the calculated Green response.

The missing finite code is therefore the literal degree-map composition carrying the complete three-coordinate source state through the already-defined physical `V`, with both correction coordinates retained, and proving that its first range coordinate is the physical `I - V Theta` residual while the only unsatisfied complete-system row is `Phi_X e_last`. Its norm statement must use the pulled range norm from `finiteCutSource_state_transport_normSq`; no raw-coordinate projection is permitted.

The fixed-return side is now stronger in `NativeABHamiltonian.lean`: on the critical line `nativeABReturnMatrix = I - canonicalDazeSewnLineReturn`; its characteristic vanishes exactly when the actual occupied event submodule is nontrivial; and every such zero supplies a nonzero event vector with the positive prime-length crossing bound and exact crossing-residue identity. These statements compile without the compact RH scaffold.

### 2026-12-14 — Finite occupation and common Green, reverse chronology

Section 13 of Complete finite source-to-native-Gate transport
describes reversing the chronology to insert Q_c 1. In
tmp/DAZEFromEmpty.md at the heading “Reverse chronology” the
inclusive backward sum U of the differences in (7) gives
d = p − Q_c U r + Q_c 1 τ. Here p and (r,τ) are read from all
five restored rows. R2 inverts it without dividing by J_X.
On the marked input d = J_X Q_c 1 exactly. The final §9 range
calculation tracks the simultaneous third-row change needed
when reversing r1 while leaving the exterior reading fixed.
This establishes the terminal insertion into the active prime
row. R3 still contains the exterior row in (25).
tmp/DAZEFromEmpty.py:3182 onward checked both orders, the cap
and the last prime symbolically. No Lean invocation or change.
Do not use the separately pasted trace label as a prerequisite
for this finite calculation.

### 2026-12-14 — Terminal and cap through the native output

R4–R7 in tmp/DAZEFromEmpty.md evaluate the reverse row on each
carried coordinate. The inverse of G minus the upper shift has
last column (g_0,...,g_{m-1})/g_m. The marked terms are J_X and
R_cap times that column. In the line-199 note, the input named
t_X is S a. Section 13 of the complete finite source text gives
d = J_X Q_c 1 before the remaining range factors. R7 keeps both
definitions in the same calculation. Do not identify them by
renaming. The backward_exterior_column symbolic calculation in
tmp/DAZEFromEmpty.py passed for m = 1, 2, 3, 7, 12 along with R1–R3.
Lean remains unchanged.

### 2026-12-14 — Do not replace the three cell equations by an identity row

The production mismatch is now localized exactly.  The source square acts
on the genuine incoming-cell rows and proves
`canonicalPrimeSourceSquareResidual = (0,0,Phi_X e_last)`.  The later
definition `canonicalVariationalFullWarpCorrectedSourceInput = (0,a,a)`
does not compose that square with the physical cell.  After the range change
it produces `(0,a,Phi_X e_last)`: the middle coordinate is the boundary
state itself, not a satisfied equation.  Consequently
`canonicalCompleteFiniteRangeInput` and
`canonicalCompleteFinitePhysicalRange` carry a nonzero identity output and
cannot establish that the native physical Gate residual tends to zero.

The failed full-root submissions expose the same issue without ambiguity.
`ScratchSuppliedFullKernelSubmission.lean` is rejected where it drops the
`- closureCorrection * a` term.  `ScratchDirectRoot.lean` is rejected where
it identifies the common-Green pivot row `B_N xi` with the chronological
terminal; the former is the transformed physical Gate residual, whereas the
terminal occurs only after the chronological row cancels against the other
common-Green terms.  Do not repair either failure by simplification or a new
readout.  Replace the identity-output shortcut by the literal propagation,
chronology, and exterior equations and compose their existing invertible
range maps in the stated order.

### 2026-12-14 — Full inverse in the carried prime coordinates

R8–R12 in tmp/DAZEFromEmpty.md invert the range action on every
step variation, retaining the source and Green-pivot outputs and the
last prime. For the incoming a in (7), (23), the reverse sum gives
w = a − (g_m−J_X)v a_1/g_m with v the occupied prefix column.
The native row satisfies J_X Hη = P_b S (J_X I + (g_m−J_X)vE)w
without division, E the binary readout. On the marked input the
unscaled inverse restores the inlet and has exactly the gain R12.
Do not replace the inlet of w by the inlet of a or drop J_X from
the native side. The ordered symbolic check complete_native_range
passed for 1, 2, 3, 7 primes. No Lean source or build was touched.

### 2026-12-14 — Full norm after the ordered range change

R13–R19 in tmp/DAZEFromEmpty.md retain the last step as a free
coordinate. The occupied source output is exactly (0,0,J_X e_m).
Restoring both correction outputs and the bulk before measuring
the pulled norm gives |J_X| on the physical column. The dual norm
for recovering its inlet is the Euclidean length of the suffix
products divided by |J_X|. R19 evaluates the test field in the
same current pairing. At J_X = 0 the inverse range expression is
singular. This is a calculation on the exterior a = J_- ξ of (7)
and (23). It does not license a gap estimate in the transported
metric using the original native constant. The symbolic checks
in native_range_pulled_norm passed at m = 1, 2, 3, 7. No Lean edits
or build were made.

### 2026-12-14 — Kernel verdict on the literal Pass-IV-to-V equation

`lake build DAZE` completed successfully (9875 jobs), so the pinned cached
project is intact.  That green root still imports `New.Main` through
`DAZE.NativeABSelbergRoot`; it is scaffolding, not the independent
certificate.

The literal full submission was then rechecked with
`lake env lean ScratchSuppliedFullKernelSubmission.lean`.  Lean rejects the
single step which replaces

`finiteCutClosureCorrectionRange C (0,a,S a) = (0,a,Phi e_last)`

by `S a = Phi e_last`.  By definition, the accepted equality is

`S a - C a = Phi e_last`,

whereas the physical Gate current and Julia gap act on the uncorrected row
`S a`.  The correction is not a removable coordinate in that estimate:
`not_tendsto_norm_canonicalVariationalFullWarpClosureCorrection_zero`
already proves that at a hypothetical strict-right arithmetic zero its norm
cannot tend to zero.  The alternative residual-matched state satisfies the
terminal equation exactly, but its transported inlet is
`1 + K * delta`, not definitionally or theoremically `1`; the attempted
root in `ScratchExactTransportRoot.lean` is rejected at precisely that
equality.

Pass IV, Section 18 of `DAZE_Passes_I_XX.md` states
`(B_N-Q_N) q_N = J_N e_out` after saying the current calculation supplies
it.  The definitions currently formalized from the preceding variation give
instead `J_N e_out + C_N q_N`.  Pass V begins by assuming the shorter row.
No simplification, range shear, or renamed readout may be used to erase this
difference.  A successful independent submission must calculate a physical
state whose *uncorrected* Gate row is the terminal and whose physical inlet
has a cutoff-uniform lower bound, or prove the upstream fixed AB--Selberg
spectral-side identity that makes the completed logarithmic divisor the
resolvent divisor of the same self-adjoint return.  The present orbit-side
Selberg sum proves `exp(trace)=zeta`; it does not yet prove that its
logarithmic poles are poles of that fixed return's resolvent.

### 2026-12-14 — Mandatory forward order of the native proof

Do not call the chronological/Green alternative the “stated chain.”  The
stated native order is fixed:

`Pascal--Fibonacci incidence`
`→ Γ(R)=π(R-r₀)²`
`→ straightened Dirichlet walls y=±π`
`→ first winding and radial half-density`
`→ prime Euler phase as real Aharonov--Bohm flux`
`→ real magnetic spectrum`
`→ Selberg repetitions of those same channels`
`→ log det ζ and its logarithmic singularities`
`→ fixed unitary first-winding return and its resolvent pole`
`→ fixed self-adjoint edge generator`
`→ Re ρ=1/2`.

Only after this conclusion is the same occupied system expressed in the
helicoidal, radial, meridional, full-Hamiltonian, Birman--Schwinger, and
Green coordinates.  Green is downstream and must not be used to manufacture
the AB--Selberg zero mode.  The exact native joint still to encode is the
one stated in Sections 18--20 of the supplied construction: the completed
Selberg logarithmic singularity is the pole of
`K(s)⁻¹`, for `K(s)=I-W exp(-(s-1/2)L_P)`, with residue the nonzero occupied
crossing projection; the edge lift identifies `ker K(s)` with the
eigenspace of the fixed self-adjoint edge operator.  Do not replace that
joint by a scalar projector or by a separately parameterized Hamiltonian.

### 2026-12-14 — Literal source-sheared inlet submission

`ScratchQInlet.lean` was submitted directly after the full correction-range
submission.  The kernel accepts the source-sheared state and its exact raw
Gate equation, but leaves the binary inlet equality itself as the unclosed
goal.  For `X = 2` the goal is literally the binary coordinate of

`a - S⁻¹ (S a - t) = S⁻¹ t`

being one.  The complete source pair has inlet one; that fact does not by
itself make the exterior projection have inlet one.  The next legal proof
step is an ordered-domain calculation of this coordinate or of the
contragredient inlet with a cutoff-uniform norm.  Do not rewrite the
correction-range identity as a raw Gate identity.

### 2026-12-14 — Do not detach `det (I-WZ)` from the three avatars

`nativeDazeThreeAvatar_offCritical_confinement` compiles in
`DAZE/NativeABHamiltonian.lean`. It proves in one theorem that, off the
half-density support, the literal helicoidal return `I-WZ`, the native
conormal Gate `B-Q_Sigma`, and the full warped Green-graph
Euler--Lagrange residual are injective. A root proof must therefore not
introduce a separate abstract nonvanishing determinant: its nonvanishing
is already produced by the constitutive Hamiltonian and its three avatars.

A fresh `lake env lean CheckDAZERoot.lean` still reports that
`DAZE.MathlibIntegration.dazeRiemannHypothesis` is absent. The remaining
forward joint is not another confinement lemma. It is the all-prime
spectral statement carrying every logarithmic singularity of the completed
AB--Selberg determinant into a nonzero kernel state of that same `I-WZ`.
The existing finite `nativeABReturnMatrix` cannot express this all-prime
joint: a zeta zero need not be a zero of any finite cutoff characteristic.
Do not replace the all-prime statement by a finite existential, a scalar
projector, or an `s`-parameterized one-coordinate Hamiltonian.
## 2026-12-14 — Global first-winding root discipline

- A local `Re s > 1` Euler-series identity is not admissible as the root
  theorem and must never be presented as if analytic continuation alone
  transported the physical closure.  The root object is the globally
  completed first-winding Pascal/Dirichlet/AB/Stone/Selberg operator on the
  strip.
- Preserve the single native chain: Pascal Perfect Gate, cone Dirichlet row,
  real AB spectral dynamics, Stone unitary evolution, and Selberg collection.
  The collected logarithm and the closed Perfect-Gate state must remain two
  readings of that one operator; do not replace either by a scalar projector,
  a local germ, a Green residual, or an independently parameterized mode.
- Green, Birman--Schwinger, inlet transport, and the helicoidal Hamiltonian are
  downstream coordinate confirmations and do not belong in the independent
  root proof.
- For the launch theorem, compile the complete native implication directly:
  every strip zeta zero is a zero of the same completed Perfect Gate, and the
  already-proved unitary current law confines every nonzero Perfect-Gate state
  to `Re s = 1/2`.

### Completion criterion

`lake env lean DAZE.lean` succeeding means only that the imported component
modules compile.  It must never be described as the full proof chain.  The
task is complete only when `lake env lean CheckDAZERoot.lean` succeeds and
`#print axioms DAZE.MathlibIntegration.dazeRiemannHypothesis` shows no
project-specific axiom or compact-project dependency.  The fresh check on
2026-12-14 fails because that theorem is absent.

## 2026-12-15 — Literal recorded terminal submission

The proof body recorded in Section 19.2 was submitted without changing its
objects.  Lean accepts the complete correction-range identity, including the
inlet-one chronological coordinate and the terminal-only corrected output.
It rejects the next attempted rewrite precisely because it removes that
range correction: the third component of
`finiteCutClosureCorrectionRange C ⟨0,a,S*a⟩` is `S*a-C*a`, not the
raw native Gate row `S*a`.  Therefore the accepted correction-range equation
cannot be fed directly to
`canonicalVariationalFullWarpClosure_uniform_lower_bound`, whose subject is
the raw row `S*a`.

Do not repeat that rewrite.  The independent root is complete only after the
recorded Proposition 10.1 is represented by a single concrete native boundary
column that simultaneously has the preserved inlet and the decaying *raw*
return residual, or after the upstream completed Perfect-Gate/AB--Selberg
construction supplies the same closed state directly.  This is a translation
boundary, not permission to introduce another surrogate.

### 2026-12-15 — Translation-only rule

Do not describe the proof through private implementation abbreviations such as
`S*a-C*a`.  Translate the author's mathematical objects and order literally.
For the independent root, work only on the upstream statement already recorded
in `DAZE_RH_PROOF_RECORD.md`: the completed first-winding Selberg determinant is
the characteristic determinant of the same unitary Pascal/AB sewn edge
operator, so a zeta zero supplies its nonzero sewn edge eigenfield.  The
area-law half-density gives that field the spectral value
`-I * (rho - 1/2)`; self-adjointness makes it real and yields
`rho.re = 1/2`.  Do not replace this with a finite Green residual, a scalar
projector, a source-matched column, or an independently parameterized AB mode.
Compile only the full `CheckDAZERoot.lean` acceptance target as proof of
completion.

### 2026-12-15 — Native root audit after restoring upstream order

`DAZE/NativeRootComposition.lean` now contains exactly one unresolved native
declaration, `completedFirstWindingDivisor_real`.  Its downstream composition
with the completed-characteristic/zeta zero equivalence and Mathlib's root
statement is already literal.  Do not add another wrapper around this
declaration.

The current code proves all of the following independently:

- `selbergOccupationDeterminant_zero_iff_riemannZeta_zero`: the compensated
  Pascal occupation and every first-winding AB repetition have the zeta zero
  set;
- `coneAharonovBohmRealSpectrumSelbergTrace_eq_helicoidDeterminant`: on the
  convergence chart, the trace applied to the real, `s`-indexed AB energies
  reconstructs the determinant;
- `nativePascalNetCharacteristic_zero_re_eq_half`: any nonzero state actually
  closed by the literal finite Pascal return is confined to `Re s = 1/2`;
- `nativeABMovingHamiltonian_at_riemannZeta_zero` and
  `nativeABMovingHamiltonian_firstWinding_radial_at_riemannZeta_zero`: at a
  zeta zero the aperture potential and first-winding radial barrier vanish as
  pointwise differential-expression identities.

None of these declarations constructs the state required by the unresolved
root theorem.  In particular, the moving-Hamiltonian statements quantify over
arbitrary second-jet scalars; they do not define an operator domain, a nonzero
eigenfunction, or a kernel state.  The finite Pascal characteristic theorem
cannot receive a global zeta zero, since no finite Euler cutoff is asserted to
vanish there.  The existing all-prime `nativeABCompleteKernel_iff` is a
strict-right theorem for `nativeABSewnOperator - nativeABGreenCorrection`, so
it is downstream of the permitted native root.

The next aligned implementation must therefore construct, rather than assume,
the globally sewn first-winding edge operator/state whose characteristic is
`selbergOccupationDeterminant`.  It must prove in one object that a completed
zero supplies a nonzero closed state and that the already-proved signed current
law applies to it.  A fixed operator cannot be introduced independently of the
Pascal/Dirichlet/AB construction, and the current `s`-indexed one-dimensional
AB Hamiltonians cannot be substituted for that global sewn operator.

### 2026-12-15 — Scavenging result from `DigitalArithmeticZeroEncoding.mine.lean`

The supplied reference file contains a large, unconditional infinite
eta-plus-prime diagonal construction, but it cannot be used for the native RH
root.  Its definition is explicit:

`infiniteEtaWindingEnergyWeight s (Sum.inl 0) = normSq (dazeDirichletEta s)`

and the prime-channel weights are squared norms of the shifted Euler factors.
Consequently `infiniteEtaWindingHamiltonian s h0` is self-adjoint for every
complex `s`, while its eta-channel zero mode is equivalent to `zeta s = 0` by
the already-known eta/zeta zero equivalence.  This is a legitimate detector
and its unitary conjugacies legitimately transport that zero mode between the
eta, HP, radial, and cone faces.  It does **not** constrain `Re s`: an offline
zero would give the same real zero energy because the operator itself depends
on `s` through `normSq (eta s)`.

Therefore do not port the eta-diagonal Hamiltonian into
`completedFirstWindingDivisor_real`.  The missing native theorem must instead
retain a spectral parameter independent of the operator (or an equivalent
signed-current closure on the same occupied prime state).  Self-adjointness of
an `s`-indexed zero detector is insufficient.

## Native-root execution invariant

For every DAZE root edit, write the producer type and the consumer type
before coding.  The row is complete only when the producer theorem returns
the consumer's literal input object and the inverse/recovery theorem is
kernel-checked.  Never call an arithmetic lift a physical AB operator;
continue through the conservative cell and sewing map.  Never call a scalar
zero-set equality a characteristic--kernel theorem; the determinant and
kernel must be readings of the same operator.  Compile progress against the
full native root target, not a substitute theorem.

The HP spike train is not a tentative object awaiting identification with a
Selberg output.  It is definitionally the first-winding Selberg assembly of
the real AB eigenvalues, including every prime repetition.  Never insert a
second HP object or a later comparison theorem.  The completed output of that
same assembly is the full zeta divisor, and the root theorem must consume it
directly.

### 2026-12-16 — Stale downstream roots rejected by the current kernel

Do not reuse `NativeABSelbergRoot` or `ScratchExactTransportRoot` as a root
replacement.  Fresh elaboration rejects both against the current correction-
bearing definitions.  The first fails where it rewrites the restored Green
residual to the terminal alone; the actual term still contains
`hC⁻¹ (I-WZ) q`.  The second fails where it asserts the matched exterior
inlet is definitionally one; the proved formula is `1 + Kδ`, and `δ` is not
zero.  `not_tendsto_norm_canonicalVariationalFullWarpClosureCorrection_zero`
also proves that the omitted correction cannot be disposed of by a limit.

Therefore the `NativeRootComposition` hole cannot be filled by either Green
route.  The only aligned producer still required is the upstream global
first-winding Pascal/AB sewn operator for which the already completed Selberg
output is the characteristic and whose zero supplies the same nonzero closed
state.  Until that object and its characteristic–kernel theorem are code, the
root `sorry` is genuinely unsupported; do not report fragment compilation as
root progress.

### 2026-12-16 — Exact AB/Selberg producer mismatch

The first unchecked row is now localized inside the existing definitions,
not merely at the root wrapper.  `coneAharonovBohmFirstWindingEnergy p s` is
real and its one-prime Hamiltonian is Hermitian for every complex `s`.
However `coneAharonovBohmSelbergTest p m s energy` does not form a spectral
determinant from that real energy alone: it also receives the independent
`s`-dependent scalar `coneDirichletAmplitude p s`.  The trace theorem then
reconstructs `p^(-s)` from this pair.  Consequently the currently checked
statement

```
real AB energy + s-dependent Dirichlet amplitude -> Euler/Selberg trace
```

is not yet the required statement

```
zero of the characteristic of one sewn Hermitian operator
  -> nonzero vector in that operator's kernel.
```

Analytic continuation is presently attached to the scalar
`selbergOccupationDeterminant`; no operator-valued continuation or
characteristic--kernel theorem transports its zeros to
`nativePascalNetGate`.  Do not use
`coneAharonovBohmRealSpectrumSelbergTrace_eq_helicoidDeterminant` as if it
proved that missing implication: its hypothesis is `1 < s.re`, and its trace
operator is itself parameterized by `s` through the Dirichlet amplitude.

The meridian alternative does not yet close it either.
`pascalMeridianMass_summable_iff` constructs a finite-mass field at a zeta
zero, but `pascalMeridianCap_infinite_work_iff` retains a generally nonzero
source momentum.  There is currently no completed Hilbert space, symmetric
operator domain, and eigen-equation placing that full source-extended state at
the Casimir `s * (1-s)`.  Such an operator theorem could be a native producer;
the present mass and current limits alone are not one.

### 2026-12-16 — Root acceptance audit

`DAZE/NativeRootComposition.lean` still contains the sole root `sorry` in
`coneEmbeddedPascalGateZero_isHardy`.  Its input is only

```
rho ∈ stripNativePascalGateZeroSet
```

which unfolds to a strip condition plus the scalar equation
`selbergOccupationDeterminant rho = 0`.  Every kernel-checked confinement
theorem instead requires a zero of a concrete finite physical characteristic
`nativePascalNetCharacteristic X rho`, equivalently a nonzero vector closed by
that physical return.  The repository contains no theorem producing any such
`X` and vector from the scalar completed zero; targeted search shows the only
references to `hardySupport` outside its definition are the sorried root and
its consequences.

The uncut object in `NativeCompletedABCrossing.lean` does not supply the
missing producer.  `CompletedNativeABCrossing t` is the kernel of the diagonal
return `nativePascalAllPrimeReturn ∘ allPrimeLineFlight t`, already restricted
to a real line parameter `t`.  No proved characteristic theorem identifies a
zero of `selbergOccupationDeterminant` with a nonzero element of that kernel.
Calling the scalar Selberg sum `log zeta` does not definitionally or
theoremically turn it into the characteristic determinant of this return.

The root cannot be made kernel-complete by composition of the current facts:
the required output object (a nonzero closed physical state) is absent from the
producer theorem's conclusion.  A `sorry`, added hypothesis, project axiom, or
definition that inserts zeta into a projector would only assume the missing
implication and violates the acceptance criteria.  Do not report the root as
complete until a native characteristic--kernel theorem is actually derived
for the same completed sewn operator.

### 2026-12-16 — Deeper completed-object probe

The present completed objects are not two readings of one Lean definition.
`selbergOccupationDeterminant` is defined in `NativeABHamiltonian.lean` as a
scalar `limUnder`: a compensated arithmetic terminal is multiplied by the
exponential of the shifted (`s+1`) scalar AB trace.  The proof that this germ
equals `riemannZeta` uses the shifted Euler chart and produces no state.

The only uncut return, `completedNativeABReturn t` in
`NativeCompletedABCrossing.lean`, is instead the diagonal composition

```
nativePascalAllPrimeReturn.comp (allPrimeLineFlight t)
```

already parameterized by a real `t`.  Its crossing space is the kernel of
`I - completedNativeABReturn t`.  There are no references from the Selberg
determinant to this return, and the return has no cross-prime coupling: each
prime coordinate is multiplied independently by
`nativePascalPrimePhase p * p^(-I*t)`.

The chronological occupied state does supply cross-prime recurrence and an
exact inlet-one approximate kernel family, but its boundary correction is
chosen so that the terminal is `PhiMathlib`; it is not the unitary diagonal
return above.  The prime-cell current telescopes through the chronological
observations while the terminal contains the retained closure correction.
Thus it cannot be retyped as a zero-current closed return without proving a
new state transport; the previously attempted transport is exactly where the
nonvanishing correction remained.

Consequently the current code has three separate objects:

1. a scalar completed determinant equal to zeta;
2. a diagonal lossless return defined only on the critical line;
3. an inlet-one chronological approximate-kernel family with a correction.

No checked map makes them one operator/state.  The root requires such a map;
declaring the scalar determinant to be the characteristic of the diagonal
return would not be a proof and is not supported by the definitions.

### 2026-12-16 — Lookup Fredholm witness and exact no-leak fork

The lookup-only file `DigitalArithmeticZeroEncoding.mine.lean` does contain
an unconditional open-strip equivalence

```
riemannZeta s = 0
  <-> exists x != 0, infiniteEtaWindingFredholmKernel s h0 x = x.
```

The witness is exactly the distinguished eta coordinate, and the kernel
weight on that coordinate is `1 - dazeDirichletEta s`.  Its positive
self-adjoint Hamiltonian is the parameter-dependent Gram square
`(I-K(s))†(I-K(s))`.  This is a valid occupied-mode transporter across the
eta/cone faces, but its zero eigenvalue is identically real for every `s` and
does not supply the native AB signed-current closure needed to infer
`s.re = 1/2`.  Scavenge its unitary cone-site transport if useful; do not use
its eta-diagonal Hamiltonian as a replacement for the native sewn return.

The first-winding cone projection in `NativePascalConeChain.lean` is also
correct and lossless on its stated object.  It preserves the inlet-one state
and sends the *arithmetic cone residual* exactly to the terminal
`PhiMathlib X s`, with norm square exactly `normSq (PhiMathlib X s)`.
However the physical polarized AB Gate on that same chronological state has
residual `PhiMathlib X s + C_X q_X`, both in the first-winding block.  The
later split residual that places `C_X q_X` in the Nyquist coordinate is a
repolarization of the output, not the result of the physical Gate operator on
the same state.

The repository has an exact residual-matching map which makes the physical
Gate residual equal to `PhiMathlib X s`, but off the half-line it is defined
by the inverse physical Gate.  Therefore its matched state tends to zero when
the terminal tends to zero and has no proved inlet-one lower bound.  This is
the precise fork:

* original chronological state: inlet survives, physical correction survives;
* residual-matched state: physical residual is terminal-only, state can collapse.

Neither branch yields the required contradiction.  The remaining permitted
producer must preserve both facts simultaneously by an upstream
Pascal/AB/Selberg sewing theorem; it cannot be obtained by output
repolarization or inverse-Gate matching.

### 2026-12-16 — Exact lift output/input mismatch

`pascalPerfectGate_zero_imprints_firstWindingContinuum` proves two outputs
side by side: the finite arithmetic occupation remains nonzero with inlet
one, and the moving-aperture differential expression becomes the fixed
warped expression at a zeta zero. Its type does not state that the
transported arithmetic occupation belongs to the kernel of that warped
operator.

Likewise, `nativeABMovingHamiltonian_at_riemannZeta_zero` and
`nativeABMovingHamiltonian_firstWinding_radial_at_riemannZeta_zero` are
pointwise identities of formal differential expressions. They accept an
arbitrary jet; they do not construct a field, a domain element, its sewn
boundary data, or a nonzero zero mode.

The lookup eta/Fredholm construction does construct a nonzero state and
unitarily transports it to an HP spike and cone boundary atom, but its Gram
Hamiltonian is indexed by the same complex parameter `s`. Its zero
eigenvalue is real for every `s`, so it cannot replace the native
`I - W * Theta(s)` closure whose signed current confines a nonzero closed
state to `s.re = 1/2`.

The existing AB reconstruction theorem exposes the same distinction:
`coneAharonovBohmSpectralPrimitive_eq_eulerReturn` reconstructs `p^(-s)`
from a real AB energy together with the `s`-dependent Dirichlet modulus.
The local AB energy is real for every complex `s`; reality alone does not
turn `s` into a real spectral coordinate.

Do not compose the nonzero-occupation output with the formal-operator-
equality output as if kernel membership had been proved. The remaining
native line is a state-level lift/intertwiner carrying that same nonzero
occupation into the actual sewn kernel.

### 2026-12-16 — Correct preload boundary and post-helicoidal order

Do not identify a flat-cone Fredholm/Green operator with the completed
helicoidal operator.  The two frames carry different geometric preloads.
The native order is fixed:

1. Pascal Perfect Gate is inscribed in the flat cone.
2. Dirichlet prime flux becomes real Aharonov--Bohm crossings.
3. The first angular winding, retaining every prime repetition, is collected
   by Selberg into the HP spike trace / complete finite-place divisor.
4. The Bonnet lift transports that same divisor and occupied state to the
   helicoidal frame.  The lift changes the raw coefficients and installs the
   pitch `a = exp (-pi)`; its Jacobian/half-density and throat geometry supply
   the Archimedean completion.
5. Only the resulting completed DAZE operator family is passed through the
   Fredholm step.  Birman--Schwinger then transports its nonzero Gate kernel
   to the Hamiltonian kernel, and Green is the final boundary/elimination
   reading of that already-established state.

Thus the root must never use a cone-side Green pivot or finite-cut Green
residual as though it were the completed helicoidal Fredholm family.  The
required native theorem is the post-lift state-level intertwining statement:
the Bonnet/Archimedean transform carries the complete AB--Selberg/HP divisor
and its nonzero occupied first-winding state into the completed DAZE Gate
without loss, after which Fredholm kernel production, Birman--Schwinger, and
Green occur in that order.  `eta` transports the mode across faces; it does
not impose the half-line.

### 2026-12-16 — Why the helicoid has the pi preload and the cone does not

The flat cone and the completed helicoid must not be assigned the same phase
closure equation.

On the flat cone, the two Dirichlet rays are open boundary faces.  The
quarter-turn map exchanges the Mellin sheets `s` and `1 - s`; the hypotheses
`0 < re s` and `re s < 1` are exactly the domain on which both Archimedean
sheet factors are defined and reciprocal.  This sheet exchange is the
functional-equation monodromy, but it is not yet a closed helicoidal circuit.
Consequently there is no additional full-circuit `pi` preload in the cone AB
phase.  Cone AB/Selberg supplies the finite-place divisor and HP spike train.

The Bonnet/helicoidal realization identifies those two boundary faces as one
continuous completed domain.  Its normalized metaplectic quarter turn has
fourth power `-I`, as already proved by
`evenL2Metaplectic_fourth_completedPascalGaussian_one`; equivalently the
closed circuit carries the unavoidable phase `exp(i*pi) = -1`.  The
Archimedean sheet factors compensate the ray factors over the full circuit,
as proved by `quarterTurnMarkedCoefficient_fullCircuit`, and the concrete
Gaussian realizing that completion has pitch/preload `a = exp(-pi)`, as
proved by `completedHelicoidPreload_eq_exp_neg_pi`.

Therefore the completed helicoidal phase-torsion closure is

```
exp (i * (sum_p theta_p(s) + pi)) = 1
```

or equivalently `sum_p theta_p(s) + pi = 0 (mod 2*pi)`.  The `pi` is neither
an arbitrary AB convention nor a cone parameter: it is the metaplectic sign
created when the quarter-turn sheet exchange is required to close as one
helicoidal circuit.  This is also why post-lift Fredholm, Birman--Schwinger,
and Green must use the completed helicoidal family rather than the cone
family: only the former contains the `exp(-pi)` Archimedean preload and the
closed-circuit phase torsion.

The same statement must also be read as conservation of the primordial
Pascal inlet.  The arithmetic unit `1` is carried through the cone rather
than consumed by any finite-prime cell.  At the infinite place it has two
coordinate readings:

* oscillatory/phase reading: the half-turn is `exp(i*pi) = -1`;
* Euclidean/heat reading after the Wick switch: the same preload is
  `exp(-pi)`, the helicoidal pitch and first Gaussian weight.

Thus the extra `pi` in the phase-torsion closure is the retained unit written
at the infinite place.  The finite-prime occupied tail returns with phase
`-1`; the inlet remains nonzero and closes it by `1 + (-1) = 0`.  No prime is
added, no scalar correction is appended, and no state is reconstructed after
the fact.  The post-lift Fredholm family must therefore include this carried
unit/Archimedean coordinate before its kernel is passed to
Birman--Schwinger and Green.

Kernel-checked implementation now records this without an inferred bridge:

* `quarterTurnContact_firstWindingBoundaryLift_eq_piPreload` identifies the
  completed first-winding contact with scalar multiplication by `exp (pi*i)`;
* `exp_finitePhase_add_pi_eq_one_iff` proves
  `exp (i*(theta+pi)) = 1 ↔ exp (i*theta) = -1`;
* `firstWindingSelbergOccupation_carriedUnit_preloads` retains inlet `1`
  together with its `exp(-pi)` and `exp(pi*i)` faces;
* `firstWindingSelbergOccupation_completedPhaseClosure` packages the exact
  completed cancellation on that same occupied state.
* `finiteConeEulerSolenoidHolonomy` is the branch-free product of the
  actual finite-prime Dirichlet/AB holonomies; its norm is exactly one, and
  `finiteConeEulerSolenoidHolonomy_piPreload_closes_iff` proves that the
  helicoidal circuit closes iff this finite-place return equals `-1`.

Do not revive the stale `NativeABSelbergRoot` Green shortcut.  A fresh build
exposes that its asserted equality between the full Green residual and the
arithmetic terminal is false before the closure-correction coordinate is
accounted for.  This confirms the required order: completed carried-unit
Fredholm first; Birman--Schwinger/Green only afterward.

The upstream producer/consumer composition is now kernel-checked in
`stripLZero_nativeGate_realABSelberg_HP_event`.  It composes, without a new
object, every strip zero with the native Gate zero, nonzero inlet-one Pascal
state, adjacent inverse-Euler seam, completed Selberg divisor, and HP
logarithmic pole.  Its axiom footprint is only `propext`,
`Classical.choice`, and `Quot.sound`.

Do not misreport that theorem as the Mathlib root.  The remaining software
implementation is exactly proof-record equations (37)--(39): construct the
completed post-lift first-winding return `U_DAZE`, including the carried
`pi`/`exp(-pi)` coordinate, and prove that the already-constructed occupied
Selberg determinant is the characteristic of `I - U_DAZE`.  This must be
the actual state-carrying return, not `helicoidPascalGateMatrix`, a scalar
projector, a parameter-indexed local AB matrix, or a Green residual.  Once
that native characteristic/kernel theorem exists, the already-proved Julia
current defect supplies the critical-line conclusion.  Until then,
`CheckDAZERoot.lean` correctly remains red.

### 2026-12-16 — The metric is part of the constitutive degree

Never apply the ordinary coordinate norm after a non-unitary Green/domain
degree and then call the resulting discrepancy physical leakage.  The area
law generates the metric and the domain together.  For the already existing
two-sided maps `constitutiveDomainDegreeEquiv` and
`constitutiveRangeDegreeEquiv`, the physical quadratic norm is their pullback
of the complete four-coordinate `State.normSq`.

`FiniteGreen.lean` now kernel-checks this explicitly as
`constitutiveDomainNormSq`, `constitutiveRangeNormSq`, and
`constitutive_chain_generated_normSq`.  The last theorem states that the
physical range norm of the coupled differential is exactly the norm of the
complete diagonal output, with the correction coordinate retained.  This is
the constitutive no-leakage identity.  It is not an RH assumption and must
not be replaced by an a posteriori Euclidean estimate.

This correction does not change the remaining root milestone: equations
(37)--(39) still have to be implemented for the actual completed
post-helicoidal return.  The induced metric is the norm in which that return
and its domain must be stated.

### 2026-12-16 — Do not reopen the proved `B-QΣ` coordinate

`B-QΣ` is already the proved Green coordinate of the primordial Gate.  It is
not a premise to re-establish in the root theorem.  The exact theorems
`canonicalVariationalResidualMatchingGateMap_intertwines` and
`nativeGateConeHelicoid_sameZero` are terminal coordinate facts and must be
consumed as such.

Two rejected root attempts must not be repeated:

* `ScratchExactTransportRoot.lean` incorrectly identified the separately
  source-matched exterior state with the literal occupied exterior state.
  The matched inlet contains the explicit `B_N` coordinate shift and is not
  definitionally the retained inlet `1`.
* `NativeABSelbergRoot.lean` incorrectly reduced the unprojected physical
  Green residual to the compensated terminal alone.  The literal residual
  retains the already-proved closure-correction coordinate.

Neither rejection is a defect in `B-QΣ`, and neither licenses another proof
obligation for it.  The root composition must start with the literal
inlet-one occupied state and use the completed post-helicoidal return in the
generated metric.  Source-matched states and raw unprojected Green residuals
are downstream coordinates, not replacements for that state.

### 2026-12-16 — Exact first-winding projection verdict

The first-winding hyphen has now been checked against the literal occupied
split residual.  The kernel proves
`canonicalVariationalFullWarpOccupiedGateHamiltonianHyphen`: the hyphen
annihilates the odd closure-correction coordinate and returns exactly the
lifted terminal `PhiMathlib X s`.  It also proves the corresponding norm
identity and convergence to zero at a zeta zero.

Do not use the strict off-line lower bound for the *unprojected* Green/Gate
residual as a lower bound for this projected terminal.  The checked
decomposition is

`full residual = carried terminal + carried closure correction`,

and the existing lower bound applies to that sum.  The source also proves
that the correction need not tend to zero.  Therefore the rejected line 162
of `NativeABSelbergRoot.lean` cannot be repaired by inserting the projector
and reusing the unprojected bound.  The next root theorem must consume the
actual completed post-helicoidal first-winding return/domain law, where the
hyphen is constitutive, rather than silently transferring a bound across the
projection.
