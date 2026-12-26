# DAZE development milestones

These are sequential milestones of one proof, not independent workstreams.
No later milestone may replace the occupied object constructed upstream.

## 1. Freeze the native object

Use one occupied Pascal--Fibonacci state throughout. Remove root dependencies
on scalar-projector Gates, replacement determinants, and compact-RH
scaffolding.

**Acceptance:** every later theorem consumes this exact state.

## 2. Complete the forced geometric prefix

Kernel-check in one chain

\[
\text{Pascal rectification}
\to \Gamma(\rho)=\pi\rho^2
\to \Delta^2\Gamma=2\pi
\to \text{half-density }\tfrac12
\to p^{1/2-s}.
\]

**Acceptance:** the \(1/2\), \(2\pi\), prime lengths, walls, and propagation
are derived rather than parameters.

## 3. Embed the Gate in the flat cone

Carry the same state through the Dirichlet walls and prime cells. Prove that
the endpoint Gate is exactly the boundary equation of the sewn prime-edge
operator:

\[
G_{\rm AB}(s)\eta=0
\iff
f_{p,s}(x)=e^{-(s-1/2)x}\eta_p
\text{ satisfies the sewn boundary condition}.
\]

## 4. Establish the real AB operator

Prove that the sewing is unitary, the Green boundary form vanishes, and the
prime-edge derivative is self-adjoint, retaining

\[
D_*f_s=-i(s-\tfrac12)f_s.
\]

**Acceptance:** `s.im` is never substituted for the centered spectral value.

## 5. Complete the first-winding Selberg collective

On that same operator, fix angular winding one while retaining every prime
repetition:

\[
\sum_p\sum_{j\ge1}\frac{p^{-js}}j=\log\zeta(s).
\]

Carry quarter-turn completion and the functional equation so the
characteristic determinant of the native sewn return is \(\zeta\) on the
strip.

**Acceptance:** this is an operator determinant theorem, never zeta inserted
into a projector.

## 6. Prove the native characteristic--kernel theorem

On the same completed return, kernel-check

\[
\zeta(\rho)=0
\iff
\exists f_\rho\ne0,\quad f_\rho\in\operatorname{Dom}(D_*),\quad
D_*f_\rho=-i(\rho-\tfrac12)f_\rho.
\]

All occupied and correction coordinates remain present.

## 7. Construct Mathlib's RH theorem

Self-adjointness makes the eigenvalue real and therefore forces
\(\Re\rho=1/2\). Expose

```lean
DAZE.MathlibIntegration.dazeRiemannHypothesis :
  _root_.RiemannHypothesis
```

**Acceptance:** `lake env lean CheckDAZERoot.lean` succeeds and `#print
axioms` reports no compact-RH dependency, `sorry`, or project-specific axiom.

## 8. Carry the established mode through the lift

Prove that the Bonnet/helicoidal transform transports the same first-winding
state into the warped DAZE Hamiltonian. Establish the radial, meridional
HP-spike, and full warped realizations as three avatars of one operator.

**Acceptance:** the complete divisor and multiplicities are preserved.

## 9. Finish Gate--Hamiltonian and Green downstream

Derive Gate and Hamiltonian from one first variation. Prove Birman--Schwinger
and Green elimination as a kernel equivalence while retaining every correction
coordinate.

**Acceptance:** Green confirms the established spectral result and never
manufactures its zero mode.

## 10. Launch cleanup

Remove compact scaffolding, failed root attempts, surrogate definitions, and
unused wrappers. Build the complete graph and archive the exact kernel output.

**Final acceptance:** the independent root theorem and complete DAZE chain
both compile from a clean build.

## 11. Lift the constitutive frames into the completed space (DONE 2026-12-17)

Kernel-check the directed system of finite constitutive frames:
`finStateExtend`, `finStateLift`, the state-level nesting identity
`finStateExtend_nest`, and exact constitutive-norm isometry
`finStateLift_normSq` (`DAZE.CompletedReturnTransport`).  Build the boundary
stage: `completedBoundaryU` with transport identity
`completedBoundaryReturn_transport` and closed-state theorem
`completedBoundaryU_closedState` (`DAZE.CompletedBoundaryReturn`).  Build
the intrinsic first-winding calculus: `firstWindingChannelReturn` with
`firstWindingChannelReturn_det` (Fredholm determinant `1 + w`),
`firstWindingChannelReturn_zeroMode_iff` (nonzero zero mode exactly at the
gate-closure weight `w = -1`), and the spike-train identification
`nativeABSpikeTrain_eq_firstWindingChannelReturn`
(`DAZE.FirstWindingChannelReturn`).  Build the coupled full return:
`completedFullReturn` with transport identity, occupied-chain lift
`completedFullReturn_occupied` (terminal readout `PhiMathlib X s`), and the
exact norm isometry `completedFullReturn_normSq_extend`
(`DAZE.CompletedSewnReturn`).

**Acceptance (met):** all four files compile green with no `sorry`; every
object is generated from `canonicalPrimeCut` and the finite sewn families;
no free primitives.

## 12. Prove the Euler–Maclaurin rise

On the prime floor, establish the weight family's promotion to the full
first-winding trace.  For the cutoff weight
\[
W(\mathrm{cut},\varphi,s)=\sum_{(p,m)\in\mathrm{cut}}
\varphi\big((m{+}1)\log p\big)\,\log p\;\mathrm{orbit}_p(m{+}1,s),
\]
apply Euler--Maclaurin on the logarithmic stations with the gate control
`w_pi(s) = 1 + |b*(s)|` bounding every station-derivative: defect =
boundary terms + Bernoulli remainder, remainder `o(1)` as the cut exhausts
`Nat.Primes × ℕ`, uniformly on compact `s`-sets with `Re s > 1/2`.  Conclude
`W → log ζ` through the checked bridge `coneAharonovBohmRealSpectrumSelbergTrace_eq_helicoidDeterminant`, and the terminal family convergence feeding `selbergOccupationDeterminant_germ`.

**Acceptance:** one kernel-checked uniformity theorem; no pointwise-only
convergence is reported as progress; the checked shadow
`selbergOccupation_logSummable` is promoted, not replaced.

## 13. Sew the double cutoff and name `U_DAZE`

Prove the `N` (Pascal depth) and `X` (prime cutoff) compatibility of the
finite sewn returns: the defect of `completedFullReturn N X s hs` against
`completedFullReturn N' X' s hs` on nested states is the Gauss--Bonnet seam
term — topological, computed by the area law, and refinement-invariant
through `finStateLift_normSq`.  Take the strong limit in the generated
constitutive metric to produce the single completed post-helicoidal
first-winding return `U_DAZE(s)`, holomorphic in `s` on the strip, Fredholm
of index zero, with determinant the gate weight `1 + b*` form.

**Acceptance:** `U_DAZE` is one operator, not a family; its construction
quantifies over nothing but the law's canonical data (Bonnet uniqueness);
the limit is taken in the generated metric, not asserted.

## 14. Prove the characteristic--kernel theorem (eq. 39)

On `U_DAZE(s)`, kernel-check
\[
\zeta(s)=0
\iff
\operatorname{selbergOccupationDeterminant}(s)=0
\iff
\exists\, q\ne 0,\quad (1-U_{\mathrm{DAZE}}(s))\,q=0,
\]
with `q` the limit of the embedded occupied states, every correction
coordinate retained.  Direction `⟸` from the checked occupied chain
`completedFullReturn_occupied` + phase closure
`firstWindingSelbergOccupation_completedPhaseClosure` + the rise of
milestone 12; direction `⟹` from `firstWindingChannelReturn_zeroMode_iff`
+ `selbergOccupationDeterminant_zero_iff_riemannZeta_zero`.  The confined
half comes from `nativeABReturnCharacteristic_zero_re_eq_half` through
`completedBoundaryReturn_transport`.

**Acceptance:** the iff is an operator theorem; the witness is the
occupied state; no determinant-identity globalization (the documented
circular route) appears anywhere.

## 15. Enter through Mathlib and close the root

Assemble `dazeRiemannHypothesis : RiemannHypothesis` via
`dazeNontrivialZeroOpenStrip` from the milestone-14 kernel theorem, and
restore `CheckDAZERoot.lean` to green.

**Final acceptance:** `lake env lean CheckDAZERoot.lean` succeeds from a
clean build; `#print axioms dazeRiemannHypothesis` reports no `sorry`, no
compact-RH dependency, and no project-specific axiom; the four completed
files of milestone 11 are folded into the build root.
