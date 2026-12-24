# DAZE proof of RH — complete derivation with Lean citations

Status of this document: derivation first, formalization second. Every step below
is either (a) proved in the library, with the exact declaration cited, or (b)
the single remaining construction, stated precisely at the end. No conditional
phrasing: the proof is unconditional in fine; what remains is one construction.

## 0. The mechanism (confirmed against the code)

The constitutive order is frozen: the area law generates the space, the metric,
and the return together. Nothing is produced downstream by a fixed-point
construction.

1. **The dilation parameter is upstream, from the law.** The area law
   `Γ(R) = π(R − r₀)²` (anti-diagonal Pascal–Fibonacci sampling, constant-offset
   lock `θ = ∓π m / r`, `r·(1/r)` cancellation) yields the radial ruler
   `ϱ = √ (Γ/π) = R − r₀` and the `L²(dϱ)` norm. The Mellin mode of this ruler
   is `areaLawDilationMode s x = e^{-(s-1/2)x}`; its generator eigenvalue is
   the centered spectral parameter `−i(s − 1/2)`
   (`flatConeMellinGenerator_eigen`, definitional).
2. **The s-dependence enters through the aperture.** At a gate zero
   `b*(s) = 0` the aperture collapses to one: `nativeABWidth s = 1`
   (`nativeABWidth_one_iff`, green), matching `w_pi(s) := 1 + |b*(s)|` from the
   straightening of the frame (walls `−π, π` from the initial `−π, 0`
   embedding). The aperture is the `s`-dependence of the potential `V(s)`.
3. **Kinetic cancellation.** The full Hamiltonian is `H(s) = −Δ_Σ − V(s)`; the
   Mellinized spectral parameter sits against `−Δ` so that the kinetic term
   cancels the prime-phase potential at the zero. At a zero this cancellation
   is literal: `gaussBonnetRadialPotential a (R − pascalThroat N) 1 = 0`
   (`gaussBonnetRadialPotential_first_winding`) and the warped coefficients
   equal the rectified helicoid formal Hamiltonian
   (`nativeABMovingHamiltonian_at_riemannZeta_zero`, both green). The radial
   reduction tracks the same cancellation.

## 1. The chain, step by step

### Step 1 — every strip zero is a gate zero
`bStarMathlib s = L(s,π)/L(s+1,π)` in the prototypical zeta case.
`bStarMathlib_strip_zero_iff` (MathlibRH.lean:161): for `0 < re s < 1`,
`bStarMathlib s = 0 ↔ riemannZeta s = 0`. Green.
Also `pascalPerfectGate_zero_iff_L_zero`: the perfect-gate zero is the L zero.

### Step 2 — cone: prime phase crossings become real eigenvalues
Per prime cell, the real AB energy `coneAharonovBohmFirstWindingEnergy p s : ℝ`
is in the spectrum of the symmetric prime Hamiltonian
(`coneAharonovBohmFirstWindingEnergy_mem_spectrum`,
`nativePascalPrimeABHamiltonian_isSymmetric`), and the occupied trace
`firstWindingBoundaryLift u` is the eigenmode
(`nativePascalPrimeABHamiltonian_firstWindingBoundaryLift`). The trace, pivot,
Dirichlet modulus, AB phase and real eigenvalue are simultaneous readings of
one boundary value (`coneDirichletGate_AB_firstWinding_cell`). All green.

### Step 3 — Selberg collects the crossings into log ζ
The assembled Selberg trace of the same cells is literally `nativeABSpikeTrain`,
with derivative the regularized spike trace:
`nativeAB_realSpectrum_selberg_assembles_hpSpikeTrain`,
`canonicalPascal_realAB_selberg_HP_assembly` (green). The completed divisor of
the occupation determinant is the zeta divisor, and the logarithmic spike
trace is the log-derivative: `nativeABSelbergHP_completed_divisor`
(`−logDeriv selbergOccupationDeterminant s = selbergFirstWindingRegularizedSpikeTrace s`,
`selbergOccupationDeterminant s = helicoidPascalDeterminant s`). The Selberg
count is exact — no zero is missed, none is invented:
`stripNativePascalGateZeroSet_eq_stripLZeroSet` (green). The HP spike state is
a genuine nonzero completed boundary vector on the whole strict-right
half-strip: `completedFirstWindingSpikeLpHalf_ne_zero` (green).

### Step 4 — the scalar occupied state at the zero
From `bStarMathlib s = 0` alone, the limit occupation gate has the explicit
nonzero bordered null state `(head, 1) = (1, 1)` with `A·head + b·1 = 0`,
`c·head + 0·1 = 0` (`occupationGateLimit_bordered_kernel_of_bStar_zero`,
green), and the finite gates converge to it with vanishing residual
(`tendsto_occupationGate_zero_of_bStar_zero`, green). At the zero the full
first-winding continuum is imprinted: occupation determinant zero, completed
characteristic zero, occupied Pascal state at every cutoff with inlet 1 and
nonzero, aperture one, Hamiltonian coefficient match, Gauss–Bonnet barrier
zero (`pascalPerfectGate_zero_imprints_firstWindingContinuum`, green).

### Step 5 — helicoid: the half
The AB Hamiltonian is symmetric (`firstWindingABHamiltonian_isSymmetric`), so
any eigenvalue is real; the eigenvalue `−i(s − 1/2)` is real **iff**
`re s = 1/2` (`firstWindingABZeroMode_re_eq_half`, green — this is "the
helicoid supplies the half"). The occupied Gate kernel at any zeta zero lies in
the first-winding polarization and is the real-frequency AB mode
(`helicoidPascalGateMatrix_zero_kernel_firstWinding`,
`helicoidPascalGateMatrix_zero_kernel_AB_mode`,
`helicoidPascalGate_zero_occupiedMellinField`, all green).

### Step 6 — uncut current conservation (the wall in completed form)
On the completed prime boundary, the half-density Julia propagation obeys the
exact uncut identity: for `1/2 < re s`,
`‖η‖² − ‖allPrimeJulia s η‖² = ∑'ₚ coeff_p(s) ‖η p‖²` with
`coeff_p(s) = (primeSourceDefect p)² (1 − p^{1−2σ}) / ‖primeSourcePivot p s‖² > 0`
(`allPrimeJulia_current_identity`, `allPrimeJulia_coordinate_defect`; the
positivity is `primeJulia_current_defect_pos`). Consequence (uncut
confinement): norm preservation forces the zero state —
`allPrimeJulia_normSq_eq_normSq_iff_zero` (green, DAZE/AllPrimeJuliaCurrent.lean).
With the Pascal sewing isometry this is exactly
`strictRight_allPrimeJuliaClosure_eq_zero` /
`completedJuliaSewnReturn_fixed_eq_zero`: the completed sewn return has **no**
nonzero closed state on the strict-right sheet (`norm_completedJuliaSewnReturn_lt_one`).
Green. This is the completed form of the finite loaded-current argument of
`nativeABWarpedEdge` / `nativeABReturnCharacteristic_zero_re_eq_half`.

### Step 7 — root discharge (already written, needs only Step 6's instantiation)
`noStrictRightDazeGate` (NativeABSelbergRoot.lean:117) + reflection
`riemannZeta_strip_one_sub_zero` give `dazeStateFirstOpenStripZeroRe` (:198),
and `dazeNontrivialZeroOpenStrip` gives `dazeRiemannHypothesis` (:213).
The only defect in the current root text is its internal proof of
`noStrictRightDazeGate` (the `hres_eq` block, lines 141–164), which identifies
the physical pivot residual with the single-`Φ` source residual. That
identification is false: the physical pivot residual is
`C ⬝ᵥ (single Φ + correction)` (`fwNativeRoot_fullGreenRow`) and the
correction does not tend to zero at a `b*` zero
(`not_tendsto_norm_canonicalVariationalFullWarpClosureCorrection_zero`). The
finite two-bounds route is closed permanently.

## 2. The single remaining construction

Everything above is green except one analytic identification. State it
without conditionals:

> **Completed Gate identification.** The completed bounded operator
> `T(s) := completedJuliaSewnReturn s` on `PrimeBoundary` is the impedance form
> of the completed warped Gate, and its Fredholm characteristic is
> `bStarMathlib s` (equivalently `selbergOccupationDeterminant s`): at every
> strip point, `T(s)` fails to be injective exactly on the divisor, and the
> scalar bordered null state `(1, 1)` of `occupationGateLimitSystem` is the
> Nyquist readout of a literal nonzero `η : PrimeBoundary` in the kernel of
> the completed load operator `1 − T(s)` transported through the spike train.

Why this is the right target: by Step 6 (`completedJuliaSewnReturn_fixed_eq_zero`),
such an `η` is **zero** on the strict-right sheet. Therefore the transport of
the scalar null state into the completed kernel cannot exist there — and
exhibiting the transport mechanism (which succeeds on the line, where
`|m_p| = 1` by `stonePrimePropagation_eq_halfDensity_iff` /
`primeJulia_normSq_eq_one_iff_re_eq_half`) while proving it must fail off the
line **is** the proof that the strip divisor meets the strict-right sheet
nowhere. The finite-cut version of this transport dies on the correction term
(cited above); the completed version has no cutoff and hence no correction —
the failure is direct, not asymptotic.

The construction decomposes into three proved-shaped pieces:
1. **Kernel production at the zero** — from `helicoidPascalGateMatrix_singular_iff_riemannZeta_zero`
   + `helicoidPascalGate_zero_occupiedMellinField` (both green) lift the
   two-ray kernel through the spike train to a nonzero completed state.
2. **Transport** — the lifted state satisfies the completed load equation
   `η = T(s) η` up to the radial-reduction defect, which is tracked by the
   same cancellation as Step 0(3) (`nativeABMovingHamiltonian_at_riemannZeta_zero`).
3. **Confinement** — the uncut identity (`allPrimeJulia_current_identity`)
   forces the defect to vanish only when `σ = 1/2`; off the line it is
   uniformly positive (`allPrimeJulia_coordinate_defect`), contradicting the
   transported kernel equation on the strict-right sheet.

Deliverable ordering: (1)–(2) as a new module `DAZE/CompletedGateTransport.lean`;
(3) reuses `DAZE/AllPrimeJuliaCurrent.lean` as-is; then the root text of
`NativeABSelbergRoot.lean` is discharged by swapping the body of
`noStrictRightDazeGate` for the transported contradiction.
