# DAZE RH translation ledger

This ledger records the Lean translation of the proof and sequential milestones
supplied by the user.  It is not mathematical authority.  Number and the
supplied construction are authoritative; `DAZE_RH_PROOF_RECORD.md` is only a
local transcription and is subordinate to them.  The supplied mathematical
chain below is frozen under translation.  An implementation change is
admissible only when it formalizes the first unchecked row without replacing
its object.

## Acceptance command

```sh
lake env lean DAZE/NativeABSelbergRoot.lean
lake env lean DAZE/LaunchRoot.lean
lake env lean DAZE.lean
lake env lean CheckDAZERoot.lean
```

The last command must print

```lean
DAZE.MathlibIntegration.dazeRiemannHypothesis : _root_.RiemannHypothesis
```

and `#print axioms` must contain no `sorryAx`, project axiom, or imported compact
RH theorem.

## Fixed declaration index (do not rediscover)

The root implementation uses this index directly.  A future pass must not
restart a workspace search for any of these declarations.

| Equation/object | Declaration | Source |
|---|---|---|
| area-law half-density flight | `halfDensityPrimePropagation`, `areaLawCenteredSpectralParameter` | `DAZE/MathlibRH.lean` and its imported geometric prefix |
| real AB eigenvalue and Hermitian prime Hamiltonian | `coneAharonovBohmEigenvalue`, `finiteConeAharonovBohmHamiltonian_isHermitian` | `DAZE/SelbergFirstWinding.lean` |
| all repetitions of the real AB channel | `coneAharonovBohmSelbergTraceTerm_hasSum`, `nativePascalPrimeABSelbergTraceOperator_trace` | `DAZE/SelbergFirstWinding.lean`, `DAZE/NativeABHamiltonian.lean` |
| completed first-winding HP spectral determinant equals zeta | `selbergOccupationDeterminant_germ`, `selbergOccupationDeterminant_zero_iff_riemannZeta_zero` (scalar readout already checked; the operator characteristic statement is row (24)) | `DAZE/NativeABHamiltonian.lean` |
| finite native return | `nativePascalNetGate`, `nativePascalNetCharacteristic` | `DAZE/NativeABHamiltonian.lean` |
| finite determinant/kernel equivalence | `nativePascalNetCharacteristic_zero_iff` | `DAZE/NativeABHamiltonian.lean` |
| finite native current confinement | `nativePascalNetCharacteristic_zero_re_eq_half` | `DAZE/NativeABHamiltonian.lean` |
| Mathlib strip entry/reflection | `dazeNontrivialZeroOpenStrip`, `riemannZeta_strip_one_sub_zero` | `DAZE/MathlibRH.lean` |
| acceptance object | `DAZE.MathlibIntegration.dazeRiemannHypothesis` | must be constructed in the native root module |

The sole unverified composition remains the literal equations (24)--(25):
the completed determinant above must be proved to be the characteristic of
the same native sewn return above, so that its zero supplies that return's
nonzero occupied kernel state.  This statement is not to be replaced by a
Green residual, a scalar projector, or a separately declared determinant.

## Frozen root chain

| Proof equations | Native object and operation | Lean declaration | Kernel status | Next consumer |
|---|---|---|---|---|
| (1)--(4) | Pascal--Fibonacci rectification; `Gamma(rho)=pi*rho^2`; unit discrete curvature `2*pi` | existing Pascal/cone area declarations; exact names are resolved before editing this row | source-checked locally; declaration map pending | (5)--(10) |
| (5)--(10) | fixed Dirichlet walls, half-density generator, centered flight `p^(1/2-s)`, and `p^(-1/2)*p^(1/2-s)=p^(-s)` | `halfDensityPrimePropagation`, `areaLawCenteredSpectralParameter`, `areaLawDilationMode_log_prime` | source-checked | (11)--(19) |
| (11)--(19) | native cone Gate, real AB holonomy, unitary sewing, and the exponential edge field with eigenvalue `-i(s-1/2)` | `nativePascalNetGate`, `nativeABWarpedEdge`; finite current confinement in `nativePascalNetCharacteristic_zero_re_eq_half` | source-checked | (20)--(25) |
| (20)--(23) | first angular winding with every prime repetition; trace equals the full Euler logarithm | `nativePascalPrimeABSelbergTraceOperator_trace`, `nativeABCollected_eq`, `nativePascalNetGate_from_collected_trace`, `coneAharonovBohmRealSpectrumSelbergTrace_eq_helicoidDeterminant` | source-checked | (24) |
| (24) | the completed first-winding HP spike-train spectral determinant of the same real AB operator is `zeta` on the strip | the scalar continuation is checked by `selbergOccupationDeterminant_germ`; the fixed-operator spectral-determinant identity is not yet a named theorem | **FIRST UNCHECKED ROW** | (25) |
| (25) | a zero of that spectral determinant is a nonzero spectral state of that same self-adjoint HP/AB operator | the finite determinant/kernel theorem `nativePascalNetCharacteristic_zero_iff` is not a substitute for this completed HP statement | blocked only by row (24), not a separate Gate reconstruction | (26) |
| (26)--(29) | the spectral value of that same nonzero state is real, hence `re s=1/2` | `centeredEigenstate_re_eq_half` is the checked final implication once (24)--(25) supply its operator and state | ready once (24)--(25) are encoded | `dazeRiemannHypothesis` |
| Mathlib root | reflect a strict-left zero with the functional equation and construct the canonical theorem | `DAZE.MathlibIntegration.dazeRiemannHypothesis` | **RED until acceptance command succeeds** | launch |
| (30)--(40) | Bonnet/helicoid lift, three avatars, Gate--Hamiltonian, Birman--Schwinger, and Green | existing downstream modules | excluded from manufacture of (24)--(29); verification follows the root | full DAZE chain |

## Prohibited translations

- No scalar projector Gate (`zeta * P + (I-P)`).
- No replacement determinant or separately normalized zero mode.
- No substitution of `s.im` for `-i(s-1/2)`.
- No Green residual, inlet limit, closure-correction cancellation, or cutoff
  contradiction in the root proof.
- No compact-RH import, conditional bridge, project axiom, or `sorry`.
- No work downstream of the first unchecked row.

## Current source verdict

`DAZE/NativeABSelbergRoot.lean` currently violates the frozen order by proving
the root through a downstream Green residual.  Its first source error occurs in
`noStrictRightDazeGate`, where that residual is identified with the compensated
terminal after a closure term has already entered.  That theorem is not part of
the frozen root chain and must be replaced, not patched.

The next edit is therefore uniquely determined: formalize equations (24)--(25)
as the spectral determinant and spectral-state theorem of the fixed
first-winding HP/AB operator.  Do not route the root through a finite
chronological terminal, a Green residual, or a separately reconstructed Gate
state.  The root then applies `centeredEigenstate_re_eq_half` to that same
spectral state.
