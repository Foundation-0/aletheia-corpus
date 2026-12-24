# DAZE RH implementation plan and frozen state of the art

This file is the single execution record for the Lean translation of
`[REDACTED_SECRET:macos_users_path]/Desktop/DAZE_RH_PROOF_RECORD.md`.  The prose proof is the
mathematical authority.  This file records only where each equation is encoded
and what code must be written next.  Existing Lean files are not to be searched
again for these declarations.

## Acceptance object

```lean
DAZE.MathlibIntegration.dazeRiemannHypothesis : _root_.RiemannHypothesis
```

Final kernel command:

```sh
lake env lean CheckDAZERoot.lean
```

`#print axioms` must show only standard Lean/Mathlib axioms.  There may be no
`sorry`, project axiom, compact-RH dependency, conditional wrapper, scalar
projector Gate, replacement determinant, or replacement state.

## Frozen proof order

1. Pascal--Fibonacci rectification.
2. `Gamma(rho)=pi*rho^2` and `Delta^2 Gamma=2*pi`.
3. Half-density generator and centered propagation `p^(1/2-s)`.
4. Flat-cone Dirichlet Gate on the same occupied state.
5. Real AB flux, unitary sewing, and the self-adjoint prime-edge derivative.
6. First angular winding with every prime repetition.
7. Selberg collective of that same operator equals the completed `log zeta`.
8. The completed characteristic determinant of that same return is `zeta`.
9. A determinant zero is a nonzero kernel state of that same return.
10. The associated edge field has eigenvalue `-i*(rho-1/2)`; self-adjointness
    forces `rho.re=1/2`.
11. Construct Mathlib's `RiemannHypothesis` theorem.
12. Only afterward carry the established state through Bonnet/helicoid,
    three avatars, Gate--Hamiltonian, Birman--Schwinger, and Green.

No downstream step may manufacture a state needed by an upstream step.

## Equations already encoded and their fixed locations

| Proof equations | Lean declaration | File and line at freeze |
|---|---|---|
| (6)--(10) | `areaLawCenteredSpectralParameter`, `areaLawDilationMode_log_prime`, `halfDensityPrimePropagation` | `DAZE/SelbergFirstWinding.lean:37,68`; `DAZE/MathlibRH.lean:309` |
| (11) | `coneDirichletGate`, `coneDirichletGate_sewn` | `DAZE/SelbergFirstWinding.lean:187,202` |
| (13)--(14) | `coneAharonovBohmFluxQuanta_eq_gammaSecondDifference`, `coneAharonovBohmAngularEigenvalue_eq_gammaSecondDifference` | `DAZE/SelbergFirstWinding.lean:331,340` |
| real AB spectrum | `finiteConeAharonovBohmHamiltonian_isHermitian`, `coneAharonovBohmFirstWindingEnergy_mem_spectrum` | `DAZE/SelbergFirstWinding.lean:508,572` |
| (18)--(19) | `nativePascalNetEdgeField`, `nativePascalNetEdgeField_centeredEigenEquation` | `DAZE/NativeABHamiltonian.lean:3081,3105` |
| Gate equals edge sewing | `nativePascalNetGate_zero_iff_edgeField_sewn` | `DAZE/NativeABHamiltonian.lean:3118` |
| local repetitions (20)--(23) | `coneAharonovBohmSelbergTraceTerm_hasSum`, `nativePascalPrimeABSelbergTraceOperator_trace` | `DAZE/SelbergFirstWinding.lean:492`; `DAZE/NativeABHamiltonian.lean:107` |
| scalar completed readout | `selbergOccupationDeterminant_germ`, `selbergOccupationDeterminant_zero_iff_riemannZeta_zero` | `DAZE/NativeABHamiltonian.lean:280,326` |
| finite determinant/kernel algebra | `nativePascalNetCharacteristic_zero_iff` | `DAZE/NativeABHamiltonian.lean:3072` |
| final real-eigenvalue implication | `centeredEigenstate_re_eq_half` | `DAZE/SelbergFirstWinding.lean:1120` |
| Mathlib strip/reflection entry | `riemannZeta_strip_one_sub_zero`, `dazeNontrivialZeroOpenStrip` | `DAZE/MathlibRH.lean:176,234` |
| downstream Gate--Hamiltonian zero-fibre equivalence | `canonicalVariationalFullWarpGateHamiltonianKernelEquiv`, `canonicalDazeGateHamiltonian_zeroMode` | `DAZE/ResolvedMeridionalGreen.lean:4588,4930` |

## Code still to be written, in order

### A. Compose the already-proved native facts

Do not introduce or re-prove an edge field, Gate, determinant, Hamiltonian,
state, or sewing law.  The remaining implementation is a proof-term
composition of the declarations in the frozen table above:

1. a strip zeta zero gives the already-completed first-winding determinant
   zero;
2. the already-proved native characteristic/kernel result supplies the same
   occupied nonzero state;
3. the already-proved centered real-spectrum result places that state on
   `re=1/2`;
4. `dazeNontrivialZeroOpenStrip` exposes the Mathlib theorem interface.

### B. Construct the independent Mathlib theorem

Write only this composition in the native root module.  Use
`dazeNontrivialZeroOpenStrip` only to enter the standard Mathlib interface.

Acceptance:

```lean
DAZE.MathlibIntegration.dazeRiemannHypothesis : _root_.RiemannHypothesis
```

and `lake env lean CheckDAZERoot.lean` succeeds.

### C. Carry the established mode downstream

After E is green, encode the Bonnet/helicoid unitary transport, the radial,
meridional HP-spike, and full warped avatars, followed by the existing
Gate--Hamiltonian and Green kernel equivalences.  These preserve the mode
proved in E and do not participate in manufacturing it.

## Change log

- The invalid `NativeFirstWindingRoot.lean` shortcut was deleted.
- `LaunchRoot.lean` was restored to the native root module.
- A redundant attempted edge-field restatement was removed.  The current task
  is only the root composition of already-proved facts.

