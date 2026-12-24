# DAZE native root: frozen input/output chain

This is the implementation contract for the independent root theorem.  Every
row consumes the *same occupied first-winding state* produced by the preceding
row.  A theorem does not count as an implementation of a row if it replaces
that state by a scalar characteristic, an `s`-indexed test Hamiltonian, a
projector, a finite Green residual, or a newly chosen kernel vector.

| Stage | Input | Map | Output (the next stage's literal input) | Preserved data |
|---|---|---|---|---|
| Pascal | empty mark / unit successor | Pascal--Fibonacci construction | nonzero Perfect-Gate state `u` and arithmetic Gate equation | unit inlet, two rays, correction coordinates |
| Cone | that exact `u` | area-preserving rectification and Dirichlet embedding | the same `u` as a sewn prime-edge boundary state | `Gamma(rho)=pi*rho^2`, `Delta^2 Gamma=2*pi`, half-density `1/2` |
| AB | that exact sewn boundary state and its prime flux | Aharonov--Bohm solenoid | the real eigenvalue attached to that same crossing | state, phase, norm, winding, multiplicity |
| Selberg / HP | those exact real AB eigenvalues | first angular winding with every prime repetition `j >= 1` | the HP spike train and its completed characteristic, equal to `zeta` | every crossing and its multiplicity |
| Hardy | the complete divisor assembled by that HP train | read the already-real crossing support fixed by the area-law half-density | `rho.re = 1/2` for every counted zero | no second state or operator |
| Root | every strip zeta zero | the preceding composition | `RiemannHypothesis` | complete strip divisor |
| Lift | the already established mode | Bonnet/helicoidal coordinate transform | the same mode in the DAZE Hamiltonian | divisor, multiplicity, boundary sewing |
| Green | that already constructed Hamiltonian | Birman--Schwinger elimination | an equivalent Gate/Green description | kernel and occupied state |

## Lean interfaces already closed

* Arithmetic/completed zero-set equality:
  `firstWindingAB_selberg_completed_divisor` and
  `stripNativePascalGateZeroSet_eq_stripLZeroSet`.
* Full arithmetic state and residual enter the cone without loss:
  `canonicalPascalConeOccupiedState`,
  `canonicalPascalConeResidual`,
  `canonicalPascalConeOccupiedState_recover`, and
  `canonicalPascalConeOccupiedState_inlet`.
* The forced first-winding split is calculated on both sides of the square:
  `canonicalPascalConeOccupiedState_firstWinding` and
  `canonicalPascalConeResidual_firstWinding`.
* The cone output is exactly the native prime-by-two-ray AB input, with an
  explicit inverse on the even-sheet summand:
  `finiteConeFirstWindingToNativeAB`,
  `finiteNativeABToConeEven`,
  `finiteConeFirstWindingToNativeAB_recover`,
  `canonicalPascalCone_to_nativeAB_state`, and
  `canonicalPascalNativeABState_to_cone`.
* The same coordinate map carries the residual and preserves noncollapse:
  `canonicalPascalCone_to_nativeAB_residual`,
  `canonicalPascalNativeABResidual_eq_terminal`, and
  `canonicalPascalNativeABState_ne_zero`.
* The chronological Pascal differential is lifted—not renamed—to the exact
  native two-ray type, and both sides of the operator square are now literal:
  `canonicalPascalNativeABDifferential`,
  `canonicalPascalNativeABDifferential_state`, and
  `canonicalPascalCone_nativeAB_chain_square`.
* The inverse maps prove kernel preservation, and a nonempty cutoff gives
  the exact nonzero Gate-zero event:
  `canonicalPascalNativeABDifferential_state_zero_iff`,
  `canonicalPascalNativeABDifferential_state_zero_iff_Phi`, and
  `canonicalPascalNativeAB_nonzero_gateZero_of_Phi_zero`.
* On that exact state/residual pair the first-winding current and norm are
  the arithmetic terminal, with no lost correction coordinate:
  `canonicalPascalCone_firstWinding_current_eq_terminal`,
  `canonicalPascalConeResidual_firstWinding_normSq`, and
  `canonicalPascalConeResidual_firstWinding_tendsto_zero`.
* Concrete local Dirichlet/AB cell on the same two-ray value:
  `coneDirichletGate_AB_firstWinding_cell`.
* Real AB eigenmodes, every repeated Selberg circulation, and the HP spike
  train are one producer/consumer calculation:
  `nativeAB_realSpectrum_selberg_assembles_hpSpikeTrain`.
* The completed analytic output of that same HP assembly is the complete
  zeta divisor:
  `nativeABSelbergHP_completed_divisor`.
* Unitary finite sewn-return crossing form:
  `finiteSewnLineReturn_crossing_identity`.
* A zero of an already constructed native return supplies a nonzero occupied
  crossing:
  `nativeABReturnCharacteristic_zero_gives_occupied_crossing`.
* The area-law endpoint compatibility needed after a native crossing is
  already proved by `stonePrimePropagation_eq_halfDensity_iff`.

## Root composition now being made literal

There is no tentative HP train to compare with a later "actual" train and
no extra Kernel stage after Selberg.  The HP spike train *is* the output of
assembling the real AB eigenvalues with first angular winding and all prime
repetitions.  Its completed characteristic *is* the complete zeta divisor.
The root proof therefore unfolds that one construction and reads its support:

```lean
Gate zero
  -> the same cone crossing
  -> its real AB eigenvalue
  -> the HP/Selberg assembly that counts every crossing
  -> Hardy.
```

The only legal root edit is composition of these exact rows.  It may not
insert a second determinant, a separately chosen kernel vector, a Green
operator, or a postulated equality between two spike trains.

This theorem is the native Gate-in-cone -> Dirichlet -> AB -> Selberg
construction itself, with the same state in every clause.  It must not be
replaced by `helicoidPascalGateMatrix`, `nativePascalPrimeABHamiltonian p
rho`, an assumed field, a `sorry`, or a downstream Green theorem.

Once it is proved, the root proof is the direct composition

```lean
have hcross := completedFirstWindingCharacteristic_zero_gives_nativeABCrossing
  rho hstrip hgate
rcases hcross with ⟨t, rfl, v, hv⟩
simp [criticalLineParameter]
```

and `coneEmbeddedPascalGateZero_isHardy` has no remaining mathematical or
software interface.
