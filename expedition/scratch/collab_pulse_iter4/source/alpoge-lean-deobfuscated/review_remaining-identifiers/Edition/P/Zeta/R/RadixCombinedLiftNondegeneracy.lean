/- Reading edition
Proves that combining two jointly nondegenerate residue maps into base Pʳ and reducing at
the top modulus yields a nondegenerate map whose Galois integer lift recovers the exact
sum.
-/

module
public import P.Zeta.L.LocalSequenceCoverStructure
public import P.ZeroEstimates.M.MixedRadixZModEquivalences
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GluedChainBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondeg_and_lift_radix_combine (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r))
    (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 fun ω => (Ê ω, H ω)) :
    Uniform2 (fun ω => coordReduce (E.w.galoisConjugateBasis 1) E.top (E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H ω)) ∧
      ∀ ω, E.w.galoisIntegerLift 1 (fun ω => coordReduce (E.w.galoisConjugateBasis 1) E.top
          (E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H ω)) ω =
        E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H ω := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hm : E.P ^ r * E.complementModulus r = E.top := by
    simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top, ← pow_add, Nat.add_sub_cancel' hr]
  have hrep : ∀ ω j, (E.w.galoisConjugateBasis 1).repr (lift2 (E.w.galoisConjugateBasis 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (H ω)) j =
      (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ℤ) := by
    intro ω j
    rw [map_add, Finsupp.add_apply, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, repr_integerLift, repr_integerLift]
    push_cast
    simp [nsmul_eq_mul]
  have hLiftSumEq : ∀ ω, coordReduce (E.w.galoisConjugateBasis 1) E.top (lift2 (E.w.galoisConjugateBasis 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (H ω)) =
      TowerDigitHelpers.copySumMixedRadixEquiv (E.P ^ r) (E.complementModulus r) E.top hm (Ê ω, H ω) := by
    intro ω
    funext j
    rw [TowerDigitHelpers.copySumMixedRadixEquiv_apply]
    simp only [coordReduce, hrep ω j, Int.cast_natCast]
  refine ⟨?_, fun ω => ?_⟩
  · have hU := Locality.nondegenerate_comp_equiv h (TowerDigitHelpers.copySumMixedRadixEquiv (E.P ^ r) (E.complementModulus r) E.top hm)
    convert hU using 1
    funext ω
    exact hLiftSumEq ω
  · show lift2 (E.w.galoisConjugateBasis 1) (coordReduce (E.w.galoisConjugateBasis 1) E.top (lift2 (E.w.galoisConjugateBasis 1) (Ê ω) +
        ((E.P ^ r : ℕ) : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (H ω))) =
      lift2 (E.w.galoisConjugateBasis 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (H ω)
    apply (E.w.galoisConjugateBasis 1).repr.injective
    ext j
    rw [repr_integerLift]
    simp only [coordReduce]
    rw [hrep ω j, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := ZMod.val_lt (Ê ω j)
    have h2 := ZMod.val_lt (H ω j)
    rw [← hm]
    calc (Ê ω j).val + E.P ^ r * (H ω j).val < E.P ^ r + E.P ^ r * (H ω j).val := Nat.add_lt_add_right h1 _
      _ = E.P ^ r * ((H ω j).val + 1) := by ring
      _ ≤ E.P ^ r * E.complementModulus r := Nat.mul_le_mul_left _ h2

end ZetaTheory.GluedChainBounds

end
