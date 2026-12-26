/- Reading edition
For a good prime P and nondegenerate digit vectors, constructs residue families modulo Pⁿ
approximating the Galois integer lift with error ≈ |D|·Pⁿ/q while staying independent of a
given local variable.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.R.ResidueApproximationOfLatticeDigits
public import P.AuxiliaryBounds.G.GaloisReductionFrames

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.GoodPointAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem exists_conjugates_near_residues2 {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) {q : ℕ} [NeZero q]
    (hPowLe23 : (P : ℕ) ^ n ≤ q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q) E (fun _ => w.galoisIntegerLift 1 X) ∧
        Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  let e1 : ResidueVector w.D q ≃ (Unit → ResidueVector w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : Uniform2 fun o (_ : Unit) => X o := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX e1
  have hIndepUnit : Indep (fun o (_ : Unit) => X o) Z :=
    Indep.mono hXZ (fun _ _ h => funext fun _ => h) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Z)
  obtain ⟨F, hFFirst, hFSecond, hFThird, hpr⟩ := exists_digit_split_family (σ := Unit) (m := m) (fun _ => w.galoisConjugateBasis 1)
    (q := fun _ => q) (X := fun _ => X) hX1 hDataZ hIndepUnit (fun _ => hPowLe23)
  let e2 : (Unit → ResidueVector w.D m × (w.D → Fin (q / m))) ≃
      (Unit → ResidueVector w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hFEquivNondeg := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hFSecond e2
  have hF : Uniform2 fun o (u : Unit) => F u o :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E' := fun o (u : Unit) => hFFirst u o) hFEquivNondeg
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hP n
  refine ⟨fun i o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionMap hb hF
  · have hrd : ∀ a, w.primePowerReduction P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.primePowerReduction, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.primePowerReduction P n (τ' • a) = reductionMap τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, lift2 (w.galoisConjugateBasis 1) (X o) =
        lift2 (w.galoisConjugateBasis 1) (F α o) + (m : ℤ) • ∑ j, ((hFFirst α o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j →
        evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F α o) τ' = w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 X o) := by
      intro o ho
      rw [hg, Setup2.galoisIntegerLift, ho, map_add, map_zsmul, residue_integerLift_eq_sum]
      simp only [evalBasisCoords, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F α o) τ' ≠ w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 X o))
        ≤ prob (fun o => lift2 (w.galoisConjugateBasis 1) (X o) ≠
            lift2 (w.galoisConjugateBasis 1) (F α o) + (m : ℤ) • ∑ j, ((hFFirst α o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q := hpr α
  · refine Indep.mono hFThird (fun ω ω' h => ?_) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end ZeroEstimates.Field.Quantitative2.GoodPointAssembly
