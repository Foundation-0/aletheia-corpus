/- Reading edition
Splits an abelian group as image times kernel of a surjective homomorphism and applies
this to a surjective modular reduction map from coefficient vectors to residues modulo a
prime power.
-/

module
public import P.AuxiliaryBounds.S.ShiftedHeightResidueRescaling
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.ModularSplitting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def prodKerEquivOfSurjective {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem apply_kernelSplitEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (prodKerEquivOfSurjective f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def basisReduction (w : Setup2 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n c₁ : ℕ) :
    ResidueVector w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.reduction_exists P hP (n + 1) (w.galoisConjugateBasis β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem modularAddHom_apply_eq_gatherAt (w : Setup2 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n c₁ : ℕ) [NeZero c₁]
    (x : ResidueVector w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    basisReduction w β hP n c₁ x = w.primePowerReduction P (n + 1) (lift2 (w.galoisConjugateBasis β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.prime_power_reduction_eq_of_mem hP]
  simp only [basisReduction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lift2, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem surjective_basis_reduction (w : Setup2 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (basisReduction w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := coordReduce (w.galoisConjugateBasis β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : coordReduce (w.galoisConjugateBasis β) (c₁ * (P : ℕ) ^ (n + 1)) (t - lift2 (w.galoisConjugateBasis β) x) = 0 := by
    have := map_sub (coordReduceHom (w.galoisConjugateBasis β) (c₁ * (P : ℕ) ^ (n + 1))) t (lift2 (w.galoisConjugateBasis β) x)
    rw [coordReduceHom_apply, coordReduceHom_apply, coordReduceHom_apply, coordReduce_integerLift] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((coordReduce_eq_zero_iff _ _ _).1 h0)
  have hQ : w.primePowerReduction P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.gatherAt_natCast hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.primePowerReduction P (n + 1) t = a := by
    rw [w.gatherAt_natCast hP, ZMod.natCast_zmod_val]
  have hd : w.primePowerReduction P (n + 1) (t - lift2 (w.galoisConjugateBasis β) x) = 0 := by
    rw [← hs, w.primePowerReduction_mul hP, hQ, mul_zero]
  rw [modularAddHom_apply_eq_gatherAt, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem exists_splitting_of_ker_le_range (w : Setup2 L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (liftMap3 : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ ResidueVector w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.primePowerReduction P (n + 1) (lift2 (w.galoisConjugateBasis β) (liftMap3 (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(basisReduction w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    prodKerEquivOfSurjective _ (surjective_basis_reduction w β hP n c₁), fun a r => ?_⟩
  rw [← modularAddHom_apply_eq_gatherAt w β hP n c₁]
  exact apply_kernelSplitEquiv _ _ a r

end ZeroEstimates.Field.Quantitative2.ModularSplitting
