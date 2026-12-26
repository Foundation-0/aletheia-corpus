/- Reading edition
Restates the existence of a prime threshold beyond which local core and integrality
properties hold, now with an explicit complexity bound on the threshold in terms of the
inputs.
-/

import P.PureShimura.C.CoreDiagonalScalingSetup
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.A.AutomorphismDecompositionHolds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusLiftNormalForm
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open SecondAuxIndex (AdmissibleRing IsUniformizer2)
open LatticeModel (TorsionApproximation Lift hCofWeight)
open FrobeniusChartsAndTransfer (pIdeal tailComplementSum PeriodData frobeniusFixedGroup diagScale)
variable {n l p N : ℕ} {H : WeightedLieData n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem exists_explicit_prime_threshold (fiberWitnesses : LatticeModel.boundedFiberWitnesses) (s : LatticeModel.TaggedSlotIndex) (c₁ : ℕ) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition s).conj2 (PureShimuraBounds2.Y.Condition c₁)) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ p (e : LatticeModel.Loc p), e.toTaggedSlotIndex = s → c < p → c₁ < p ∧ p.Prime ∧ TorsionApproximation p e.W ∧
    (pIdeal p e.W).IsMaximal ∧ Lift p e.frobeniusOnValuationRing ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.frobeniusOnValuationRing ∧ ∃ c₀, HasFiniteCosetRepresentatives e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → IsGoodRing e.H R ∧ AdmissibleRing e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.exists_good_ring_bound
  obtain ⟨b, -, hb⟩ := automorphism_decomp_holds _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := fiberWitnesses.2 p e
  have hB : HasFiniteCosetRepresentatives e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → IsGoodRing e.H R ∧ AdmissibleRing e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (isUnit_factorial_of_lt_prime2 hp u (by omega)), isUnit_factorial_of_lt_prime2 hp u (by omega)⟩
  have M : (pIdeal p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [pIdeal, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := SecondAuxIndex.isUniformizer_of_dvr d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have hComapSubring := q (e.W.comap c).toSubring fun u => nu2 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, core_of_finite_coset_representatives (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) hComapSubring.2.1 hComapSubring.2.2 hB hμ hp, b, hB, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end PureShimura2.FrobeniusLiftNormalForm
