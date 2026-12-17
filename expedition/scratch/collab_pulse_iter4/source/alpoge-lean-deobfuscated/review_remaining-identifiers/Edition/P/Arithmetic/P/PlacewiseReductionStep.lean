/- Reading edition
Shows the place bound equal to one is inherited by smaller arguments and that valuation
constraints on an element and its inverse are incompatible, assembling a placewise
reduction step.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
import P.Arithmetic.R.RationalPlacesFactsProof
import P.Arithmetic.P.PairHeightTransferPreliminaries
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2 val_eq_phi_of_mem23 val_mul_of_mem)

namespace PlacewiseReduction

theorem bound_eq_one_antitone {F : Type} [Field F] [NumberField F] (w : IndexSet F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (factorialPNat c) = 1) : w.bound (factorialPNat a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorialPNat c = factorialPNat a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (product_formula_properties_hold F).2.1 w
  rw [he, (hl (factorialPNat a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (factorialPNat a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem23 z z.A.one_mem]
  exact map_one z.φ

theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem23 z z.A.zero_mem]
  exact map_zero z.φ

theorem false_of_valuation_inv_lt {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : O.valuation x ≤ 1) (h2 : O.valuation x⁻¹ < 1) : False := by
  have h := (mul_le_of_le_one_left' h1 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ (h.trans_lt h2)

end PlacewiseReduction

open PlacewiseReduction in
theorem placewise_reduction : PlacewiseReduction := by
  classical
  intro G G' hLift hL hC hCount E g F _ _ z w hcard hz hw
  have hG := hLift.1
  set g₀ := G g
  have hgLeBase : g ≤ g₀ := hG.le_growth_iterate 1 g
  have hgBaseLe : g₀ ≤ G' g := hLift.le (i := 1) le_rfl (by norm_num)
  have hτ : Fintype.card E.τ ≤ g₀ := hcard.trans hgLeBase
  obtain ⟨hCFst, hSc⟩ := hC E g₀ hτ
  let S : Set E.K := {f | AlgOfSize2 g₀ E.y f}
  have : Fintype S := hCFst.fintype
  have hCardLe : Fintype.card S ≤ G g₀ := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  set g₁ := G^[2] g
  have hGBaseLe : G g₀ ≤ g₁ := le_rfl
  have hgBaseLeNext : g₀ ≤ g₁ := hG.le_growth_iterate 1 g₀
  have hNextLe : g₁ ≤ G' g := hLift.le (i := 2) le_rfl (by norm_num)
  have hGNextLe : G g₁ ≤ G' g := hLift.le (i := 3) (Function.iterate_succ_apply' G 2 g).ge (by norm_num)
  let α := {f : S // w (z.val f) ≤ 1}
  let β := {f : S // w (z.val f) < 1}
  let a : α → E.K := fun f => f.1.1
  let b : β → E.K := fun f => f.1.1
  have hFa : E.StructuralData g₁ a :=
    ⟨hτ.trans hgBaseLeNext, (Fintype.card_subtype_le _).trans (hCardLe.trans hGBaseLe), fun f => alg_of_size_mono2 hgBaseLeNext f.1.2⟩
  have hGraded : E.StructuralData g₁ b :=
    ⟨hτ.trans hgBaseLeNext, (Fintype.card_subtype_le _).trans (hCardLe.trans hGBaseLe), fun f => alg_of_size_mono2 hgBaseLeNext f.1.2⟩
  have hgen : ContainsAlgebraicElementsOfSize (G g₁) E.y z := fun f hf => hz f (alg_of_size_mono2 hGNextLe hf)
  have hw₁ : IndexSet.bound (.inr w) (factorialPNat g₁) = 1 := bound_eq_one_antitone _ hNextLe hw
  have hw₂ : IndexSet.bound (.inr w) (factorialPNat (G g₁)) = 1 := bound_eq_one_antitone _ hGNextLe hw
  obtain ⟨O, hContains, hValLtOne⟩ : ∃ O : ValuationSubring E.K, ContainsCoords O a ∧ ∀ j, O.valuation (b j) < 1 := by
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj⟩ := hCount E g₁ α β a b hFa hGraded hno F z (.inr w) hgen fun i => by
      rw [hw₁]
      exact i.2
    rw [hw₂, one_mul] at hj
    exact not_lt.mpr hj j.2
  refine ⟨O, hContains.1, fun x hx => ?_⟩
  have hx₀ : AlgOfSize2 g₀ E.y x := alg_of_size_mono2 hgLeBase hx
  have hxi : AlgOfSize2 g₀ E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x (alg_of_size_mono2 hgBaseLe hx₀)
  have hInvMem : x⁻¹ ∈ z.A := hz _ (alg_of_size_mono2 hgBaseLe hxi)
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← val_mul_of_mem z hxA hInvMem, mul_inv_cancel₀ h0, val_one2]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have hValZero : w (z.val 0) = 0 := by rw [val_zero2, map_zero]
  have hMemOfLe : w (z.val x) ≤ 1 → x ∈ O := fun h => hContains.2 ⟨⟨x, hx₀⟩, h⟩
  have hValLtOfLt : w (z.val x) < 1 → O.valuation x < 1 := fun h => hValLtOne ⟨⟨x, hx₀⟩, h⟩
  have hInvMemOfLe : w (z.val x⁻¹) ≤ 1 → x⁻¹ ∈ O := fun h => hContains.2 ⟨⟨x⁻¹, hxi⟩, h⟩
  have hInvValLt : w (z.val x⁻¹) < 1 → O.valuation x⁻¹ < 1 := fun h => hValLtOne ⟨⟨x⁻¹, hxi⟩, h⟩
  refine ⟨⟨fun hxO => ?_, hMemOfLe⟩, ⟨fun hxLt => ?_, hValLtOfLt⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hValZero] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact false_of_valuation_inv_lt O h0 ((O.valuation_le_one_iff x).mpr hxO) (hInvValLt hlt)
  · by_contra hNegOne2
    push_neg at hNegOne2
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hValZero] at hNegOne2
      exact absurd hNegOne2 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ hNegOne2
    exact false_of_valuation_inv_lt O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr (hInvMemOfLe hle)) (by rwa [inv_inv])

end ArithmeticCore.ProofSteps
