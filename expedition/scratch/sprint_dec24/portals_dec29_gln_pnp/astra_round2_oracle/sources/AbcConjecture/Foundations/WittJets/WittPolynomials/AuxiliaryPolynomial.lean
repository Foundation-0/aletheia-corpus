module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialClass
public import AbcConjecture.Preliminaries.WittJets.AuxiliaryPolynomial
public import AbcConjecture.Preliminaries.WittJets.OrderEstimate
import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.GenericPoints

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

theorem exists_aux : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ PolynomialClass p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WittJetsTheory.exists_aux 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (AuxiliaryOrder.frame' (WittVector p K))
  obtain ⟨Q, rfl⟩ := AuxiliaryOrder.exists_rename hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_polynomialClass.2 ⟨fun i => mem_dLe.2 fun a ha => ?_, ?_⟩⟩
  ·
    have hup := hP.up 0 i
    rw [show AuxiliaryOrder.frame' (WittVector p K) 0 = 1 from rfl, WittJetsTheory.act_one, WittJetsTheory.ev_uni] at hup
    have hinj : Function.Injective fun v : Var (constDepth 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hup _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [AuxiliaryOrder.deg_towerIndicator_eq_weight_div, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he her
    refine mem_valGe.2 fun I a ha => ?_
    have h := AuxiliaryOrder.le_exponent hP v (Nat.not_dvd_of_pos_of_lt he (her.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [AuxiliaryOrder.deg_one_eq, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end AbcFoundations.WittJets.WittPolynomials
