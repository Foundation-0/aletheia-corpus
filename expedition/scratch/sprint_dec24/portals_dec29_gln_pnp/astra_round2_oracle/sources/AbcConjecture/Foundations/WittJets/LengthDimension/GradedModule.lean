module

public import AbcConjecture.Foundations.WittJets.LengthDimension.ConjugateTranslation
import AbcConjecture.Foundations.WittJets.LengthDimension.ModuleAction.DegreesCells

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_boxMonomials (j s : B → ℕ) :
    Fintype.card (BoxMonomials p j s) = {I : WittPolynomials.Mon (blockDepth₂ j) | ∀ β, WittPolynomials.tw p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_boxMonomials_pos (j s : B → ℕ) : 0 < Fintype.card (BoxMonomials p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittPolynomials.tw]⟩⟩

theorem exists_nonempty_gradedModule (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)) (w : Window M j c), Nonempty (WindowGradedModule w s η) := by
  obtain ⟨s, slow⟩ := exists_slow p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_boxMonomials j s, ← card_boxMonomials j fun β => s β + c * p ^ j β] at slow
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (BoxMonomials p j s) := Nat.cast_pos.2 (card_boxMonomials_pos j s)
  obtain ⟨C⟩ := exists_conj w s
  obtain ⟨Z⟩ : Nonempty (ModuleAction.Sheet C.𝕄 (Fintype.card (BoxMonomials p j s) : ℝ)⁻¹) :=
    ModuleAction.exists_sheet C.𝕄 (Fintype.card (BoxMonomials p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (card_boxMonomials_pos j s).ne'))
  obtain ⟨a, ha⟩ := ModuleAction.exists_induced C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.lift_inf, lift_top := Z.lift_top
            leLengthLift S := ?_, lengthLiftLe S := ?_, near₁ := ha.near₁ bound, near₂ := ha.near₂ bound, move := ha.move }⟩
  ·
    let incl : BoxMonomials p j s → BoxMonomials p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.le_length_lift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ lg S := ENNReal.toReal_nonneg
    refine (Z.length_lift_le (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 slow) nonneg

end AbcFoundations.WittJets.AutomorphicFormDictionary
