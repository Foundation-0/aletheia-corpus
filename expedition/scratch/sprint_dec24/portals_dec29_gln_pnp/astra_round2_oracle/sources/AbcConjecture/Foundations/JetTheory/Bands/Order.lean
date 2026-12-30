module

public import AbcConjecture.Foundations.JetTheory.Bands.Star
import AbcConjecture.Foundations.JetTheory.Bands.MemberOrder.Difference
import AbcConjecture.Foundations.JetTheory.Bands.MemberOrder.RationalNodeInequalities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard MemberOrder

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
namespace Member
def MemberDifferenceFunctional (A B Y : Member a) : ℝ :=
  -ip (Y.leg (1 : ZMod p)) (A.leg (0 : ZMod p) ⊞₂ B.leg OnePoint.infty)
variable {X Y Z L A B : Member a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem Compat.memberInner_nonneg (h : Compat X Y) : 0 ≤ ipL X Y := by
  have := (Y.leg_opp zero_ne_infty).ip_add_ip_nonpos (X.leg (1 : ZMod p))
  rw [inner_leg_leg_of_ne h zero_ne_one'.symm, inner_leg_leg_of_ne h infty_ne_one.symm] at this
  linarith
theorem MemberLe.memberInner_le_of_le (h : MemberLe X Y) (hX : Compat X Z) (hY : Compat Y Z) : ipL X Z ≤ ipL Y Z := by
  obtain ⟨W, hW⟩ := h
  have hWZ := hW.compat_of_isSum_right hX hY
  rw [hW.ipL hX hWZ]
  exact le_add_of_nonneg_right hWZ.memberInner_nonneg
theorem NW_eq_neg_inner_leg (A B Y : Member a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    MemberDifferenceFunctional A B Y = -ip (Y.leg u) (A.leg s ⊞₂ B.leg t) := by
  obtain ⟨g, hg⟩ := exists_move_three (a := a) zero_ne_infty zero_ne_one' infty_ne_one h₁ h₂ h₃
  rw [MemberDifferenceFunctional, ← inner_fil_fil_finitaryGL (a := a) g, fil_box, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem NW_swap (A B Y : Member a) : MemberDifferenceFunctional A B Y = MemberDifferenceFunctional B A Y := by
  rw [NW_eq_neg_inner_leg B A Y zero_ne_infty.symm infty_ne_one zero_ne_one', box_comm, MemberDifferenceFunctional]
theorem NW_eq_of_isSum {A' B' C : Member a} (hA : IsSum A C A') (hB : IsSum B C B') (hAB : Compat A B) (Y) :
    MemberDifferenceFunctional A' B' Y = MemberDifferenceFunctional A B Y := by
  rw [MemberDifferenceFunctional, hA.leg, hB.leg, Par.box_box_cancel (C.leg_opp zero_ne_infty) (par_leg hA.1 zero_ne_infty)
    (par_leg' hB.1 zero_ne_infty), MemberDifferenceFunctional]
theorem NW_smul_smul (s t : ℝ≥0) (A B Y : Member a) : MemberDifferenceFunctional (s • A) (s • B) (t • Y) = s * t * MemberDifferenceFunctional A B Y := by
  rw [MemberDifferenceFunctional, MemberDifferenceFunctional, leg_smul, leg_smul, leg_smul, ← smul_box, coneInner_smul_smul]
  ring
theorem NW_eq_half_ipL_of_isSum (h : IsSum B Z A) (hZ : Compat Z Y) : MemberDifferenceFunctional A B Y = ipL Z Y / 2 := by
  rw [MemberDifferenceFunctional, h.symm.leg, Par.cancel (B.leg_opp zero_ne_infty) (par_leg h.1.symm zero_ne_infty), coneInner_comm,
    inner_leg_leg_of_ne hZ zero_ne_one']
  ring
theorem NW_subadditive_left {A₁ A₂ B₁ B₂} (hA : IsSum A₁ A₂ A) (hB : IsSum B₁ B₂ B) (h₁₁ : Compat A₁ B₁)
    (h₁₂ : Compat A₁ B₂) (h₂₁ : Compat A₂ B₁) (h₂₂ : Compat A₂ B₂) (Y) :
    MemberDifferenceFunctional A B Y ≤ MemberDifferenceFunctional A₁ B₁ Y + MemberDifferenceFunctional A₂ B₂ Y := by
  have ne := zero_ne_infty (p := p)
  rw [MemberDifferenceFunctional, MemberDifferenceFunctional, MemberDifferenceFunctional, hA.leg, hB.leg, Par.box_box_comm (A₂.leg_opp ne) (B₂.leg_opp ne.symm) (par_leg hA.1 ne)
    (par_leg' h₂₁.symm ne) (par_leg' h₁₂ ne.symm) (par_leg hB.1 ne.symm) (par_leg' h₂₂ ne.symm)]
  linarith [coneInner_box_superadditive (Y.leg (1 : ZMod p)) (A₁.leg (0 : ZMod p) ⊞₂ B₁.leg OnePoint.infty)
    (A₂.leg (0 : ZMod p) ⊞₂ B₂.leg OnePoint.infty)]
theorem NW_subadditive_right {Y₁ Y₂} (h : IsSum Y₁ Y₂ Y) (A B) : MemberDifferenceFunctional A B Y ≤ MemberDifferenceFunctional A B Y₁ + MemberDifferenceFunctional A B Y₂ := by
  rw [MemberDifferenceFunctional, MemberDifferenceFunctional, MemberDifferenceFunctional, h.leg, coneInner_comm, coneInner_comm (Y₁.leg _), coneInner_comm (Y₂.leg _)]
  linarith [coneInner_box_superadditive (A.leg (0 : ZMod p) ⊞₂ B.leg OnePoint.infty) (Y₁.leg (1 : ZMod p)) (Y₂.leg (1 : ZMod p))]
theorem le_of_memberDifferenceFunctional_le (h : Compat X Z) (hN : MemberDifferenceFunctional Z X X ≤ (ipL Z X - ipL X X) / 2) : MemberLe X Z := by
  refine FreeLeg.le (fun s t u hst hsu => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact leg_box_leg_eq_of_le_memberInner h.symm hst hsu (NW_eq_neg_inner_leg Z X X hst hsu htu ▸ hN)
variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem IsUnstablePart.le {P : Member a} (h : IsUnstablePart X P) : MemberLe X P ∧ MemberLe P ((p : ℝ≥0) • X) := by
  refine ⟨le_of_memberDifferenceFunctional_le h.compat (upper_of_isP hM h zero_ne_infty _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [Member.smul_smul, mul_inv_cancel₀ hp, Member.one_smul]
  have hc : Compat ((p : ℝ≥0)⁻¹ • P) X := by simpa only [Member.one_smul] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (le_of_memberDifferenceFunctional_le hc (lower_of_isP hM (e.symm ▸ h) hc zero_ne_infty _)).smul p
end Member

end AbcFoundations.JetTheory
