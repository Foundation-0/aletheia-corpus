module

public import AbcConjecture.Foundations.WittJets.LevelOperators.WeightedLevels

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace AbcFoundations.WittJets.PlaneCurves
open HCone AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} (a b c : M.F)

theorem labelsAtZeroOneInfty_zero : labelsAtZeroOneInfty a b c (0 : Kb p) = a := ite_eq_left rfl
theorem labelsAtZeroOneInfty_one : labelsAtZeroOneInfty a b c (1 : Kb p) = b := by simp [labelsAtZeroOneInfty]
theorem labelsAtZeroOneInfty_infty : labelsAtZeroOneInfty a b c ∞ = c := by simp [labelsAtZeroOneInfty]
theorem forall_nodes3 {P : OnePoint (Kb p) → Prop} : (∀ v ∈ nodes3 p, P v) ↔ P (0 : Kb p) ∧ P (1 : Kb p) ∧ P ∞ := by
  simp only [nodes3, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev fib3 (s : OnePoint (Kb p)) : M.F := hInf p (nodes3 p) (labelsAtZeroOneInfty a b c) s

theorem threeNodeFiber_swap (s : Kb p) : fib3 b a c (1 - s : Kb p) = fib3 a b c s := by
  classical
  let γ : GL (Fin 2) (Kb p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : Kb p, γ • (t : OnePoint (Kb p)) = (1 - t : Kb p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : Kb p) : OnePoint (Kb p)) = (1 : Kb p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : Kb p) : OnePoint (Kb p)) = (0 : Kb p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (Kb p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (nodes3 p).image (γ • ·) = nodes3 p := by
    simp only [nodes3, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [fib3, fib3, ← strongFiber_mobius p _ (labelsAtZeroOneInfty a b c) s γ, nodes, fin]
  refine hInf_congr p _ _ _ _ (forall_nodes3.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_one]
  · rw [inv_smul_eq_iff.2 e₀.symm, labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_one]
  · rw [inv_smul_eq_iff.2 e.symm, labelsAtZeroOneInfty_infty, labelsAtZeroOneInfty_infty]

section Keep
variable {a b c} {N : Lvl M} (ha : N.Keeps a) (hb : N.Keeps b) (hc : N.Keeps c) (s : OnePoint (Kb p))
include ha hb hc
private theorem keeps_labelsAtZeroOneInfty : ∀ v ∈ nodes3 p, N.Keeps (labelsAtZeroOneInfty a b c v) :=
  forall_nodes3.2 ⟨by rwa [labelsAtZeroOneInfty_zero], by rwa [labelsAtZeroOneInfty_one], by rwa [labelsAtZeroOneInfty_infty]⟩
theorem keeps_threeNodeFiber : N.Keeps (fib3 a b c s) := hInf_keeps p _ _ s N.opp (keeps_labelsAtZeroOneInfty ha hb hc)
theorem threeNodeFiber_box₂ : fib3 a b (c ⊞₂ N.up) s = fib3 a b c s ⊞₂ N.up := by
  classical
  have keep := hInf_keep p _ _ s N.opp (keeps_labelsAtZeroOneInfty ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [nodes3]), one_smul] at keep
  refine (hInf_congr p _ _ _ _ (forall_nodes3.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_zero, ite_eq_right (OnePoint.coe_ne_infty _), HCone.zero_smul, box_zero]
  · rw [labelsAtZeroOneInfty_one, labelsAtZeroOneInfty_one, ite_eq_right (OnePoint.coe_ne_infty _), HCone.zero_smul, box_zero]
  · rw [labelsAtZeroOneInfty_infty, labelsAtZeroOneInfty_infty, ite_eq_left rfl, one_smul]
end Keep

theorem smul_threeNodeFiber {m : ℕ} {κ : ℝ} (X : ExactModuleSystem m M κ) (g : FinitaryGLZModPow p m) (s : OnePoint (Kb p)) :
    X.a g • fib3 a b c s = fib3 (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (hInf_hom p _ _ s (X.act.hom g) (X.act.lg g Unit)).symm.trans
    (hInf_congr p _ _ _ _ (forall_nodes3.2 ⟨?_, ?_, ?_⟩))
  · rw [labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_zero]; rfl
  · rw [labelsAtZeroOneInfty_one, labelsAtZeroOneInfty_one]; rfl
  · rw [labelsAtZeroOneInfty_infty, labelsAtZeroOneInfty_infty]; rfl

end AbcFoundations.WittJets.PlaneCurves
