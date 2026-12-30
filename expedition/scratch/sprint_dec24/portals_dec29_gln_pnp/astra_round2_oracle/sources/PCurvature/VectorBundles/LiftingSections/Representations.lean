import PCurvature.DifferentialEquations.Charts

namespace PCurvatureTheory.Lift
open Complex Filter Topology

variable {P : Finset ℂ} {e : ℕ} {G H V W α : Type*} [Monoid G] [Monoid H]

theorem isRep_of_eval [MulAction G V] [FaithfulSMul G V] [MulAction H W] {N : Cochain P G} {M : α → Cochain P H} (hM : ∀ a, IsRep e (M a))
    (ev : V → α → W) (inj : ev.Injective) (h : ∀ i j v a, ev (N i j • v) a = M a i j • ev v a) : IsRep e N := by
  have ext {g g' : G} (h : ∀ v a, ev (g • v) a = ev (g' • v) a) : g = g' := eq_of_smul_eq_smul fun v => inj (funext (h v))
  have word (γ v a) : ev (holonomy N γ • v) a = holonomy (M a) γ • ev v a := by induction γ <;> simp [mul_smul, *]
  have pow (γ v a) (k : ℕ) : ev (holonomy N γ ^ k • v) a = holonomy (M a) γ ^ k • ev v a := by induction k <;> simp [pow_succ', mul_smul, *]
  refine ⟨⟨fun i => ext fun v a => ?_, fun hi hj hk => ext fun v a => ?_⟩, fun c => ext fun v a => ?_⟩
  · simp [h, (hM a).refl]
  · simp [h, mul_smul, ← (hM a).trans hi hj hk]
  · simp [pow, (hM a).turn]

end PCurvatureTheory.Lift
