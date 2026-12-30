import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix

theorem firstMomentsSpanImplication_holds : FirstMomentsSpanImplication := by
  intro hb hd g v hv hy
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨hth, hrest⟩ := hb g
  let w : (NN g → ℚ) → (Fin g → ℂ) := fun y => thetaFirstMoment (sym v) fun i => (y i : ℂ)
  by_cases hs : Submodule.span ℂ (Set.range w) = ⊤
  · obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range w)
    let B : Module.Basis b ℂ (Fin g → ℂ) := Module.Basis.mk hli (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan, hs])
    let e : b ≃ Fin g := B.indexEquiv (Pi.basisFun ℂ (Fin g))
    have hmem : ∀ a : Fin g, ∃ y, w y = (e.symm a : Fin g → ℂ) := fun a => hbs (e.symm a).2
    choose y hyw using hmem
    refine ⟨y, ?_⟩
    have hcols : LinearIndependent ℂ (of fun j a => w (y a) j).col := by
      have : (of fun j a => w (y a) j).col = fun a => ((e.symm a : b) : Fin g → ℂ) := by
        funext a j
        simp [Matrix.col_apply, hyw]
      rw [this]
      exact hli.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero
  · exfalso
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    have han : AnalyticOnNhd ℂ (fun y : NN g → ℂ => f (thetaFirstMoment (sym v) y)) Set.univ := by
      intro y _
      have hw : AnalyticAt ℂ (fun y : NN g → ℂ => thetaFirstMoment (sym v) y) y := by
        refine analyticAt_pi_iff.2 fun j => ?_
        exact ((hrest v hv y).2.1 j).comp (AnalyticAt.prod analyticAt_const analyticAt_id)
      exact (LinearMap.toContinuousLinearMap f).analyticAt _ |>.comp hw
    have hzero := hd (NN g) _ han fun y => by
      exact hf (Submodule.subset_span ⟨y, rfl⟩)
    obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := by
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hf0
      exact ⟨t, ht⟩
    let y₁ : NN g → ℂ := fun i => (y₀ i : ℂ)
    obtain ⟨κ, hκ, hshift⟩ := (hrest v hv y₁).2.2.2 t
    have h1 := hzero (y₁ + fromRows (sym v) (1 : Pt g) *ᵥ t)
    have h2 := hzero y₁
    rw [hshift, map_smul, map_sub, map_smul, h2] at h1
    have hθ : thC (sym v) y₁ ≠ 0 := by rw [← hth]; exact hy₀
    simp only [smul_eq_mul, zero_sub, mul_neg, neg_eq_zero] at h1
    exact mul_ne_zero hκ (mul_ne_zero hθ ht) h1

end SiegelZilberPink.AxSchanuelOnArc
