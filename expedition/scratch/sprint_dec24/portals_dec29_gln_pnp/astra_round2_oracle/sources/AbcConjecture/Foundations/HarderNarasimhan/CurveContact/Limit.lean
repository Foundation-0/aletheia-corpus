module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveContact.Steps

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ValLat
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace CurveContact

theorem le_of_curves {F G : CurveFiltration Λ M → CurveFiltration Λ M → ℝ} (hF : Continuous fun p : CurveFiltration Λ M × CurveFiltration Λ M => F p.1 p.2)
    (hG : Continuous fun p : CurveFiltration Λ M × CurveFiltration Λ M => G p.1 p.2)
    (h : ∀ f (c c' : Curve M), F (c.toStrongCurve Λ f) (c'.toStrongCurve Λ f) ≤ G (c.toStrongCurve Λ f) (c'.toStrongCurve Λ f)) (ξ η : CurveFiltration Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', near, near'⟩ := CurveFiltration.exists_curve ξ η (half_pos hε) 0
  exact ⟨(c.toStrongCurve Λ f, c'.toStrongCurve Λ f), h f c c', (max_le near near').trans_lt (half_lt_self hε)⟩

theorem le_of_curve {F G : CurveFiltration Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : Curve M), F (c.toStrongCurve Λ f) ≤ G (c.toStrongCurve Λ f)) (ξ : CurveFiltration Λ M) : F ξ ≤ G ξ :=
  le_of_curves (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : CurveFiltration Λ M) (s : OnePoint K) (z z' : M.F)

theorem con_zero_left : CurveFiltration.con s (0 : M.F) ξ = 0 := by simp [CurveFiltration.con, Fil.choquet, Cv.con_zero]

theorem con_lip_right : CurveFiltration.con s z ξ - CurveFiltration.con s z η ≤ nrm z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, CurveFiltration.con s (z.clip A) ξ - CurveFiltration.con s (z.clip A) η ≤ dist (z.clip A) 0 * dist ξ η := fun A =>
    le_of_curves (F := fun ξ η => CurveFiltration.con s (z.clip A) ξ - CurveFiltration.con s (z.clip A) η)
      (G := fun ξ η => dist (z.clip A) 0 * dist ξ η)
      (((continuous_contact_clip s z A).comp continuous_fst).sub ((continuous_contact_clip s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [con_zero_left, sub_zero] using fin_quad c c' f s (z.clip A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((tendsto_curveFiltration_contact_clip ξ s z).sub (tendsto_curveFiltration_contact_clip η s z))
    ((z.tendsto_clip.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_con : Continuous (CurveFiltration.con s z : CurveFiltration Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (nrm z) fun ξ η => sub_le_iff_le_add'.1 (con_lip_right ξ η s z)).continuous

theorem continuous_fib : Continuous fun ξ : CurveFiltration Λ M => ξ.fib s :=
  (LipschitzWith.mk_one fun ξ η => CurveFiltration.dist_fib_le ξ η s).continuous

end CurveContact
end HarderNarasimhan
end AbcFoundations
