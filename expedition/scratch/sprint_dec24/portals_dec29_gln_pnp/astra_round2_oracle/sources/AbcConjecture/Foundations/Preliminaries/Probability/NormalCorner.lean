module

public import AbcConjecture.Foundations.Preliminaries.Probability.Quadrant
public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AbcFoundations
open HCone

theorem normalCorner_congr {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : normalCorner p q r a b = normalCorner p' q' r' a b := by
  have law : normalPair p q r = normalPair p' q' r' := by
    refine measure_ext_of_mgf₂ (allExp_normalPair _ _ _) (allExp_normalPair _ _ _) fun s _ t _ => ?_
    rw [mgf₂_normalPair, mgf₂_normalPair]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← normalPair_quadrant, law, normalPair_quadrant]

theorem integral_fst_sq_normalPair (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂normalPair p q r = p ^ 2 := by
  have h := integral_sub_sq_normalPair p 0 0
  rw [integral_normalPair _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integral_snd_sq_normalPair (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂normalPair p q r = q ^ 2 + r ^ 2 := by
  have h := integral_sub_sq_normalPair 0 q r
  rw [integral_normalPair _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem Fil.cov_of_normalCorner {L : Type*} [RkLat L] {x y : Fil L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = normalCorner p q r a b) :
    nrm x ^ 2 = p ^ 2 ∧ ip x y = p * q ∧ nrm y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : Fil.law2 x y = normalPair p q r :=
    Fil.jointLaw_unique _ _ fun a b => (normalPair_quadrant p q r a b).trans (h a b).symm
  have fst : nrm x ^ 2 = p ^ 2 := by
    rw [Fil.nrm_sq_eq, ← Fil.map_fst_jointLaw x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_fst_sq_normalPair]
  have snd : nrm y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [Fil.nrm_sq_eq, ← Fil.map_snd_jointLaw x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_snd_sq_normalPair]
  refine ⟨fst, ?_, snd⟩
  rw [ip, fst, snd, Fil.dist_sq, law, integral_sub_sq_normalPair]
  ring

end AbcFoundations
