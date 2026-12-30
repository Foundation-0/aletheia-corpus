import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcFoundations.JetTheory.Double (node)

namespace NormDefectOf

variable {X : Type*} [MetricSpace X] [HCone X]

theorem nrm_le_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := by
  unfold nrm
  linarith [dist_triangle x y 0]

theorem inner_le_norm_mul_norm₂ (x y : X) : ip x y ≤ nrm x * nrm y := by
  have h₁ := nrm_le_add_dist x y
  have h₂ := nrm_le_add_dist y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (nrm x - nrm y)) * (dist x y + (nrm x - nrm y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold ip
  nlinarith

end NormDefectOf

open NormDefectOf in
theorem normDefectOf : NormDefectOf := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he hv
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have htpos : (0 : ℝ) < t := by linarith [hR.big]
  have h3t : 3 / t ≤ 1 := by rw [div_le_one htpos]; linarith [hR.big]
  have h3t₀ : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := nrm_le_add_dist (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have hμpos : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (node _ v))) - lineDegree η l / (ν - 1) ≤
      nrm (hZ p (node _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (hv v).2.2.1).trans (inner_le_norm_mul_norm₂ _ _)
    rw [(hγ σ).1, mul_comm (nrm _)] at h
    exact le_of_mul_le_mul_left h hμpos
  have hnode : ∀ v, nrm (a v) - μ + dist (a v) (γ (node _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, hyq, -, ha⟩ := hv v
    obtain ⟨hγn, hγq, -⟩ := hγ (node _ v)
    have hqn := (hq (node _ v)).1
    have hyγ : dist (y v) (γ (node _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (node _ v)) (γ (node _ v)), dist_comm (q (node _ v)) (γ (node _ v))]
    have hay := nrm_le_add_dist (a v) (share v • y v)
    have haγ := dist_triangle (a v) (share v • y v) (γ (node _ v))
    unfold share at hay haγ ha
    split_ifs at hay haγ ha ⊢ with hv2
    · rw [one_smul] at hay haγ ha
      have hr := nrm_le_add_dist (y v) (q (node _ v))
      rw [hy, hqn] at hr
      rw [hy] at hay
      linarith
    · have hhalf := hH (γ (node _ v)) (y v) e ν (by linarith) (by linarith) (by rw [hγn]; linarith)
      rw [HCone.nrm_smul, hy] at hay
      rw [hy] at hhalf
      push_cast at hay hhalf
      linarith
  have hsum : ∑ v : Fin (halves t + 2), (nrm (a v) - μ + dist (a v) (γ (node _ v))) ≤
      2 * (2 * e + 2 * r₀) + halves t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => hnode v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, nrm (a v) - ∑ v, (μ - dist (a v) (γ (node _ v))) =
      ∑ v, (nrm (a v) - μ + dist (a v) (γ (node _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hloss : normLoss t η l ν e (2 * r₀) =
      lineDegree η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + halves t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold normLoss
    ring
  rw [hloss]
  linarith

end AbcNumberFields.E.LiftsS
