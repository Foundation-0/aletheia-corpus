module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.RootMeanSquare
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizingCurve
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

theorem nrm_box_le {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by
  simpa [nrm] using dist_box x y 0 0

theorem nrm_le_add {X : Type*} [MetricSpace X] [HCone X] (x y : X) : nrm x ≤ dist x y + nrm y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {hM : M.mass = 1} {L : CurveLat M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : Fil L.S}

abbrev gap (L : CurveLat M hM) (ν : ι → K) (z : ι → M.F) (ξ : Fil L.S) : ℝ :=
  rootMeanSquare fun i => dist (z i) (L.evF (ν i) ξ)

omit [Nonempty ι] in
theorem energy_eq_gap_sq_add_degree (z : ι → M.F) (ξ : Fil L.S) : L.PenalizedMeanSquareDistance ν ϑ z ξ = gap L ν z ξ ^ 2 / 2 + ϑ * (L.dgF ξ).toReal := by
  rw [rootMeanSquare_sq, CurveLat.PenalizedMeanSquareDistance]

theorem min_le (h : L.IsMin ν ϑ z ξ) (hϑ : 0 ≤ ϑ) (hz : ∀ i, nrm (z i) ≤ m) :
    gap L ν z ξ ≤ m ∧ ϑ * (L.dgF ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (nrm_nonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, nrm (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (nrm_nonneg _) (hz i) 2
  have en := h.penalizedMeanSquareDistance_le
  rw [energy_eq_gap_sq_add_degree] at en
  have dg : 0 ≤ ϑ * (L.dgF ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (gap L ν z ξ)]⟩

theorem min_nrm_le (h : L.IsMin ν ϑ z ξ) (hϑ : 0 ≤ ϑ) (hz : ∀ i, nrm (z i) ≤ m) : nrm ξ ≤ m := by
  have hm : 0 ≤ m := (nrm_nonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, ip (z i) (L.evF (ν i) ξ)) ≤ m * nrm ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (abs_coneInner_le _ _).trans <| by
      rw [L.norm_evalFil]
      exact mul_le_mul_of_nonneg_right (hz i) (nrm_nonneg _)
  have self := h.meanInnerSubDegree_self
  have dg : 0 ≤ ϑ * (L.dgF ξ).toReal := by positivity
  rw [CurveLat.MeanInnerSubDegree] at self
  nlinarith [nrm_nonneg ξ]

theorem rootMeanSquare_dist_fiber_box_le (hν : Spread ν π) (hR : 0 ≤ R) (hξ : InRange ξ R) (hζ : InRange ζ R) (h₁ : L.dgF ξ ≠ ∞)
    (h₂ : L.dgF ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.dgF ξ).toReal + (L.dgF ζ).toReal))) ≤ ε ^ 2) :
    rootMeanSquare (fun i => dist (L.evF (ν i) (ξ ⊞₂ ζ)) (L.evF (ν i) ξ ⊞₂ L.evF (ν i) ζ)) ≤ ε := by
  refine rootMeanSquare_le hε₀ ((Finset.expect_le_expect fun i _ => L.dist_evalFil_box_sq_le (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.drop_mean hν hR hξ hζ h₁ h₂]

theorem degree_box_ne_top_and_le (hξ : InRange ξ R) (hζ : InRange ζ R) (h₁ : L.dgF ξ ≠ ∞) (h₂ : L.dgF ζ ≠ ∞) :
    L.dgF (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.dgF (ξ ⊞₂ ζ)).toReal ≤ (L.dgF ξ).toReal + (L.dgF ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.degreeFil_box_le hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.degreeFil_box_le hξ hζ)

theorem above {x : ι → M.F} {χ ξ₀ : Fil L.S} {β : ℝ} (hν : Spread ν π) (hϑ : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, nrm (z i) ≤ m) (hχ : InRange χ R) (fin : L.dgF χ ≠ ∞) (hx : ∀ i, dist (x i) (L.evF (ν i) χ) ≤ β)
    (h₀ : L.IsMin ν ϑ z ξ₀) (hξ₀ : InRange ξ₀ R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.dgF χ).toReal + (L.dgF ξ₀).toReal))) ≤ ε ^ 2) :
    L.PenalizedMeanSquareDistance ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ ξ₀) ≤
      L.PenalizedMeanSquareDistance ν ϑ z ξ₀ + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.dgF χ).toReal := by
  have tri : gap L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ ξ₀) ≤ gap L ν z ξ₀ + (β + ε) := by
    refine (rootMeanSquare_le_add hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (rootMeanSquare_dist_fiber_box_le hν hR hχ hξ₀ fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.evF (ν i) (χ ⊞₂ ξ₀)) (L.evF (ν i) χ ⊞₂ L.evF (ν i) ξ₀),
      dist_box (x i) (z i) (L.evF (ν i) χ) (L.evF (ν i) ξ₀), hx i]
  have sq := pow_le_pow_left₀ (rootMeanSquare_nonneg _) tri 2
  have cross := mul_le_mul_of_nonneg_right (min_le h₀ hϑ hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (degree_box_ne_top_and_le hχ hξ₀ fin h₀.1).2 hϑ
  rw [energy_eq_gap_sq_add_degree, energy_eq_gap_sq_add_degree]
  linarith

theorem fibre_box {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ ξ₀ : Fil L.S} {β : ℝ} (hν : Spread ν π) (hR : 0 ≤ R)
    (hχ : InRange χ R) (fin : L.dgF χ ≠ ∞) (hξ₀ : InRange ξ₀ R) (fin₀ : L.dgF ξ₀ ≠ ∞) (hm : nrm ξ₀ ≤ m)
    (hx : ∀ i, dist (L.evF (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.evF c₀ χ) x₀ ≤ β)
    (orth : ∀ i, ip (L.evF (ν i) ξ₀) (x i) = 0) (orth₀ : ip (L.evF c₀ ξ₀) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.dgF χ).toReal + (L.dgF ξ₀).toReal))) ≤ ε ^ 2) :
    dist (L.evF c₀ (χ ⊞₂ ξ₀)) (L.evF c₀ χ ⊞₂ L.evF c₀ ξ₀) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.evF c χ) y ≤ β → ip (L.evF c ξ₀) y = 0 →
      |ip (L.evF c χ) (L.evF c ξ₀)| ≤ m * β := fun c y hy h0 => by
    have := abs_coneInner_sub_le (L.evF c ξ₀) (L.evF c χ) y
    rw [h0, sub_zero, coneInner_comm, L.norm_evalFil] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((nrm_nonneg _).trans hm))
  have drop := L.drop_mean hν hR hχ hξ₀ fin fin₀
  have low : -(m * β) - ip χ ξ₀ ≤ 𝔼 i, (ip (L.evF (ν i) χ) (L.evF (ν i) ξ₀) - ip χ ξ₀) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (orth i))).1]
  linarith [L.dist_evalFil_box_sq_le c₀ χ ξ₀, (abs_le.1 (small _ _ hx₀ orth₀)).2]

end AbcFoundations.JetTheory.MinimizerSplitting
