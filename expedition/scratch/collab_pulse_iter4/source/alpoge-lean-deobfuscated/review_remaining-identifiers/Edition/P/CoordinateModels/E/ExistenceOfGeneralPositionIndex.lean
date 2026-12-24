/- Reading edition
Combines counting bounds on grid boxes with kernel mass estimates to find an index t in
the window from 2Δ to 3Δ whose leading coefficient space has nearly expected dimension and
small kernel part.
-/

module

public import P.CoordinateModels.K.KernelDimensionSmallBound
import P.CoordinateModels.G.GradedAveragingLayerBands
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem AffineWeightedSystem.leadingCoeffSpace_le_intStep (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ) {a : WittPolynomials.WittMultiIndex dep}
    (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤ size2 (S.leadingCoefficientSpace (t + a)) := by
  have e := dim_eq_endo_add_ker (S.h.μ (MvPolynomial.monomial a 1)) (S.leadingCoefficientSpace t)
  have h₁ := dim_mono ((S.mu_monomial_has_shift a).leadingCoefficientSpace t)
  have h₂ := dim_mono (inf_le_inf_left (S.leadingCoefficientSpace t) (S.mu_monomial_kernel_le_top_kernel h))
  linarith

namespace GradedAveraging
variable (S : AffineWeightedSystem dep)

private theorem dim_le_of_adjacent_graded_families {t t' : WittPolynomials.CoordIndex dep → ℕ}
    (ht : t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ gradedFamily (clippedFloor S) (3 * S.P.Δ) S.P.Δ) :
    size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤ size2 (S.leadingCoefficientSpace t') := by
  have hq β : (0 : ℝ) < clippedFloor S β := one_pos.trans_le (one_le_level_weight S β)
  simp only [quotient_mem_graded_family_iff (one_le_level_weight S), div_lt_iff₀ (hq _), le_div_iff₀ (hq _)] at ht ht'
  have hN : 4 * S.P.Δ ≤ S.sizeCeiling := by
    linarith [hundred_delta_le_N S, S.eight_le_delta, show S.P.N ≤ S.sizeCeiling from Nat.le_ceil _]
  have hle β : t β ≤ t' β := by
    exact_mod_cast (by linarith [(ht β).2, (ht' β).1] : (t β : ℝ) ≤ t' β)
  convert S.leadingCoeffSpace_le_intStep t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => ?_ using 3
  · funext β; simp [Nat.add_sub_cancel' (hle β)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply]
  refine (Nat.sub_le _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  push_cast
  nlinarith [(ht' β).2, hq β]

private theorem sum_dim_leadingCoeffSpace (a : ℝ) :
    ∑ t ∈ gradedFamily (clippedFloor S) a S.P.Δ, size2 (S.leadingCoefficientSpace t) = size2 (S.m.a.G.sub2 (layerBand S a)) := by
  simpa only [top_inf_eq] using (dim_inf_band_eq_sum (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem sum_dim_leadingCoeff_inf_kernel_le : ∑ t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ, size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤
    5 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  simp only [inf_comm (S.leadingCoefficientSpace _)]
  rw [← dim_inf_band_eq_sum S.kernel_graded_of_intertwining]
  refine le_trans (dim_mono (inf_le_inf_left _ (S.m.a.G.sub_mono_on_support fun d hd _ => ?_))) S.kernel
  intro β
  linarith [(relative_gain_bounds_of_mem_band hd β).2, hundred_delta_le_N S, S.eight_le_delta, show S.P.N ≤ S.sizeCeiling from Nat.le_ceil _]

private theorem card_graded_family_le {a : ℝ} (ha : 0 ≤ a) : (gradedFamily (clippedFloor S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale := by
  refine (card_box_le (one_le_level_weight S) ha (by linarith [S.eight_le_delta])).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (add_pow_le_of_small (by linarith [S.eight_le_delta]) zero_le_one
    S.ok.ε_pos.le (by linarith [S.ok.hundred_le_lam])
    (by linarith [hundred_card_eps_add_le_one S, card_mul_epsilon_nonneg S, S.ok.ε_pos])) S.degreeScale_pos.le

private theorem le_card_graded_family {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale ≤
      (gradedFamily (clippedFloor S) a S.P.Δ).card := by
  refine le_trans ?_ (le_card_box (one_le_level_weight S) ha (by linarith [S.eight_le_delta]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (one_sub_mul_pow_le_sub_pow _ (by linarith [S.eight_le_delta]) (by linarith [epsilon_le_one_div_hundred S])
    (by linarith [S.ok.hundred_le_lam])) S.degreeScale_pos.le

private theorem exists_good_leadingCoeffSpace {η : ℝ}
    (hη : η = (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε) :
    ∃ t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ,
      |size2 (S.leadingCoefficientSpace t) - S.P.r / S.degreeScale| ≤ 5 * η * (S.P.r / S.degreeScale) ∧
      size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤ 5 * η * (S.P.r / S.degreeScale) := by
  have hΔ : 0 < S.P.Δ := by linarith [S.eight_le_delta]
  have hV := mul_pos (pow_pos hΔ (Fintype.card (WittPolynomials.CoordIndex dep))) S.degreeScale_pos
  have hVr : S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale * (S.P.r / S.degreeScale) =
      S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) := by field_simp [S.degreeScale_pos.ne']
  have := hundred_card_eps_add_le_one S
  have := card_mul_epsilon_nonneg S
  have hε := S.ok.ε_pos
  subst hη
  refine exists_close_with_small_error hV (div_pos S.ok.r_pos S.degreeScale_pos) (by positivity) (by linarith) hε
    (by linarith) (fun _ => dim_nonneg _) (Finset.card_pos.1 ?_) ((card_graded_family_le S (by linarith)).trans ?_)
    ((le_card_graded_family S (by linarith)).trans' ?_) ?_ ?_ ?_ fun _ ht _ ht' => dim_le_of_adjacent_graded_families S ht ht'
  · exact_mod_cast (mul_pos (mul_pos (by linarith) (pow_pos hΔ _)) S.degreeScale_pos).trans_le
      (le_card_graded_family S (a := 2 * S.P.Δ) (by linarith))
  all_goals try rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hV.le
  all_goals rw [hVr]
  · rw [sum_dim_leadingCoeffSpace]; exact le_dim_band le_rfl (by linarith [hundred_delta_le_N S])
  · rw [sum_dim_leadingCoeffSpace]; exact dim_band_le (by linarith) (by linarith [hundred_delta_le_N S])
  · exact (sum_dim_leadingCoeff_inf_kernel_le S).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (mul_pos S.ok.r_pos (pow_pos hΔ _)).le)
end GradedAveraging

theorem exists_restricted_action (dep : ι → ℕ) : UniformForSmallEpsilon dep fun S C => ∃ t, S.GeneralPosition2 t C := by
  refine ⟨5 * (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1), 1, by positivity, one_pos,
    fun S _ => ?_⟩
  obtain ⟨t, ht, hm, hk⟩ := GradedAveraging.exists_good_leadingCoeffSpace S rfl
  rw [GradedAveraging.quotient_mem_graded_family_iff (GradedAveraging.one_le_level_weight S)] at ht
  have hP := S.degreeScale_pos
  rw [← mul_div_assoc, le_div_iff₀ hP] at hm hk
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, by linarith⟩
  rw [show S.degreeScale * size2 (S.leadingCoefficientSpace t) - S.P.r = (size2 (S.leadingCoefficientSpace t) - S.P.r / S.degreeScale) * S.degreeScale by
    field_simp [hP.ne'], abs_mul, abs_of_pos hP]
  linarith

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
