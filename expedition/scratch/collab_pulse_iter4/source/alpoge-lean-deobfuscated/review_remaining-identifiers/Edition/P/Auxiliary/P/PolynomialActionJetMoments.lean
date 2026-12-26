/- Reading edition
Computes first moments of shiftedJetFiltration and jets. Over infinite K with invertible
g, k ≥ 2, adapted D, and nonzero ξ ≥ k - 2, proves the jet box identity, bounds
genericInner / ξ by localPairing, and lower-bounds localPairing when M.mass2 = 1.
-/

module

public import P.Auxiliary.S.SupportFiltrationTransformations
import P.Auxiliary.H.HasseDerivativeJetBounds
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem firstMoment_sum {J : Type} [Fintype J] (x : J → M.F) : (coordinateFiltration x).firstMoment = ∑ j, (x j).firstMoment := by
  have one : coordinateFiltration (fun _ : J => (Filtration2.const 1 : M.F)) = Filtration2.const 1 := Filtration2.ext (funext fun a => by
    change productSub (fun _ => (Filtration2.const 1 : M.F).step a) = _
    simp only [Filtration2.step_const]
    split_ifs
    exacts [productSub_top, productSub_bot])
  simpa only [one, Filtration2.inner_const_left, one_mul] using inner_coordinateFiltration (fun _ => Filtration2.const 1) x

theorem mass_sub_fin (q : ℕ) : mass2 (M.Sub (Fin q)) = q * M.mass2 :=
  (FiniteRankModel.dim_top (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem firstMoment_shiftedJet (z : M.F) (q : ℕ) : (shiftedJetFiltration z q).firstMoment = (shiftedJetFiltration (0 : M.F) q).firstMoment + q * z.firstMoment := by
  simp only [shiftedJetFiltration, firstMoment_sum, Filtration2.firstMoment_translate, Filtration2.first_moment_eq_zero2, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem shiftedJetFiltration_step (z : M.F) (q : ℕ) (a : ℝ) : (shiftedJetFiltration z q).step a = productSub fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem shiftedJet_translate (z : M.F) (c : ℝ) (q : ℕ) : shiftedJetFiltration (z.translate2 c) q = (shiftedJetFiltration z q).translate2 c :=
  Filtration2.ext (funext fun a => by simp only [shiftedJetFiltration_step, Filtration2.step_translate, sub_right_comm])

theorem smul_translate2 {L : Type*} [CompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) (c : ℝ) :
    t • x.translate2 c = (t • x).translate2 (t * c) := Filtration2.ext (funext fun a => by
  rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero ht, Filtration2.smul_step_of_ne_zero ht, Filtration2.step_translate, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem firstMoment_jets (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.jets g hg q).firstMoment = q * (c.eval2 p).firstMoment := by
  rw [Filtration2.firstMoment_eq_integral_val_step, Filtration2.firstMoment_eq_integral_val_step, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.jets g hg q).step a) = q * (c.step a).growthRate := (c.step a).val_jet hg q
  have h₂ : val ((c.eval2 p).step a) = (c.step a).growthRate := (c.step a).dim_eval_eq_growthRate hp
  simp only [h₁, h₂, mass_sub_fin, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem tail_mem_jets_of_zero_prefix (𝔟 : SaturatedFamily M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.jets g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.jets g m).1 := by
  rw [← 𝔟.comap_X_pow_jets hg m n, SubmoduleModel.Sub.mem_comap2]
  convert hy using 1
  funext r
  simp only [matrixAction_apply, multMatrix, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : Data2 M k) (hk : 2 ≤ k) (hoff : D.IsAdapted (firstRowKernelVector g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem shiftedJet_zero_add_jets (q : ℕ) : shiftedJetFiltration (0 : M.F) q ⊞₂ ξ⁻¹ • D.supportFiltration.jets g hg q = shiftedJetFiltration (ξ⁻¹ • D.supportFiltration.eval2 (firstRowKernelVector g)) q := by
  refine Filtration2.box_eq_of_step_and_firstMoment_le (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [Filtration2.smul_step_of_ne_zero (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (mem_productSub_iff (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [Filtration2.zero_step, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (mem_productSub_iff (fun i : Fin q => (ξ⁻¹ • D.supportFiltration.eval2 (firstRowKernelVector g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := jets_step_le_kernel D hk hg hoff _ m (tail_mem_jets_of_zero_prefix hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (mem_productSub_iff _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [Filtration2.smul_step_of_ne_zero (inv_ne_zero h0)]
    refine (D.supportFiltration.eval2 (firstRowKernelVector g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [firstMoment_shiftedJet, Filtration2.firstMoment_smul, Filtration2.firstMoment_smul, firstMoment_jets hg _ hoff.1, mul_left_comm]

theorem gram_jets_div_le (q : ℕ) (y : Filtration2 (M.Sub (Fin q))) : pairing2 (D.supportFiltration.jets g hg q) y / ξ ≤
    pairing2 (shiftedJetFiltration (ξ⁻¹ • D.supportFiltration.eval2 (firstRowKernelVector g)) q) y - pairing2 (shiftedJetFiltration (0 : M.F) q) y := by
  have := inner_add_le_inner_box y (shiftedJetFiltration (0 : M.F) q) (ξ⁻¹ • D.supportFiltration.jets g hg q)
  rw [shiftedJet_zero_add_jets hg D hk hoff hξ h0, inner_smul_right2, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [inner_comm _ y]
  linarith

include hg in
theorem genericInner_div_le_localPairing (c : SaturatedFiltration M) : D.supportFiltration.genericInner c / ξ ≤ c.localPairing g (ξ⁻¹ • D.supportFiltration.eval2 (firstRowKernelVector g)) := by
  refine ge_of_tendsto (c.tendsto_localPairing hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.supportFiltration.mul_generic_inner_le_jet_gram hg c q) ξ.coe_nonneg).trans (gram_jets_div_le hg D hk hoff hξ h0 q _)

include hg in
theorem localPairing_lower_bound (hM : M.mass2 = 1) (z : M.F) :
    norm2 (D.supportFiltration.eval2 (firstRowKernelVector g)).centerByFirstMoment ^ 2 / ξ - dist z.centerByFirstMoment (ξ⁻¹ • (D.supportFiltration.eval2 (firstRowKernelVector g)).centerByFirstMoment) * norm2 (D.supportFiltration.eval2 (firstRowKernelVector g)).centerByFirstMoment
      + z.firstMoment * (D.supportFiltration.eval2 (firstRowKernelVector g)).firstMoment ≤ D.supportFiltration.localPairing g z := by
  refine ge_of_tendsto (D.supportFiltration.tendsto_localPairing hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := gram_jets_div_le hg D hk hoff hξ h0 q ((D.supportFiltration.jets g hg q).translate2 (-(D.supportFiltration.eval2 (firstRowKernelVector g)).firstMoment))
  have hJetsMean := firstMoment_jets hg D.supportFiltration hoff.1 q
  have hJetNormSq := D.supportFiltration.jet_norm_sq_eq_mul_generic_self hg q
  rw [D.supportFiltration.generic_self_eq_fiber_norm_sq hoff.1] at hJetNormSq
  set h := D.supportFiltration.eval2 (firstRowKernelVector g)
  set H := D.supportFiltration.jets g hg q
  have m0 : (H.translate2 (-h.firstMoment)).firstMoment = 0 := by rw [Filtration2.firstMoment_translate, hJetsMean, mass_sub_fin, hM]; ring
  have hGramTranslate : pairing2 H (H.translate2 (-h.firstMoment)) = q * norm2 h.centerByFirstMoment ^ 2 := by
    rw [Filtration2.inner_translate_right, inner_self, hJetNormSq, hJetsMean, Filtration2.normOf_centerByFirstMoment_sq (L := M.Sub Unit) hM]; ring
  have n0 : norm2 (H.translate2 (-h.firstMoment)) ^ 2 = q * norm2 h.centerByFirstMoment ^ 2 := by
    rw [← inner_self, Filtration2.inner_translate_left, m0, hGramTranslate, mul_zero, add_zero]
  have hShiftedJetComparison := inner_sub_le_norm_mul_dist (H.translate2 (-h.firstMoment)) (shiftedJetFiltration (ξ⁻¹ • h.centerByFirstMoment) q) (shiftedJetFiltration z.centerByFirstMoment q)
  have bound : norm2 (H.translate2 (-h.firstMoment)) * dist (shiftedJetFiltration (ξ⁻¹ • h.centerByFirstMoment) q) (shiftedJetFiltration z.centerByFirstMoment q) =
      q * (dist z.centerByFirstMoment (ξ⁻¹ • h.centerByFirstMoment) * norm2 h.centerByFirstMoment) := by
    refine (sq_eq_sq₀ (mul_nonneg (normOf_nonneg _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (normOf_nonneg _)))).1 ?_
    rw [mul_pow, n0, dist_shiftedJetFiltration_sq, dist_comm]; ring
  have e₁ : pairing2 (H.translate2 (-h.firstMoment)) (shiftedJetFiltration (ξ⁻¹ • h.centerByFirstMoment) q) = pairing2 (shiftedJetFiltration (ξ⁻¹ • h) q) (H.translate2 (-h.firstMoment)) := by
    rw [Filtration2.centerByFirstMoment, smul_translate2 (inv_ne_zero h0), shiftedJet_translate, Filtration2.inner_translate_right, m0, mul_zero, add_zero,
      inner_comm]
  have e₂ : pairing2 (H.translate2 (-h.firstMoment)) (shiftedJetFiltration z.centerByFirstMoment q) = pairing2 (shiftedJetFiltration z q) H - h.firstMoment * (shiftedJetFiltration z q).firstMoment := by
    rw [Filtration2.centerByFirstMoment, shiftedJet_translate, Filtration2.inner_translate_right, m0, mul_zero, add_zero, Filtration2.inner_translate_left, inner_comm]; ring
  rw [bound, e₁, e₂, firstMoment_shiftedJet] at hShiftedJetComparison
  rw [hGramTranslate, Filtration2.inner_translate_right (shiftedJetFiltration 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end PolynomialAction
end LocalModels
end AuxiliaryTheory
