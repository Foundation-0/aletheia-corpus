/- Reading edition
Relates rescaled filtrations, ranks of evaluated generated families and their truncated
pairings, then sums these step estimates to bound a p-adic weighted pairing at a nonzero
evaluation point.
-/

module
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.E.EvaluationRowsAndTruncation
import P.Auxiliary.S.SaturatedShiftStepIndex
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub Closed2 LocalModels ArithmeticModel MetricCone

section IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {z : Filtration2 𝔏}

theorem step_le_smul_step (z : Filtration2 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [Filtration2.zero_step]
  · rw [Filtration2.smul_step_of_ne_zero hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem scaled_step_lift_le_scaled_point (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.scale2 (i * q) (v.placeImage (z.step (R - i))) ≤ v.T.scale2 (R * q) (v.lubMap (q • z)).pt.1 := by
  have hC : ∀ S, v.placeImage S ∈ v.T.C Unit := fun S => (v.pure S).1
  refine ((Closed2.shift_le_shift_iff _ (hC _) (hC _)).2 (v.placeImage.monotone (step_le_smul_step z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, Closed2.shift_add5 _ _ (hC _)]
  exact (Closed2.shift_le_shift_iff _ (v.T.tensorPow_mem _ _ (hC _)) (v.T.closure3 Unit (v.lubMap (q • z)).pt.2)).2
    ((v.lubMapSpec (q • z) (Filtration2.finite_range_smul hz q)).1 ⟨q * (R - i), rfl⟩)

theorem first_moment_rel_le_height {S : v.T.Sub Unit} (hS : v.T.isIntegralSaturated S) (z : Filtration2 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.mean2) * q * v.T.growthRate S - (v.T.rel S (v.T.scale2 (R * q) (v.lubMap (q • z)).pt.1)).toReal ≤
      v.T.heightAt S (v.nu2 (q • z)).pt.1 := by
  set 𝔫 := v.T.scale2 (R * q) (v.lubMap (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := Closed2.shift_mem_lattice _ (v.lubMap (q • z)).pt.2
  have h := Closed2.le_heightAt (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [SubmoduleModel.Sub.pow_unit]; exact inf_le_right) (by rw [neg_zero, Closed2.shift_zero hS.1]; exact inf_le_left)
    (by rw [MeasuredSystem.rel_refl]; exact BaseLattice.rel_ne_top hS.1 hL)
  rw [BaseLattice.stepIndex_of_le inf_le_left, MeasuredSystem.rel_refl] at h
  rw [IndexSet.center_pt, Filtration2.degree_smul, show v.T.scale2 _ _ = v.T.scale2 (-((R - z.mean2) * q)) 𝔫 by
    rw [← Closed2.shift_add5 _ _ (v.T.closure3 Unit (v.lubMap (q • z)).pt.2)]; ring_nf, Closed2.heightAt_shift hS hL]
  linarith
end IndexSet

variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem trunc_sections_le_jets (e n : ℕ) : mapIntMatrix (trunc ℤ n e) (E.sectionSubmodule e) ≤ (E.generatedFamily e).jets 1 n := by
  unfold mapIntMatrix LocalModels.SaturatedFamily.jets
  rw [cast_trunc]
  refine le_trans ?_ (le_iSup _ e)
  rw [LocalModels.symPowMatrix_one, SubmoduleModel.Sub.comap_one]
  exact SubmoduleModel.Sub.map_le_iff_le_comap3.2 ((E.sections_le_saturatedFamily le_rfl).trans (SubmoduleModel.Sub.le_comap_map2 _ _))

theorem dim_eval_eq_dimensionIncrement (h : E.IsAdapted (u, 1)) (e : ℕ) : FiniteRankModel.size2 (mapIntMatrix (ev u e) (E.sectionSubmodule e)) = E.rho2 e := by
  unfold mapIntMatrix; rw [cast_ev]; exact E.dim_eval_eq_dimensionIncrement h e

include d in
theorem truncated_pairing_le_local_height (h₀ : E.IsAdapted (0, 1)) (hu : u ≠ 0) (hoff : E.IsAdapted (u, 1)) (fin : A.isFiniteBasic z) (hz : IsIntegerStep z R)
    (e : ℕ) : padicValInt ℓ u * ((E.generatedFamily e).truncatedLocalPairing 1 z R - z.mean2 * E.rho2 e) -
      2 * R * A.localDefect ℓ (ev 0 e) (E.sectionSubmodule e) ≤
      A.localHeight ℓ (mapIntMatrix (ev u e) (E.sectionSubmodule e)) ((A.pl ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have key := lifted_eval_rel_bound_of_trunc_le (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.scale2 (R * q) ((A.pl ℓ).lubMap (q • z)).pt.1) ℓ hu
    (fun i j hij => z.anti (sub_le_sub_left (Nat.cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i => by rw [ArithmeticModel.embeddingEq, ← hqr]; exact scaled_step_lift_le_scaled_point (A.pl ℓ) fin.1 q R i)
    (by rw [dim_eval_eq_dimensionIncrement E hoff e, dim_eval_eq_dimensionIncrement E (u := 0) (by exact_mod_cast h₀) e])
    (trunc_sections_le_jets E e _) (by unfold mapIntMatrix; rw [cast_shift]; exact LocalModels.SaturatedFamily.map_poly_jets_le _ (by simp) _ _)
  have hEvalNeTop : A.localMapDefect ℓ (ev 0 e) (E.sectionSubmodule e) ≠ ∞ :=
    ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ (ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin e))
  have hfin := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hEvalNeTop,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteRankModel.size2 ((E.generatedFamily e).jets 1 (2 * R)))⟩
  have hKeyToReal := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hEvalNeTop) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _)),
    ENNReal.toReal_natCast, ArithmeticModel.embeddingEq, LocalModels.SaturatedFamily.val_jet _ (by simp), LocalModels.Data2.growthRate_generatedFamily,
    ← hqr] at hKeyToReal
  have hb := first_moment_rel_le_height (A.pl ℓ) ((A.pl ℓ).pure (mapIntMatrix (ev u e) (E.sectionSubmodule e))) z q R
  rw [(A.pl ℓ).valFrobenius, FiniteRankModel.val_eq_dim, dim_eval_eq_dimensionIncrement E hoff] at hb
  have hcon : jetStepSpace z R = productSub fun j : Fin (2 * R) => U j := rfl
  change _ ≤ (A.pl ℓ).T.heightAt (A.placeImage ℓ (mapIntMatrix (ev u e) (E.sectionSubmodule e))) ((A.pl ℓ).nu2 (q • z)).pt.1
  rw [ArithmeticModel.embeddingEq, LocalModels.SaturatedFamily.truncatedLocalPairing, hcon, LocalModels.Data2.growthRate_generatedFamily, ArithmeticModel.localDefect_eq_toReal, ← hqr]
  push_cast at hKeyToReal hb ⊢
  linarith

theorem sum_step_index_eq_sum_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, f (E.stepIndex i) =
    ∑ e ∈ Finset.range (2 * E.degree2), f (e + 1) := by
  refine Finset.sum_bij' (fun i _ => (E.degree2 - i).toNat) (fun e _ => (E.degree2 : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢
  all_goals first | omega | (simp only [LocalModels.Data2.stepIndex, Int.ceil_intCast]; congr 1; omega)

theorem sum_rho_eq_radius_add_first_moments : ∑ e ∈ Finset.range (2 * E.degree2), E.rho2 (e + 1) = E.degree2 + ∑ v, (E.z v).mean2 := by
  have h0 : FiniteRankModel.size2 (E.sectionSubmodule 0) = 0 :=
    le_antisymm ((FiniteRankModel.dim_mono le_top).trans (by simp [FiniteRankModel.dim_top])) (FiniteRankModel.dim_nonneg _)
  have hl := E.dim_sections_shift 0
  rw [zero_add] at hl
  refine (Finset.sum_range_sub (fun e => FiniteRankModel.size2 (E.sectionSubmodule e)) _).trans ?_
  simpa [h0, A.mass, Finset.sum_add_distrib, show E.degree2 = ∑ v, E.R v from rfl, add_comm] using hl

theorem truncated_pairing_generated_zero (z : A.M.F) (R : ℕ) : (E.generatedFamily 0).truncatedLocalPairing 1 z R = 0 := by
  have hrk : (E.generatedFamily 0).growthRate = 0 := by simp [LocalModels.Data2.growthRate_generatedFamily, LocalModels.Data2.rho2]
  have hDoubleRadius := (E.generatedFamily 0).val_jet (g := 1) (by simp) (2 * R)
  simp only [LocalModels.SaturatedFamily.truncatedLocalPairing, hrk, mul_zero, sub_zero] at hDoubleRadius ⊢
  exact le_antisymm ((FiniteRankModel.dim_mono inf_le_left).trans hDoubleRadius.le) (FiniteRankModel.dim_nonneg _)

theorem truncated_pairing_of_large_degree (hz : IsIntegerStep z R) {e : ℕ} (he : 2 * E.degree2 < e) : (E.generatedFamily e).truncatedLocalPairing 1 z R = z.mean2 := by
  have hb : E.generatedFamily e = LocalModels.SaturatedFamily.const ⊤ := by
    unfold LocalModels.Data2.generatedFamily LocalModels.SaturatedFamily.const
    congr 1
    funext e'
    rw [E.saturatedFamily_eq_top_of_large he, LocalModels.sigmaTensor_top]
  rw [hb, LocalModels.SaturatedFamily.truncatedLocalPairing, LocalModels.SaturatedFamily.jet_const _ (by simp), LocalModels.SaturatedFamily.growthRate_const, LocalModels.sigmaTensor_top, top_inf_eq,
    LocalModels.jetStepSpace, LocalModels.rank_sigmaTensor, Fin.sum_univ_eq_sum_range (fun i => FiniteRankModel.size2 (z.step ((R : ℝ) - i))),
    ← hz.state_comparison_of_same_subset]
  simp [FiniteRankModel.mass2]

theorem truncated_pairing_eq_sum_sub_moment (hz : IsIntegerStep z R) : (E.h A.mass).truncatedLocalPairing 1 z R =
    ∑ e ∈ Finset.range (2 * E.degree2), (E.generatedFamily (e + 1)).truncatedLocalPairing 1 z R - E.degree2 * z.mean2 := by
  set c : ℕ → ℝ := fun e => (E.generatedFamily e).truncatedLocalPairing 1 z R with hc
  have hae : (fun a : ℝ => c (E.stepIndex a) - if a < 0 then z.mean2 else 0) =ᵐ[volume]
      fun a => c (E.stepIndex a) - if a ≤ 0 then z.mean2 else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).truncatedLocalPairing 1 z R = ∫ a, c (E.stepIndex a) - if a ≤ 0 then z.mean2 else 0 from
    integral_congr_ae hae, integral_eq_sum_ceil_grid one_pos (r := E.degree2)]
  · have hneg : Finset.filter (fun i : ℤ => (i : ℝ) ≤ 0) (Finset.Ioc (-(E.degree2 : ℤ)) E.degree2) =
        Finset.Ioc (-(E.degree2 : ℤ)) 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]; omega
    simp only [mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite, hneg, Int.card_Ioc,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, sum_step_index_eq_sum_range E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, LocalModels.Data2.stepIndex, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_le,
      Int.cast_zero]
  · intro a ha
    have hidx : 2 * E.degree2 < E.stepIndex a := by
      have : ⌈a⌉ ≤ -(E.degree2 : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      simp only [LocalModels.Data2.stepIndex]; omega
    simp [hc, truncated_pairing_of_large_degree E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.degree2]]
  · intro a ha
    have hidx : E.stepIndex a = 0 := by
      have : (E.degree2 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
      simp only [LocalModels.Data2.stepIndex]; omega
    simp [hc, hidx, truncated_pairing_generated_zero, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.degree2]]

include d in
theorem generic_fiber_pairing_lower_bound (h₀ : E.IsAdapted (0, 1)) (hu : u ≠ 0) (hoff : E.IsAdapted (u, 1)) (fin : A.isFiniteBasic z) (hz : IsIntegerStep z R) :
    padicValInt ℓ u * ((E.h A.mass).truncatedLocalPairing 1 z R - z.mean2 * ∑ v, (E.z v).mean2) -
      2 * R * ∑ e ∈ Finset.range (2 * E.degree2), A.localDefect ℓ (ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) ≤
      (A.pl ℓ).b (E.eval2 (u, 1)) ((A.pl ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI : IsIntegerStep (E.eval2 (u, 1)) E.degree2 := E.supportFiltration_eval_of_adapted hoff ▸ E.supportFiltration_eval_boundedBy hoff.1
  rw [ArithmeticModel.local_b_eq_sum_height ℓ hI _ (((A.pl ℓ).center_properties _ z).2.1)]
  have hStepEq : ∀ i : ℤ, (E.eval2 (u, 1)).step i = mapIntMatrix (ev u (E.stepIndex i)) (E.sectionSubmodule (E.stepIndex i)) :=
    fun i => by rw [E.eval_step_eq_map hoff, mapIntMatrix, cast_ev]
  simp only [hStepEq]
  rw [sum_step_index_eq_sum_range E fun e => A.localHeight ℓ (mapIntMatrix (ev u e) (E.sectionSubmodule e)) ((A.pl ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun e _ => truncated_pairing_le_local_height d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_rho_eq_radius_add_first_moments, truncated_pairing_eq_sum_sub_moment E hz]
  ring

end AuxiliaryTheory.EvaluationDefects
