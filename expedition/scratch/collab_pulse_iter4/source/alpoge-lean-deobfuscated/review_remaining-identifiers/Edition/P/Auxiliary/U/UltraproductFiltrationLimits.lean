/- Reading edition
Develops limits of filtrations along an ultrafilter, proving uniqueness, existence for
uniformly approximable families, continuity of gram pairings and distances, scaling,
integrality, and compatibility of level sets with tensor sections and shifted spans.
-/

module
public import P.Auxiliary.S.SubquotientFiltrationContraction
public import P.Auxiliary.S.StackedSubobjectUltralimitPart2
public import P.Auxiliary.F.FiltrationOrderLimitsAndTruncationBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels
open MetricCone
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {M' : FiniteRankModel.{0} K}
  {U : FiniteRankModel.UltraLimit 𝒰 M M'} {C : ℝ}
theorem is_ultraproduct_filtration_iff {x : ∀ i, (M i).F} {y : M'.F} :
    isUltraproductFiltration U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.weightLevelSet fun i => (x i).step b := by
  refine ⟨fun h a => h (fun b => SubmoduleModel.piSub fun i => (x i).step b) (fun _ _ => SubmoduleModel.mem_piSub) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (SubmoduleModel.Sub.ext fun w => SubmoduleModel.mem_piSub.trans (hA b w).symm)
theorem isUltraproductFiltration.unique2 {x : ∀ i, (M i).F} {y y' : M'.F} (h : isUltraproductFiltration U x y) (h' : isUltraproductFiltration U x y') : y = y' :=
  Filtration2.ext (funext fun a => (is_ultraproduct_filtration_iff.1 h a).trans (is_ultraproduct_filtration_iff.1 h' a).symm)
theorem uniformly_approximable_of_bounded {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).SupportedIn R) : uniformlyApproximableAlong 𝒰 x :=
  Filtration2.uniformlyApproximableAlong.of_eventually_truncate_eq R (.of_forall fun i => (h i).truncate_eq_self)
theorem exists_common_truncation_finset {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, uniformlyApproximableAlong 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).truncate2 A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (Filtration2.dist_truncate_mono _ (Finset.le_sup hj)).trans (by linarith)
theorem uniformlyApproximableAlong.pair2 {x y : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε ∧ dist (y i) ((y i).truncate2 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i hi => ⟨?_, ?_⟩⟩
  · exact (Filtration2.dist_truncate_mono _ (le_max_left A B)).trans (by linarith [hi.1])
  · exact (Filtration2.dist_truncate_mono _ (le_max_right A B)).trans (by linarith [hi.2])
theorem uniformlyApproximableAlong.norm_le_of_boundedBy (hC : ∀ i, (M i).mass2 ≤ C) {x : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), norm2 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √(max C 0), hA.mono fun i hi => ?_⟩
  have hm : AuxiliaryTheory.mass2 ((M i).Sub Unit) ≤ max C 0 := by
    rw [FiniteRankModel.lattice_unitDim_pi, Fintype.card_unit, Nat.cast_one, one_mul]
    exact (hC i).trans (le_max_left _ _)
  have h₁ := ((Filtration2.truncate_supportedIn (x i) A).normFromZero_le_mul_sqrt_mass A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) A.2)
  have h₂ : dist (x i) 0 ≤ dist (x i) ((x i).truncate2 A) + dist ((x i).truncate2 A) 0 := dist_triangle _ _ _
  exact h₂.trans (by unfold norm2 at h₁; linarith)
private theorem eq_limitMap_of_isUltraproductFiltration (hC : ∀ i, (M i).mass2 ≤ C) {x : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) {y : M'.F}
    (h : isUltraproductFiltration U x y) : y = (U.ultraLimitUnitSub hC).ultralimitFiltration x :=
  Filtration2.ext (funext fun a => (is_ultraproduct_filtration_iff.1 h a).trans ((U.ultraLimitUnitSub hC).ultraproduct_step hx a).symm)
theorem uniformlyApproximableAlong.exists_ultraproduct_filtration (U : FiniteRankModel.UltraLimit 𝒰 M M') (hC : ∀ i, (M i).mass2 ≤ C) {x : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) :
    ∃ y, isUltraproductFiltration U x y :=
  ⟨(U.ultraLimitUnitSub hC).ultralimitFiltration x, is_ultraproduct_filtration_iff.2 fun a => (U.ultraLimitUnitSub hC).ultraproduct_step hx a⟩
theorem isUltraproductFiltration.tendsto_scaled_inner (hC : ∀ i, (M i).mass2 ≤ C) {x x' : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) (hx' : uniformlyApproximableAlong 𝒰 x')
    {y y' : M'.F} (h : isUltraproductFiltration U x y) (h' : isUltraproductFiltration U x' y') :
    Tendsto (fun i => pairing2 (x i) (x' i)) 𝒰 (𝓝 (pairing2 y y')) := by
  rw [eq_limitMap_of_isUltraproductFiltration hC hx h, eq_limitMap_of_isUltraproductFiltration hC hx' h']
  exact (U.ultraLimitUnitSub hC).tendsto_scaled_inner hx hx'
theorem isUltraproductFiltration.dist_le2 (hC : ∀ i, (M i).mass2 ≤ C) {x x' : ∀ i, (M i).F} (hx : uniformlyApproximableAlong 𝒰 x) (hx' : uniformlyApproximableAlong 𝒰 x')
    {y y' : M'.F} (h : isUltraproductFiltration U x y) (h' : isUltraproductFiltration U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [eq_limitMap_of_isUltraproductFiltration hC hx h, eq_limitMap_of_isUltraproductFiltration hC hx' h']
  exact le_of_tendsto ((U.ultraLimitUnitSub hC).tendsto_dist_ultraproduct hx hx') hε
theorem isUltraproductFiltration.smul {x : ∀ i, (M i).F} {y : M'.F} (h : isUltraproductFiltration U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    isUltraproductFiltration U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine is_ultraproduct_filtration_iff.2 fun a => ?_
  rw [Filtration2.smul_step_of_ne_zero hc, is_ultraproduct_filtration_iff.1 h]
  simp only [Filtration2.smul_step_of_ne_zero hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le (fun b => U.weightLevelSet fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.weightLevelSet fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
theorem is_ultraproduct_of_step_eq {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.weightLevelSet fun i => (x i).step a) = y.step a) :
    isUltraproductFiltration U x y :=
  is_ultraproduct_filtration_iff.2 fun a => by simp only [h]; exact y.left a
theorem isUltraproductFiltration.step_eq3 {x : ∀ i, (M i).F} {y : M'.F} (h : isUltraproductFiltration U x y) {R : ℕ} (hx : ∀ i, IsIntegerStep (x i) R) (a : ℝ) :
    (U.weightLevelSet fun i => (x i).step a) = y.step a := by
  rw [is_ultraproduct_filtration_iff.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.weight_level_set_mono fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le (fun b => U.weightLevelSet fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.weightLevelSet (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem isUltraproductFiltration.isIntegerStep_even_smul {x : ∀ i, (M i).F} {y : M'.F} (h : isUltraproductFiltration U x y) {R : ℕ} (hx : ∀ i, IsIntegerStep (x i) R) :
    IsIntegerStep y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.step_eq3 hx]
  · exact congrArg U.weightLevelSet (funext fun i => (hx i).1 a)
  · exact (congrArg U.weightLevelSet (funext fun i => (hx i).2.1)).trans U.class_top
  · exact (congrArg U.weightLevelSet (funext fun i => (hx i).2.2)).trans U.class_bot
private theorem step_eq_map_eval_row [Infinite K] {N : FiniteRankModel.{0} K} {k : ℕ} (E : Data2 N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.supportFiltration.eval2 p).step a = (E.shiftPreimageFamily (E.stepIndex a) (E.stepIndex a)).map (evalRow p _) := by
  rw [SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
  exact E.eval_generatedFamily_eq_diagonal _ hp
section CMFieldProperties2
variable {k : ℕ} {D : ∀ i, Data2 (M i) k} {D' : Data2 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.weightLevelSet fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem level_set_sigma_tensor {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.weightLevelSet fun i => productSub fun j => A j i) = productSub fun j => U.weightLevelSet (A j) := by
  simp only [productSub]
  rw [U.levelSet_iInf]
  exact iInf_congr fun j => U.class_comap _ _
include hg hR hz
theorem level_set_sections (e : ℕ) : (U.weightLevelSet fun i => (D i).sectionSubmodule e) = D'.sectionSubmodule e := by
  simp only [Data2.sectionSubmodule, hg, hR]
  rw [U.levelSet_iInf]
  refine iInf_congr fun v => ?_
  rw [U.class_map, level_set_sigma_tensor]
  exact congrArg _ (congrArg productSub (funext fun j => hz v _))
theorem level_set_shift_span (e e' : ℕ) : (U.weightLevelSet fun i => (D i).shiftSpan e e') = D'.shiftSpan e e' := by
  simp only [Data2.shiftSpan]
  rw [U.levelSet_iSup]
  exact iSup_congr fun j => by rw [U.class_map, level_set_sections hg hR hz]
theorem level_set_saturated_family (e e' : ℕ) : (U.weightLevelSet fun i => (D i).shiftPreimageFamily e e') = D'.shiftPreimageFamily e e' := by
  have hTotalRadiusEq : ∀ i, (D i).degree2 = D'.degree2 := fun i => by simp only [Data2.degree2, hR]
  have hl : ∀ i, (D i).productPolynomial_mul = D'.productPolynomial_mul := fun i => by simp only [Data2.productPolynomial_mul, hg, hR]
  have h : ∀ i, (D i).shiftPreimageFamily e e' = ((D i).shiftSpan (min e (2 * D'.degree2 + 1)) (e' + 2 * D'.degree2)).comap2
      (multMatrix D'.productPolynomial_mul e' (e' + 2 * D'.degree2)) := fun i => by simp only [Data2.shiftPreimageFamily]; rw [hl i, hTotalRadiusEq i]
  rw [funext h, U.class_comap, level_set_shift_span hg hR hz]; rfl
theorem level_set_generic_fiber_step [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.weightLevelSet fun i => ((D i).supportFiltration.eval2 p).step a) = (D'.supportFiltration.eval2 p).step a := by
  have hidx : ∀ i, (D i).stepIndex a = D'.stepIndex a := fun i => by simp only [Data2.stepIndex, Data2.degree2, hR]
  have h : ∀ i, ((D i).supportFiltration.eval2 p).step a = ((D i).shiftPreimageFamily (D'.stepIndex a) (D'.stepIndex a)).map (evalRow p _) :=
    fun i => by rw [step_eq_map_eval_row _ hp, hidx]
  rw [funext h, U.class_map, level_set_saturated_family hg hR hz, step_eq_map_eval_row _ hp]
end CMFieldProperties2
end AuxiliaryTheory.LocalModels
