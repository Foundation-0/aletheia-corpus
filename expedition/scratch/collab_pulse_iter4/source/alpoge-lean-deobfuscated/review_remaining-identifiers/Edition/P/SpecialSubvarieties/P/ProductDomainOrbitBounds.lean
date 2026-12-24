/- Reading edition
Bounds row spans, intersections and orbit sizes along iterates of a growth function and
shows admissibility is preserved by arithmetic group actions on product domains.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.P.PairedLocusWitnessesAndFiberInvariance
import P.MixedShimura.P.PairedLieAlgebraGeneratorBounds
import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.GraphAvoidanceCharts
open PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.L MixedShimura3.MixedDatum Matrix
open PureShimura2.LinearGroup.isChartPlace (hJT concatLinear pair2 action_pair_concat mem_congruence_product_iff exists_concat_eq concat_add cast_append concat_mem_domain_iff)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (mono indicator2)
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar isBoundedDatum)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {E IsDirectSumDecomposition E' E₂ : Datum2} {e' : Fin IsDirectSumDecomposition.n ⊕ Fin E.n ≃ Fin E'.n} {e₂ : Fin E.n ⊕ Fin E'.n ≃ Fin E₂.n} {U : RationalSubspace E.n} {t : Vec2 E.n ℤ}
  {F : ℕ → ℕ} {R : ℕ}

theorem commutatorPreimage_eq (U V : RationalSubspace E.n) : LinearGroup.commutatorPreimage E U V = norm2 E U V := Submodule.ext fun a => by
  simp only [LinearGroup.commutatorPreimage, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun x _ => by rw [ad_mul_vec_antisymm, neg_mem_iff]
theorem curve_valuation_ratio_cases (h : LinearGroup.IsProductDatum e') (q : LinearGroup.IsProductDatum e₂) (s : E.Sub U) {W : RationalSubspace E.n} (s' : E.Sub W) (l : W ≤ norm2 E U U) {X : ℕ} (o : 1 ≤ X) (h1 : LinearGroup.SpannedByBounded U X)
    (h2 : LinearGroup.SpannedByBounded W X) : ∃ G, E₂.Sub G ∧ LinearGroup.SpannedByBounded G X ∧ ∀ a c b, hJT e₂ a (hJT e' c b) ∈ project2 G ↔ b ∈ project2 W ∧ a - b ∈ project2 U := by
  let G := scaledBoxBudget ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) W ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e₂ ∘ .inl) - LinearMap.funLeft ℚ ℚ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)))
  have m : ∀ a c b, hJT e₂ a (hJT e' c b) ∈ G ↔ b ∈ W ∧ a - b ∈ U := fun a c b => by
    show (LinearGroup.prob e₂ a (LinearGroup.prob e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ W ∧
      LinearGroup.prob e₂ a (LinearGroup.prob e' c b) ∘ (e₂ ∘ .inl) - (LinearGroup.prob e₂ a (LinearGroup.prob e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ U ↔ _
    rw [paired_vector_comp_left, paired_vector_comp_right, paired_vector_comp_right]
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a c b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (exists_concat_eq e₂ a) (exists_concat_eq e₂ b)
    obtain ⟨⟨c, a', rfl⟩, c', b', rfl⟩ := And.intro (exists_concat_eq e' a') (exists_concat_eq e' b')
    rw [m] at u v
    rw [LinearGroup.isChartPlace.ad_concat_mulVec q, LinearGroup.isChartPlace.ad_concat_mulVec h, m]
    refine ⟨s' _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (l u.1 _ v.2) (l v.1 _ u.2)) using 1
    rw [ad_mul_vec_antisymm b']
    simp only [ad_sub, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := exists_concat_eq e₂ z
    obtain ⟨c, b, rfl⟩ := exists_concat_eq e' b
    rw [m] at u
    let V := (Submodule.span ℚ {x ∈ G | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}).comap (concatLinear ℚ e₂ ∘ₗ LinearMap.id.prodMap (concatLinear ℚ e'))
    have k : ∀ (a : Vec2 E.n ℤ) (c : Vec2 IsDirectSumDecomposition.n ℤ) (b : Vec2 E.n ℤ), matrixCentralizer b ∈ W → matrixCentralizer a - matrixCentralizer b ∈ U → (∀ i, |a i| ≤ X) → (∀ i, |c i| ≤ X) → (∀ i, |b i| ≤ X) → (matrixCentralizer a, matrixCentralizer c, matrixCentralizer b) ∈ V :=
      fun a c b k1_2 k2 hLower8 hPowEq19 hMulLe18 => Submodule.subset_span ⟨(m _ _ _).2 ⟨k1_2, k2⟩, hJT e₂ a (hJT e' c b), by rw [cast_append, cast_append]; rfl,
        N.forall_sumCombine_iff (P := (|·| ≤ (X : ℤ))) hLower8 (N.forall_sumCombine_iff (P := (|·| ≤ (X : ℤ))) hPowEq19 hMulLe18)⟩
    have z0 : ∀ n, matrixCentralizer (0 : Vec2 n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
    have k1_2 : (a - b, 0, 0) ∈ V := indicator2 (W := V.comap (LinearMap.inl ℚ _ _)) h1 (fun a p r => by
      have := k a 0 0 (by simp [z0]) (by simpa [z0] using p) r (by simp) (by simp)
      rw [z0, z0] at this
      exact this) u.2
    have k2 : (b, 0, b) ∈ V := indicator2 (W := V.comap (LinearMap.id.prod (LinearMap.inr ℚ _ _))) h2 (fun a p r => by
      simpa [z0] using k a 0 a p (by simp) r (by simp) r) u.1
    have hLower8 : (0, c, 0) ∈ V := (Submodule.span_le (p := V.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _))).2 (by
      rintro _ ⟨i, rfl⟩
      have := k 0 (Pi.single i 1) 0 (by simp [z0]) (by simp) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o]) (by simp)
      rw [z0, show matrixCentralizer (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [matrixCentralizer, Pi.single_apply]] at this
      simpa using this) ((Pi.basisFun ℚ _).mem_span c)
    have := add_mem (add_mem k1_2 k2) hLower8
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add] at this
    exact this
  · simp only [mem_real_span_iff_rho_add_central, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ hJT e₂ a (hJT e' c b) = hJT e₂ (φ ∘ a) (φ ∘ hJT e' c b) from comp_paired_vector φ, show φ ∘ hJT e' c b = hJT e' (φ ∘ c) (φ ∘ b) from comp_paired_vector φ, m,
      show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
def IsCompatibleWithFrame (U : RationalSubspace E.n) (t : Vec2 E.n ℤ) (a b : Vec2 E.n ℝ) : Prop := E.TorsionMatrixCompatibility U a ∧ b ∈ E.subspaceSlice U a ∧ LinearGroup.RationalSlTwoFrame E U t b
theorem arithmeticAction_inv_apply2 {n : ℕ} (γ : IntGL n) (y : Vec2 n ℝ) : act2 γ⁻¹ (act2 γ y) = y := by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
theorem isBoundedDatum_mono10 (s : isBoundedDatum E R) {R' : ℕ} (l : R ≤ R') : isBoundedDatum E R' :=
  ⟨le_trans s.1 l, ⟨s.2.1.1.trans l, fun i j k => (s.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := s.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem intStep (g : MonotoneWithAckermannLowerBound F) (_ : ScaleAtLeast65536 R) {j k y : ℕ} (h : y ≤ A k (F^[j] R)) (l : k ≤ 9 := by decide) : y ≤ F^[j + 1] R :=
  ((h.trans (ackIterate_mono l _)).trans (g.le _)).trans (apply_le_iterate_succ5 g le_rfl)
theorem rowspan_bounds_step (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) (g : MonotoneWithAckermannLowerBound F) (s : isBoundedDatum E R) {j : ℕ} (l : 4 ≤ j) {U : RationalSubspace E.n} (h : LinearGroup.SpannedByBounded U (F^[j] R)) :
    (∀ y, E.TorsionMatrixCompatibility U y → ∃ N ≤ F^[j + 1] R, E.PrimePowerOrbitLocalSpec U N) ∧ ∀ V, LinearGroup.SpannedByBounded V (F^[j] R) → LinearGroup.SpannedByBounded (U ⊓ V) (F^[j + 1] R) ∧ LinearGroup.SpannedByBounded (norm2 E U V) (F^[j + 1] R) := by
  obtain ⟨c, c1, c2⟩ := scaleChain E R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  have b : ScaleAtLeast65536 (F^[j] R) := le_trans s.1 (iterate_mono_count g j.zero_le R)
  have e : (F^[j] R + 2) ^ c ≤ F^[j + 1] R := intStep g s.1 (PureShimuraBounds2.Setup6.scale2 b (PureShimuraBounds2.Setup6.ad (j := 0) b le_rfl (PureShimuraBounds2.Setup6.constantLift b (by decide)))
    (PureShimuraBounds2.Setup6.standardProductBasis (((c1.trans (ackIterate_mono (by decide) R)).trans (ackIterate_le_iterate g 4 R)).trans (iterate_mono_count g l R))))
  obtain ⟨h1, h2⟩ := c2 U _ h
  exact ⟨fun y n => (h1 y n).imp fun _ p => ⟨p.1.trans e, p.2⟩, fun V v => ⟨mono (h2 V v).1 e, commutatorPreimage_eq U V ▸ mono (h2 V v).2 e⟩⟩
variable (x : LieAndAnalyticInputs)
include x
theorem IsCompatibleWithFrame.modularAction {γ : IntGL E.n} (g : γ ∈ E.level2 3) {a b} (h : IsCompatibleWithFrame U t a b) : IsCompatibleWithFrame (U.map (castMap2 γ).mulVecLin) (γ.1 *ᵥ t) (act2 γ a) (act2 γ b) :=
  have g := (((x.lv E 3).1 γ).1 g).1
  ⟨(PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 g h.1).1, (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 g h.1).2.1.le ⟨b, h.2.1, rfl⟩, LinearGroup.EffectiveHeightBounds4.sl_two_frame_map g h.2.2⟩
theorem admissible_map_of_mem {γ : IntGL E.n} (g : γ ∈ E.level2 3) {a} (h : E.IsAdmissibleExtension U a) : E.IsAdmissibleExtension (U.map (castMap2 γ).mulVecLin) (act2 γ a) :=
  have n := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 (((x.lv E 3).1 γ).1 g).1 (compatible_of_admissible h)).1
  ⟨n.1, n.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span h.2.2⟩
theorem reduce2 (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) (g : MonotoneWithAckermannLowerBound F) (h : LinearGroup.IsProductDatum e') (q : LinearGroup.IsProductDatum e₂) (s : isBoundedDatum E R) (u : E.Sub U) (m : matrixCentralizer t ∈ U) (h1 : LinearGroup.SpannedByBounded U (F^[4] R))
    (h2 : ∀ i, |t i| ≤ F^[4] R) : ∃ G, LinearGroup.SpannedByBounded G (F^[8] R) ∧ ∀ a c b, E₂.IsAdmissibleExtension G (hJT e₂ a (hJT e' c b)) ↔ c ∈ IsDirectSumDecomposition.X ∧ IsCompatibleWithFrame U t a b := by
  have hBotLe : ∀ X, LinearGroup.SpannedByBounded (⊥ : RationalSubspace E.n) X := fun _ => show (⊥ : RationalSubspace E.n) ≤ _ from bot_le
  have s1 := ((rowspan_bounds_step scaleChain g s le_rfl (U := Submodule.span ℚ {matrixCentralizer t}) (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, t, rfl, h2⟩))).2 _ (hBotLe _)).2
  have s2 := ((rowspan_bounds_step scaleChain g s (j := 5) (by decide) (mono h1 (iterate_mono_count g (by decide) R))).2 _ s1).1
  have hSixthStage := ((rowspan_bounds_step scaleChain g s (j := 6) (by decide) s2).2 _ (hBotLe _)).2
  have hSeventhStage := ((rowspan_bounds_step scaleChain g s (j := 7) (by decide) (mono ((rowspan_bounds_step scaleChain g s le_rfl h1).2 _ h1).2 (iterate_mono_count g (by decide) R))).2 _ hSixthStage).1
  obtain ⟨G, g1, g2, hInfProps⟩ := curve_valuation_ratio_cases h q u (W := _ ⊓ _) (fun a p b r => ⟨transporter_sub_of_le le_rfl a p.1 b r.1, transporter_sub_of_le bot_le a p.2 b r.2⟩) inf_le_left
    (le_trans (by decide) (le_trans s.1 (iterate_mono_count g (Nat.zero_le 8) R))) (mono h1 (iterate_mono_count g (by decide) R)) hSeventhStage
  have hC : ∀ a, a ∈ U ⊓ norm2 E (Submodule.span ℚ {matrixCentralizer t}) ⊥ ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ matrixCentralizer t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨G, g2, fun a c b => ?_⟩
  have := hInfProps a c b
  rw [realSpan_inf, Submodule.mem_inf, mem_realSpan_transporter_iff, mem_realSpan_transporter_iff, real_span_bot] at this
  refine ⟨fun ⟨p1, _, p2⟩ => ?_, fun ⟨p1, p2, hStep16, transpose_mul_killingForm_comm⟩ => ⟨(concat_mem_domain_iff q _ _).2 ⟨p2.1, (concat_mem_domain_iff h _ _).2 ⟨p1, hStep16.1⟩⟩, g1, this.2
    ⟨⟨((x.energyBounds E U a p2).1 b hStep16).1.2.2, fun a v => transpose_mul_killingForm_comm.2 a ((hC a).1 v).1 ((hC a).1 v).2⟩, by simpa using neg_mem hStep16.2⟩⟩⟩
  obtain ⟨r1, r2⟩ := (concat_mem_domain_iff q _ _).1 p1
  obtain ⟨r2, hMemImage⟩ := (concat_mem_domain_iff h _ _).1 r2
  obtain ⟨⟨hEvalFour, hRootAux⟩, hGrowth⟩ := this.1 p2
  exact ⟨r2, ((x.energyBounds E U b ⟨hMemImage, u, hEvalFour⟩).1 a ⟨r1, hGrowth⟩).1, ⟨hMemImage, by simpa using neg_mem hGrowth⟩, m, fun a v w => hRootAux a ((hC a).2 ⟨v, w⟩)⟩
theorem exists_avoidance_extension (t1 : LinearGroup.HeightSizeComparisons) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) (g : MonotoneWithAckermannLowerBound F) (re : PureShimuraBounds2.AdaptedPolynomialBasis F) (pt : PureShimuraBounds2.EffectiveBounds3.uniformIntegralVectorBound F) (h : LinearGroup.IsProductDatum e') (q : LinearGroup.IsProductDatum e₂) (s : isBoundedDatum E R)
    (s₂ : isBoundedDatum E₂ R) {y c₀} (n : E.TorsionMatrixCompatibility U y) (c0 : c₀ ∈ IsDirectSumDecomposition.X) {N : ℕ} (l : N ≤ R) (d : E.PrimePowerOrbitLocalSpec U N) : ∃ t G, (∀ y, E.TorsionMatrixCompatibility U y → ∃ y', IsCompatibleWithFrame U t y y') ∧
      (∃ n ≤ F^[9] R, E₂.PrimePowerOrbitLocalSpec G n) ∧ ∀ a c b, E₂.IsAdmissibleExtension G (hJT e₂ a (hJT e' c b)) ↔ c ∈ IsDirectSumDecomposition.X ∧ IsCompatibleWithFrame U t a b := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have hGammaProp := (((x.lv E 3).1 γ).1 hγ).1
  have n' := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 hGammaProp n).1
  obtain ⟨v, hVSpec⟩ := ((x.overflow_le_bucket_capacity E _ _ n').2.1 N).1 (PrimeFiltrationFamily.projection_level_map_aut hGammaProp d)
  obtain ⟨t₀, t2, hStageBound⟩ := pt E R _ s le_rfl
  have b : ∀ j, ScaleAtLeast65536 (F^[j] R) := fun j => le_trans s.1 (iterate_mono_count g j.zero_le R)
  have v0 : F (F R) * N ^ 2 ≤ F^[3] R := intStep g s.1 (j := 2) (PureShimuraBounds2.Setup6.segmentProfile (b 2) (PureShimuraBounds2.Setup6.standardProductBasis le_rfl) (PureShimuraBounds2.Setup6.scale2 (j := 0) (b 2)
    (l.trans (iterate_mono_count g (Nat.zero_le 2) R)) (PureShimuraBounds2.Setup6.constantLift (b 2) (by decide))))
  have v1 : ∀ i j, |v i j| ≤ F^[3] R := fun i j => ((re E _ (isBoundedDatum_mono10 s (lt_growth_self g R).le)).2.1 _ _ N v r n' hVSpec i j).trans (by exact_mod_cast v0)
  have v2 : E.n * (F^[3] R * F R) ≤ F^[4] R := intStep g s.1 (j := 3) (PureShimuraBounds2.Setup6.segmentProfile (b 3) (PureShimuraBounds2.Setup6.standardProductBasis (s.2.1.1.trans (iterate_mono_count g (Nat.zero_le 3) R)))
    (PureShimuraBounds2.Setup6.segmentProfile (j := 0) (b 3) le_rfl (iterate_mono_count g (m := 1) (by decide) R)))
  obtain ⟨G, g1, g2⟩ := reduce2 x scaleChain g h q s n'.2.1 (hVSpec.2 t₀).1 (LinearGroup.EffectiveHeightBounds4.le_of_basis_mem hVSpec n' fun i => Submodule.subset_span ⟨(hVSpec.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact (v1 j i).trans (Int.ofNat_le.2 (iterate_mono_count g (by decide) R))⟩) fun i => (LinearGroup.HeightBoundedSubspaces.rowSchedule (v1 i) t2).trans (Int.ofNat_le.2 v2)
  have p := (mem_congruence_product_iff q x.lv dvd_rfl _).2 ⟨_, hγ, _, (mem_congruence_product_iff h x.lv dvd_rfl _).2 ⟨_, one_mem _, _, hγ, rfl⟩, rfl⟩
  have e1 : ∀ a c b, act2 (pair2 e₂ γ (pair2 e' 1 γ)) (hJT e₂ a (hJT e' c b)) = hJT e₂ (act2 γ a) (hJT e' c (act2 γ b)) := fun a c b => by
    rw [action_pair_concat, action_pair_concat, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have scaledBoxBudget : ∀ a b, IsCompatibleWithFrame _ (v *ᵥ t₀) (act2 γ a) b → IsCompatibleWithFrame U (γ⁻¹.1 *ᵥ v *ᵥ t₀) a (act2 γ⁻¹ b) := fun a b w => by
    have := IsCompatibleWithFrame.modularAction x (U := U.map (castMap2 γ).mulVecLin) (inv_mem hγ) w
    rwa [map_inverse_map_eq_self, arithmeticAction_inv_apply2] at this
  have ex : ∀ y, E.TorsionMatrixCompatibility U y → ∃ y', IsCompatibleWithFrame _ (v *ᵥ t₀) (act2 γ y) y' := fun y n =>
    have n' := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 hGammaProp n).1
    (t1 E t₀ _ _ N v hStageBound n' hVSpec).imp fun _ w => ⟨n', w⟩
  obtain ⟨y', w⟩ := ex y n
  obtain ⟨N', d1, d2⟩ := (rowspan_bounds_step scaleChain g s₂ (by decide) g1).1 _ (compatible_of_admissible ((g2 _ _ _).2 ⟨c0, w⟩))
  refine ⟨_, _, fun y n => (ex y n).elim fun y' w => ⟨_, scaledBoxBudget y y' w⟩, ⟨N', d1, PrimeFiltrationFamily.projection_level_map_aut (((x.lv E₂ 3).1 _).1 (inv_mem p)).1 d2⟩,
    fun a c b => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have := admissible_map_of_mem x (inv_mem (inv_mem p)) w
    rw [map_inverse_map_eq_self, inv_inv, e1, g2] at this
    exact ⟨this.1, arithmeticAction_inv_apply2 γ b ▸ scaledBoxBudget a _ this.2⟩
  · have := IsCompatibleWithFrame.modularAction x hγ w.2
    rw [mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    have := admissible_map_of_mem x (inv_mem p) ((g2 _ _ _).2 ⟨w.1, this⟩)
    rwa [← e1, arithmeticAction_inv_apply2] at this

theorem iterated_bound_holds2 (a : OptimalSubvarietyInputs) (t1 : LinearGroup.HeightSizeComparisons) (sl : ZilberPink3.BoundedLieDecomposition) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound) (S : Scheme2) (g : MonotoneWithAckermannLowerBound F) (re : PureShimuraBounds2.AdaptedPolynomialBasis F) (pt : PureShimuraBounds2.EffectiveBounds3.uniformIntegralVectorBound F) :
    RefinementExists (hxPolar F) S := by
  intro g₀ M lv b _ R hAffineFinite E' E₂ e' h e₂ q _ s₂ l z n u ⟨hTraceBounds, N, topGram, hRatioBound⟩
  obtain ⟨𝔮, 𝔟, ambientLie, uPrime, 𝒟, γ, a1, a2, a3, s, hBoundsPull, hγ, hs⟩ := sl g₀ M lv b.r R hAffineFinite.1.1 b.𝔲 l.1 z.1 n.1 u hTraceBounds
  obtain ⟨t, G, p1, ⟨N', p2, hStep16⟩, transpose_mul_killingForm_comm⟩ := exists_avoidance_extension x t1 scaleChain g re pt h q hAffineFinite.2.2.2.1 s₂ n.2 ((b.B.levelPowerOperator_prod.2.1 _ _).1 n.2.1).1 topGram hRatioBound
  obtain ⟨𝔥, hBlockProd, hBlockSpec⟩ := MixedShimura2.BlockLieProducts.exists_paired_lie_with_membership a.l.hMFourth 𝔮 𝔟 ambientLie a1.2.1 s.le.2.1 s.le.2.2.1
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs ambientLie (.inr (.inr rfl))
  have e1 : GrowthBounds.E 20 R ≤ F^[1] R := iterate_bound_step g (m := 0) s₂.1 le_rfl
  have hSpecialLinearOne : ScaleAtLeast65536 (F^[1] R) := le_trans s₂.1 (lt_growth_self g R).le
  have e2 := PureShimuraBounds2.Setup6.segmentProfile (j := 0) hSpecialLinearOne e1 e1
  have hScaleBound := (intStep g s₂.1 (PureShimuraBounds2.Setup6.ad hSpecialLinearOne e2 e2)).trans (iterate_mono_count g (n := 99) (by decide) R)
  replace e1 := e1.trans (iterate_mono_count g (n := 99) (by decide) R)
  have nb : ∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → MixedShimura2.TorsionMatrixCompatibility 𝔟 T := fun T k =>
    (((a.l.hMatrixInput g₀ b.r).2.2 T k.1).2.2.2.1 𝔟 fun A m => k.2.1 A (s.le.1 m)).2 ((k.partner_le a.l).trans s.le.2.1)
  refine ⟨𝔟, 𝔮, ambientLie, uPrime, 𝒟, t, a1, a2, a3, ⟨⟨hBoundsPull.1.1.trans e1, hBoundsPull.1.2.trans e1⟩, hBoundsPull.2.1.trans e1, fun i => (hBoundsPull.2.2.1 i).trans e1,
    le_trans hBoundsPull.2.2.2 (Submodule.span_mono fun _ ⟨m, B, c, d⟩ => ⟨m, B, fun i j => (c i j).trans (Int.ofNat_le.2 e1), d⟩)⟩, s, fun y k => (p1 y k).imp fun _ w => w.2,
    ⟨MixedShimura2.budget_mono2 ⟨γ, hγ, MixedShimura2.BlockLieProducts.mem_span_bounded_conjugates c1 s1⟩ e1, N, topGram.trans (iterate_mono_count g (Nat.zero_le 99) R), hRatioBound⟩, 𝔥, G,
    MixedShimura2.BlockLieProducts.paired_lie_size_le a.l hγ a1.2.1 s.le.1 s.le.2.2.1 hBlockProd e1 hScaleBound (MixedShimura2.BlockLieProducts.mem_span_bounded_conjugates c1 s1) (MixedShimura2.BlockLieProducts.mem_span_bounded_conjugates c2 s2),
    ⟨N', p2.trans (iterate_mono_count g (by decide) R), hStep16⟩, hBlockSpec, fun w w' => ⟨fun ⟨k1_2, k2⟩ => ?_, fun ⟨k, r⟩ => ⟨(hBlockSpec _).2 ⟨_, _, rfl, k, r.2.2.1, r.2.1⟩,
      (transpose_mul_killingForm_comm _ _ _).2 ⟨((h.2.1 _ _).1 (paired_point_mem_domain (B := b.B.up h) ⟨r.2.1.1, r.2.2.2.1.1⟩)).1, r.1.2, r.2.2.2⟩⟩⟩⟩
  obtain ⟨T, T', e, hLower8, hPowEq19, hMulLe18⟩ := (hBlockSpec _).1 k1_2
  obtain ⟨rfl, rfl⟩ := pair_injective e
  obtain ⟨-, hLowerMem, hLiftMem⟩ := (transpose_mul_killingForm_comm _ _ _).1 k2
  exact ⟨hLower8, ⟨nb _ hLower8, hLowerMem⟩, hMulLe18, hPowEq19, hLiftMem⟩
end ShimuraComponentBounds.GraphAvoidanceCharts
