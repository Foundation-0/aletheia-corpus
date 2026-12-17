/- Reading edition
Studies sign matrices built from three vectors, showing proportionality decomposes into
components, norms are bounded below by products, and projector determinant data is stable
under divisibility and tensoring.
-/

import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.PureShimura.W.WronskianCuspSmallnessAndRegularity
import P.PureShimura.A.AutomorphyFactorTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
open PureShimura2 PureShimura2.L Matrix PureShimura2.ModelValuationsAndHeights.K PureShimura2.ModularFunctionBounds.GradedRelations Filter Topology
open Siegel2 (NonzeroScalarProportional)
open W (reindexRat realSquareMatrix CoordinateRankEmbedding)
section
variable {κ κ' : Type} {a a' a'' : κ → ℂ} {b b' c c' : κ' → ℂ}
theorem hOrderAux : NonzeroScalarProportional a a' → NonzeroScalarProportional a' a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem point2 : NonzeroScalarProportional a a' → NonzeroScalarProportional a' a'' → NonzeroScalarProportional a a'' := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem dominanceTransferBound (h : NonzeroScalarProportional a a') (n : a ≠ 0) : a' ≠ 0 := let ⟨_, h, e⟩ := h; e ▸ smul_ne_zero h n
theorem proportional_of_cross_eq (n : a ≠ 0) (n' : a' ≠ 0) (h : ∀ i j, a i * a' j = a j * a' i) : NonzeroScalarProportional a a' := by
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 n
  have e : a' = (a' i / a i) • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h i j
  exact ⟨_, fun z => n' (by rw [e, z, zero_smul]), e⟩
theorem proportional_components_of_signMatrix (n : signMatrix a b c ≠ 0) (h : NonzeroScalarProportional (signMatrix a b c) (signMatrix a' b' c')) : NonzeroScalarProportional a a' ∧ NonzeroScalarProportional b b' ∧ NonzeroScalarProportional c c' := by
  obtain ⟨⟨i, j, k⟩, u : a i * (b j * c k) ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨t, t0, e⟩ := h
  replace e : ∀ i j k, a' i * (b' j * c' k) = t * (a i * (b j * c k)) := fun i j k => congrFun e (i, j, k)
  have v := (e i j k).trans_ne (mul_ne_zero t0 u)
  simp only [mul_ne_zero_iff] at u v
  obtain ⟨⟨u1, hUMiddle, hULast⟩, v1, v2, v3⟩ := And.intro u v
  refine ⟨⟨t * (b j * c k) / (b' j * c' k), by positivity, funext fun l => ?_⟩, ⟨t * (a i * c k) / (a' i * c' k), by positivity,
    funext fun l => ?_⟩, t * (a i * b j) / (a' i * b' j), by positivity, funext fun l => ?_⟩ <;>
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exacts [by linear_combination e l j k, by linear_combination e i l k, by linear_combination e i j l]
variable [Fintype κ] [Fintype κ']
theorem digitIndex {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ * t ≤ C) : ‖a‖ * t ≤ C := by
  have e : ∀ x : ℝ, x * t = ‖t‖ * x := fun x => by rw [Real.norm_of_nonneg ht, mul_comm]
  rw [e, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_smul t (a i)).trans_le (e _ ▸ h i)
theorem norm_mul_le_signMatrix_norm : ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖signMatrix a b c‖ := by
  refine digitIndex (by positivity) (norm_nonneg _) fun i => ?_
  rw [mul_left_comm]
  refine digitIndex (by positivity) (norm_nonneg _) fun j => ?_
  rw [← mul_assoc, mul_comm]
  refine digitIndex (by positivity) (norm_nonneg _) fun k => le_of_eq_of_le ?_ (norm_le_pi_norm (signMatrix a b c) (i, j, k))
  simp only [signMatrix, norm_mul]; ring
theorem signMatrix_single_dot [DecidableEq κ'] (i : κ') : signMatrix a (Pi.single i 1) (Pi.single i 1) ⬝ᵥ signMatrix a' b c = (a ⬝ᵥ a') * (b i * c i) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_eq_single (i, i) (fun p _ h => ?_) (by simp)).trans (by simp [signMatrix, mul_assoc])
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h) <;> simp [signMatrix, Pi.single_eq_of_ne h]
end
variable {D : Datum2} {x y : Vec2 D.n ℝ} {α : SquareMatrix D.n ℚ} {M M' w w' r Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ}
theorem projectorPairDet_of_dvd (E : CoordinateRankEmbedding D M w z Δ) (p : 0 < M') (d : M ∣ M') : leftKer D M' w z :=
  ⟨fun i => homogeneous_of_dvd_level (E.coordForm i) d, fun k f h => ModularFunctionBounds.logDisc.exists_const_bound_of_integral (E.int M' k f p h)⟩
theorem projectorPairDet_signMatrix {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : Vec2 D.n ℝ → κ → ℂ} {b c : Vec2 D.n ℝ → κ' → ℂ} (p : 0 < w) (ha : leftKer D M w a)
    (hb : leftKer D M w' b) (hc : leftKer D M w' c) : leftKer D M (w + (w' + w')) fun x => signMatrix (a x) (b x) (c x) := by
  refine ⟨fun i => homogeneous_mul (ha.1 _) (homogeneous_mul (hb.1 _) (hc.1 _)), fun k f h => ?_⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩, C₃, h3⟩ := And.intro (ha.2 _ _ (homogeneous_pow3 h w)) (And.intro (hb.2 _ _ (homogeneous_pow3 h w')) (hc.2 _ _ (homogeneous_pow3 h w')))
  refine ⟨|C₁| * (|C₂| * |C₃|) + 1, fun y hy => le_of_pow_le_pow_left₀ (n := w + (w' + w')) (by omega) (by positivity) ?_⟩
  have u : ∀ {s C t : ℝ}, s ≤ C * t → 0 ≤ t → s ≤ |C| * t := fun h t => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t)
  have k1_2 := u (h1 y hy) (by positivity)
  have k2 := u (h2 y hy) (by positivity)
  have hLower8 := u (h3 y hy) (by positivity)
  rw [norm_pow] at k1_2 k2 hLower8
  rw [mul_pow, ← pow_mul, mul_comm k, pow_add ‖f y‖, pow_add ‖f y‖]
  generalize (w + (w' + w')) * k = n at k1_2 k2 hLower8
  calc _ ≤ |C₁| * ‖a y‖ ^ n * (|C₂| * ‖b y‖ ^ n * (|C₃| * ‖c y‖ ^ n)) := by gcongr
    _ = |C₁| * (|C₂| * |C₃|) * (‖a y‖ * (‖b y‖ * ‖c y‖)) ^ n := by ring
    _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega)))
      (pow_le_pow_left₀ (by positivity) norm_mul_le_signMatrix_norm n) (by positivity) (by positivity)
theorem fixed_vector_in_eigenspaces_zero {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {p : ℂ → Prop} (h : ¬p 1) {u : V} (e : T u = u)
    (m : u ∈ ⨆ l, ⨆ _ : p l, T.eigenspace l) : u = 0 := by
  have l : (⨆ l, ⨆ _ : p l, T.eigenspace l) ≤ ⨆ l, ⨆ _ : l ≠ 1, T.eigenspace l := biSup_mono fun l a b => h (b ▸ a)
  exact Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep 1) u (Module.End.mem_eigenspace_iff.2 (e.trans (one_smul _ _).symm)) (l m)
theorem projection_mulVec {v : Vec2 D.n ℝ} (hy : y ∈ D.X) (vp : v ∈ D.pp y) : D.pm y *ᵥ permutationTags v = (2 : ℂ)⁻¹ • (Complex.I • permutationTags (ad D.L ℝ y *ᵥ v) + permutationTags v) := by
  have e : permutationTags (-v) = -permutationTags v := funext fun _ => Complex.ofReal_neg _
  rw [Datum2.pm, Datum2.complexAdjoint, ad_complexify, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ← complexify_mulVec2, ← complexify_mulVec2, ad_sq_on_pp_eq_neg hy vp, e, sub_neg_eq_add]
theorem eq_of_fixed (gp : SubdataAndModularForms.QuadraticFieldExtensionBound) (N : FormAlgebra D y α) (hy : y ∈ D.X) (hx : x ∈ D.X) (e : reindexRat α x = x) : x = y := by
  obtain ⟨g1, g2, hGroupCondition, O, π, -, p1, le⟩ := N
  obtain ⟨v, vp, ex, h⟩ := ((gp D).2.2.2.2 y hy).2.2.1 x hx
  replace h : realMatrix α *ᵥ v = v := h (realMatrix α) ((gp D).2.2.1 (realMatrix α) g2).1 e hGroupCondition
  have h2 : realMatrix α *ᵥ ad D.L ℝ y *ᵥ v = ad D.L ℝ y *ᵥ v := by
    rw [mulVec_mulVec, realMatrix_mul_ad_eq_ad_mul g1.1.2.2, show realMatrix α *ᵥ y = y from hGroupCondition, ← mulVec_mulVec, h]
  have m := le (LinearMap.mem_range_self _ (permutationTags v))
  rw [mulVecLin_apply, projection_mulVec hy vp] at m
  generalize ad D.L ℝ y *ᵥ v = u at h2 m
  have k : ∀ a, realMatrix α *ᵥ a = a → (scaleFactor5.ratMatrixToComplex D α).mulVecLin (permutationTags a) = permutationTags a := fun a h => (complexify_mulVec2 (realMatrix α) a).symm.trans (congrArg permutationTags h)
  have z := fixed_vector_in_eigenspaces_zero (fun a => p1.ne (a.symm.trans (map_one _))) (by rw [map_smul, map_add, map_smul, k u h2, k v h]) m
  have v0 : v = 0 := funext fun i => by
    have : Complex.I * (u i : ℂ) + (v i : ℂ) = 0 := congrFun ((smul_eq_zero.1 z).resolve_left (by norm_num)) i
    simpa using congrArg Complex.re this
  rw [ex, v0, ad_zero, NormedSpace.exp_zero, one_mulVec]

theorem projective_image_core_assembly : DiagonalIsolationReduction := fun hMonoElt gp hControlledTensor derivation_eq_fderiv_chart D M w r z z' Δ M₁ w₁ r₁ z₁ Δ₁ α y hy E E₁ N hMDvd dl hRingHomBound => by
  classical
  obtain ⟨-, M0, d3, hPosCondition, -⟩ := E₁.pos
  have hCoordDependence := projectorPairDet_signMatrix hPosCondition (projectorPairDet_of_dvd E₁ M0 dvd_rfl) (projectorPairDet_of_dvd E M0 hMDvd) dl
  obtain ⟨nz, -, hTensorConclusion⟩ := hControlledTensor D M₁ _ _ _ M0 d3 (by omega) hCoordDependence
  obtain ⟨β, hβ⟩ := (hMonoElt D).1
  obtain ⟨cd, c⟩ := ModelValuationsAndHeights.K.ex hMonoElt hβ
  have hCongruenceLeThree : ∀ {M}, 3 ∣ M → D.level2 M ≤ D.level2 3 := fun d =>
    Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  refine ⟨hCoordDependence, fun p₁ p hPairCondition q => ?_⟩
  obtain ⟨a, a0, hASpec⟩ := E₁.exists_uniform_bound8 y hy
  obtain ⟨i, hi : p i ≠ 0⟩ := Function.ne_iff.1 (dominanceTransferBound q (coord_ne_zero_of_mem E hy))
  have n0 : 0 < ‖(a ⬝ᵥ p₁) * (p i * p i)‖ := norm_pos_iff.2 (mul_ne_zero (by
    obtain ⟨s, s0, rfl⟩ := hPairCondition
    rw [dotProduct_smul]; exact mul_ne_zero s0 a0) (mul_ne_zero hi hi))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt n0 ‖signMatrix p₁ p p‖
  obtain ⟨K, k1_2, k2, hLower8⟩ := hASpec ε ε0
  have U : ∀ᶠ x in 𝓝 y, x ∈ D.X → ∀ γ ∈ D.level2 3, reindexRat α x = act2 γ x → γ = 1 := ((continuous_id.prodMk
    (continuous_const.matrix_mulVec continuous_id : Continuous (reindexRat α))).tendsto' y (y, y) (Prod.ext rfl N.2.2.1)).eventually (derivation_eq_fderiv_chart D y hy)
  have V := k2.eventually_forall_of_forall_eventually (x₀ := (p₁, p)) (P := fun q x => x ∈ D.X → NonzeroScalarProportional (z₁ x) q.1 → ∃ γ ∈ D.level2 M₁,
      act2 γ x ∈ D.X → ∀ γ' ∈ D.level2 3, reindexRat α (act2 γ x) = act2 γ' (act2 γ x) → γ' = 1) fun x hx => by
    by_cases h : NonzeroScalarProportional (z₁ x) p₁
    · obtain ⟨γ, g, e⟩ := E₁.sep x (k1_2 hx) y hy (point2 h (hOrderAux hPairCondition))
      exact (((continuous_const.matrix_mulVec continuous_snd : Continuous fun t : _ × _ => act2 γ t.2).tendsto' ((p₁, p), x) y e.symm).eventually U).mono
        fun t u _ _ => ⟨γ, g, u⟩
    · obtain ⟨j, l, ne⟩ : ∃ j l, z₁ x j * p₁ l - z₁ x l * p₁ j ≠ 0 := by_contra fun n =>
        h (proportional_of_cross_eq (coord_ne_zero_of_mem E₁ (k1_2 hx)) (dominanceTransferBound hPairCondition (coord_ne_zero_of_mem E₁ hy)) fun j l => by_contra fun m => n ⟨j, l, sub_ne_zero.2 m⟩)
      have hContinuousWithinMul : ∀ j l, ContinuousWithinAt (fun t : ((Fin r₁ → ℂ) × (Fin r → ℂ)) × Vec2 D.n ℝ => z₁ t.2 j * t.1.1 l) {t | t.2 ∈ D.X} ((p₁, p), x) :=
        fun j l => ContinuousWithinAt.mul (f := fun t : _ × _ => z₁ t.2 j) (g := fun t : ((Fin r₁ → ℂ) × _) × _ => t.1.1 l)
          (ContinuousWithinAt.comp (g := fun x => z₁ x j) (f := Prod.snd) (x := ((p₁, p), x)) (c.continuous_level_four_map (E₁.coordForm j).1.1 x (k1_2 hx))
            continuousWithinAt_snd fun _ => id) (Continuous.continuousWithinAt (by fun_prop))
      refine (eventually_nhdsWithin_iff.1 (((hContinuousWithinMul j l).sub (hContinuousWithinMul l j)).tendsto.eventually_ne ne)).mono fun t u m ⟨s, _, e⟩ => (u m ?_).elim
      change z₁ t.2 j * t.1.1 l - z₁ t.2 l * t.1.1 j = 0
      rw [show t.1.1 = s • z₁ t.2 from e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have W : ∀ᶠ t : (Fin r₁ → ℂ) × (Fin r → ℂ) in 𝓝 (p₁, p), ‖signMatrix t.1 t.2 t.2‖ * ε < ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖ :=
    (isOpen_lt (f := fun t : (Fin r₁ → ℂ) × (Fin r → ℂ) => ‖signMatrix t.1 t.2 t.2‖ * ε) (g := fun t => ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖)
      (by unfold signMatrix; fun_prop) (by fun_prop)).mem_nhds hε
  filter_upwards [V, W] with t v u frameZeroSet
  obtain ⟨x, hx, pa⟩ := hTensorConclusion (signMatrix a (Pi.single i 1) (Pi.single i 1)) _ ε K k1_2 k2 (fun x hx => by
    rw [signMatrix_single_dot, norm_mul, norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left norm_mul_le_signMatrix_norm ε0.le)
    rw [← mul_assoc ε]
    gcongr
    exacts [hLower8 x hx, norm_le_pi_norm _ i, norm_le_pi_norm _ i]) frameZeroSet (by rwa [signMatrix_single_dot, mul_comm ε])
  obtain ⟨γ, g, v⟩ := v x hx (k1_2 hx) (proportional_components_of_signMatrix (nz x (k1_2 hx)) pa).1
  have m := EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (isAut_unipotent_real (hCongruenceLeThree d3 g)) (k1_2 hx)
  have e : signMatrix _ _ _ = D.idx5 (γ.1.map Int.cast) x ^ _ • signMatrix _ _ _ := funext fun o => (hCoordDependence.1 o).2 γ g x (k1_2 hx)
  obtain ⟨hScalarRelation, hScalarBound, hIndexBound⟩ := proportional_components_of_signMatrix (nz _ m) (point2 (hOrderAux ⟨_, fun h => nz _ m (by rw [e, h, zero_smul]), e⟩) pa)
  obtain ⟨γ', g', e'⟩ := E.sep _ m _ (N.1.1.2.2.2 _ m) (point2 hScalarBound (hOrderAux (point2 (hRingHomBound _ m) hIndexBound)))
  have := eq_of_fixed gp N hy m (by rw [show reindexRat α _ = _ from e', v m γ' (hCongruenceLeThree E.pos.2.2.1 g') e']; exact (congrArg (· *ᵥ _) cast_integral_matrix_one).trans (one_mulVec _))
  exact this ▸ ⟨hScalarRelation, hScalarBound⟩

end PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
