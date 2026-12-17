/- Reading edition
Introduces a predicate for functions that extend analytically to frames, grow polynomially
under the arithmetic action and transform by a character, and shows coordinates and theta
functions give weighted frame forms.
-/

import P.Shimura.S.SymplecticEmbeddingOfDomain

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.EmbeddingCompatibility
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedShimura3.LocalUniformization
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2 periodGraphQuotient periodGraphInclusion)
open Siegel2.AnalyticUniformization (upperTriangularCoords sym)
open MixedShimura2 (toSubmodule2 scaledBoxBudget LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance local_rules tau2 lowerUnit hSignSq siegelBlockMatrices IsPowerProductForm ReducedFourVertexData e3)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {χ χ' : Vec2 n ℚ} {φ φ' : Vec2 n ℂ → ℂ}
abbrev automorphismEntrySum (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (a : {a // IsAut2 D μ₀ a}) : ℝ := ∑ i, ∑ j, |a.1 i j|
structure TaggedIndex (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (χ : Vec2 n ℚ) (φ : Vec2 n ℂ → ℂ) : Prop where
  ho : ∃ f : Frame2 D μ₀ → ℂ, ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  translate_mem2 : ∀ μ ∈ hermitianDomain2 D μ₀, (fun a => φ (local_rules a.1⁻¹ *ᵥ μ)) ∈ polynomialGrowthSubalgebra (automorphismEntrySum D μ₀)
  finiteIndex : ∀ s ∈ G D ℂ 2, ∀ μ ∈ hermitianDomain2 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = MixedShimura2.hIdem4 (splitting_map ℂ χ ⬝ᵥ s) * φ μ
theorem expTwoPiI_zero_char (s : Vec2 n ℂ) : MixedShimura2.hIdem4 (splitting_map ℂ 0 ⬝ᵥ s) = 1 := by simp [MixedShimura2.hIdem4, splitting_map, dotProduct]
theorem TaggedIndex.c (c : ℂ) : TaggedIndex D μ₀ 0 fun _ => c :=
  ⟨⟨fun _ => c, fun _ _ _ => ⟨analyticAt_const, rfl⟩⟩, fun _ _ => (polynomialGrowthSubalgebra _).algebraMap_mem c, fun _ _ _ _ => by rw [expTwoPiI_zero_char, one_mul]⟩
theorem TaggedIndex.mul (h : TaggedIndex D μ₀ χ φ) (h' : TaggedIndex D μ₀ χ' φ') : TaggedIndex D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩,
    fun μ m => mul_mem (h.translate_mem2 μ m) (h'.translate_mem2 μ m), fun s a μ m => by
      rw [h.finiteIndex s a μ m, h'.finiteIndex s a μ m, show splitting_map ℂ (χ + χ') = splitting_map ℂ χ + splitting_map ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        MixedShimura2.hIdem4, MixedShimura2.hIdem4, MixedShimura2.hIdem4, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
theorem TaggedIndex.sum2 {ι : Type} (t : Finset ι) {φ : ι → Vec2 n ℂ → ℂ} (h : ∀ i ∈ t, TaggedIndex D μ₀ χ (φ i)) : TaggedIndex D μ₀ χ fun μ => ∑ i ∈ t, φ i μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (TaggedIndex D μ₀ χ) (fun _ _ h h' => ⟨h.ho.elim fun f p => h'.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩, fun μ m => add_mem (h.translate_mem2 μ m) (h'.translate_mem2 μ m),
      fun s a μ m => by rw [Pi.add_apply, h.finiteIndex s a μ m, h'.finiteIndex s a μ m, Pi.add_apply, mul_add]⟩)
    ⟨(TaggedIndex.c 0).ho, (TaggedIndex.c 0).translate_mem2, fun _ _ _ _ => (mul_zero _).symm⟩ h
theorem TaggedIndex.degree_le_of_bounded_shear {ι : Type} {χ : ι → Vec2 n ℚ} {φ : ι → Vec2 n ℂ → ℂ} (h : ∀ i, TaggedIndex D μ₀ (χ i) (φ i)) (β : ι → ℕ) (t : Finset ι) :
    TaggedIndex D μ₀ (∑ i ∈ t, β i • χ i) fun μ => ∏ i ∈ t, φ i μ ^ β i := by
  induction t using Finset.cons_induction with
  | empty => exact .c 1
  | cons i t _ ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    refine .mul ?_ ih
    induction β i with
    | zero => simpa using TaggedIndex.c 1
    | succ k integrable_fderiv_smul => simpa only [pow_succ, succ_nsmul] using integrable_fderiv_smul.mul (h i)
variable (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D)
include idealUnit h₀
theorem inv_action_mem_domain (a : {a // IsAut2 D μ₀ a}) {μ} (m : μ ∈ hermitianDomain2 D μ₀) : local_rules a.1⁻¹ *ᵥ μ ∈ hermitianDomain2 D μ₀ :=
  ((idealUnit n D μ₀ h₀).1 _ _ a.2 a.2).2.2.2.2.le ⟨μ, m, rfl⟩
theorem TaggedIndex.exists_weight_zero_form (h : TaggedIndex D μ₀ χ φ) : ∃ f, IsWeightedFrameForm D μ₀ 0 χ f ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → f F = φ μ := by
  obtain ⟨f, p⟩ := h.ho
  refine ⟨f, ⟨fun F ⟨μ, m⟩ => (p μ F m).1.analyticWithinAt, fun μ F m u d => ?_, fun s a μ F m => ?_, fun μ F m => ?_⟩, fun μ F m => (p μ F m).2⟩
  · rw [pow_zero, mul_one, (p μ F m).2]
    refine (p μ (of F * u :) ⟨m.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans m.2.2⟩).2
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, m.2.1, Matrix.neg_mul]
  · rw [(p μ F m).2, ← h.finiteIndex s a μ m.1]
    exact (p _ _ (survives (hHalfBound a) m (((idealUnit n D μ₀ h₀).2.1 μ m.1).1 _ ((G D ℂ 2).neg_mem a)))).2
  · obtain ⟨C, N, b⟩ := h.translate_mem2 μ m.1
    refine ⟨C, N, fun a ha => (congrArg _ (p _ _ (survives (aut_preserves_and_inverse ha) m (inv_action_mem_domain idealUnit h₀ ⟨a, ha⟩ m.1))).2).trans_le ((b ⟨a, ha⟩).trans_eq ?_)⟩
    rw [abs_of_nonneg (by positivity)]
theorem inv_action_growth {μ} (m : μ ∈ hermitianDomain2 D μ₀) : scaleFactor6 (polynomialGrowthSubalgebra (automorphismEntrySum D μ₀)) fun a => local_rules a.1⁻¹ *ᵥ μ := by
  obtain ⟨C, N, b⟩ := ((idealUnit n D μ₀ h₀).2.1 μ m).2.2
  have k : weights5 (polynomialGrowthSubalgebra (automorphismEntrySum D μ₀)) fun a => local_rules a.1 := fun i j => ⟨1, 1, fun a => (norm_real _).trans_le (by
    rw [one_mul, pow_one, Real.norm_eq_abs]; linarith [entry_le_sum_sum (fun i j => abs_nonneg (a.1 i j)) i j, le_abs_self (automorphismEntrySum D μ₀ a)])⟩
  have p := ((has_polynomial_growth_const 1).add (has_polynomial_growth_pi_norm fun i => k.of_matrix_entries.bilinear (.const μ) toLin'.toLinearMap (LinearMap.proj i))).scale2 C N
  exact (weights5.of_matrix_entries (F := fun a : {a // IsAut2 D μ₀ a} => local_rules a.1⁻¹) fun i j => p.le fun a => (norm_real _).trans_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (b a.1 a.2 i j))).bilinear (.const μ) toLin'.toLinearMap
omit idealUnit h₀ in
theorem holomorphic {κ : Type} [Fintype κ] {p : Vec2 n ℂ → κ → ℂ} (h : ∀ k, (fun z => p z.1 k) ∈
    embed2 {z : Vec2 n ℂ × Frame2 D μ₀ | IsAdaptedFrame2 D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2) {ψ : (κ → ℂ) → ℂ}
    (a : ∀ μ ∈ hermitianDomain2 D μ₀, AnalyticAt ℂ ψ (p μ) ∧ ψ (p μ) = φ μ) : ∃ f : Frame2 D μ₀ → ℂ, ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ := by
  obtain ⟨ω, q⟩ := exists_analytic_extension2 h
  exact ⟨fun F => ψ (ω fun p => F p.1 p.2), fun μ F m => ⟨(a μ m.1).1.comp_of_eq' ((q (μ, F) m).1.comp_of_eq'
    ((ContinuousLinearMap.pi fun p : _ × _ => (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ => Vec2 (complexDimension2 D μ₀) ℂ) p.1)).analyticAt F) rfl) (q (μ, F) m).2, (congrArg ψ (q (μ, F) m).2).trans (a μ m.1).2⟩⟩
variable {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs)
def stepIndex (v : Vec2 r ℚ) (i : Fin n) : ℚ := -(v ⬝ᵥ centralBlock2 (e.ρ (Pi.single i 1)) *ᵥ v) / 2
omit idealUnit h₀ in
theorem character_pairing_eq {R : Type} [Field R] [CharZero R] (v : Vec2 r ℚ) (s : Vec2 n R) :
    splitting_map R (stepIndex e v) ⬝ᵥ s = -(splitting_map R v ⬝ᵥ centralBlock2 (scalarExtensionRepresentation e R s) *ᵥ splitting_map R v) / 2 := by
  rw [show centralBlock2 (scalarExtensionRepresentation e R s) = ∑ i, s i • hqMem3 R (centralBlock2 (e.ρ (Pi.single i 1))) by
    ext; simp [centralBlock2, scalarExtensionRepresentation, hqMem3, Fintype.linearCombination_apply, Matrix.sum_apply], sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, ratCastMatrix_mulVec_ratCastVec]
  simp only [splitting_map, stepIndex, dotProduct, smul_eq_mul]
  push_cast; ring
include a x
theorem coord_tagged_character (M : ℕ) (k) : TaggedIndex D μ₀ (stepIndex e (MixedShimura2.pairIndicator k.1)) fun μ => MixedShimura2.co M (e.σ μ).1 k := by
  obtain ⟨-, -, 𝓗, h1, -, -, h2, -⟩ := a.hMax2 g r
  have hH := (h1 _).1 (h2 M k)
  have c := fun μ m => sym_of_is_symm (point2 e (μ := μ) m).1.1
  refine ⟨holomorphic (p := fun μ => upperTriangularCoords (e.σ μ).1) (fun p => (frame_entries_definable e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth idealUnit h₀ x.ch x.aut).1 _ _) fun μ m =>
    ⟨hH.1 _ ((c μ m).symm ▸ (point2 e m).1 :), by rw [c μ m]⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · have := tagCoordMap a.l.hML2 a.l.hSymmetricInput a.l.hMFourth (fun b => (point2 e (inv_action_mem_domain idealUnit h₀ b m)).1) (by
      simp only [fun b => (point2 e (inv_action_mem_domain idealUnit h₀ b m)).2.2.2]
      exact hMax2 ((inv_action_growth idealUnit h₀ m).ratio_scalar_descends ((2 * I) • scalarExtensionRepresentation e ℂ)))
      (fun b => imag_part_invariant_aut e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth ((idealUnit n D μ₀ h₀).1 _ _ b.2 b.2).2 m) hH
    simpa only [fun b => c _ (inv_action_mem_domain idealUnit h₀ b m)] using this
  · have h' := (G D ℂ 2).neg_mem h
    obtain ⟨-, p1, p2, hP3⟩ := shift e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth idealUnit h₀ m h'
    rw [(((a.b.hB1 g r).1 _ (point2 e (((idealUnit n D μ₀ h₀).2.1 μ m).1 _ h')).1).2.2.2 M k).1, (((a.b.hB1 g r).1 _ (point2 e m).1).2.2.2 M k).1,
      p1, p2, hP3, character_pairing_eq, map_neg, show ∀ X : MatrixFamily (g + r) ℂ, centralBlock2 (-X) = -centralBlock2 X from fun _ => rfl, add_mulVec, neg_mulVec, dotProduct_add,
      dotProduct_neg, add_div, Siegel2.ex, mul_add, Complex.exp_add, ← mul_assoc, mul_comm]
    rfl
theorem theta_tagged_trivial {θ} (h : θ ∈ B.D.polynomialGrowthFunctions) : TaggedIndex D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.holomorphic_axioms_of_frame B.D).2.1 θ h.1).2.1
  obtain ⟨C, N, b⟩ := h.2
  refine ⟨holomorphic (fun k => (frame_entries_definable e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth idealUnit h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (point2 e m).2.1, rfl⟩, (q _ (point2 e m).2.1).symm⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · refine (((has_polynomial_growth_const 1).add (has_polynomial_growth_pi_norm fun i => (inv_action_growth idealUnit h₀ m).ratio_scalar_descends (I • (hqMem3 ℂ e.α).mulVecLin) (LinearMap.proj i))).scale2 C N).le fun t =>
      (b _ (point2 e (inv_action_mem_domain idealUnit h₀ t m)).2.1).trans_eq ?_
    congr 3
    exact Eq.trans (by simp [Pi.norm_def, permutationTags]) (congrArg _ (point2 e (inv_action_mem_domain idealUnit h₀ t m)).2.2.1)
  · rw [(shift e a.G.f.hCoefficientNorm a.l.hML2 a.l.hMFourth idealUnit h₀ m ((G D ℂ 2).neg_mem h)).1, expTwoPiI_zero_char, one_mul]
theorem exists_frame_form_coord (M : ℕ) (k) : ∃ χ f, IsWeightedFrameForm D μ₀ 0 χ f ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → f F = MixedShimura2.co M (e.σ μ).1 k :=
  ⟨_, (coord_tagged_character idealUnit h₀ e a x M k).exists_weight_zero_form idealUnit h₀⟩
theorem exists_frame_form_theta {θ} (h : θ ∈ B.D.polynomialGrowthFunctions) : ∃ f, IsWeightedFrameForm D μ₀ 0 0 f ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → f F = θ (e.σ μ).2 :=
  (theta_tagged_trivial idealUnit h₀ e a x h).exists_weight_zero_form idealUnit h₀
omit h₀ in
theorem coordinate_closed_implies_growth_closed : CoordinateClosedImpliesGrowthClosed := fun g => ⟨1, one_pos, fun M _ _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, hS2⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → Vec2 n ℚ, (∀ i, TaggedIndex D μ₀ (χ i) fun μ => MixedDatum.stateAt 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (TaggedIndex.degree_le_of_bounded_shear (coord_tagged_character idealUnit h₀ e a x M) (𝒟.α i.1) _).mul (theta_tagged_trivial idealUnit h₀ e a x (b.holomorphic i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.hML2 g r).2.2.1 𝔲 _).1 ((e.hyPolar.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => character_pairing_eq e v y
    simp only [ratCastVec_rat, lieEmbed_rat, q, central_block_of_block_matrix] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (TaggedIndex.sum2 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, MixedDatum.stateAt 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (TaggedIndex.c _).mul (TaggedIndex.degree_le_of_bounded_shear G β β.support)).exists_weight_zero_form idealUnit h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], hS2⟩⟩
end MixedShimura3.EmbeddingCompatibility
