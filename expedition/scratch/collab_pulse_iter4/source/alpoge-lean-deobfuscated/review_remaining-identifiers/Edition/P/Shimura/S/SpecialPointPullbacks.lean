/- Reading edition
Shows special points pull back along compatible coordinate maps, constructs continuous
local sections of the period map, and decomposes mixed points into base and fiber data to
assemble a special point statement.
-/

import P.MixedShimura.C.CornerShiftsAndLiftInvariance
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LevelStructure4
open PureShimura2 MixedDatum Filter Topology Matrix MixedShimura3.L
open Siegel2 (CoordinateFamily)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem special_point_of_pullback {D E : Datum2} {f : Fin D.n → Fin E.n} (h : MixedShimura3.L.LayeredIndex E D f) {u : Vec2 E.n ℝ} (hy : u ∘ f ∈ D.X) (m : E.IsAdmissibleExtension (E.partner u) u)
    (cm : E.IsSpecialPoint u) : D.IsSpecialPoint (u ∘ f) := by
  have hCommute : ∀ a ∈ (E.partner u).map (LinearMap.funLeft ℚ ℚ f), ∀ b ∈ (E.partner u).map (LinearMap.funLeft ℚ ℚ f), ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    have : ad E.L ℚ a *ᵥ b = 0 := (Submodule.mem_bot ℚ).1 (cm.2.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
    exact (h ℚ a b).symm.trans (by rw [this]; rfl)
  have le : D.partner (u ∘ f) ≤ (E.partner u).map (LinearMap.funLeft ℚ ℚ f) := sInf_le ⟨fun a p b q => by rw [hCommute a p b q]; exact zero_mem _,
    mem_real_coordinate_comap_iff.1 (PureShimura2.L.realSpan_le_realSpan_iff.2 (Submodule.le_comap_map _ _) m.2.2)⟩
  exact ⟨hy, le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact hCommute a (le p) b (le q)))⟩
theorem exists_continuous_section (B : MixedDatum g) : ∃ ψ : Vec2 B.IsDirectSumDecomposition.n ℝ → CoordinateFamily g, ∀ τ ∈ Siegel2.siegelProof g, ψ (B.π τ) = τ ∧ ContinuousAt ψ (B.π τ) := by
  obtain ⟨C, c, e⟩ : ∃ C : Vec2 B.IsDirectSumDecomposition.n ℝ → Siegel2.MatrixFamily g ℝ, Continuous C ∧ ∀ τ ∈ Siegel2.siegelProof g, C (B.π τ) = Siegel2.hcLe2 τ :=
    ⟨fun y => (2 : ℝ) • ∑ i, y i • Siegel2.toR (B.ρ (Pi.single i 1)), by fun_prop, fun τ h => (B.sum_single_mul_eq.2.2.2.2.2 τ h).symm⟩
  refine ⟨fun y => ((C y).toBlocks₁₁ * (C y).toBlocks₂₁⁻¹).map Complex.ofReal + Complex.I • ((C y).toBlocks₂₁⁻¹).map Complex.ofReal,
    fun τ h => ?_⟩
  have d : IsUnit (τ.map Complex.im).det := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  constructor
  · simp only [e τ h, Siegel2.hcLe2, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ d,
      nonsing_inv_mul_cancel_right _ _ d]
    ext i j
    exact (congrArg (_ + ·) (mul_comm _ _)).trans (Complex.re_add_im (τ i j))
  have c1 : Continuous fun y => (C y).toBlocks₁₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c2 : Continuous fun y => (C y).toBlocks₂₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have hContInv : ContinuousAt (fun y => (C y).toBlocks₂₁⁻¹) (B.π τ) := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv', e τ h, Siegel2.hcLe2, toBlocks_fromBlocks₂₁]
    exact continuousAt_inv₀ (isUnit_nonsing_inv_det _ d).ne_zero)).comp (f := fun y => (C y).toBlocks₂₁) c2.continuousAt
  have k : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
  have := (k.continuousAt.comp (c1.continuousAt.mul hContInv)).add ((k.continuousAt.comp hContInv).const_smul Complex.I)
  exact this
section
open Siegel2 MixedShimura2 MixedShimura2.C
theorem exists_model_decomposition (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) :
    ∃ V S, T = point2 (tau2 T) V S ∧ ∀ τ, Siegel2.IsAdmissibleExtension (Siegel2.partner (tau2 T)) τ → MixedShimura2.IsAdmissibleExtension (MixedShimura2.partner T) (point2 τ V S) := by
  obtain ⟨v₀, s₀, hyPolar, hw⟩ := (l.subvarSpec g r T h).1
  obtain ⟨m₁, -, mul⟩ := (l.hMFourth g r T h).2.2.2 _ (lift_isLowFixing l v₀ hyPolar)
  have pβ := lift_isLowFixing l (-v₀) hyPolar.neg
  have e := mul _ pβ
  rw [(((l.hOptimalInput g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show jacobiBlockMatrix (1 * 1) _ _ = jacobiBlockMatrix 1 (0 : IsPowerProductForm g r ℚ) 0 by simp [MixedShimura2.scaledBoxBudget],
    ((l.hOptimalInput g r).1 ℚ).2.1, ((G.f.hLTwo _).2.2.1 T).1] at e
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.hMatrixInput g r).2.2 T₁ m₁).1
  obtain ⟨hMem, -, eq, -⟩ := (l.subvarSpec g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, a1, a2⟩ := ((l.subvarSpec g r T₁ m₁).2.1 _ _ _ hMem).1.1 (eq hw ▸ am)
  have up := (tangentRank_invariant_under_lift l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, hSymmetricInput2, -⟩ := (l.hSymmetricInput g r).1 T₁ m₁
  rw [← e1, lift_action_on_model G l _ hyPolar.neg (τ := tau2 T₁) m₁.2 _ hSymmetricInput2] at e
  have hTauEq : tau2 T = tau2 T₁ := (congrArg tau2 e).trans (tau_point_to_model _ _ _)
  rw [hTauEq]
  refine ⟨_, _, e, fun τ hτ => ?_⟩
  obtain ⟨m₂, -, e2, hE3, -⟩ := (l.hSymmetricInput g r).2.1 τ hτ.1 (lowerUnit T₁) _ hSymmetricInput2
  rw [← lift_action_on_model G l _ hyPolar.neg hτ.1 _ hSymmetricInput2]
  refine up _ (eq hw ▸ ((l.subvarSpec g r _ m₂).2.1 _ _ _ hMem).1.2 ?_)
  rw [tau_point_to_model, e2, hE3, (l.subvarSpec g r T₁ m₁).2.2.2 hw]
  exact ⟨hτ, a1, a2⟩
end
theorem special_points_assembly (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) : SpecialPointDensity := fun g r B M c 𝒯 hg l x h => by
  obtain ⟨ψ, hψ⟩ := exists_continuous_section B
  obtain ⟨V, S, e, li⟩ := exists_model_decomposition a.G a.l h.1.1
  have am : ∀ D : Datum2, ∀ u ∈ D.X, D.IsAdmissibleExtension (D.partner u) u := fun D u m => (y.overflow_le_bucket_capacity D ⊥ u (bot_compatible m)).2.2.2.2.1
  have t0 : MixedShimura2.tau2 x.1 ∈ Siegel2.siegelProof g := h.1.1.2
  let f : Vec2 B.E.n ℝ → B.P r := fun u => (MixedShimura2.point2 (ψ (u ∘ (B.e ∘ .inl))) V S, u ∘ (B.e ∘ .inr))
  have fx : x = f (B.flipFirstBlock x) := Prod.ext (by simp only [f]; rwa [flip_inl, (hψ _ t0).1]) (paired_vector_comp_right _ _).symm
  have cf : ContinuousAt f (B.flipFirstBlock x) := ((a.l.hSymmetricInput g r).2.2.2.2.2.1.continuousAt.comp
    (f := fun u : Vec2 B.E.n ℝ => (ψ (u ∘ (B.e ∘ .inl)), V, S)) (((hψ _ t0).2.comp_of_eq (f := fun u : Vec2 B.E.n ℝ => u ∘ (B.e ∘ .inl))
      (continuous_pi fun _ => continuous_apply _).continuousAt flip_inl).prodMk continuousAt_const)).prodMk
    (continuous_pi fun _ => continuous_apply _).continuousAt
  refine closure_closure.le (Set.mem_of_eq_of_mem fx
    (cf.continuousWithinAt.mem_closure ((y.hFiniteRank B.E).2.2 _ _ (am _ _ h.2.1)) ?_))
  rintro u ⟨hu, cm⟩
  obtain ⟨u1, hu1, rfl⟩ := exists_paired_vector B.e u
  obtain ⟨m1, hm1⟩ := (B.levelPowerOperator_prod.2.1 _ _).1 hu.1
  have c1 := special_point_of_pullback (left_projection_preserves_bracket B.levelPowerOperator_prod) (by rwa [paired_vector_comp_left]) (am _ _ hu.1) cm
  have c2 := special_point_of_pullback (right_projection_preserves_bracket B.levelPowerOperator_prod) (by rwa [paired_vector_comp_right]) (am _ _ hu.1) cm
  rw [paired_vector_comp_left] at c1
  rw [paired_vector_comp_right] at c2
  have a0 := ((a.G.f.hLocalUniformization g).2.2.2.2 _ t0).1
  obtain ⟨d1, d2⟩ := (d g _ _ _ B.sum_single_mul_eq).2 _ t0
  have w := mem_real_coordinate_comap_iff.1 (PureShimura2.L.realSpan_le_realSpan_iff.2 ((left_projection_preserves_bracket B.levelPowerOperator_prod).partner (y := B.flipFirstBlock x) (flip_inl (x := x) ▸ mem_X h.1.1)) hu.2)
  rw [Pi.sub_comp, flip_inl, paired_vector_comp_left, d1] at w
  obtain ⟨τ, w', rfl⟩ := (Set.ext_iff.1 (d2 _ a0.2.1).2.1 u1).2 ⟨m1, w⟩
  have hUp := (li τ ⟨w'.1, a0.2.1, by simpa using add_mem w'.2 a0.2.2⟩).up (h.1.partner_le a.l) h.1.2.1
  have am' := ((a.l.hMatrixInput g r).2.2 _ hUp.1).1
  have hyPolar : MixedShimura2.Special2.depth4 (⊥ : MixedShimura2.Sub r) := fun S u => by rw [(Submodule.mem_bot ℚ).1 u]; exact isSymm_zero
  have nm := projected_comap_dim_and_locus (B := B) a d ((hull_admissible a hyPolar hUp.1).left_combined_of_linear_input a.l)
  rw [hull_comap_eq_partner a d hyPolar hUp.1, MixedShimura2.C.tau_point_to_model] at nm
  have q := ((y.energyBounds _ ⊥ _ (bot_compatible m1)).2.1 _ nm.1 (locus_mono bot_le)).2 ((((y.hFiniteRank _).2.1 _ m1).1 c1).le.trans (Nat.zero_le _))
  simp only [f, paired_vector_comp_left, paired_vector_comp_right, (hψ τ w'.1).1]
  refine map_mem_closure (f := fun T => ((T, hu1) : B.P r)) (continuous_id.prodMk continuous_const) (a.b.hBoundInput4 g r M c 𝒯 hg _ _ am')
    fun T hT => ⟨⟨h.1.mem_lie_domain_iff_admissible.2 ((am'.mem_lie_domain_iff_admissible.1 hT.1).up (hUp.partner_le a.l) h.1.2.1), ?_⟩, hT.2, c2⟩
  have k := (q.ge (nm.2.2 T (MixedShimura2.locus_mono le_sup_left _ hT.1))).2
  rw [real_span_bot, Submodule.mem_bot, sub_eq_zero] at k
  show LinearGroup.prob B.e (B.π (MixedShimura2.tau2 T)) hu1 ∈ _
  rw [k]
  exact locus_mono (show B.E.partner (B.flipFirstBlock x) ≤ l.2 from sInf_le ⟨h.2.2.1, h.2.2.2⟩) hu
end MixedShimura3.LevelStructure4
