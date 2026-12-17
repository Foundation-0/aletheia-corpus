/- Reading edition
Shows integral symplectic matrices are symplectic over any field, and under suitable
hypotheses the trace form on the complex span of a Lie algebra is nondegenerate with an
orthogonal projection, used in assembly results.
-/

import P.MixedShimura.C.ComplexSpanBlockMatrixAlgebra
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem arithmetic_matrix_mem_symplectic_group (R : Type) [Field R] (γ : SubFamily g) : repMatrix R γ ∈ symplecticGroup (Fin g) R := by
  have h := congrArg (fun x : MatrixFamily g ℤ => x.map (Int.castRingHom R)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, map_J] at h
  exact SymplecticGroup.mem_iff.2 h
theorem inv_arithmetic_matrix (R : Type) [Field R] (γ : SubFamily g) : (repMatrix R γ)⁻¹ = repMatrix R γ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← cast_mul7, mul_inv_cancel, cast_one4])

theorem cocycle_assembly_proof : MainImplication4 := by
  intro m1 hRhoInvMulRho _ dg g r Γ _ π b c B L A a ha ⟨s₀, t₀, hs0Spec, hNondeg⟩ x hx S hS
  classical
  let W := ℚ × ↥(infSymplecticSubmodule g ℚ) × IsPowerProductForm g r ℚ × ReducedFourVertexData r ℚ
  let Y : W →ₗ[ℚ] MatrixFamily (g + r) ℚ := lieBlockLinearMap m1 ℚ ∘ₗ LinearMap.id.prodMap ((infSymplecticSubmodule g ℚ).subtype.prodMap LinearMap.id)
  have hY : ∀ w : W, Y w = toSubmodule2 w.1 w.2.1.1 w.2.2.1 w.2.2.2 := fun _ => rfl
  obtain ⟨n, ⟨β⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℚ W) := ⟨_, ⟨Module.finBasis ℚ W⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : Γ → MatrixFamily (g + r) ℚ, ∀ γ, G γ = jacobiBlockMatrix (repMatrix ℚ (π γ)) (b γ) (c γ) := ⟨_, fun _ => rfl⟩
  have hc : ∀ γ (w : W), G γ * Y w * (G γ)⁻¹ - Y w = toSubmodule2 0 (conjAction3 ℚ (π γ) w.2.1.1 - w.2.1.1)
      (repMatrix ℚ (π γ) * w.2.2.1 - w.2.2.1 + (w.1 • b γ - conjAction3 ℚ (π γ) w.2.1.1 * b γ))
      (scaledBoxBudget (b γ) (repMatrix ℚ (π γ) * w.2.2.1) - (2 : ℚ)⁻¹ • scaledBoxBudget (b γ) (conjAction3 ℚ (π γ) w.2.1.1 * b γ) + (2 * w.1) • c γ) := by
    intro γ w
    obtain ⟨k1_2, -, k2⟩ := (hRhoInvMulRho g r).1 ℚ
    have u := SymplecticGroup.symplectic_det ((k1_2 _).2 ⟨_, arithmetic_matrix_mem_symplectic_group ℚ (π γ), b γ, c γ, A.spliceComm.hyPolar γ, hG γ⟩).1
    rw [hY, hG, (k2 _ (arithmetic_matrix_mem_symplectic_group ℚ (π γ)) (b γ) (c γ)).2.2 _ _ _ _ w.2.1.2, ← hG, Matrix.mul_nonsing_inv_cancel_right _ _ u,
      lie_block_sub_lie_block m1, inv_arithmetic_matrix, sub_self]
    congr 1 <;> rw [conjAction3] <;> abel
  have key : (fun k => toSubmodule2 0 a x S * Y (β k) - Y (β k) * toSubmodule2 0 a x S) ∈
      Submodule.span ℚ (Set.range fun γ k => G γ * Y (β k) * (G γ)⁻¹ - Y (β k)) := by
    refine mem_of_annihilators_vanish _ _ fun φ hφ => ?_
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (ℚ × MatrixFamily g ℚ × IsPowerProductForm g r ℚ × ReducedFourVertexData r ℚ) →ₗ[ℚ] ℚ,
        ∀ F : Fin n → ℚ × MatrixFamily g ℚ × IsPowerProductForm g r ℚ × ReducedFourVertexData r ℚ, φ (fun k => lieBlockLinearMap m1 ℚ (F k)) = ∑ k, ψ k (F k) :=
      ⟨fun k => φ ∘ₗ LinearMap.single ℚ (fun _ => MatrixFamily (g + r) ℚ) k ∘ₗ lieBlockLinearMap m1 ℚ, fun F => by
        rw [← Finset.univ_sum_single (fun k => lieBlockLinearMap m1 ℚ (F k)), map_sum]; rfl⟩
    obtain ⟨reciprocalCoord, firstThetaCoord, secondThetaCoord, hψ'⟩ : ∃ (reciprocalCoord : Fin n → MatrixFamily g ℚ →ₗ[ℚ] ℚ) (firstThetaCoord : Fin n → IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ)
        (secondThetaCoord : Fin n → ReducedFourVertexData r ℚ →ₗ[ℚ] ℚ), ∀ (a' : Fin n → MatrixFamily g ℚ) (v' : Fin n → IsPowerProductForm g r ℚ) (S' : Fin n → ReducedFourVertexData r ℚ),
        φ (fun k => toSubmodule2 0 (a' k) (v' k) (S' k)) = ∑ k, (reciprocalCoord k (a' k) + firstThetaCoord k (v' k) + secondThetaCoord k (S' k)) :=
      ⟨fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _, fun a' v' S' =>
        (hψ fun k => (0, a' k, v' k, S' k)).trans (Finset.sum_congr rfl fun k _ => by
          simp only [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add])⟩
    have hFamilyInvariant : ∀ z : MatrixFamily g ℚ, CoordinatesInAlgebra π fun γ => conjAction3 ℚ (π γ) z := fun z =>
      (rep_entries_mem_coeffAlgebra.mul (const_matrix_entries_mem z)).mul fun i j => mem_of_eq2 (inv_comp_mem (rep_entries_mem_coeffAlgebra i j)) fun γ => by simp only [map_inv]
    have hd := dg g r Γ π b c B L A (fun _ => ∑ k, (2 * (β k).1) • secondThetaCoord k)
      (fun γ => ∑ k, (-(2 : ℚ)⁻¹) • ((pairingBilin2 ℚ).compr₂ (secondThetaCoord k)).compl₂
        (mulLeftLinearMap (Fin r) ℚ (conjAction3 ℚ (π γ) (β k).2.1.1)))
      (fun γ => ∑ k, ((β k).1 • firstThetaCoord k - firstThetaCoord k ∘ₗ mulLeftLinearMap (Fin r) ℚ (conjAction3 ℚ (π γ) (β k).2.1.1) +
        secondThetaCoord k ∘ₗ (pairingBilin2 ℚ).flip (repMatrix ℚ (π γ) * (β k).2.2.1)))
      (fun γ => ∑ k, (reciprocalCoord k (conjAction3 ℚ (π γ) (β k).2.1.1 - (β k).2.1.1) + firstThetaCoord k (repMatrix ℚ (π γ) * (β k).2.2.1 - (β k).2.2.1)))
      (fun _ => const_mem_coeffAlgebra _)
      (fun y z => mem_of_eq2 (sum_mem3 fun k => mul_mem11 (const_mem_coeffAlgebra (-(2 : ℚ)⁻¹))
        (((hFamilyInvariant (β k).2.1.1).mul (const_matrix_entries_mem z)).ratio_scalar_descends (secondThetaCoord k ∘ₗ pairingBilin2 ℚ y))) fun γ => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl)
      (fun y => mem_of_eq2 (sum_mem3 fun k => add_mem7 (sub_mem4 (const_mem_coeffAlgebra ((β k).1 * firstThetaCoord k y))
        (((hFamilyInvariant (β k).2.1.1).mul (const_matrix_entries_mem y)).ratio_scalar_descends (firstThetaCoord k)))
        ((rep_entries_mem_coeffAlgebra.mul (const_matrix_entries_mem (β k).2.2.1)).ratio_scalar_descends (secondThetaCoord k ∘ₗ pairingBilin2 ℚ y))) fun γ => by rw [LinearMap.sum_apply]; rfl)
      (sum_mem3 fun k => add_mem7 (CoordinatesInAlgebra.ratio_scalar_descends (fun i j => sub_mem4 (hFamilyInvariant (β k).2.1.1 i j) (const_mem_coeffAlgebra _)) (reciprocalCoord k))
        (CoordinatesInAlgebra.ratio_scalar_descends (fun i j => sub_mem4 ((rep_entries_mem_coeffAlgebra.mul (const_matrix_entries_mem (β k).2.2.1)) i j) (const_mem_coeffAlgebra _)) (firstThetaCoord k)))
      (fun γ => by
        have h1 := hφ _ (Submodule.subset_span ⟨γ, rfl⟩)
        simp only [hc] at h1
        rw [hψ'] at h1
        rw [← h1]
        simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply, pairing_bilin_apply,
          mulLeftLinearMap_apply, smul_eq_mul]
        ring)
    have e1 := (hd 1).1 S hS
    have e2 := ((hd 1).2.1 x hx).2
    have hSumZero : ∑ k, (reciprocalCoord k (a * (β k).2.1.1 - (β k).2.1.1 * a) + firstThetaCoord k (a * (β k).2.2.1)) = 0 := by
      have h1 : ∀ v : IsPowerProductForm g r ℚ, a * v = ∑ γ ∈ s₀, t₀ γ • (repMatrix ℚ (π γ) * v - v) := fun v => by
        conv_lhs => rw [hs0Spec]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [hNondeg, h1, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ _ => by rw [← Finset.smul_sum, (hd γ).2.2, smul_zero]
    have termIdentity := fun k => blockMatrix_commutator m1 (c := 0) (v := x) (S := S) (c' := (β k).1) (a' := (β k).2.1.1) (v' := (β k).2.2.1)
      (S' := (β k).2.2.2) ha (β k).2.1.2
    simp only [hY, termIdentity]
    rw [hψ', ← add_zero (0 : ℚ), ← add_zero (0 + 0 : ℚ)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ e1 e2) hSumZero)
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, pairing_bilin_apply, mulLeftLinearMap_apply, smul_eq_mul, map_one, conjAction3,
      inv_one, cast_one4, Matrix.one_mul, Matrix.mul_one]
    ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 key
  refine ⟨t.support, t, fun Z ⟨hDataZ, c₀, hc₀⟩ => ?_⟩
  obtain ⟨a', v', S', h1, -, rfl⟩ := ((m1 g r).2.1 ℚ Z (-c₀)).1 ⟨hDataZ, by simpa only [neg_neg] using hc₀⟩
  have hD : (LinearMap.mulLeft ℚ (toSubmodule2 0 a x S) - LinearMap.mulRight ℚ (toSubmodule2 0 a x S)) ∘ₗ Y =
      ∑ γ ∈ t.support, t γ • (LinearMap.mulRight ℚ (G γ)⁻¹ ∘ₗ LinearMap.mulLeft ℚ (G γ) - LinearMap.id) ∘ₗ Y :=
    β.ext fun k => by
      have h2 := congrFun ht k
      rw [Finsupp.sum, Finset.sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2.symm
  have h3 := LinearMap.congr_fun hD (-c₀, ⟨a', h1⟩, v', S')
  rw [LinearMap.sum_apply] at h3
  simp only [← hG]
  exact h3

open scoped MatrixOrder ComplexOrder in
theorem trace_form_assembly_proof : InvariantCenterReduction := by
  intro l1 overflow_le_bucket_capacity g r 𝔫 τ N x hn hN
  obtain ⟨hcc, -, hQ, hQPart, -⟩ := (l1 g).1 τ hn.1
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have ht : ∀ z : MatrixFamily g ℝ, (local_rules z)ᴴ = local_rules zᵀ := fun z => by ext i j; simp [local_rules]
  have hQ' : local_rules (extendModuli τ) = (local_rules P)ᴴ * local_rules P := by rw [ht, ← local_rules_mul2, hP]; rfl
  have hTraceDefinite : ∀ z : IsPowerProductForm g r ℂ, (zᴴ * (local_rules (extendModuli τ) * z)).trace = 0 → z = 0 := fun z hz => by
    rw [hQ', Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    have h1 : local_rules (extendModuli τ)⁻¹ * local_rules (extendModuli τ) = 1 := by
      rw [← local_rules_mul2, Matrix.nonsing_inv_mul _ (by rw [hQPart]; exact isUnit_one)]
      exact Matrix.map_one _ ofReal_zero ofReal_one
    rw [← Matrix.one_mul z, ← h1, hQ', Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]
  have hadj : ∀ a ∈ MixedShimura2.degreeBlock 𝔫, ∃ a' ∈ MixedShimura2.degreeBlock 𝔫, aᴴ * local_rules (extendModuli τ) = local_rules (extendModuli τ) * a' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      refine ⟨_, complexify_mem_complexSpan ((overflow_le_bucket_capacity g 𝔫 τ hn).1 _ (rat_cast_mem_scalar_extension (U := 𝔫.toSubmodule) hA)), ?_⟩
      have hEqNeg := eq_neg_of_add_eq_zero_left (is_symplectic_lie_map (Rat.castHom ℝ).toAddMonoidHom (hn.2.1 A hA))
      change (A.map (Rat.cast : ℚ → ℝ))ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * A.map (Rat.cast : ℚ → ℝ)) at hEqNeg
      rw [MixedShimura2.toC, ← complexify_ratCast, ht, ← local_rules_mul2, ← local_rules_mul2, extendModuli, Matrix.mul_neg, ← Matrix.mul_assoc, hEqNeg, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc (hcLe2 τ), Matrix.mul_assoc _ (hcLe2 τ), ← Matrix.mul_assoc (hcLe2 τ) (hcLe2 τ),
        hcc, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', h1, h2⟩ := hy
      obtain ⟨z', h3, h4⟩ := hz
      exact ⟨_, add_mem h1 h3, by rw [conjTranspose_add, Matrix.add_mul, h2, h4, Matrix.mul_add]⟩
    | smul t y _ hy =>
      obtain ⟨y', h1, h2⟩ := hy
      exact ⟨star t • y', Submodule.smul_mem _ _ h1, by rw [conjTranspose_smul, Matrix.smul_mul, h2, Matrix.mul_smul]⟩
  let β : LinearMap.BilinForm ℝ (IsPowerProductForm g r ℂ) := LinearMap.mk₂ ℝ (fun u w => (wᴴ * (local_rules (extendModuli τ) * u)).trace.re)
    (fun _ _ _ => by simp only [Matrix.mul_add, trace_add, add_re])
    (fun _ _ _ => by simp only [Matrix.mul_smul, trace_smul, smul_re])
    (fun _ _ _ => by simp only [conjTranspose_add, Matrix.add_mul, trace_add, add_re])
    (fun _ _ _ => by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_re])
  have hβ : ∀ u w, β u w = (wᴴ * (local_rules (extendModuli τ) * u)).trace.re := fun _ _ => rfl
  have hrefl : β.IsRefl := fun u w h => by
    rw [hβ] at h ⊢
    rw [← h, ← conj_re, ← star_def, ← trace_conjTranspose, hQ']
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hOrthTraceZero : ∀ y ∈ β.orthogonal (N.restrictScalars ℝ), ∀ z ∈ N, (yᴴ * (local_rules (extendModuli τ) * z)).trace = 0 := by
    intro y hy z hz
    have h1 : β z y = 0 := hy z hz
    have h2 : β (I • z) y = 0 := hy _ (N.smul_mem I hz)
    rw [hβ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h2
    exact Complex.ext h1 h2
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := N.restrictScalars ℝ) hrefl).2
    (Submodule.disjoint_def.2 fun z h1 h2 => hTraceDefinite z (hOrthTraceZero z h2 z h1))
  obtain ⟨n, hn', y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, by rwa [add_sub_cancel_right], fun a ha => hTraceDefinite _ ?_⟩
  obtain ⟨a', h1, h2⟩ := hadj a ha
  have h3 : a * y ∈ N := by
    have := N.sub_mem (hN a ha).1 ((hN a ha).2 n hn')
    rwa [Matrix.mul_add, add_sub_cancel_left] at this
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, h2, Matrix.mul_assoc]
  exact hOrthTraceZero y hy _ ((hN a' h1).2 _ h3)

theorem trace_form_nondegenerate_and_projection (overflow_le_bucket_capacity : SpecialLieStructure) {𝔫 : Lie g} {τ : CoordinateFamily g} (hn : Siegel2.TorsionMatrixCompatibility 𝔫 τ) :
    (∀ Y ∈ MixedShimura2.degreeBlock 𝔫, (∀ Z ∈ MixedShimura2.degreeBlock 𝔫, (Z * Y).trace = 0) → Y = 0) ∧ ∃ p : MatrixFamily g ℂ →ₗ[ℂ] MatrixFamily g ℂ,
      ∀ Y, p Y ∈ MixedShimura2.degreeBlock 𝔫 ∧ ∀ Z ∈ MixedShimura2.degreeBlock 𝔫, (Z * (Y - p Y)).trace = 0 := by
  have h1 : ∀ Y ∈ MixedShimura2.degreeBlock 𝔫, (∀ Z ∈ MixedShimura2.degreeBlock 𝔫, (Z * Y).trace = 0) → Y = 0 := fun Y hY h =>
    (Submodule.mem_bot ℂ).1 (mem_of_rational_projections_mem ⊥ Y fun l => by
      have h2 := (overflow_le_bucket_capacity g 𝔫 τ hn).2.1 _ (rat_cast_mem_scalar_extension (U := 𝔫.toSubmodule) (map_mem_of_mem_degreeBlock hY l)) fun Z hDataZ =>
        rationalSpan_le (U := 𝔫.toSubmodule) (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ
          LinearMap.mulLeft ℝ ((Y.map l).map Rat.cast))) (fun A hA => by
            change ((Y.map l).map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace = 0
            have h3 : (Y.map l * A).trace = 0 := by
              rw [trace_mul_comm, ← linear_map_rat_mul_left, ← AddMonoidHom.map_trace l]
              exact (congrArg l (h _ (toC_mem_complexSpan3 hA))).trans (map_zero l)
            rw [← ratCast_mul]
            exact (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm.trans (by rw [h3, map_zero])) hDataZ
      rw [← complexify_ratCast, h2]
      exact (Submodule.mem_bot ℂ).2 (Matrix.map_zero _ ofReal_zero))
  let β : LinearMap.BilinForm ℂ (MatrixFamily g ℂ) := (LinearMap.mul ℂ (MatrixFamily g ℂ)).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := β) (W := MixedShimura2.degreeBlock 𝔫)
    fun u w h => (trace_mul_comm w u).trans h).2 (Submodule.disjoint_def.2 fun z h2 h3 => h1 z h2 h3)
  refine ⟨h1, (MixedShimura2.degreeBlock 𝔫).projection _ hc, fun Y => ⟨Submodule.projection_apply_mem hc Y, ?_⟩⟩
  refine (Submodule.projection_apply_eq_zero_iff hc).1 ?_
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc Y), sub_self]

theorem commute_of_commute_rat_centralizer {𝔫 : Lie g} {a : MatrixFamily g ℂ}
    (h : ∀ z : MatrixFamily g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * MixedShimura2.toC z = MixedShimura2.toC z * a) (z : MatrixFamily g ℂ)
    (hz : ∀ b ∈ MixedShimura2.degreeBlock 𝔫, z * b = b * z) : a * z = z * a :=
  mem_matrix_centralizer_iff.1 (mem_of_rational_projections_mem (matrixCentralizer3 a) z fun l => mem_matrix_centralizer_iff.2 (h _ fun b hb => by
    rw [← linear_map_mul_rat_right, ← linear_map_rat_mul_left]
    exact congrArg (fun x : MatrixFamily g ℂ => x.map l) (hz _ (toC_mem_complexSpan3 hb))))

theorem centralizer_assembly_proof : CommutingPartFromInputs := by
  intro _ overflow_le_bucket_capacity g 𝔫 τ a hn ha h1 h2
  obtain ⟨nd, p, hp⟩ := trace_form_nondegenerate_and_projection overflow_le_bucket_capacity hn
  obtain ⟨k1_2, k2⟩ := hp a
  generalize p a = n at k1_2 k2
  have s1 : IsInfinitesimallySymplectic (a - n) := (infSymplecticSubmodule g ℂ).sub_mem ha (infSymplectic_of_mem_complexSpan hn.2.1 k1_2)
  have c1 : ∀ b ∈ MixedShimura2.degreeBlock 𝔫, (a - n) * b = b * (a - n) := fun b hb => by
    refine sub_eq_zero.1 (nd _ ?_ fun Z hDataZ => ?_)
    · convert (MixedShimura2.degreeBlock 𝔫).sub_mem (h2 b hb) (commutator_mem_complexification k1_2 hb) using 1
      noncomm_ring
    · rw [← k2 _ (commutator_mem_complexification hb hDataZ)]
      generalize a - n = ζ
      simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm b, Matrix.mul_assoc]
  have c2 : ∀ z : MatrixFamily g ℂ, (∀ b ∈ MixedShimura2.degreeBlock 𝔫, z * b = b * z) → (a - n) * z = z * (a - n) := fun z hz => by
    rw [Matrix.sub_mul, Matrix.mul_sub, commute_of_commute_rat_centralizer h1 z hz, hz n k1_2]
  refine ⟨a - n, by rwa [sub_sub_cancel], s1, ?_, c1, c2, fun y hy => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := (overflow_le_bucket_capacity g 𝔫 τ hn).2.2.2.2.1
    have h3 := c2 (local_rules (hcLe2 τ - A)) fun b hb => mem_matrix_centralizer_iff.1 (degreeBlock_le (matrixCentralizer3 _) (fun B hB => mem_matrix_centralizer_iff.2 (by
      rw [MixedShimura2.toC, ← complexify_ratCast, ← local_rules_mul2, ← local_rules_mul2, (hA' _ (rat_cast_mem_scalar_extension (U := 𝔫.toSubmodule) hB)).1])) hb)
    rw [complexify_sub, Matrix.mul_sub (a - n), Matrix.sub_mul _ _ (a - n), c1 _ (complexify_mem_complexSpan hA)] at h3
    exact sub_left_injective h3
  · have e : ∀ b : MatrixFamily g ℂ, IsInfinitesimallySymplectic b → b * (vecMulVec y y * J (Fin g) ℂ) - vecMulVec y y * J (Fin g) ℂ * b =
        (vecMulVec (b *ᵥ y) y + vecMulVec y (b *ᵥ y)) * J (Fin g) ℂ := fun b hb => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hb, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul y y bᵀ, vecMul_transpose, Matrix.add_mul]
    have h3 := c2 (vecMulVec y y * J (Fin g) ℂ) fun b hb => (sub_eq_zero.1 (by
      rw [e b (infSymplectic_of_mem_complexSpan hn.2.1 hb), hy b hb]; simp)).symm
    rw [← sub_eq_zero, e _ s1] at h3
    have h4 := congrArg (fun X : MatrixFamily g ℂ => X * J (Fin g) ℂ) h3
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at h4
    by_cases h0 : y = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    generalize (a - n) *ᵥ y = u at h4
    have h5 : ∀ i, u i * y j + y i * u j = 0 := fun i => congrFun (congrFun h4 i) j
    have hUjZero : u j = 0 := (mul_eq_zero.1 (show u j * y j = 0 by linear_combination h5 j / 2)).resolve_right hj
    ext i
    exact (mul_eq_zero.1 (show u i * y j = 0 by linear_combination h5 i - y i * hUjZero)).resolve_right hj

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
