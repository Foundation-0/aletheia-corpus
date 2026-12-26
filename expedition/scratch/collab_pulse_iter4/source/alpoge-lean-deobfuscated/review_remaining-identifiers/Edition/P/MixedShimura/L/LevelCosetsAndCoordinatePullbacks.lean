/- Reading edition
Bounds the number of level coset representatives, transports homogeneous vanishing
conditions under the group action and constructs coordinate charts from nonvanishing
coordinates.
-/

import P.MixedShimura.M.MixedThetaCoordinatesUnderLowFixingAction
import P.MixedShimura.L.LieSubalgebraBoundAssembly
import P.MixedShimura.R.RationalQuadraticFormsAndDualBases
import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

namespace MixedShimura2.B.ThetaTransformationHypotheses
theorem exists_bounded_level_representatives (X : ThetaTransformationHypotheses) (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (SubFamily (g + r)),
    G.card ≤ (Fintype.card (LayeredIndex g M)).factorial * (4 * M) ^ Fintype.card (PreservesUpper g r M) ∧
      ∀ γ, FixesLowVectors γ → ∃ γ' ∈ G, FixesLowVectors γ' ∧ γ'⁻¹ * γ ∈ degree_closure_realization g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : SubFamily (g + r) // FixesLowVectors γ} := ⟨⟨1, X.fixesLow_one⟩⟩
  choose π n H using fun γ : {γ : SubFamily (g + r) // FixesLowVectors γ} => X.exists_coord_permutation_of_fixesLow (M := M) hM h2 γ.2
  let d : {γ : SubFamily (g + r) // FixesLowVectors γ} → (LayeredIndex g M ≃ LayeredIndex g M) × (PreservesUpper g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun (α := PreservesUpper g r M), ZMod.card]), fun γ h => ?_⟩
  have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
  generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
  have hi := X.fixes_low_inv γ'.2
  refine ⟨γ'.2, (X.mem_projStabilizer_iff _).2 ⟨X.fixes_low_mul hi h, fun T hT => ?_⟩⟩
  obtain ⟨s, hs, hsSpec⟩ := H ⟨γ, h⟩ T hT
  obtain ⟨s', hs', es'⟩ := H γ' T hT
  have := X.proportional_arithmetic_action hM h2 hi (X.arithmeticAction_mem_of_terms γ'.2 hT) (X.arithmeticAction_mem_of_terms h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
    obtain ⟨k, rfl⟩ := (π γ').surjective k
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
    have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
      rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← ex_intCast q, ← ex_add]
      congr 1
      push_cast; field_simp
    rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, hsSpec (o, k), e2, smul_eq_mul]
    field_simp⟩
  rwa [← X.arithmeticAction_mul_apply hi γ'.2 hT, inv_mul_cancel, X.arithmeticAction_one_apply, ← X.arithmeticAction_mul_apply hi h hT] at this

open MvPolynomial in
theorem exists_homogeneous_action_pullback (X : ThetaTransformationHypotheses) (hM : 0 < M) (h2 : 2 ∣ M) {γ : SubFamily (g + r)} (h : FixesLowVectors γ) {n : ℕ} {P : MvPolynomial (PreservesUpper g r M) ℂ}
    (hP : P.IsHomogeneous n) : ∃ P' : MvPolynomial (PreservesUpper g r M) ℂ, P'.IsHomogeneous n ∧
      ∀ T ∈ siegelBlockMatrices g r, eval (co M T) P' = 0 ↔ eval (co M (act2 γ.1 T)) P = 0 := by
  obtain ⟨π, m, H⟩ := X.exists_coord_permutation_of_fixesLow hM h2 h
  refine ⟨bind₁ (fun k => C (ex (m (k.1, π.symm k.2) / (4 * M))) * MvPolynomial.X (k.1, π.symm k.2)) P,
    by simpa using! hP.aeval _ fun k => isHomogeneous_C_mul_X (ex (m (k.1, π.symm k.2) / (4 * M))) (k.1, π.symm k.2),
    fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  rw [eval_bind]
  refine (eq_zero_iff_of_proportional (θ := id) (K := Set.univ) ⟨n, P, hP, fun _ => trivial, rfl⟩ ⟨s, s0, funext fun k => ?_⟩).symm
  have := e (k.1, π.symm k.2)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  simp only [id, Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
end MixedShimura2.B.ThetaTransformationHypotheses

namespace MixedShimura2.ParabolicLieAlgebraBounds
theorem exists_low_fixing_reduction (routing_lower_bound : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (prod_pow_bounds : N.SiegelReductionBound2) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    ∃ δ : SubFamily (g + r), FixesLowVectors δ ∧ ZilberPink3.JordanSl2Decomposition (act2 δ.1 T) := by
  obtain ⟨γ, hc⟩ := (prod_pow_bounds g).1 (tau2 T) hT.2
  obtain ⟨a1, a2, -, hAuxSpec, cs, -⟩ := base_ad_cube_mul_vec g r
  obtain ⟨b, hb⟩ : ∃ b : IsPowerProductForm g r ℤ, ∀ i j, |(toR (intToRat γ.1) * lowerUnit T + realMatrix (intMatrixCast2 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (intToRat γ.1) * lowerUnit T) i j), fun i j => by
      simpa [realMatrix, sub_eq_add_neg] using abs_sub_round ((toR (intToRat γ.1) * lowerUnit T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (rho_inv_mul_rho g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((pairing_is_symm2 (realMatrix (intMatrixCast2 ℚ b)) (toR (intToRat γ.1) * lowerUnit T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((routing_lower_bound g).2.1 γ).1
  have hyPolar : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 ((rho_inv_mul_rho g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (blocks_reindex_apply ..).symm.trans
      ((congrFun (congrFun (congrArg (vectorBlockLinearMap ℚ) e') i) j).trans (blocks_reindex_apply ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (blocks_reindex_apply ..).symm.trans
      ((congrFun (congrFun (congrArg (centralBlockLinearMap ℚ) e') i) j).trans (blocks_reindex_apply ..))
    exact sub_left_injective h2 ▸ h1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (a2 (tau2 T) hT.2 (lowerUnit T) (hSignSq T) (a1 T hT).2.1).2.2.2.2 _ hγ (intMatrixCast2 ℚ b) s hyPolar
  rw [show point2 _ _ _ = T from (a1 T hT).1, ← e, ← (routing_lower_bound _).1, ← (routing_lower_bound _).1] at h4
  obtain ⟨hFirstProp, hSecondProp, hLower, hFirstTerm, -⟩ := a2 _ hc.1 (toR (intToRat γ.1) * lowerUnit T + realMatrix (intMatrixCast2 ℚ b)) _ ((a1 T hT).2.1.add (((hyPolar.map Rat.cast).add
    ((pairing_is_symm2 (realMatrix (intMatrixCast2 ℚ b)) (toR (intToRat γ.1) * lowerUnit T) m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨hFirstProp, hSecondProp.symm ▸ hc, hLower.symm ▸ fun i j => (hb i j).trans (by norm_num),
    fun i j => le_of_eq_of_le (congrArg abs ?_) ((hs i j).trans (by norm_num))⟩
  exact (congrArg re (congrFun (congrFun hFirstTerm i) j)).trans
    ((add_assoc (hSignSq T i j).re (realMatrix s i j) _).symm.trans (add_right_comm _ _ _))
end MixedShimura2.ParabolicLieAlgebraBounds

namespace MixedShimura2.C
theorem exists_linear_coordinate_chart {𝔲 : Sub r} (hyPolar : ∀ S ∈ 𝔲, S.IsSymm) (c : UpperIndex r → LayeredIndex g M) : ∃ Z : coefficientSpace g r M 𝔲, (∀ i, (Z.β' i).degree = 1) ∧
    ∀ T ∈ siegelBlockMatrices g r, (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.CoordPolynomial := by
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℚ
    fun o : UpperIndex r => (LinearMap.proj o ∘ₗ quadraticValueMap r ∘ₗ 𝔲.subtype : Module.Dual ℚ 𝔲)
  have := Fintype.ofInjective a a1
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℚ 𝔲)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq]; exact a3.fintype_card_le_finrank)
  obtain ⟨o, ho⟩ : ∃ o : Fin (Module.finrank ℚ 𝔲) → UpperIndex r, ∀ k, o (e k) = a k :=
    ⟨Function.extend e a fun _ => none, e.injective.extend_apply _ _⟩
  refine ⟨⟨fun i => Finsupp.single (o i, c (o i)) 1, fun _ => Finsupp.single (none, c none) 1,
    fun i => by simp only [Finsupp.degree_single], fun S m h => eq_zero_of_symmetric_weights_eq_zero (hyPolar _ m) (funext fun k => ?_)⟩,
    fun i => Finsupp.degree_single _ _, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval ℚ 𝔲 ⟨S, m⟩))).2 ?_
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩))
    rintro _ ⟨k, rfl⟩
    have := (isWeightCompatible_iff_form.1 (h (e k))).2 S (Submodule.mem_span_singleton_self S)
    rw [form_apply_eq_wt, form_apply_eq_wt, wt_single, wt_single, show countable_algebraicClosure_rat S none = 0 by simp [countable_algebraicClosure_rat, pairIndicator, dotProduct], mul_zero, Nat.cast_one,
      one_mul, ho] at this
    exact this
  · constructor <;> exact (monomial_single _ _ _).trans_ne (pow_ne_zero _ (h _))
end MixedShimura2.C
