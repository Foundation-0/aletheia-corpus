/- Reading edition
Relates level subgroups under divisibility, proves fixed-point rigidity under congruence
hypotheses and uses product coordinate separation to describe arithmetic orbits of
embedded points.
-/

import P.SpecialSubvarieties.B.BlockLieImagesOfHermitianDomains

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.choices
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.ProjectiveVarieties2
open Siegel2 (CoordinateFamily MatrixFamily Lie SubFamily hcLe2 siegelProof CongruentMod NonzeroScalarProportional intToRat thetaConstantAtLevel)
open MixedShimura2 (siegelBlockMatrices co degree_closure_realization FixesLowVectors reindexedBlockDiagonal ThetaFamilyStructure)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m M : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {Γ : Subgroup (IntGL n)}

theorem eq_one_of_fixes (f : Siegel2.AuxiliaryResults15) {γ : SubFamily g} {σ : CoordinateFamily g} (h : CongruentMod 4 γ.1 1) (m : σ ∈ siegelProof g) (k : Siegel2.act2 γ.1 σ = σ) : γ = 1 := by
  have z : ∀ A ∈ (⊥ : Lie g), A = 0 := fun A => (LieSubalgebra.mem_bot _).1
  have b : Siegel2.project2 (⊥ : Lie g) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨A, p, rfl⟩; simp [z A p])
  have w : Siegel2.lieLocus ⊥ σ = {σ} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨m, by simp⟩, fun x p => (f.hCoefficientNorm g).2.1 p.1 m (sub_eq_zero.1 (b p.2))⟩
  have c := fun A => (f.hIntegerGalois g ⊥ σ γ ⟨⟨m, fun A p => by simp [z A p, Siegel2.IsInfinitesimallySymplectic], fun A p => by simp [z A p, Siegel2.toR]⟩, fun _ _ => bot_le⟩
    (by rw [w, Set.image_singleton, k])).2 (.inl h) A fun A p => by simp [z A p]
  obtain ⟨t, ht⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (c (single i j 1)).symm
  have s : intToRat γ.1 * J _ ℚ * (intToRat γ.1)ᵀ = J _ ℚ := ((f.hLTwo g).2.1 γ).1
  rw [c (J _ ℚ), show (intToRat γ.1)ᵀ = intToRat γ.1 by rw [← ht]; exact diagonal_transpose _] at s
  have s2 : intToRat (γ * γ).1 = intToRat (1 : SubFamily g).1 := by
    have := congrArg (J _ ℚ * ·) s
    simp only [← mul_assoc, J_squared] at this
    rw [rational_symplectic_mul, rational_symplectic_one]; simpa using this
  have hSqOne : γ.1 ^ 2 = 1 := (sq _).trans (Matrix.map_injective Int.cast_injective s2)
  exact Subtype.ext (mulVec_injective (funext fun v =>
    (f.hMulVecIdentity _ γ.1 v 2 h two_pos (by rw [hSqOne, one_mulVec])).trans (one_mulVec v).symm))
theorem coeff_monomial_sum_of_not_mem (a : OptimalSubvarietyInputs) : MixedShimura2.ProjectiveTransfer.FiniteCoords := ⟨a.G.f.hLTwo, a.G.f.hSecondAux2, a.l.hML2, a.l.hOptimalInput, a.l.hSymmetricInput, a.l.hMFourth⟩
theorem eq_one_of_fixes_point (a : OptimalSubvarietyInputs) {β : SubFamily (g + r)} {T} (p : FixesLowVectors β) (h : CongruentMod 4 (MixedShimura2.castBlock β.1) 1) (m : T ∈ siegelBlockMatrices g r) (k : Siegel2.act2 β.1 T = T) :
    β = 1 := by
  have H := coeff_monomial_sum_of_not_mem a
  obtain ⟨γ, b, c, d⟩ := H.exists_scaled_trace_projection p
  obtain rfl : γ = 1 := eq_one_of_fixes (σ := MixedShimura2.tau2 T) a.G.f (H.base_block_eq_of_lift d ▸ h) m.2 ((H.tau_arithmetic_action d m).symm.trans (congrArg _ k))
  obtain ⟨σ, hσ, v, s, hs, rfl⟩ := H.rep m
  have hs' := hs.add (MixedShimura2.ProjectiveTransfer.complexify_isSymm (H.shift_isSymm (intToRat (1 : SubFamily g).1) (MixedShimura2.ProjectiveTransfer.hBoxCompat b) d.hyPolar v))
  rw [H.action_on_grid_components hσ v hs d, MixedShimura2.arithmeticAction_one_apply] at k
  have hCongr := congrArg MixedShimura2.lowerUnit k
  have hkAddTwo := congrArg MixedShimura2.hSignSq k
  rw [H.lowerUnit_pointToModel hσ _ hs', H.lowerUnit_pointToModel hσ _ hs, rational_symplectic_one, show Siegel2.toR 1 = 1 from ratCastMatrix_one, Matrix.one_mul, add_eq_left] at hCongr
  rw [H.subspaceBlock_pointToModel hσ _ hs', H.subspaceBlock_pointToModel hσ _ hs, add_eq_left, MixedShimura2.ProjectiveTransfer.shift2, hCongr, (pairing_zero_left_right_and_self _).1, smul_zero, add_zero] at hkAddTwo
  refine Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (d.eq.trans ?_))
  rw [show MixedShimura2.ProjectiveTransfer.hBoxCompat b = 0 from Matrix.ext fun i j => by simpa [MixedShimura2.realMatrix] using congrFun (congrFun hCongr i) j,
    show c = 0 from Matrix.ext fun i j => by simpa [MixedShimura2.realMatrix, MixedShimura2.local_rules] using congrFun (congrFun hkAddTwo i) j, rational_symplectic_one]
  exact ((a.l.hOptimalInput g r).1 ℚ).2.1.trans rational_symplectic_one.symm
theorem level_subgroup_le_of_dvd (shiftedVertexProduct : MixedShimura2.periodMatrix3.CoordinateProductAndLevelCompatibility) {N : ℕ} (h : 0 < M) (d : N ∣ M) : degree_closure_realization g r M ≤ degree_closure_realization g r N :=
  let ⟨_, k⟩ := (shiftedVertexProduct g r 0 N).2 M h d
  Subgroup.closure_mono fun _ p => ⟨p.1, fun T t => (p.2 T t).imp fun s o => ⟨o.1, funext fun i =>
    (k _ i).trans ((congrFun o.2 _).trans (congrArg (s * ·) (k _ i).symm))⟩⟩
theorem product_coordinate_relation_iff {κ κ₁ κ₂ : Type} {x x' : κ₁ → ℂ} {y y' : κ₂ → ℂ} {p : κ → κ₁} {q : κ → κ₂} (s : ∀ i j, ∃ k, p k = i ∧ q k = j)
    {i j} (h : x' i ≠ 0) (h' : y' j ≠ 0) :
    NonzeroScalarProportional (fun k => x (p k) * y (q k)) (fun k => x' (p k) * y' (q k)) ↔ NonzeroScalarProportional x x' ∧ NonzeroScalarProportional y y' := by
  constructor
  · rintro ⟨t, t0, e⟩
    have k : ∀ i j, x' i * y' j = t * (x i * y j) := fun i j => by obtain ⟨k, rfl, rfl⟩ := s i j; exact congrFun e k
    have o := right_ne_zero_of_mul ((k i j).symm.trans_ne (mul_ne_zero h h'))
    refine ⟨⟨_, div_ne_zero (mul_ne_zero t0 (right_ne_zero_of_mul o)) h', funext fun i => ?_⟩,
      _, div_ne_zero (mul_ne_zero t0 (left_ne_zero_of_mul o)) h, funext fun j => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h', k]; ring
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h, mul_comm, k]; ring
  · rintro ⟨⟨t, a, rfl⟩, u, b, rfl⟩
    exact ⟨t * u, mul_ne_zero a b, funext fun k => mul_mul_mul_comm ..⟩
theorem orthogonal_co_product (a : OptimalSubvarietyInputs) {𝒯 blockFamily2} (b : ThetaFamilyStructure g r M 𝒯) (l : Siegel2.GradingRep g' M blockFamily2) {s s'} {σ σ' : CoordinateFamily g'} (p : s ∈ siegelBlockMatrices g r) (p' : s' ∈ siegelBlockMatrices g r)
    (q : σ ∈ siegelProof g') (q' : σ' ∈ siegelProof g') : NonzeroScalarProportional (co M (reindexedBlockDiagonal (g := g') (r := 0) s σ)) (co M (reindexedBlockDiagonal (g := g') (r := 0) s' σ')) ↔
      NonzeroScalarProportional (co M s) (co M s') ∧ NonzeroScalarProportional (thetaConstantAtLevel M σ) (thetaConstantAtLevel M σ') := by
  obtain ⟨hScaledLe, hTagCapacity⟩ := a.b.hB1 g' 0
  obtain ⟨π₁, π₂, u, v⟩ := hTagCapacity g r M
  have k : ∀ s ∈ siegelBlockMatrices g r, ∀ σ ∈ siegelProof g', co M (reindexedBlockDiagonal (g := g') (r := 0) s σ) = fun k => co M s (π₁ k) * thetaConstantAtLevel M σ (π₂ k).2 :=
    fun s p σ q => funext fun k => by
      rw [u s p σ (mem_gridContraction_zero_iff.2 q)]
      generalize π₂ k = z
      obtain ⟨_ | o, i⟩ := z
      · exact congrArg _ ((hScaledLe σ (mem_gridContraction_zero_iff.2 q)).2.2.2 M (none, i)).2
      · exact o.1.1.elim0
  obtain ⟨i, hi⟩ := (b.off s' p').2 none
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ((a.G.f.hSecondAux2 g' M _ l).2.2.2.1 σ' q')
  rw [k s p σ q, k s' p' σ' q']
  exact product_coordinate_relation_iff (fun i j => (v i (none, j) (.inr rfl)).imp fun k h => ⟨h.1, congrArg Prod.snd h.2⟩) hi hj
theorem equiv_iff_exists_integral_action : Eqv D.trivialValue2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, o, h⟩ => by
    rwa [show s = 0 from eq_zero_of_dual_comp (FieldEmbeddingTransfer.mem_spanOver_iff.1 o), ad_zero, add_zero, mul_one] at h,
    fun h => ⟨0, zero_mem _, by rwa [ad_zero, add_zero, mul_one]⟩⟩

variable (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
def ControlAssignment (M : ℕ) (Λ : Subgroup (IntGL B.D.n)) : Subgroup (IntGL n) where
  carrier := {γ | ∃ β ∈ degree_closure_realization g r M, ∃ δ ∈ Λ, IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [rational_symplectic_mul, show castMap2 _ = _ from cast_integral_matrix_mul _ _, show castMap2 _ = _ from cast_integral_matrix_mul _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [rational_symplectic_one, show castMap2 _ = _ from cast_integral_matrix_one, show castMap2 _ = _ from cast_integral_matrix_one]; exact identity_intertwines e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.inv2 (rational_symplectic_mul_inv β).2 (rational_matrix_mul_inv δ).2 (rational_matrix_mul_inv _).1⟩
variable (a : OptimalSubvarietyInputs)
include a
theorem stepIndex (lv : F.CanonicalHeights2) {𝒯 Λ s t} (b : ThetaFamilyStructure g r M 𝒯) (p : e.IsLevelCompatible M Γ) (i : Index2 D μ₀ Γ s) (j : PureShimuraBounds2.Index2 B.D.L B.D.y₀ Λ t) :
    Index2 D μ₀ (ControlAssignment e M Λ) (s * t) := by
  classical
  have : ∀ t : IntGL B.D.n, ∃ u : IntGL n, ∀ γ, ∀ β ∈ degree_closure_realization g r M, ∀ δ, t⁻¹ * δ ∈ Λ → IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ) → u⁻¹ * γ ∈ ControlAssignment e M Λ :=
    fun t => by
      by_contra! h
      obtain ⟨u, β, p, δ, d, R, -⟩ := h 1
      obtain ⟨γ, β', p', δ', d', R', k⟩ := h u
      refine k ⟨_, mul_mem (inv_mem p) p', δ⁻¹ * δ', by simpa [mul_assoc] using mul_mem (inv_mem d) d', ?_⟩
      rw [rational_symplectic_mul, show castMap2 _ = _ from cast_integral_matrix_mul _ _, show castMap2 _ = _ from cast_integral_matrix_mul _ _]
      exact (R.inv2 (rational_symplectic_mul_inv _).2 (rational_matrix_mul_inv _).2 (rational_matrix_mul_inv _).1).mul R'
  choose u hu using this
  obtain ⟨-, T, c, h⟩ := i
  obtain ⟨j, T', c', h'⟩ := j
  refine ⟨fun γ ⟨β, s, δ, t, R⟩ => R.isAut_unipotent_real a ((b.mem _).1 s).1 (j _ t) ((b.mem _).1 (inv_mem s)).1 (j _ (inv_mem t)),
    Finset.image₂ (fun s t => s * u t) T T', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul c c'), fun γ o => ?_⟩
  obtain ⟨x, x1, hX⟩ := h γ o
  obtain ⟨β, s, δ, d, R⟩ := p.2.1 _ hX
  obtain ⟨y, hY, y2⟩ := h' δ (((lv _ M).1 δ).1 d).1
  exact ⟨_, Finset.mem_image₂_of_mem x1 hY, by rw [_root_.mul_inv_rev, mul_assoc]; exact hu y _ β s δ y2 R⟩
include e in
theorem leading_block_congruent_one_mod_four {𝒯 β} (b : ThetaFamilyStructure g r M 𝒯) (d : 2 ∣ M) (s : β ∈ degree_closure_realization g r M) : CongruentMod 4 (MixedShimura2.castBlock β.1) 1 := fun i j =>
  (b.hLiftCongr β s).1.elim (fun h => (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 d)).trans (h i j)) fun h => by
    obtain ⟨F, hF, -⟩ := exists_column_splitting e a
    obtain rfl := h.1
    simpa using congrFun (congrFun hF i) i
theorem product_construction {c : HermitianTransfer.PeriodRepresentation B.D.L B.D.y₀ g' m} {τ 𝒯} (hCompatLift : PureShimuraBounds2.B.HasCompatibleGaloisLift c τ) (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (b : ThetaFamilyStructure (g + g') (r + 0) M 𝒯) (h₀ : μ₀ ∈ periodPoints2 D)
    (i : ∀ γ ∈ Γ, ∀ μ ∈ hermitianDomain2 D μ₀, γ.1.map Int.cast *ᵥ μ ∈ hermitianDomain2 D μ₀) (sep : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀,
      NonzeroScalarProportional (co M (signMatrix e τ μ)) (co M (signMatrix e τ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) :
    SymplecticGrowth D μ₀ Γ (siegelBlockMatrices (g + g') (r + 0)) (co M) (MixedShimura2.periodMatrix3.SpecialPointSystem M) (signMatrix e τ) := by
  have hMapsTo : Set.MapsTo (signMatrix e τ) (hermitianDomain2 D μ₀) (siegelBlockMatrices _ _) := fun μ h => (embedded_point_mem_and_graph_eq e a hCompatLift h).1
  have s1 : ∀ W ⊆ hermitianDomain2 D μ₀, hom_isSaturated (siegelBlockMatrices _ _) (co M) (signMatrix e τ) W = Siegel2.orbitSet (degree_closure_realization _ _ M) (signMatrix e τ '' W) := fun W w => Set.ext fun T =>
    ⟨fun ⟨p, μ, q, k⟩ => let ⟨β, o, k⟩ := b.sep _ (hMapsTo (w q)) _ p k; ⟨β, o, _, ⟨μ, q, rfl⟩, k⟩, by
      rintro ⟨β, o, _, ⟨μ, q, rfl⟩, rfl⟩
      obtain ⟨hOneLeI, hThreeLePow⟩ := (b.mem β).1 o
      exact ⟨(coeff_monomial_sum_of_not_mem a).arithmetic_action_mem hOneLeI (hMapsTo (w q)), μ, q, hThreeLePow _ (hMapsTo (w q))⟩⟩
  have s2 : ∀ W ⊆ hermitianDomain2 D μ₀, hom_isSaturated (siegelBlockMatrices _ _) (co M) (signMatrix e τ) (MixedShimura2.hull2 (Eqv D.trivialValue2 Γ) W) = Siegel2.orbitSet (degree_closure_realization _ _ M) (signMatrix e τ '' W) := fun W w =>
    (Set.ext fun T => and_congr_right fun _ => ⟨fun ⟨μ', ⟨μ, q, k⟩, t, t0, t1⟩ => by
      obtain ⟨γ, o, rfl⟩ := equiv_iff_exists_integral_action.1 k
      obtain ⟨s, s0, s1⟩ := (sep μ (w q) _ (i γ o μ (w q))).2 ⟨γ, o, rfl⟩
      exact ⟨μ, q, t * s, mul_ne_zero t0 s0, by rw [t1, s1, smul_smul]⟩,
      fun ⟨μ, q, t⟩ => ⟨μ, ⟨μ, q, equiv_iff_exists_integral_action.2 ⟨1, one_mem _, by simp⟩⟩, t⟩⟩).trans (s1 W w)
  refine ⟨hMapsTo, sep, ?_, ?_⟩
  · rintro _ ⟨U, u, -, ⟨μ, q⟩, rfl⟩
    obtain ⟨k, k'⟩ := commutant_bound_of_pow_sub e (U := U) u a hCompatLift pt q
    exact ⟨_, _, k, lie_span_bot_le2 _, (s2 _ fun _ h => h.1).trans (congrArg _ k'.symm)⟩
  · rintro _ z ⟨𝔩, T, p, u, rfl⟩
    obtain ⟨t1, t2⟩ := top e a hCompatLift pt (mem_connectedComponentIn h₀)
    rw [s1 _ le_rfl, ← t2] at z
    obtain ⟨hBase, T', x, -, y, w⟩ := MixedShimura2.ProjectiveTransfer.U.PointCountHypotheses.exists_orbit_subset_with_same_saturation ⟨coeff_monomial_sum_of_not_mem a, a.G.f.hCoefficientNorm, a.G.f.hLocalUniformization, a.G.f.hStabilizer, a.G.f.hRouting2, a.l.hMatrixInput, a.l.subvar, a.l.subvarSpec,
      a.l.dataExists, a.l.algebraic, a.b.hB1⟩ b p u t1 (lie_span_bot_le2 _) z
    obtain ⟨U, u, ne, k⟩ := eq_of_comp_equiv_symm_eq e a hCompatLift pt x (y.trans t2.le)
    exact ⟨_, ⟨U, u, bot_le, ne, rfl⟩, w.trans ((congrArg _ k).trans (s2 _ fun _ h => h.1).symm)⟩
end ShimuraComponentBounds.choices
