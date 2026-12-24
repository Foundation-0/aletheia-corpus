/- Reading edition
Bounds valuations of integral analytic functions at a generic point, transforms theta
ratios under level subgroups, and compares Kronecker conjugates modulo primes using
congruence and translation bound hypotheses.
-/

import P.Siegel.T.ThetaCharacteristicsAndCuspLimits
set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords heightSubmodule ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5 imagPartMatrix)
open Siegel2.FrobeniusProjectiveFiltration (IC integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem valuation_le_one5 (pu : AlgebraicFunctionHasExpOrder) (o : IsAdaptedPoint r y u₀ O) (h : isAlgebraicAlongCurve r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (constant_one_admissible r y).1 a (constant_one_admissible r y).2).2 hq
theorem valuation_lt_one_of_tendsto_zero (pu : AlgebraicFunctionHasExpOrder) (o : IsAdaptedPoint r y u₀ O) (h : isAlgebraicAlongCurve r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := tendsto_nonzero_of_zero_growth a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (constant_one_admissible r y).1 h (constant_one_admissible r y).2 a).not.2 hq.not_ge
theorem valuation_eq_one_of_mul_eq_one6 {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem exp_pow_eq_one (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← GaloisActionOnDomainPoints.ex_int_mul2]
  refine Eq.trans (congrArg ex ?_) (GaloisActionOnDomainPoints.ex_intCast 1)
  push_cast; field_simp
theorem reduce_mul_inv (N : ℕ) (γ : SubFamily g) : GaloisActionOnDomainPoints.rho2 N γ.1 * GaloisActionOnDomainPoints.rho2 N (γ⁻¹).1 = 1 ∧ GaloisActionOnDomainPoints.rho2 N (γ⁻¹).1 * GaloisActionOnDomainPoints.rho2 N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem congruent_inv {N : ℕ} {γ : SubFamily g} (h : CongruentMod N γ.1 1) : CongruentMod N (γ⁻¹).1 1 := GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (by
  have := (reduce_mul_inv N γ).1
  rwa [GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 h, map_one, one_mul, ← map_one (GaloisActionOnDomainPoints.rho2 N)] at this)
theorem dvd_sub_iff_reduce_eq {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    placeDividesInt l (A - B) ↔ GaloisActionOnDomainPoints.rho2 l A = GaloisActionOnDomainPoints.rho2 l B := GaloisActionOnDomainPoints.congr_iff_limMatrix_eq
theorem reduction_kroneckerConj_eq_of_congr {l : ℕ} {a b : SubFamily g} (h : CongruentMod l a.1 b.1 ∨ CongruentMod l a.1 (-b.1)) : GaloisActionOnDomainPoints.rho2 l (adjointKron a) = GaloisActionOnDomainPoints.rho2 l (adjointKron b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ GaloisActionOnDomainPoints.rho2 l a.1 = ε • GaloisActionOnDomainPoints.rho2 l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 h⟩
    · exact ⟨-1, by simp, by rw [GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 h]; simp⟩
  have hRhoEq : GaloisActionOnDomainPoints.rho2 l (b⁻¹).1 = ε • GaloisActionOnDomainPoints.rho2 l (a⁻¹).1 := by
    rw [← mul_one (GaloisActionOnDomainPoints.rho2 l (b⁻¹).1), ← (reduce_mul_inv l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (reduce_mul_inv l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun hRhoEq q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, GaloisActionOnDomainPoints.reduceMod_apply] at a1 a2
  simp only [GaloisActionOnDomainPoints.reduceMod_apply, adjointKron, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem commutes_mod_of_scaled_congr {l : ℕ} (hl : l.Prime) {A N : MatrixFamily g ℤ} {s b : ℤ} {v : TensorMatrix g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : placeDividesInt l (s • A - b • N)) (h' : placeDividesInt l (adTensor N * v - v * adTensor N)) : placeDividesInt l (adTensor A * v - v * adTensor A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [dvd_sub_iff_reduce_eq, GaloisActionOnDomainPoints.reduceMod_smul, GaloisActionOnDomainPoints.reduceMod_smul] at h
  have e : (s : ZMod l) • GaloisActionOnDomainPoints.rho2 l (adTensor A) = (b : ZMod l) • GaloisActionOnDomainPoints.rho2 l (adTensor N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, GaloisActionOnDomainPoints.reduceMod_apply, adTensor, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : MatrixFamily g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : MatrixFamily g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [dvd_sub_iff_reduce_eq, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem conj_unipotent_square_zero (γ R : SubFamily g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : IsInfinitesimallySymplectic (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ IsInfinitesimallySymplectic ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have b1 : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have b2 : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose b1
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, b1, ← mul_assoc (J _ _), ← mul_assoc (J _ _), b2]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem arithmeticAction_mul_apply (routing_lower_bound : GramDeterminantBounds) (δ γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  rw [(routing_lower_bound g).1, (routing_lower_bound g).1, (routing_lower_bound g).1, Submonoid.coe_mul, GaloisActionOnDomainPoints.rat_matrix_mul,
    (((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 γ).1).2 τ h).2.2 _ ((routing_lower_bound g).2.1 δ).1]
theorem theta_transform_under_level_group (hA : BoundedThetaActionMatrices) (lv : logT g M) (hM : 0 < M) (c₀ : LayeredIndex g M) {γ : SubFamily g} (h : γ ∈ diagonal_equalizer_stable g M ∧ CongruentMod 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 → ∀ a,
      modular_uniform_below_budget l c₀ (act2 γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * modular_uniform_below_budget l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, exp_pow_eq_one hM, one_pow, one_mul]
theorem reduction_eq_of_translation_bounds (theta_congruence_up_to_sign : thetaRigidity) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g)
    {c₀ : LayeredIndex g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (modular_uniform_below_budget l c₀ τ a) ≤ 1)
    {T : Finset (LayeredIndex g M)} (hT : IsCharacteristicCover T) (one : ∀ c ∈ T, O.valuation (valueRatio M c₀ τ c) = 1) {U : AuxVar2 g → ℂ} {ω : ℂ}
    (hValOne5 : O.valuation ω = 1) {a b : SubFamily g} (pa : BoundedEntries 32 a.1) (pb : BoundedEntries 32 b.1) (hZero5 : IsTranslationBound ω U (modular_uniform_below_budget l c₀ τ) O a.1)
    (channelSide : IsTranslationBound ω U (modular_uniform_below_budget l c₀ τ) O b.1) : GaloisActionOnDomainPoints.rho2 l (adjointKron a) = GaloisActionOnDomainPoints.rho2 l (adjointKron b) := by
  obtain ⟨k, hZero5⟩ := hZero5
  obtain ⟨k', channelSide⟩ := channelSide
  have hThetaEq : ∀ x, (thetaConstantAtLevel M τ c₀)⁻¹ * hShiftIndep2 (2 * l) τ x = modular_uniform_below_budget l c₀ τ x := fun x => by rw [modular_uniform_below_budget, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at hValOne5
  have F := theta_congruence_up_to_sign g l hl ho τ hτ (thetaConstantAtLevel M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, hValOne5]; simp)
    (fun c => by
      simp only [hThetaEq]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        thetaRatio_scaled_eq hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (channelSide x) (hZero5 x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, hValOne5, one_pow,
        one_mul] at this
      rwa [hThetaEq, hThetaEq]
  exact reduction_kroneckerConj_eq_of_congr (F.imp (fun h => GaloisActionOnDomainPoints.sameValueAt.of_dvd3 h (Dvd.intro_left _ rfl))
    fun h => GaloisActionOnDomainPoints.sameValueAt.of_dvd3 h (Dvd.intro_left _ rfl))
theorem tendsto_thetaRatio_along_imag (canonical_height_bound_proof : jacobianIdentity) {β : ℂ → Point3 g} {b : Point3 g} (h : HasTaggedMatrixLimit β b) {c₀ : LayeredIndex g M} (h0 : thetaConstantAtLevel M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : AuxVar2 g) : Tendsto (fun t : ℝ => modular_uniform_below_budget l c₀ (sym (β (t * I))) a) atTop (𝓝 (modular_uniform_below_budget l c₀ (sym b) a)) :=
  (tendsto_theta_along_imag canonical_height_bound_proof h _).div (tendsto_theta_along_imag canonical_height_bound_proof h _) h0

theorem main_step (routing_lower_bound : GramDeterminantBounds) (canonical_height_bound_proof : jacobianIdentity) (pu : AlgebraicFunctionHasExpOrder) (monoElt : ModularDerivationStatement) (hA : BoundedThetaActionMatrices) (theta_congruence_up_to_sign : thetaRigidity) (hSpecialize8 : UnipotentMonodromyCongruence) : LocalStructure3 := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl hLevel he hInputE u1 hUOne hκ
  obtain ⟨A1, A2⟩ := monoElt g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨hPos56, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ upperHalf, FieldInequalityAt I c₀ (zilber_pink_main (β u)) (symTrueBlock (β u)) (β u).2 := fun u hu => (C.periodPoints2 _ (B.2 u hu)).1
  have hBetaIs : Is I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.periodPoints2 _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ isTagged_map φ hξ ty
  have hPowSum : ∀ k : ℕ, isAlgebraicAlongCurve r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    isIntegralAnalytic_pow (isIntegralAnalytic_congr (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, hFalseIndex⟩ := theta_transform_under_level_group hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, hTrueIndex⟩ := theta_transform_under_level_group hA lv hM c₀ (C.st true γ) hl.pos
  have hFalseBound : ∀ a, isAlgebraicAlongCurve r y fun u => modular_uniform_below_budget l c₀ (act2 (ρ false γ).1 (zilber_pink_main (β u))) a := fun a =>
    isIntegralAnalytic_congr (mul36 (hPowSum k₁) (A2 _).1) fun u hu => (hFalseIndex _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have hTrueBound : ∀ a, isAlgebraicAlongCurve r y fun u => modular_uniform_below_budget l c₀ (act2 (ρ true γ).1 (symTrueBlock (β u))) a := fun a =>
    isIntegralAnalytic_congr (mul36 (hPowSum k₂) (A2 _).2) fun u hu => (hTrueIndex _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, hFalseSpec⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, hTrueSpec⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨hEqFalse, hEqTrue⟩ := C.stab γ _ (B.2 _ o.1)
  rw [show zilber_pink_main (actFiber γ.1 (β u₀)) = _ from hEqFalse, show symTrueBlock (actFiber γ.1 (β u₀)) = _ from hEqTrue, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, hPtA, hPtB, -, hPtC⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨hKappa, hGammaLe, b, prodB, b1, b2⟩ := hκ rfl
    obtain ⟨-, k, hkSpec⟩ := hA g M lv c₀ κ hKappa (GaloisActionOnDomainPoints.sameValueAt.of_dvd3 hGammaLe ⟨8, rfl⟩)
    obtain ⟨hProj, -, hProjSpec⟩ := hkSpec _ b1.1 prodB
    have hSymEq : sym (act5 κ b) = act2 κ.1 (sym b) := sym_of_isSymm (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound κ b1.1).1.1
    have hDvdTwiceM : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 hPos56
    have pm : BoundedEntries 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 (GaloisActionOnDomainPoints.sameValueAt.of_dvd3 g2 hDvdTwiceM), GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 hGammaLe,
        GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 (congruent_inv (GaloisActionOnDomainPoints.sameValueAt.of_dvd3 g1 hDvdTwiceM))]; simp))
    have hValOne5 : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := ValuationGaloisDescent.valuation_eq_one_of_root_of_unity _ (by positivity) (exp_pow_eq_one hM)
    have rel : ∀ x, O.valuation (modular_uniform_below_budget l c₀ (act2 (ρ false γ).1 (zilber_pink_main (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        modular_uniform_below_budget l c₀ (act2 (ρ true γ).1 (symTrueBlock (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [hFalseIndex _ p1 hPtA, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((hTrueSpec _ p2 hPtB).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, hValOne5, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (tendsto_thetaRatio_along_imag canonical_height_bound_proof b1 prodB l a).sub
        ((tendsto_thetaRatio_along_imag canonical_height_bound_proof b2 (by rw [hSymEq]; exact hProj) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [hSymEq, ← (hProjSpec l hl.pos).1 a, sub_self] at t0
      have := valuation_lt_one_of_tendsto_zero pu o (isIntegralAnalytic_sub (A2 a).1 (mul36 (hPowSum k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', hPm, hRel⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := valuation_le_one5 pu o (A1 i); exact this
    have hTwoLNe : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := reduction_eq_of_translation_bounds theta_congruence_up_to_sign hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM hPos56; omega))
      (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound (ρ true γ) p2).1
      (valuation_eq_one_of_mul_eq_one6 (by have := valuation_le_one5 pu o (isIntegralAnalytic_ratConst (2 * l)); push_cast at this; exact this)
        (by have := valuation_le_one5 pu o (isIntegralAnalytic_ratConst (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hTwoLNe))
      (fun a => by have := valuation_le_one5 pu o (hTrueBound a); exact this) hBetaIs.1 (fun c' hc' => by
        have := hBetaIs.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(hTrueSpec _ p2 hPtB).2.1, ← (hPtC c').2]
        refine valuation_eq_one_of_mul_eq_one6 (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) hValOne5 pm pm' ⟨_, rel⟩ hPm
    refine dvd_sub_iff_reduce_eq.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact dvd_sub_iff_reduce_eq.1 hRel
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, hsSpec, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have hConjMap : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := conj_unipotent_square_zero (ρ false γ) _ u1 hUOne
    rw [← hConjMap] at c1 c2
    obtain ⟨b, hb⟩ := hSpecialize8 g M lv c₀ (fun u => act2 (ρ false γ).1 (zilber_pink_main (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl hLevel he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound _ (pt u hu).1).1, (hFalseSpec _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [hInputE u hu, show zilber_pink_main (actFiber R.1 (β u)) = _ from (C.stab R _ (B.2 u hu)).1, ← arithmeticAction_mul_apply routing_lower_bound _ _ (pt u hu).1,
          ← arithmeticAction_mul_apply routing_lower_bound _ _ (pt u hu).1, hConjMap, inv_mul_cancel_right], by rw [hInputE u hu]; rfl⟩) az hsSpec.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, hqSpec⟩ := pu _ r y _ (hFalseBound ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, hqSpec, le_antisymm
          ((o.2.2 _ _ _ _ (isIntegralAnalytic_pow (A1 _) k) (isIntegralAnalytic_pow (hFalseBound _) D) (growth_pow az k) (growth_pow hqSpec D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (isIntegralAnalytic_pow (hFalseBound _) D) (isIntegralAnalytic_pow (A1 _) k) (growth_pow hqSpec D) (growth_pow az k)).1 sl.le), qc⟩
    exact commutes_mod_of_scaled_congr hl hs hb hsSpec.2

end Siegel2.uniformHeightOrSubspace.R
