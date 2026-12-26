/- Reading edition
Relates twice the period dimension of a decomposed Lie algebra to its base dimension plus
the ranks of the blocks, and combines several structural statements to prove the unipotent
decomposition statement.
-/

import P.MixedShimura.M.MixedLieAlgebraBlockDecomposition

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.FieldDegreeStatement
open Matrix Complex Siegel2 MixedShimura2.ParabolicLieAlgebraBounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L : Sub r} {T T' : CoordinateFamily (g + r)}
variable (l1 : coefficientNorm2) (m1 : LieBlockAlgebraStatement) (hTransport14 : ComplexStructureEquivariance) (hT : T ∈ siegelBlockMatrices g r)
include l1 m1 hTransport14 hT

theorem twice_dimension_eq_sum_of_block_dimensions (gradientModels : TangentSymplecticCorrespondence) (hd : HasLieBlockDecomposition 𝔩 𝔥 B L) (hn : TorsionMatrixCompatibility 𝔩 T) :
    2 * hFinMod 𝔩 T = 2 * Siegel2.hFinMod 𝔥 (tau2 T) + finrank ℚ B + 2 * finrank ℚ L := by
  have h := compatible_of_decomposed l1 m1 hTransport14 hT hd hn
  have ge := evalLinear_bracket_graph (hTransport14 g r T hT).1
  obtain ⟨hTauSpec, hSpanMem6, -⟩ := (l1 g).1 (tau2 T) hT.2
  have hMemIff : ∀ a, a ∈ anticommutingSubmodule (tau2 T) ↔ hcLe2 (tau2 T) * a + a * hcLe2 (tau2 T) = 0 := fun a => .rfl
  have hCommMem : ∀ a, hcLe2 (tau2 T) * a - a * hcLe2 (tau2 T) ∈ anticommutingSubmodule (tau2 T) := fun a => (hMemIff _).2 (by
    rw [mul_sub, sub_mul, ← mul_assoc, hTauSpec, mul_assoc a, hTauSpec]; noncomm_ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(project2 𝔥 ⊓ anticommutingSubmodule (tau2 T)) × baseChangeSubmodule ℝ B × baseChangeSubmodule ℂ L) →ₗ[ℝ] CoordinateFamily (g + r),
      ∀ x, Φ x = infinitesimalAction2 T (toSubmodule2 0 (local_rules x.1.1) (local_rules x.2.1.1) x.2.2.1) :=
    ⟨⟨⟨fun x => infinitesimalAction2 T (toSubmodule2 0 (local_rules x.1.1) (local_rules x.2.1.1) x.2.2.1), fun x y => by
      rw [← map_add, to_submodule_add_to_submodule _ _ _ _ _ _ _ _ m1, add_zero]; congr 2 <;> ext <;> simp [local_rules]⟩, fun t x => by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul, smul_to_submodule _ _ _ _ _ m1, mul_zero]
      refine congrArg (infinitesimalAction2 T) ?_
      congr 1 <;> ext <;> simp [local_rules]⟩, fun _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩⟩ e => by
    have e1 := (ge _).2 ((hΦ _).symm.trans e)
    have hRealize2 := property_of_mem_span h.1.2.1 a1
    obtain rfl : a = 0 := by
      obtain ⟨X, Y, e2⟩ := exists_bracket_graph_blockVector l1 m1 hTransport14 hT 0 hRealize2 (local_rules b) S
      obtain ⟨X', Y', e3⟩ := exists_bracket_graph_blockVector l1 m1 hTransport14 hT 0 (infinitesimal_symplectic_commutator hSpanMem6 hRealize2) X Y
      rw [e2, e3, smul_to_submodule _ _ _ _ _ m1, lie_block_eq_iff _ _ _ _ _ _ _ _ m1] at e1
      have hCommute30 : hcLe2 (tau2 T) * a - a * hcLe2 (tau2 T) = 0 := by
        ext i j
        simpa [local_rules, -ofReal_sub, -Matrix.sub_apply] using congrArg (fun M => (M i j).im) e1.2.1
      have hTwoSmulZero : (2 : ℝ) • (hcLe2 (tau2 T) * (hcLe2 (tau2 T) * a)) = 0 := by
        rw [two_smul, ← mul_add, ← mul_zero (hcLe2 (tau2 T)), ← (hMemIff a).1 a2, ← sub_eq_zero.1 hCommute30]
      simpa [← mul_assoc, hTauSpec] using hTwoSmulZero
    have k : ∀ (b : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ), ⁅inducedMap T, toSubmodule2 0 0 b S⁆ = toSubmodule2 0 0 (local_rules (hcLe2 (tau2 T)) * b - I • b)
        (scaledBoxBudget (I • local_rules (lowerUnit T) - local_rules (hcLe2 (tau2 T) * lowerUnit T)) b - (2 * I) • S) := fun b S => by
      rw [(hTransport14 g r T hT).2.2.1, lie_bracket_lie_block _ _ _ _ _ _ m1 (a := local_rules _) (map_infinitesimal_symplectic ofRealHom hSpanMem6) is_symplectic_lie_zero2]; simp
    simp only [complexify_zero, k, smul_to_submodule _ _ _ _ _ m1, lie_block_eq_iff _ _ _ _ _ _ _ _ m1] at e1
    obtain rfl : b = 0 := by
      have e2 := e1.2.2.1
      rw [Matrix.mul_sub, Matrix.mul_smul, ← of_real_matrix_mul5, ← of_real_matrix_mul5, ← Matrix.mul_assoc, hTauSpec] at e2
      ext i j
      have := congrArg (fun M => (M i j).re) e2
      simp [local_rules] at this
      show b i j = 0
      linarith
    obtain rfl : S = 0 := by
      have e2 := e1.2.2.2
      simp only [complexify_zero, Matrix.mul_zero, smul_zero, sub_zero, pairing_zero_right5, zero_sub] at e2
      ext i j
      have e3 : -(2 * I * -(2 * I * S i j)) = 2 * I * -(2 * I * S i j) := congrFun (congrFun e2 i) j
      show S i j = 0
      linear_combination (-1 / 8 : ℂ) * e3 + S i j * I_mul_I
    rfl
  have p1 : ∀ a ∈ project2 𝔥, a ∈ anticommutingSubmodule (tau2 T) → ∀ b ∈ baseChangeSubmodule ℝ B, ∀ S ∈ baseChangeSubmodule ℂ L, infinitesimalAction2 T (toSubmodule2 0 (local_rules a) (local_rules b) S) ∈ LinearMap.range Φ :=
    fun a a1 a2 b hb S hS => ⟨(⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩), hΦ _⟩
  have p2 : ∀ a (b : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ), a ∈ anticommutingSubmodule (tau2 T) → toSubmodule2 0 (local_rules a) b S ∈ degreeBlock 𝔩 → infinitesimalAction2 T (toSubmodule2 0 (local_rules a) b S) ∈ LinearMap.range Φ :=
    fun a b S a2 hm => by
      obtain ⟨a1, hb, hS⟩ := hd.complex_block_mem_iff.1 hm
      obtain ⟨hFirstMem, hSecondMem⟩ := re_im_mem_real_span hb
      convert sub_mem (p1 a a1 a2 _ hFirstMem S hS) (p1 0 (zero_mem _) (zero_mem _) _ (h.complex_structure_mul_mem hSecondMem) _
        (I_smul_sub_mem_complex_span_iff.2 ⟨h.bracket_mem_real_span hSecondMem, h.shifted_mem_lattice_of_mem l1 hT hSecondMem⟩)) using 1
      have e := (ge (toSubmodule2 0 (local_rules 0) (local_rules (b.map im)) 0)).1
      rw [lie_bracket_block_formula l1 m1 hTransport14 hT is_symplectic_lie_zero2, ← map_smul, smul_to_submodule _ _ _ _ _ m1, ← sub_eq_zero, ← map_sub] at e
      rw [← sub_eq_zero, ← e, ← map_sub, ← map_sub]
      simp only [to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1, complexify_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, sub_self,
        mul_zero, sub_sub_cancel]
      clear * -
      congr 2
      ext i j
      simp [local_rules, Complex.ext_iff]
      ring
  have hRangeEq : LinearMap.range Φ = (lieTangentSubspace 𝔩 T).restrictScalars ℝ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact hΦ x ▸ map_mem_of_mem_rationalSpan (U := 𝔩.toSubmodule) (V := lieTangentSubspace 𝔩 T) (infinitesimalAction2 T) (fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩)
        (hd.complex_block_mem_iff.2 ⟨x.1.2.1, of_real_matrix_mem_complex_span x.2.1.2, x.2.2.2⟩)
    refine one_smul ℂ x ▸ (?_ : ∀ t : ℂ, t • x ∈ LinearMap.range Φ) 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => exact fun t => smul_add t x y ▸ add_mem (a t) (b t)
    | smul s x _ a => exact fun t => smul_smul t s x ▸ a (t * s)
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have c1 : ⁅inducedMap T, toC A⁆ ∈ degreeBlock 𝔩 := hn.2.2 A hA
      have c2 : ⁅inducedMap T, ⁅inducedMap T, toC A⁆⁆ ∈ degreeBlock 𝔩 := map_mem_of_mem_rationalSpan (U := 𝔩.toSubmodule) (LieAlgebra.ad ℂ _ (inducedMap T)) hn.2.2 c1
      have e1 := (ge (toC A)).1
      have e2 := (ge ⁅inducedMap T, toC A⁆).1
      rw [e1] at e2
      obtain ⟨c, a, v, S, hRealize2, -, eA⟩ := (block_condition_iff_decomposition m1).1 (hn.2.1 A hA)
      obtain ⟨X, Y, e3⟩ := exists_bracket_graph_blockVector l1 m1 hTransport14 hT c (a := toR a) (map_infinitesimal_symplectic (Rat.castHom ℝ) hRealize2) (local_rules (realMatrix v)) (local_rules (realMatrix S))
      obtain ⟨X', Y', hCommute30⟩ := exists_bracket_graph_blockVector l1 m1 hTransport14 hT 0 (infinitesimal_symplectic_commutator hSpanMem6 (b := toR a) (map_infinitesimal_symplectic (Rat.castHom ℝ) hRealize2)) X Y
      rw [← toC_blockMatrix_cast, ← eA] at e3
      rw [e3] at c1 c2 e1 e2
      rw [hCommute30] at c2 e2
      intro t
      convert add_mem (Submodule.smul_mem _ (-t.im / 2) (p2 _ _ _ (hCommMem _) c1))
        (Submodule.smul_mem _ (-t.re / 4) (p2 _ _ _ (hCommMem _) c2)) using 1
      rw [e1, e2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (t.re : ℂ) * I_mul_I - re_add_im t
  have f := LinearMap.finrank_range_of_inj inj
  have f2 : ∀ {k : Type} [Fintype k] (W : Submodule ℂ (Matrix k k ℂ)), finrank ℝ W = 2 * finrank ℂ W :=
    fun W => by rw [← finrank_mul_finrank ℝ ℂ W, finrank_real_complex]
  rw [hRangeEq, finrank_prod, finrank_prod, f2 (baseChangeSubmodule ℂ L), finrank_rationalSpan_eq, finrank_rationalSpan_eq, ((gradientModels g (tau2 T) hT.2).2.2.2 𝔥 h.1).2.2.2] at f
  exact ((f2 (lieTangentSubspace 𝔩 T)).symm.trans f).trans (add_assoc _ _ _).symm

omit hT in
theorem unipotent_decomposition_of_inputs (uniformization : LocalUniformization) (gradientModels : TangentSymplecticCorrespondence) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hTowerBound4 : MumfordTateAlgebraStatement) (hLattice9 : ConjugationTransportStatement) : UnipotentDecompositionStatement := by
  intro g r T hT
  obtain ⟨ad, least, -⟩ := (hTowerBound4 g r).2.2 T hT
  have hNormalizerProp : ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → lowerRightBlock2 g r ∈ 𝔩.normalizer → HasLieBlockDecomposition 𝔩 (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩) ∧
      IsSplitGadget (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩) ∧ mk false (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩) ≤ 𝔩 ∧
      (lowerRightBlock2 g r ∈ 𝔩 → 𝔩 = mk true (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩)) := fun 𝔩 hp hw => by
    have hd : HasLieBlockDecomposition 𝔩 (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩) := fun a v S => ⟨fun h => (components_mem_of_grading_normalizes m1 hp hw h).imp_left (mem_levi_iff m1 hp).2,
      fun h => lie_block_mem_of_components_mem m1 ((mem_levi_iff m1 hp).1 h.1) h.2.1 h.2.2⟩
    have sp : IsSymplecticLieSubalgebra (baseBlockLieSubalgebra 𝔩) := fun a ha => (symplectic_lie_and_symm_of_block_condition m1 (hp _ ((mem_levi_iff m1 hp).1 ha))).1
    have k := fun a (ha : a ∈ baseBlockLieSubalgebra 𝔩) v (hWitness : v ∈ weight_polynomial_matrix_bound 𝔩) v' (hv' : v' ∈ weight_polynomial_matrix_bound 𝔩) => (hd _ _ _).1
      (lie_bracket_lie_block _ _ _ _ _ _ m1 (sp a ha) is_symplectic_lie_zero2 ▸ 𝔩.lie_mem ((hd a v 0).2 ⟨ha, hWitness, zero_mem _⟩) ((mem_vectorPart_iff m1).1 hv'))
    have ht : IsSplitGadget (baseBlockLieSubalgebra 𝔩) (weight_polynomial_matrix_bound 𝔩) (two_pow_mono 𝔩) := ⟨sp, fun S hS => (symplectic_lie_and_symm_of_block_condition m1 (hp _ ((mem_symPart_iff m1).1 hS))).2,
      fun a ha v hWitness => by simpa using (k a ha 0 (zero_mem _) v hWitness).2.1,
      fun v hWitness v' hv' => by simpa using (k 0 (zero_mem _) v hWitness v' hv').2.2⟩
    refine ⟨hd, ht, fun A hA => ?_, fun w => LieSubalgebra.ext _ _ fun A => ?_⟩
    · obtain ⟨c, hc, a, ha, v, hWitness, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ ht).1 A).1 hA
      exact hc rfl ▸ (hd a v S).2 ⟨ha, hWitness, hS⟩
    have sh : ∀ c a v S, toSubmodule2 c a v S ∈ 𝔩 ↔ toSubmodule2 0 a v S ∈ 𝔩 := fun c a v S => by
      have := 𝔩.toSubmodule.sub_mem_iff_left (x := toSubmodule2 c a v S) (𝔩.smul_mem c w)
      rw [lowerRightBlock2, smul_to_submodule _ _ _ _ _ m1, to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1] at this
      simpa using this.symm
    rw [((m1 g r).2.2.2 _ _ _ _ ht).1]
    refine ⟨fun hA => ?_, fun ⟨c, _, a, ha, v, hWitness, S, hS, e⟩ => e ▸ (sh c a v S).2 ((hd a v S).2 ⟨ha, hWitness, hS⟩)⟩
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (block_condition_iff_decomposition m1).1 (hp A hA)
    obtain ⟨ha, hWitness, hS⟩ := (hd a v S).1 ((sh c a v S).1 hA)
    exact ⟨c, nofun, a, ha, v, hWitness, S, hS, rfl⟩
  refine ⟨?_, fun 𝔥 B L ht => ⟨admissible_split_iff m1 hTransport14 hT ht, compatible_of_decomposed l1 m1 hTransport14 hT (mk_decomposed_and_parabolic m1 _ ht).1, mk_compatible_of_conditions l1 m1 hTransport14 hT ht⟩,
    fun 𝔩 hp hw => ?_, fun w => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
    have hPsiOne : ψ 1 = 1 := by simpa using LinearMap.congr_fun hψ 1
    obtain ⟨v, S, h⟩ : ∃ v S, toSubmodule2 1 0 v S ∈ partner T := by
      have h := (mem_rationalSpan_iff_functionals (U := (partner T).toSubmodule)).1 ad.2.2 (ψ ∘ₗ imLm.restrictScalars ℚ)
      rw [(hTransport14 g r T hT).2.2.1] at h
      have h' := (congrArg (· ∈ partner T) (map_lie_block_matrix (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom _ _ _ _)).mp h
      rw [show (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom I = 1 from hPsiOne,
        show (local_rules (hcLe2 (tau2 T))).map (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom = 0 from
          Matrix.ext fun _ _ => map_zero ψ] at h'
      exact ⟨_, _, h'⟩
    have hs := (symplectic_lie_and_symm_of_block_condition m1 (ad.2.1 _ h)).2.smul (-(2 : ℚ)⁻¹)
    have u : ∀ T : CoordinateFamily (g + r), specialHull ⊥ T = partner T := fun T => sup_eq_left.2 fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
      rw [(Submodule.mem_bot ℚ).1 hS, lie_block_zero3 m1]
      exact zero_mem _
    have hBotSpec := (hLattice9 g r _ (lift_isLowFixing rho_inv_mul_rho (one_mem _) (-v) hs)).2.2.1 ⊥ T hT
    rw [u, u] at hBotSpec
    refine ⟨-v, _, hs, ?_⟩
    convert (hBotSpec _).1 h using 1
    rw [unipotent_conj_blocks_zero rho_inv_mul_rho (one_mem _) (-v) hs, lowerRightBlock2]
    clear * -
    simp [pairing_eq_bilinear_map, pairing_bilinear_self, smul_smul]
  · obtain ⟨hd, ht, h1, h2⟩ := hNormalizerProp 𝔩 hp hw
    refine ⟨ht, h1, h2, fun hn => ?_⟩
    have h := compatible_of_decomposed l1 m1 hTransport14 hT hd hn
    exact ⟨mk_compatible_of_conditions l1 m1 hTransport14 hT ht h, Set.ext fun T' => and_congr_right (graph_sub_mem_iff l1 m1 hTransport14 hT hd ht h),
      twice_dimension_eq_sum_of_block_dimensions l1 m1 hTransport14 hT gradientModels hd hn⟩
  · obtain ⟨hd, ht, -, h2⟩ := hNormalizerProp (partner T) ad.2.1 ((partner T).le_normalizer w)
    obtain ⟨a, b⟩ := (admissible_split_iff m1 hTransport14 hT ht).1 (h2 w ▸ ad)
    obtain ⟨c, d⟩ := (uniformization g).2.2.2.2 (tau2 T) hT.2
    have le := d _ a.2.2
    have ht' : IsSplitGadget (Siegel2.partner (tau2 T)) (weight_polynomial_matrix_bound (partner T)) (two_pow_mono (partner T)) := ⟨c.2.1, ht.2.1, fun x hx => ht.2.2.1 x (le hx), ht.2.2.2⟩
    exact le_antisymm (fun x hx => (((mk_decomposed_and_parabolic m1 _ ht').1 x 0 0).1 (least _ ((admissible_split_iff m1 hTransport14 hT ht').2 ⟨c, b⟩).2.2
      ((hd x 0 0).2 ⟨hx, zero_mem _, zero_mem _⟩))).1) le

end MixedShimura2.FieldDegreeStatement
