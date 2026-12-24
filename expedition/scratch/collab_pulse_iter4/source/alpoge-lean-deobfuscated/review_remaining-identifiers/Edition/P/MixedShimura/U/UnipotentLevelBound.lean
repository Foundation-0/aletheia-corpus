/- Reading edition
Proves row-span bounds are monotone and combines reduction, integrality and generator
bounds to show that a square-zero unipotent element yields a polynomially bounded cut-out
level for the period.
-/

import P.MixedShimura.B.BlockDiagonalHullsAndParabolics
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem Frame2.exists_bounded_affine_decomposition (F : Frame2) (hAdmissible42 : UnipotentDecompositionStatement) (ms : weightSpan) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (𝔮 : Lie (g + r)) a N,
    IsReducedMixedPoint c a → MixedShimura2.IsAdmissibleExtension 𝔮 a → SizeAtMost2 𝔮 N → ∃ (q : ℕ) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ Control ((N + 2) ^ e : ℕ) v₀ ∧ SpannedByBounded 𝔥.toSubmodule ((N + 2) ^ e) ∧ SpannedByBounded B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, castBlock A' = A) ∧ (∀ b ∈ B, ∃ S, toSubmodule2 0 0 b S ∈ 𝔮) ∧
      ∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → Siegel2.IsAdmissibleExtension 𝔥 (tau2 T) ∧ lowerUnit T - cast2 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ baseChangeSubmodule ℝ B := by
  obtain ⟨e, ms⟩ := ms g r c hc
  refine ⟨e, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, hqPos4, hFormulaQ, s1, v1, -, hQSpec, hWidthBound, hMNonneg24, hQBound, p1', -⟩ := ms 𝔮 a N red (F.compatible_of_admissible2 ad) sz
  obtain ⟨p, d, hPdSpec, hPdRest⟩ := F.unipotent_lift_conj_and_siegel_action ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : MixedShimura2.IsAdmissibleExtension 𝔮 T) => (((F.auxInput6 g r _ (F.auxInput6 g r _ p).1).2.2.2 _ _ (conj_relation_inv d hQSpec)).2.2 T h.1).2.1 h
  obtain ⟨hFirst, le, eq, -⟩ := (hAdmissible42 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 hWidthBound
  have mem : ∀ A ∈ baseBlockLieSubalgebra 𝔩, ∀ v ∈ weight_polynomial_matrix_bound 𝔩, _ ∈ 𝔮 := fun A hA v hWitness => hPdSpec A v 0 (hFirst.1 A hA) ▸
    (hQSpec _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ hFirst).1 _).2 ⟨0, fun _ => rfl, A, hA, v, hWitness, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, hqPos4, hFormulaQ, int_matrix_bound_iff.2 (by exact_mod_cast v1), hQBound, p1', hFirst.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.projection_frame _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := hPdRest T h.1
    have := ((hAdmissible42 g r _ t1).2.1 _ _ _ hFirst).1.1 ((congrArg (MixedShimura2.IsAdmissibleExtension · _) (eq (hMNonneg24 ad))).mp (tr T h))
    rw [hEstimate13, zilber_pink_of_orthogonal_to_both] at this
    exact ⟨this.1, this.2.1⟩

theorem cut_out_in_weight_of_bounded_data {T : CoordinateFamily (g + r)} {𝔥 𝔨 : Lie g} {B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} {ε : MatrixFamily g ℚ} {e : MatrixFamily g ℤ}
    {v₀ : MixedShimura2.IsPowerProductForm g r ℤ} {q q₁ K : ℕ} (q0 : 0 < q) (hqPos4 : 0 < q₁) (K0 : 0 < K) (be : Control K e) (bv : Control K v₀)
    (he : intToRat e = (q₁ : ℚ) • ε) (s1 : SpannedByBounded 𝔥.toSubmodule K) (s2 : SpannedByBounded B K) (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε) (e3 : ∀ A ∈ 𝔥, A * ε = ε * A) (hb : ∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B)
    (hk : 𝔨.toSubmodule = 𝔥.toSubmodule.map (leftMulLinearMap ε)) (sk : IsSymplecticLieSubalgebra 𝔨) (hBlockMem3 : ∀ b ∈ B, toSubmodule2 0 0 (ε * b) 0 ∈ specialHull (symmetricSpan r) T)
    (hMem89 : cast2 ℝ ε * hcLe2 (tau2 T) ∈ project2 𝔨) (hWitness : lowerUnit T - cast2 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ baseChangeSubmodule ℝ B)
    (hWidthBound : Siegel2.lieLocus 𝔨 (tau2 T) ⊆ Siegel2.lieLocus (Siegel2.partner (tau2 T)) (tau2 T)) (hMNonneg24 : ∃ τ' ∈ Siegel2.lieLocus 𝔨 (tau2 T), τ' ≠ tau2 T) :
    CutOutInWeight2 (q₁ * q * ((Fintype.card (SymplecticIndex g) + 1) * (K * K))) T := by
  have k1_2 : Fintype.card (SymplecticIndex g) * (K * K) ≤ (Fintype.card (SymplecticIndex g) + 1) * (K * K) := by gcongr; omega
  have k2 : K ≤ (Fintype.card (SymplecticIndex g) + 1) * (K * K) := by nlinarith [Nat.le_mul_self K]
  generalize (Fintype.card (SymplecticIndex g) + 1) * (K * K) = Q at *
  have hQPos : 0 < Q := by omega
  have hQLe : Q ≤ q₁ * q * Q := Nat.le_mul_of_pos_left _ (by positivity)
  have hQqLe : q * Q ≤ q₁ * q * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hqPos4
  have bs : ∀ {m n : Type} (c L : ℕ) (x : Matrix m n ℤ), Control L x → c ≤ q₁ * q * Q → L ≤ q₁ * q * Q →
      Control (((q₁ * q * Q : ℕ) : ℝ) ^ 2) ((c : ℤ) • x) := fun c L x h a b i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Int.norm_natCast, pow_two]
    exact mul_le_mul (by exact_mod_cast a) ((h i j).trans (by exact_mod_cast b)) (norm_nonneg _) (by positivity)
  have mp : ∀ {m n : Type} (c : ℕ) (x : Matrix m n ℤ), ((c : ℤ) • x).map (Int.cast : ℤ → ℚ) = (c : ℚ) • x.map Int.cast :=
    fun c x => by ext; simp
  have hE : intToRat (((q * Q : ℕ) : ℤ) • e) = ((q₁ * q * Q : ℕ) : ℚ) • ε := by
    rw [intToRat, mp, show e.map _ = _ from he, smul_smul]; congr 1; push_cast; ring
  have hV : (((Q : ℕ) : ℤ) • (e * v₀)).map (Int.cast : ℤ → ℚ) =
      ((q₁ * q * Q : ℕ) : ℚ) • (ε * ((q : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) : MixedShimura2.IsPowerProductForm g r ℚ) : MixedShimura2.IsPowerProductForm g r ℚ) := by
    rw [mp, show (e * v₀).map (Int.cast : ℤ → ℚ) = intToRat e * v₀.map (Int.cast : ℤ → ℚ) from Matrix.map_mul (f := Int.castRingHom ℚ),
      he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; push_cast; field_simp
  have hBsQ := bs (q * Q) K e be hQqLe (k2.trans hQLe)
  have hBsQQ := bs Q Q (e * v₀) (bound_mono8 (coeff_degree_bound_mul be bv) (by exact_mod_cast k1_2)) hQLe hQLe
  have t1 := row_span_bound_map hqPos4 he be s1 (k1_2.trans hQLe)
  have t2 := row_span_bound_map hqPos4 he be s2 (k1_2.trans hQLe)
  have hProdPos : 0 < q₁ * q * Q := by positivity
  generalize ((q * Q : ℕ) : ℤ) • e = E at *
  generalize ((Q : ℕ) : ℤ) • (e * v₀) = V at *
  generalize q₁ * q * Q = N at *
  have inj : Function.Injective (intToRat (g := g)) := Matrix.map_injective Int.cast_injective
  have hMapJ : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [intToRat, J, one_apply]
  have hR : toR (intToRat E) = (N : ℝ) • cast2 ℝ ε := by rw [hE]; exact (cast_smul3 _ _).trans (by rw [Rat.cast_natCast])
  refine ⟨E, 𝔨, B.map (leftMulLinearMap ε), V, hProdPos, inj ?_, inj ?_, hBsQ, hBsQQ, sk, hk ▸ t1, t2, fun A hA => ?_, ?_, ?_, ?_, hWidthBound, hMNonneg24⟩
  · rw [uniformHeightOrSubspace.G.rat_matrix_mul, ← Nat.cast_smul_eq_nsmul ℤ, show intToRat ((N : ℤ) • E) = (N : ℚ) • intToRat E from mp N E, hE,
      smul_mul_assoc, mul_smul_comm, e1]
  · rw [uniformHeightOrSubspace.G.rat_matrix_mul, uniformHeightOrSubspace.G.rat_matrix_mul, show intToRat Eᵀ = (intToRat E)ᵀ from rfl, hE, hMapJ, transpose_smul, smul_mul_assoc,
      mul_smul_comm, e2]
  · obtain ⟨A, hA', rfl⟩ := hk.le hA
    refine ⟨?_, ?_⟩
    · change _ * (ε * A) = N • (ε * A)
      rw [hE, smul_mul_assoc, ← mul_assoc, e1, Nat.cast_smul_eq_nsmul]
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨_, hb A hA' b h, ?_⟩
      change ε * (A * b) = ε * A * (ε * b)
      rw [← Matrix.mul_assoc (ε * A), mul_assoc ε, e3 A hA', ← mul_assoc, e1, Matrix.mul_assoc]
  · rintro _ ⟨b, h, rfl⟩
    refine ⟨?_, hBlockMem3 b h⟩
    change intToRat E * (ε * b) = N • (ε * b)
    rw [hE, Matrix.smul_mul, ← Matrix.mul_assoc, e1, Nat.cast_smul_eq_nsmul]
  · rw [hR, smul_mul_assoc]; exact Submodule.smul_mem _ _ hMem89
  · rw [hR, show V.map (Int.cast : ℤ → ℝ) = cast2 ℝ (V.map Int.cast) by ext; simp, hV, cast_smul3, cast_mul5, Rat.cast_natCast,
      Matrix.smul_mul, ← smul_sub, ← Matrix.mul_sub]
    refine Submodule.smul_mem _ _ (span_induction_cast (leftMulLinearMap (cast2 ℝ ε)) _ (fun b h => ?_) _ hWitness)
    change cast2 ℝ ε * cast2 ℝ b ∈ _
    rw [← cast_mul5]; exact rat_cast_mem_base_change ⟨b, h, rfl⟩
theorem row_spans_mono2 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : SpannedByBounded U N) (hN : N ≤ N') : SpannedByBounded U N' :=
  h.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)
theorem add_two_pow_add_two_pow_le (N a b : ℕ) : ((N + 2) ^ a + 2) ^ b ≤ (N + 2) ^ ((a + 2) * b) := by
  rw [pow_mul, pow_add]
  have : 1 ≤ (N + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem exists_poly_unipotent_level_bound (F : Frame2) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (hAdmissible42 : UnipotentDecompositionStatement) (ms : weightSpan) (bounded_lie_generators_holds : BoundedLieGeneratorsStatement) (exists_uniform_linear_system_bound : IntegerSolutionBoundStatement) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (R : G) (N : ℕ), PairedMonodromyData ρ π 𝒯 →
    (repMatrix ℚ (ρ true R) - 1) * (repMatrix ℚ (ρ true R) - 1) = 0 → IsInfinitesimallySymplectic (repMatrix ℚ (ρ true R) - 1) → castBlock (repMatrix ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, IsReducedMixedPoint c₀ (a j)) → SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) N → (∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 T)) → ∀ s ∈ 𝒯,
    (∀ γ, repMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ beta2 (symmetricSpan r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeight2 N' (s true) := by
  obtain ⟨c₁, consequence_of_common_and_shared⟩ := F.consequence_of_common_and_shared bounded_lie_generators_holds g r hc
  obtain ⟨c₂, exists_bounded_affine_decomposition⟩ := F.exists_bounded_affine_decomposition hAdmissible42 ms g r hc
  obtain ⟨c₃, hC3Bound⟩ := exists_bounded_integral_idempotent F.l1 exists_uniform_linear_system_bound g
  obtain ⟨c₄, hC4Bound⟩ := exists_const_mul_pow_le_pow (Fintype.card (SymplecticIndex g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, fun G _ ρ π 𝒯 R N D r1 r2 hNe29 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, hTraceBound, hTopGram, hQuadForm, hQuadSpec⟩ := consequence_of_common_and_shared a N red sz
  have hTPreserves : ∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (mem_beta_iff.1 (hQuadForm hA)).2, complexification_mono hTopGram (hQuadSpec T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, hqPos4, bv, s1, s2, hb, h1, h2, h3⟩ := exists_bounded_affine_decomposition 𝔮 _ _ (red true) (hTPreserves a ha) hTraceBound
  have hAdConj : ∀ γ δ, conjAction3 ℚ (ρ true γ) (repMatrix ℚ (ρ true δ) - 1) = repMatrix ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [conj_sub_one, map_mul, map_mul, map_inv]
  have hNormEq : ∀ δ, castBlock (repMatrix ℚ (ρ true δ) - 1) = repMatrix ℚ (π true δ) - 1 := fun δ => by
    rw [restrict_sub, projection_one, repMatrix, repMatrix, (D.rho_spec true δ).2]; rfl
  have hNilp2 : ∀ γ, IsSymplecticLieWithLowScalar 0 (repMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => hAdConj γ R ▸ IsSymplecticLieWithLowScalar.conjugate_of_fixes_low_vectors
    ⟨r2, by rw [sub_mul, cast_mul_lowProjection (D.rho_spec true R).1]; simp⟩ (D.rho_spec true γ).1
  have hSqZeroQ : ∀ γ, (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) * (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← hNormEq, ← restrict_mul_of_lowEigen (hNilp2 γ) (hNilp2 γ), ← hAdConj, ← conjAct_mul_apply, r1, conj_zero2]; rfl
  have hSqZeroR : ∀ γ, (repMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) * (repMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← rat_cast_sub_one, ← cast_mul5, hSqZeroQ, cast_zero7]
  have xs : ∀ γ, IsInfinitesimallySymplectic (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.exists_frame_decomposition (hNilp2 γ)
    rwa [hNormEq] at h
  obtain ⟨𝒰, u1, hCoverProp⟩ := exists_unipotent_conjugate_span D.pure R hSqZeroQ xs
  have hTMem : ∀ T ∈ 𝒯, hcLe2 (tau2 (T true)) ∈ project2 (Siegel2.partner (tau2 (a true))) := fun T h =>
    restrict_mem_realSpan (complexification_mono (le_sup_left.trans (F.hull_le_restricted_lie locUnif (m a ha _) bot_is_symmetric)) (hQuadSpec T (m T h) (ad T h))) (F.restrict_complexStructure (m T h _))
  have ja : ∀ δ, conjAction3 ℝ (π true δ) (hcLe2 (tau2 (a true))) ∈ project2 (Siegel2.partner (tau2 (a true))) := fun δ => by
    have := hTMem _ (D.diagonal_equalizer_stable δ a ha)
    rwa [F.tau_arithmetic_action2 (m a ha _) (D.rho_spec true δ).1 (D.rho_spec true δ).2, (siegel_action_mem_and_equivariant F.routing_lower_bound _ (τ := tau2 _) (m a ha _).2).2] at this
  have haMem : Siegel2.TorsionMatrixCompatibility 𝒰 (tau2 (a true)) := hCoverProp _ ⟨a, ha, rfl⟩
  have hsMem : Siegel2.TorsionMatrixCompatibility 𝒰 (tau2 (s true)) := hCoverProp _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, k1_2, k2, e3, hEps, hk, sk, hMem89, hWidthBound⟩ := exists_idempotent_cut_subalgebra F.l1 locUnif overflow_le_bucket_capacity energyBounds u1 (by rintro _ ⟨γ, rfl⟩; exact hSqZeroQ γ) haMem hsMem
    (by rintro _ ⟨γ, rfl⟩
        refine norm2 locUnif haMem.1 (mem_of_two_smul_mem ?_)
        rw [rat_cast_sub_one, (cellsFromWires (hSqZeroR γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.restrict_mem_normalizer locUnif (m s hs _) symmetricSpan_isSymm (nu γ); rwa [hNormEq] at this) (hTMem s hs) (h3 _ (hTPreserves a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.restrict_mem_normalizer locUnif (m a ha _) bot_is_symmetric (hQuadForm x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := hC3Bound 𝔥 _ _ ε (h3 _ (hTPreserves a ha)).1 (row_spans_mono2 s1 (add_two_pow_add_two_pow_le N c₁ c₂)) E.idem E.adj e3 hEps
  have K1 := add_two_pow_add_two_pow_le N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have hNLe := (add_two_pow_add_two_pow_le N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have hPowBound := hC4Bound N
  rw [pow_mul] at hPowBound
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 hNLe hPowBound K0
  refine ⟨_, le_trans ?_ hPowBound, cut_out_in_weight_of_bounded_data q0 p0 K0 (bound_mono8 be (Nat.cast_le.2 K2)) (bound_mono8 bv (Nat.cast_le.2 hNLe)) he
    (row_spans_mono2 s1 hNLe) (row_spans_mono2 s2 hNLe) E.idem E.adj e3 hb hk sk (fun b h => ?_) hMem89 (h3 _ (hTPreserves s hs)).2 hWidthBound ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (hqPos4.trans hNLe))).trans_eq (by ring)
  · obtain ⟨b₁, hSpan31, y2⟩ := exists_scaled_trace_projection F.l1 haMem (fun x hx => hb x (k1_2 hx))
      (fun w hw => mul_mem_span_of_mul_mem (U := 𝔥.toSubmodule) hb _ (h3 _ (hTPreserves a ha)).1.2.2 _ (rat_cast_mem_base_change hw)) b h
    have hKill2 := E.kill _ (cast2 ℝ (b - b₁)) fun x hx => by rw [← cast_mul5, y2 x hx, cast_zero7]
    have hZeroDiff : cast2 ℝ ε * cast2 ℝ b₁ - cast2 ℝ b₁ = 0 := map_cast_mem_of_mem_span (leftMulLinearMap (cast2 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change cast2 ℝ ε * cast2 ℝ (x * w) - cast2 ℝ (x * w) = 0
      rw [cast_mul5, ← Matrix.mul_assoc, E.unit (cast2 ℝ x) (toR_mem_span hx), sub_self]) b₁ hSpan31
    rw [cast_sub2, Matrix.mul_sub, sub_eq_zero.1 hZeroDiff, ← cast_mul5, sub_eq_zero] at hKill2
    rw [cast_injective4 hKill2]
    have z0 : toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 = 0 := by simpa using (F.blockMatrix_add_smul (-1) 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 0 0).symm
    let f : MixedShimura2.IsPowerProductForm g r ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ := ⟨⟨fun v => toSubmodule2 0 0 v 0, fun v v' => by
      simpa using (F.blockMatrix_add_smul 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.blockMatrix_add_smul t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (specialHull (symmetricSpan r) (s true)).toSubmodule.comap f)).2 ?_ hSpan31
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (specialHull (symmetricSpan r) (s true)).toSubmodule.comap (f ∘ₗ rightMulLinearMap w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.exists_hull_partner (m a ha _) (hQuadForm t1)
    have hDecomp := conjugate_beta_compatible F D symmetricSpan_isSymm hs a ha
    have hEstimate13 := neg_mem (mem_normalizer_iff3.1 (sup_le ((F.compatible_iff_partner_le_normalizer hDecomp.1 hDecomp.2.1).1 hDecomp) (lie_span_bot_le _) t2) _ fun δ => by
      rw [hAdConj δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, zilber_pink_of_orthogonal_to_both⟩ := F.exists_frame_decomposition (hNilp2 γ)
    rw [map_one, conjAct_one, neg_sub, zilber_pink_of_orthogonal_to_both, hNormEq, F.frame_commutator _ _ _ _ _ _ (xs γ) infinitesimal_symplectic_zero] at hEstimate13
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at hEstimate13
    obtain ⟨_, hMemSup⟩ := F.exists_hull_partner (m s hs _) hEstimate13
    exact F.zero_symm_mem_symmetricHull (m s hs _) hMemSup
  · obtain ⟨hSpan31, y2⟩ := siegel_action_mem_and_equivariant F.routing_lower_bound (π true (1 * R * 1⁻¹)) hsMem.1
    have hKill2 : repMatrix ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ project2 𝒰 := rat_cast_sub_one (K := ℝ) _ ▸ toR_mem_span (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have hZeroDiff := neg_mem (commutator_mem_of_span2 hsMem.2.2 _ hKill2)
    rw [neg_sub] at hZeroDiff
    refine ⟨_, ⟨hSpan31, lie_image_span_mono k2 (mem_of_two_smul_mem ?_)⟩, fun h => hNe29 ?_⟩
    · rw [y2, (cellsFromWires (hSqZeroR 1) _).2]
      exact add_mem (nsmul_mem hZeroDiff 2) (commutator_mem_realSpan3 (fun _ a _ b => commutator_mem a b) _ hKill2 _ hZeroDiff)
    · rw [h, conjAction3] at y2
      have hNilp := (trace_form_nonpos_of_comm F.l1 hsMem.1 (z := repMatrix ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := castMatrix_inv_mul2 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize repMatrix ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize repMatrix ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * hcLe2 (tau2 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (isInfinitesimallySymplectic_of_mem_span2 locUnif hsMem.2.1 hKill2), neg_mul, mul_assoc (J (Fin g) ℝ), hSqZeroR]; simp)
      rw [← rat_cast_sub_one, ← cast_zero7] at hNilp
      rw [hNormEq]; simpa using cast_injective4 hNilp

theorem unipotent_level_bound_holds (F : Frame2) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (red : AdaptedPolynomialBasis) (hAdmissible42 : UnipotentDecompositionStatement) (ms : weightSpan) (bounded_lie_generators_holds : BoundedLieGeneratorsStatement) (exists_uniform_linear_system_bound : IntegerSolutionBoundStatement) : UnipotentLevelBoundStatement :=
  fun g r => by
  obtain ⟨c₀, hc, red⟩ := red g
  obtain ⟨c, e0⟩ := exists_poly_unipotent_level_bound F locUnif overflow_le_bucket_capacity energyBounds hAdmissible42 ms bounded_lie_generators_holds exists_uniform_linear_system_bound g r hc
  refine ⟨c, fun G _ ρ π 𝒯 R N D r1 r2 hNe29 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.base_ad_cube_mul_vec g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.exists_conjugated_action_data D hα
  obtain ⟨δ, d1, -, -, hDeltaProp⟩ := F.exists_paired_action hα
  have c := F.conj_normalizer_hull (𝔲 := ⊥) (F.product_mem_and_graph_eq (D.mem a ha)).1 d1
  rw [hDeltaProp a (D.mem a ha)] at c
  have e : ∀ x : SubFamily (g + r), intToRat (x.1 - 1) = repMatrix ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have hNilp2 : IsSymplecticLieWithLowScalar 0 (repMatrix ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, cast_mul_lowProjection (D.rho_spec true R).1]; simp⟩
  obtain ⟨N', n1, hNPrime⟩ := e0 G _ π' _ R N D' (by
      rw [conjHom_apply, ← conj_sub_one, ← conjAct_mul_apply, ← e, ← uniformHeightOrSubspace.G.rat_matrix_mul, r1, show intToRat 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        conj_zero2]) (by rw [conjHom_apply, ← conj_sub_one]; exact conjAct_infSymplectic _ _ hNilp2.1) (fun h => hNe29 (by
      obtain ⟨α₀, e0⟩ := F.exists_restricted_element (hα true)
      rw [conjHom_apply, ← conj_sub_one, restrict_conj hNilp2 (hα true) e0] at h
      have := congrArg (conjAction3 ℚ α₀⁻¹) h
      rw [conjAct_inv_conjAct, conj_zero2, ← e] at this
      rw [← sub_eq_zero, ← projection_one (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.translateWitt d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (MixedShimura2.IsAdmissibleExtension _) (hDeltaProp P (D.mem P hP))).mp (((F.translateWitt d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [conjHom_apply, ← conj_sub_one]
      refine (mem_iff_conj_mem_of_transport (F.conj_normalizer_hull (D.mem s hs true) (hα true)) _).1 (F.mem_of_mem_normalizer (D.mem s hs true) symmetricSpan_isSymm
        (block_condition_iff_decomposition.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← conj_sub_one]; exact hNilp2.conjugate_of_fixes_low_vectors (D.rho_spec true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, hNPrime⟩

end MixedShimura2.Special2.G
