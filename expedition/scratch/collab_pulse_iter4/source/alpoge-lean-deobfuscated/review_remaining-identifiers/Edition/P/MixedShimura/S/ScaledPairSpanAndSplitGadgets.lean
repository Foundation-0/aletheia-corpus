/- Reading edition
Defines the span of scaled pair products of a submodule, proves its bilinearity facts,
transfers membership through bounded generators, and uses split gadgets to obtain cut-out
witnesses and the small sub-special statement.
-/

import P.MixedShimura.B.BoundedIntegerMatrixEntries
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def scaledPairSpan (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) : Sub r := Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = scaledBoxBudget b b'}
def alternatingPairing (R : Type) [Field R] : MixedShimura2.IsPowerProductForm g r R →ₗ[R] MixedShimura2.IsPowerProductForm g r R →ₗ[R] ReducedFourVertexData r R := LinearMap.mk₂ R scaledBoxBudget
  (fun _ _ _ => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun _ _ _ => by simp [scaledBoxBudget, smul_sub]) (fun _ _ _ => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  fun _ _ _ => by simp [scaledBoxBudget, smul_sub]
theorem scaled_pair_smul_left (c : ℚ) (p q : MixedShimura2.IsPowerProductForm g r ℚ) : scaledBoxBudget (c • p) q = c • scaledBoxBudget p q := by simp [scaledBoxBudget, smul_sub]
theorem scaled_pair_smul_right (c : ℚ) (p q : MixedShimura2.IsPowerProductForm g r ℚ) : scaledBoxBudget p (c • q) = c • scaledBoxBudget p q := by simp [scaledBoxBudget, smul_sub]
theorem scaled_pair_zero_right (p : MixedShimura2.IsPowerProductForm g r ℚ) : scaledBoxBudget p 0 = 0 := by simp [scaledBoxBudget]
theorem HasBoundedIntegralEntries.eq {m n : Type} {P a b : ℕ} {A B : Matrix m n ℚ} (h : HasBoundedIntegralEntries (P ^ a) A) (hP : 2 ≤ P) (k : a ≤ b) (e : B = A) :
    HasBoundedIntegralEntries (P ^ b) B := e ▸ h.up (Nat.pow_le_pow_right (by omega) k)
theorem mem_of_bounded_generators {m n W : Type} [AddCommGroup W] [Module ℚ W] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : SpannedByBounded U N)
    (f : Matrix m n ℚ →ₗ[ℚ] W) (K : Submodule ℚ W) (k : ∀ A ∈ U, HasBoundedIntegralEntries N A → f A ∈ K) : ∀ A ∈ U, f A ∈ K := fun _ hA =>
  (Submodule.span_le (p := K.comap f)).2 (by rintro A ⟨a, b⟩; exact k A a b) (h hA)
theorem Frame2.row_span_bound_conjugate_split_lie (F : Frame2) {𝔨 : Lie g} {B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} (hGen17 : IsSplitGadget 𝔨 B (scaledPairSpan B)) {V : MixedShimura2.IsPowerProductForm g r ℚ}
    {N P : ℕ} (hPos13 : 0 < N) (hP : 2 ≤ P) (hn : Fintype.card (SymplecticIndex g) ≤ P) (hN : 2 * N * N ≤ P) (hV : HasBoundedIntegralEntries (P ^ 1) V)
    (s1 : SpannedByBounded 𝔨.toSubmodule N) (s2 : SpannedByBounded B N) {𝔫 : Lie (g + r)}
    (c : Siegel2.HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((N : ℚ)⁻¹ • V) 0) (MixedShimura2.mk false 𝔨 B (scaledPairSpan B)) 𝔫) : SpannedByBounded 𝔫.toSubmodule (P ^ 10) := by
  obtain ⟨-, d, hDen5, -⟩ := F.unipotent_lift_conj_and_siegel_action ((N : ℚ)⁻¹ • V) (c := 0) isSymm_zero
  generalize jacobiBlockMatrix 1 ((N : ℚ)⁻¹ • V) 0 = α at c d hDen5
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℚ (MatrixFamily g ℚ × MixedShimura2.IsPowerProductForm g r ℚ × ReducedFourVertexData r ℚ), ∀ a v S, (a, v, S) ∈ K ↔
      α * toSubmodule2 0 a v S * α⁻¹ ∈ Submodule.span ℚ {A | A ∈ 𝔫.toSubmodule ∧ HasBoundedIntegralEntries (P ^ 10) A} :=
    ⟨Submodule.comap (LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α ∘ₗ F.frameLinearMap g r) _, fun _ _ _ => Submodule.mem_comap⟩
  have hNPos4 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  have h2 : 2 * N ≤ P := (Nat.le_mul_of_pos_right _ hPos13).trans hN
  have h1 : N ≤ P ^ 1 := by rw [pow_one]; omega
  have hSmul : ∀ (t : ℚ) a (v : MixedShimura2.IsPowerProductForm g r ℚ) S, t • toSubmodule2 0 a v S = toSubmodule2 0 (t • a) (t • v) (t • S) := fun t a v S =>
    ((F.frameLinearMap g r).map_smul t (a, v, S)).symm
  have gen : ∀ a ∈ 𝔨, ∀ v ∈ B, ∀ S ∈ scaledPairSpan B, ∀ t : ℚ, t ≠ 0 → HasBoundedIntegralEntries (P ^ 9) (t • a) →
      HasBoundedIntegralEntries (P ^ 9) (t • (v - a * ((N : ℚ)⁻¹ • V : MixedShimura2.IsPowerProductForm g r ℚ) : MixedShimura2.IsPowerProductForm g r ℚ)) → HasBoundedIntegralEntries (P ^ 9) (t • (S + scaledBoxBudget ((N : ℚ)⁻¹ • V) v -
        (2 : ℚ)⁻¹ • scaledBoxBudget ((N : ℚ)⁻¹ • V) (a * ((N : ℚ)⁻¹ • V : MixedShimura2.IsPowerProductForm g r ℚ)))) → (a, v, S) ∈ K :=
    fun a ha v hWitness S hS t t0 hEq47 hTLe hTMem => (hK _ _ _).2 ((Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span
      ⟨𝔫.smul_mem t ((c _).1 ((F.mk_iff hGen17 _).2 ⟨a, ha, v, hWitness, S, hS, rfl⟩)),
        (HasBoundedIntegralEntries.toSubmodule2 hP hn hEq47 hTLe hTMem).eq hP (by omega) (by rw [hDen5 a v S (hGen17.1 a ha), hSmul])⟩))
  have k1_2 : ∀ a ∈ 𝔨, (a, 0, 0) ∈ K := mem_of_bounded_generators s1 (LinearMap.inl ℚ _ _) K fun a ha i =>
    have i := i.up h1
    gen a ha 0 (zero_mem _) 0 (zero_mem _) (2 * N * N : ℕ) (by positivity) ((i.smul hN).eq hP (by omega) rfl)
      (((i.mul hn hV).smul h2).neg2.eq hP (by omega) (by
        rw [Matrix.mul_smul]; match_scalars; field_simp))
      (((hV.eq hP (by omega) rfl).scaledBoxBudget hP hn (i.mul hn hV)).neg2.eq hP (by omega) (by
        rw [Matrix.mul_smul, scaled_pair_zero_right, scaled_pair_smul_left, scaled_pair_smul_right]; match_scalars; field_simp))
  have k2 : ∀ v ∈ B, (0, v, 0) ∈ K := mem_of_bounded_generators s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) K fun v hWitness i =>
    have i := i.up h1
    gen 0 (zero_mem _) v hWitness 0 (zero_mem _) N hNPos4 (by rw [smul_zero]; exact bounded_integral_entries_zero)
      ((i.smul (c := N) (by omega)).eq hP (by omega) (by rw [Matrix.zero_mul, sub_zero]))
      ((hV.scaledBoxBudget hP hn i).eq hP (by omega) (by rw [Matrix.zero_mul, scaled_pair_zero_right, scaled_pair_smul_left]; match_scalars; field_simp))
  have hLower8 : ∀ S ∈ scaledPairSpan B, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      exact mem_of_bounded_generators s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ (alternatingPairing ℚ).flip b') K (fun b hb i =>
        mem_of_bounded_generators s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ alternatingPairing ℚ b) K (fun b' hb' i' =>
          gen 0 (zero_mem _) 0 (zero_mem _) (scaledBoxBudget b b') (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩) 1 one_ne_zero
            (by rw [smul_zero]; exact bounded_integral_entries_zero) (by rw [Matrix.zero_mul, sub_zero, smul_zero]; exact bounded_integral_entries_zero)
            (((i.up h1).scaledBoxBudget hP hn (i'.up h1)).eq hP (by omega) (by rw [Matrix.zero_mul, scaled_pair_zero_right]; simp))) b' hb') b hb) hS
  intro A hA
  obtain ⟨a, ha, v, hWitness, S, hS, e⟩ := (F.mk_iff hGen17 _).1 ((conj_relation_inv d c A).1 hA)
  have k := add_mem (add_mem (k1_2 a ha) (k2 v hWitness)) (hLower8 S hS)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at k
  rw [hK, ← e, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one] at k
  exact k

theorem Frame2.cut_out_of_split_gadget (F : Frame2) (locUnif : LocalUniformization) (hAdmissible42 : UnipotentDecompositionStatement) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) {𝔲 : Sub r} (u : depth4 𝔲) {𝔨 : Lie g}
    {B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} (hGen17 : IsSplitGadget 𝔨 B (scaledPairSpan B)) {ε : MatrixFamily g ℝ} (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε)
    (k1_2 : ∀ Y ∈ project2 𝔨, ε * Y = Y) (k2 : ∀ b ∈ baseChangeSubmodule ℝ B, ε * b = b) (hLower8 : ∀ b ∈ B, toSubmodule2 0 0 b 0 ∈ specialHull (symmetricSpan r) T)
    (hMem89 : ε * hcLe2 (tau2 T) ∈ project2 𝔨) (hWitness : ε * lowerUnit T ∈ baseChangeSubmodule ℝ B) (hWidthBound : Siegel2.lieLocus 𝔨 (tau2 T) ⊆ Siegel2.lieLocus (Siegel2.partner (tau2 T)) (tau2 T))
    (hMNonneg24 : ∃ τ' ∈ Siegel2.lieLocus 𝔨 (tau2 T), τ' ≠ tau2 T) : IsStrictHullCandidate 𝔲 (MixedShimura2.mk false 𝔨 B (scaledPairSpan B)) T := by
  have cm : ∀ Y, IsInfinitesimallySymplectic Y → IsInfinitesimallySymplectic (ε * Y) → Y * ε = ε * Y := fun Y a b => by
    unfold IsInfinitesimallySymplectic at a b
    rw [transpose_mul] at b
    linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ * (Y * ε - ε * Y) - J (Fin g) ℝ * a * ε
      + J (Fin g) ℝ * b - J (Fin g) ℝ * Yᵀ * e2
  have hMem := cm _ ((F.l1 g).1 (tau2 T) h.2).2.1 (isInfinitesimallySymplectic_of_mem_span2 locUnif hGen17.1 hMem89)
  have hMulEps : ∀ Y ∈ project2 𝔨, Y * ε = Y := fun Y hY =>
    (cm Y (isInfinitesimallySymplectic_of_mem_span2 locUnif hGen17.1 hY) ((k1_2 Y hY).symm ▸ isInfinitesimallySymplectic_of_mem_span2 locUnif hGen17.1 hY)).trans (k1_2 Y hY)
  have m := mul_mem_span_of_mul_mem (K := ℝ) (U := 𝔨.toSubmodule) hGen17.2.2.1
  have hOptimal : MixedShimura2.TorsionMatrixCompatibility (MixedShimura2.mk false 𝔨 B (scaledPairSpan B)) T := ((hAdmissible42 g r T h).2.1 _ _ _ hGen17).2.2 ⟨⟨h.2, hGen17.1, fun A hA => by
    convert commutator_mem_realSpan3 (fun _ a _ b => commutator_mem a b) _ hMem89 _ (toR_mem_span hA) using 1
    linear_combination (norm := noncomm_ring) hMem * toR A - hcLe2 (tau2 T) * k1_2 _ (toR_mem_span hA)
      + hMulEps _ (toR_mem_span hA) * hcLe2 (tau2 T)⟩, fun b hb => ⟨by
    have := m _ hMem89 _ (rat_cast_mem_base_change hb)
    rwa [← hMem, Matrix.mul_assoc, k2 _ (rat_cast_mem_base_change hb)] at this, by
    have e := k2 _ (rat_cast_mem_base_change hb)
    have : scaledBoxBudget (ε * lowerUnit T) (cast2 ℝ b) ∈ baseChangeSubmodule ℝ (scaledPairSpan B) := span_induction_cast ((alternatingPairing ℝ).flip (cast2 ℝ b)) _ (fun b' hb' => by
      have := rat_cast_mem_base_change (K := ℝ) (U := scaledPairSpan B) (Submodule.subset_span ⟨b', hb', b, hb, rfl⟩)
      rwa [scaledBoxBudget, cast_sub2, cast_mul5, cast_mul5, cast_mul5, cast_mul5, cast_J] at this) _ hWitness
    rwa [scaledBoxBudget, transpose_mul, Matrix.mul_assoc _ εᵀ, e2, Matrix.mul_assoc (lowerUnit T)ᵀ, Matrix.mul_assoc _ ε, e,
      ← Matrix.mul_assoc (lowerUnit T)ᵀ, ← Matrix.mul_assoc _ ε, Matrix.mul_assoc _ _ ε, ← e2, ← Matrix.mul_assoc _ εᵀ,
      ← transpose_mul, e] at this⟩, fun a ha => by
    have := m _ (toR_mem_span ha) _ hWitness
    rwa [← Matrix.mul_assoc, hMulEps _ (toR_mem_span ha)] at this⟩
  refine ⟨hOptimal, fun x hx => ⟨hx.1, complexification_mono le_sup_left (split_orbit_inclusion F locUnif g r T _ _ _ hGen17 hOptimal le_rfl hLower8 hWidthBound hx).2⟩, fun k => ?_⟩
  obtain ⟨τ', t1, t2⟩ := hMNonneg24
  obtain ⟨hOneLeY, y2, hy2Spec, hY2Bound, -⟩ := (F.base_ad_cube_mul_vec g r).2.1 τ' t1.1 (lowerUnit T) _ ((F.base_ad_cube_mul_vec g r).1 T h).2.1
  have := (((hAdmissible42 g r T h).2.2.1 _ hOptimal.2.1 (mem_normalizer_iff3.2 fun A hA => by
    obtain ⟨a, ha, v, hWitness, S, hS, rfl⟩ := (F.mk_iff hGen17 _).1 hA
    refine (F.mk_iff hGen17 _).2 ⟨0, zero_mem _, -v, neg_mem hWitness, -((2 : ℚ) • S), neg_mem (Submodule.smul_mem _ _ hS), ?_⟩
    rw [lowerRightBlock2, F.frame_commutator _ _ _ _ _ _ infinitesimal_symplectic_zero (hGen17.1 a ha)]
    simp [scaledBoxBudget])).2.2.2 hOptimal).2.1.ge ⟨hOneLeY, by rwa [((F.m1 g r).2.2.2 false _ _ _ hGen17).2.1, y2],
      by rw [hy2Spec, sub_self]; exact zero_mem _, by rw [hY2Bound, sub_self]; exact zero_mem _⟩
  have z : castBlock (inducedMap (point2 τ' (lowerUnit T) (hSignSq T)) - inducedMap T) = 0 := span_induction_cast (U := (modular_uniform_below_budget g 𝔲).toSubmodule) (projectionLinearMap ℂ) ⊥ (fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 A).1 hA
    change cast2 ℂ (castBlock (toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) S)) = 0
    rw [F.projection_frame, cast_zero7]) _ (k this).2
  rw [restrict_sub, F.restrict_complexStructure hOneLeY, F.restrict_complexStructure h, y2, sub_eq_zero] at z
  exact t2 ((F.l1 g).2.1 t1.1 h.2 (Matrix.map_injective ofReal_injective z))

theorem small_sub_special_holds (F : Frame2) (locUnif : LocalUniformization) (hAdmissible42 : UnipotentDecompositionStatement) : SmallSubSpecialStatement := fun g r => by
  obtain ⟨c, hc⟩ := exists_const_mul_pow_le_pow ((Fintype.card (SymplecticIndex g) + 2) ^ 10) (2 * 10)
  refine ⟨c, fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, hPos13, e1, e2, _, bv, sk, s1, s2, k1_2, k2, hMem89, hWitness, hWidthBound, hMNonneg24⟩ => ?_⟩
  have m := (F.action_mem_and_complexStructure h hγ).1
  have ii := F.action_inv_cancel h hγ
  generalize act2 γ.1 T = T₁ at k2 hMem89 hWitness hWidthBound hMNonneg24 m ii
  have hGen17 : IsSplitGadget 𝔨 B (scaledPairSpan B) := ⟨sk, fun S hS => symmetricSpan_isSymm S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (k1_2 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, hDen5, hSpec⟩ := F.unipotent_lift_conj_and_siegel_action ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, hT1T2, hZilberPink⟩ := hSpec T₁ m
  obtain ⟨𝔫, c1⟩ := exists_conj_lie d (MixedShimura2.mk false 𝔨 B (scaledPairSpan B))
  obtain ⟨witness, c2⟩ := exists_conjugate_lie2 γ⁻¹ 𝔫
  have hNPos4 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hPos13.ne'
  have un : ∀ {κ : Type} (b : Matrix (SymplecticIndex g) κ ℚ), intToRat e * b = N • b → ((N : ℝ)⁻¹ • cast2 ℝ (intToRat e)) * cast2 ℝ b - cast2 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← cast_mul5, k, ← Nat.cast_smul_eq_nsmul ℚ, cast_smul3, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ hNPos4, one_smul, sub_self]
  have hProjFix : ∀ b ∈ baseChangeSubmodule ℝ B, ((N : ℝ)⁻¹ • cast2 ℝ (intToRat e)) * b = b := fun b hb =>
    sub_eq_zero.1 (span_induction_cast (leftMulLinearMap _ - LinearMap.id) ⊥ (fun b hb => un b (k2 b hb).1) b hb)
  have i0 := F.cut_out_of_split_gadget locUnif hAdmissible42 t1 u hGen17 (ε := (N : ℝ)⁻¹ • cast2 ℝ (intToRat e)) (by
      have := congrArg (fun M => cast2 ℝ (intToRat M)) e2
      simp only [uniformHeightOrSubspace.G.rat_matrix_mul, cast_mul5, show intToRat (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [intToRat, J, one_apply], cast_J] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (linearMap_mem_of_realSpan (leftMulLinearMap _ - LinearMap.id) ⊥ (fun b hb => un b (k1_2 b hb).1) Y hY)) hProjFix
    (fun b hb => by
      rw [(F.auxInput6 g r _ p).2.2.1 _ _ t1, t2, hDen5 _ _ _ infinitesimal_symplectic_zero]
      have := add_mem (k2 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : MixedShimura2.modular_uniform_below_budget g _ ≤ specialHull (symmetricSpan r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.blockMatrix_add_smul] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show scaledBoxBudget b₀ 0 = 0 by simp [scaledBoxBudget]] using this)
    (by rw [hT1T2, smul_mul_assoc]; exact Submodule.smul_mem _ _ hMem89) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ hWitness
      have k' := sub_eq_zero.1 (un (intToRat e) (by
        rw [← uniformHeightOrSubspace.G.rat_matrix_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← hProjFix _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (intToRat e) = cast2 ℝ (intToRat e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [hZilberPink]
      convert k using 3
      ext; simp [realMatrix]) (hT1T2 ▸ hWidthBound) (hT1T2 ▸ hMNonneg24)
  have hEq47 := F.strictHullCandidate_transport (F.matrix_condition_of_fixes_low_vectors (fixes_low_inv hγ)) c2 (F.strictHullCandidate_transport p c1 i0)
  rw [t2, ← F.arithmetic_action_of_mem, ii] at hEq47
  have sp := F.row_span_bound_conjugate_split_lie hGen17 (P := (Fintype.card (SymplecticIndex g) + 2) * (N + 2) ^ 2) hPos13 (by nlinarith [Nat.zero_le (Fintype.card (SymplecticIndex g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (SymplecticIndex g) * (N + 2) ^ 2)])
    (HasBoundedIntegralEntries.up (a := N ^ 2) ⟨v₀, int_matrix_bound_iff.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (SymplecticIndex g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨witness, hEq47.1, hEq47.2.1, hEq47.2.2, (F.translateWitt (fixes_low_inv hγ) c2).1 _ (size_at_most_mono3 ⟨1, fixes_low_vectors_one, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, hTrace, hTopGram⟩ => ⟨a, Z, hTrace, hTopGram.trans (conjAct_one A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c

end MixedShimura2.Special2.G
