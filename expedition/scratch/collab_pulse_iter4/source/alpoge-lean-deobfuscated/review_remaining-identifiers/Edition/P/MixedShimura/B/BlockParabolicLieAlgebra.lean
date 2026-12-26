/- Reading edition
Develops the block parametrisation of parabolic matrices by a scalar, a Lie block, a
vector part and a symmetric part, with linearity, coordinate extraction, conjugation
transport and unipotent conjugation formulas.
-/

import P.MixedShimura.B.BoundedIntegralBasesAndEquations
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [Field R]
theorem blocks_reindex_apply (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (v' : Matrix (Fin r) (SymplecticIndex g) R) (S c d : ReducedFourVertexData r R) (x y) :
    matrixBlock a v v' S c d (e3 g r x) (e3 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
def submatrixLinear (R : Type) [CommRing R] {m n m' n' : Type} (e : m' → m) (f : n' → n) : Matrix m n R →ₗ[R] Matrix m' n' R where
  toFun A := A.submatrix e f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev principalBlockLinearMap (R : Type) [CommRing R] : MatrixFamily (g + r) R →ₗ[R] MatrixFamily g R := submatrixLinear R (fun i => e3 g r (.inl i)) fun i => e3 g r (.inl i)
abbrev vectorBlockLinearMap (R : Type) [CommRing R] : MatrixFamily (g + r) R →ₗ[R] IsPowerProductForm g r R :=
  submatrixLinear R (fun i => e3 g r (.inl i)) fun j => e3 g r (.inr (.inr j))
abbrev centralBlockLinearMap (R : Type) [CommRing R] : MatrixFamily (g + r) R →ₗ[R] ReducedFourVertexData r R :=
  submatrixLinear R (fun i => e3 g r (.inr (.inl i))) fun j => e3 g r (.inr (.inr j))
variable (c c' : R) (a a' : MatrixFamily g R) (v v' : IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R)
theorem topLeft_blocks : principalBlockLinearMap R (toSubmodule2 c a v S) = a := Matrix.ext fun _ _ => blocks_reindex_apply ..
theorem vectorPart_blocks : vectorBlockLinearMap R (toSubmodule2 c a v S) = v := Matrix.ext fun _ _ => blocks_reindex_apply ..
theorem symPart_blocks : centralBlockLinearMap R (toSubmodule2 c a v S) = S := Matrix.ext fun _ _ => blocks_reindex_apply ..
theorem blocks_diag_low (j : Fin r) : toSubmodule2 c a v S (e3 g r (.inr (.inr j))) (e3 g r (.inr (.inr j))) = c :=
  (blocks_reindex_apply ..).trans (by simp)
def pairingBilinearMap (R : Type) [Field R] : IsPowerProductForm g r R →ₗ[R] IsPowerProductForm g r R →ₗ[R] ReducedFourVertexData r R := LinearMap.mk₂ R scaledBoxBudget
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem pairing_eq_bilinear_map : scaledBoxBudget v v' = pairingBilinearMap R v v' := rfl
theorem pairing_skew : scaledBoxBudget v v' = -scaledBoxBudget v' v := (neg_sub _ _).symm
theorem pairing_bilinear_self : pairingBilinearMap R v v = 0 := sub_self _
theorem pairing_zero_right5 : scaledBoxBudget v 0 = 0 := (pairingBilinearMap R v).map_zero
theorem pairing_zero_left4 : scaledBoxBudget 0 v = 0 := by rw [pairing_skew, pairing_zero_right5, neg_zero]
theorem is_symplectic_lie_zero2 : IsInfinitesimallySymplectic (0 : MatrixFamily g R) := by simp [IsInfinitesimallySymplectic]
variable (m1 : LieBlockAlgebraStatement)
include m1
theorem lie_block_eq_iff : toSubmodule2 c a v S = toSubmodule2 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem to_submodule_add_to_submodule : toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem to_submodule_sub_to_submodule : toSubmodule2 c a v S - toSubmodule2 c' a' v' S' = toSubmodule2 (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem lie_block_zero3 : toSubmodule2 (0 : R) 0 (0 : IsPowerProductForm g r R) 0 = 0 := by
  simpa only [sub_self] using (to_submodule_sub_to_submodule (0 : R) 0 0 0 (0 : IsPowerProductForm g r R) 0 0 0 m1).symm
theorem smul_to_submodule : c' • toSubmodule2 c a v S = toSubmodule2 (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, lie_block_zero3 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem pairing_is_symm2 : (scaledBoxBudget v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {a a'} in
theorem lie_bracket_lie_block (h : IsInfinitesimallySymplectic a) (h' : IsInfinitesimallySymplectic a') : ⁅toSubmodule2 c a v S, toSubmodule2 c' a' v' S'⁆ =
    toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.2.2.2 h h'
def lieBlockLinearMap2 (R : Type) [Field R] (m1 : LieBlockAlgebraStatement) : (R × MatrixFamily g R × IsPowerProductForm g r R × ReducedFourVertexData r R) →ₗ[R] MatrixFamily (g + r) R where
  toFun x := toSubmodule2 x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' _ _ := (to_submodule_add_to_submodule _ _ _ _ _ _ _ _ m1).symm
  map_smul' _ _ := (smul_to_submodule _ _ _ _ _ m1).symm
end

section
variable {G : ℕ} {α β : MatrixFamily G ℚ} {𝔩 𝔪 𝔫 : Lie G}
theorem conjugate_lie_bracket (h : IsUnit α.det) (A B : MatrixFamily G ℚ) : α * ⁅A, B⁆ * α⁻¹ = ⁅α * A * α⁻¹, α * B * α⁻¹⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
theorem conj_inv_conj3 (h : IsUnit α.det) (A : MatrixFamily G ℚ) : α * (α⁻¹ * A * α) * α⁻¹ = A := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h, mul_nonsing_inv_cancel_left _ _ h]
def conjLinear (α : MatrixFamily G ℚ) : MatrixFamily G ℚ →ₗ[ℚ] MatrixFamily G ℚ := LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α
theorem exists_conjugate_lie2 (h : IsUnit α.det) (𝔪 : Lie G) : ∃ 𝔩, HasBoundedDuplicationModel α 𝔩 𝔪 :=
  ⟨⟨𝔪.toSubmodule.comap (conjLinear α), fun {x y} hx hy =>
    Set.mem_of_eq_of_mem (s := (𝔪 : Set _)) (conjugate_lie_bracket h x y) (𝔪.lie_mem hx hy)⟩,
    fun _ => Iff.rfl⟩
theorem lie_conjugacy_inv (h : IsUnit α.det) (c : HasBoundedDuplicationModel α 𝔩 𝔪) : HasBoundedDuplicationModel α⁻¹ 𝔪 𝔩 := fun A => by
  rw [c, nonsing_inv_nonsing_inv _ h, conj_inv_conj3 h]
theorem exists_conj_image (h : IsUnit α.det) (𝔩 : Lie G) : ∃ 𝔪, HasBoundedDuplicationModel α 𝔩 𝔪 :=
  (exists_conjugate_lie2 (isUnit_nonsing_inv_det _ h) 𝔩).imp fun _ c => nonsing_inv_nonsing_inv _ h ▸ lie_conjugacy_inv (isUnit_nonsing_inv_det _ h) c
theorem conjugates_mul2 (c : HasBoundedDuplicationModel α 𝔩 𝔪) (c' : HasBoundedDuplicationModel β 𝔪 𝔫) : HasBoundedDuplicationModel (β * α) 𝔩 𝔫 := fun A => by
  rw [c, c', Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
theorem conjugates_normalizer (h : IsUnit α.det) (c : HasBoundedDuplicationModel α 𝔩 𝔪) : HasBoundedDuplicationModel α 𝔩.normalizer 𝔪.normalizer := fun A => by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun hA B hB => ?_, fun hA B hB => ?_⟩
  · rw [← conj_inv_conj3 h B, ← conjugate_lie_bracket h, ← c]
    exact hA _ ((c _).2 (by rwa [conj_inv_conj3 h]))
  · rw [c, conjugate_lie_bracket h]
    exact hA _ ((c _).1 hB)
theorem conj_le_iff {liePrime secondLie : Lie G} (h : IsUnit α.det) (c : HasBoundedDuplicationModel α 𝔩 𝔪) (c' : HasBoundedDuplicationModel α liePrime secondLie) : 𝔩 ≤ liePrime ↔ 𝔪 ≤ secondLie :=
  ⟨fun hl B hB => by
    rw [← conj_inv_conj3 h B] at hB ⊢
    exact (c' _).1 (hl ((c _).2 hB)), fun hm A hA => (c' _).2 (hm ((c _).1 hA))⟩
theorem rat_matrix_inv (γ : SubFamily G) : (intToRat γ.1)⁻¹ = intToRat γ⁻¹.1 := Matrix.inv_eq_right_inv (by
  refine (intCast_matrix_mul2 ℚ _ _).symm.trans ?_
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one)
end
theorem det_isUnit_of_lowFixing {α : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) : IsUnit α.det := SymplecticGroup.symplectic_det h.1

variable (m1 : LieBlockAlgebraStatement) {𝔨 𝔪 : Lie (g + r)} {c : ℚ} {a : MatrixFamily g ℚ} {v : IsPowerProductForm g r ℚ} {S : ReducedFourVertexData r ℚ}
include m1
theorem block_condition_iff_decomposition {A : MatrixFamily (g + r) ℚ} : IsParabolicInfinitesimal A ↔ ∃ c a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = toSubmodule2 c a v S :=
  ⟨fun ⟨h, c, hc⟩ => ⟨-c, ((m1 g r).2.1 ℚ A (-c)).1 ⟨h, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩
theorem symplectic_lie_and_symm_of_block_condition (h : IsParabolicInfinitesimal (toSubmodule2 c a v S)) : IsInfinitesimallySymplectic a ∧ S.IsSymm := by
  obtain ⟨c', a', v', S', h1, h2, e⟩ := (block_condition_iff_decomposition m1).1 h
  obtain ⟨-, rfl, -, rfl⟩ := (lie_block_eq_iff _ _ _ _ _ _ _ _ m1).1 e
  exact ⟨h1, h2⟩
theorem mem_vectorPart_iff : v ∈ weight_polynomial_matrix_bound 𝔨 ↔ toSubmodule2 0 0 v 0 ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (lieBlockLinearMap2 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem mem_symPart_iff : S ∈ two_pow_mono 𝔨 ↔ toSubmodule2 0 0 0 S ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (lieBlockLinearMap2 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem mem_levi_iff (hp : ∀ A ∈ 𝔨, IsParabolicInfinitesimal A) : a ∈ baseBlockLieSubalgebra 𝔨 ↔ toSubmodule2 0 a 0 0 ∈ 𝔨 := ⟨fun h => (LieSubalgebra.lieSpan_le
  (K := ⟨𝔨.toSubmodule.comap (lieBlockLinearMap2 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _), fun {x y} hx hy => by
    have h1 : ⁅toSubmodule2 0 x 0 0, toSubmodule2 0 y 0 0⁆ ∈ 𝔨 := 𝔨.lie_mem hx hy
    rw [lie_bracket_lie_block _ _ _ _ _ _ m1 (symplectic_lie_and_symm_of_block_condition m1 (hp (toSubmodule2 0 x 0 0) hx)).1 (symplectic_lie_and_symm_of_block_condition m1 (hp (toSubmodule2 0 y 0 0) hy)).1] at h1
    simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, pairing_zero_right5] at h1
    exact h1⟩)).2 (fun _ h => h) h, fun h => LieSubalgebra.subset_lieSpan h⟩
theorem components_mem_of_grading_normalizes (hp : ∀ A ∈ 𝔨, IsParabolicInfinitesimal A) (hw : lowerRightBlock2 g r ∈ 𝔨.normalizer) (h : toSubmodule2 c a v S ∈ 𝔨) :
    toSubmodule2 c a 0 0 ∈ 𝔨 ∧ v ∈ weight_polynomial_matrix_bound 𝔨 ∧ S ∈ two_pow_mono 𝔨 := by
  have key : ∀ c a v S, toSubmodule2 c a v S ∈ 𝔨 → toSubmodule2 0 0 v ((2 : ℚ) • S) ∈ 𝔨 := fun c a v S h => by
    have h1 := (𝔨.mem_normalizer_iff' _).1 hw _ h
    rw [lowerRightBlock2, lie_bracket_lie_block _ _ _ _ _ _ m1 (symplectic_lie_and_symm_of_block_condition m1 (hp _ h)).1 is_symplectic_lie_zero2] at h1
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, pairing_zero_right5, one_smul, mul_one] using h1
  have h1 := key _ _ _ _ h
  have h2 := 𝔨.sub_mem (key _ _ _ _ h1) h1
  rw [to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1, two_smul ℚ (_ • S), add_sub_cancel_right, sub_self, sub_self, sub_self] at h2
  have h3 := 𝔨.sub_mem h1 h2
  rw [to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1, sub_self, sub_self, sub_self, sub_zero] at h3
  have h4 := (Submodule.smul_mem_iff _ two_ne_zero).1 ((mem_symPart_iff m1).2 h2)
  have h5 := 𝔨.sub_mem (𝔨.sub_mem h h3) ((mem_symPart_iff m1).1 h4)
  simp only [to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1, sub_self, sub_zero] at h5
  exact ⟨h5, (mem_vectorPart_iff m1).2 h3, h4⟩
theorem lie_block_mem_of_components_mem (h : toSubmodule2 c a 0 0 ∈ 𝔨) (hWitness : v ∈ weight_polynomial_matrix_bound 𝔨) (hS : S ∈ two_pow_mono 𝔨) : toSubmodule2 c a v S ∈ 𝔨 := by
  simpa only [to_submodule_add_to_submodule _ _ _ _ _ _ _ _ m1, add_zero, zero_add] using
    𝔨.add_mem (𝔨.add_mem h ((mem_vectorPart_iff m1).1 hWitness)) ((mem_symPart_iff m1).1 hS)
def blockSubmodule (p : Submodule ℚ ℚ) (q : Submodule ℚ (MatrixFamily g ℚ)) (s : Submodule ℚ (IsPowerProductForm g r ℚ)) : Submodule ℚ (MatrixFamily (g + r) ℚ) :=
  (p.prod (q.prod (s.prod ⊤))).map (lieBlockLinearMap2 ℚ m1)
theorem mem_blockSubmodule_iff {p q s} {A : MatrixFamily (g + r) ℚ} : A ∈ blockSubmodule m1 p q s ↔ ∃ c ∈ p, ∃ a ∈ q, ∃ v ∈ s, ∃ S, toSubmodule2 c a v S = A :=
  ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2.1, _, h.2.2.1, _, e⟩,
    fun ⟨c, h1, a, h2, v, h3, S, e⟩ => ⟨(c, a, v, S), ⟨h1, h2, h3, trivial⟩, e⟩⟩

variable (rho_inv_mul_rho : JacobiGroupLiftStatement) {γ : MatrixFamily g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm)
include rho_inv_mul_rho hγ hs
omit m1 in
theorem lift_isLowFixing : IsLowFixingSymplectic (jacobiBlockMatrix γ b s) := (((rho_inv_mul_rho g r).1 ℚ).1 _).2 ⟨γ, hγ, b, s, hs, rfl⟩
omit m1 in
theorem unipotent_conj_blocks (c : ℚ) (ha : IsInfinitesimallySymplectic a) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) : jacobiBlockMatrix γ b s * toSubmodule2 c a v S * (jacobiBlockMatrix γ b s)⁻¹ =
    toSubmodule2 c (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + c • b)
      (S + scaledBoxBudget b (γ * v) - (2 : ℚ)⁻¹ • scaledBoxBudget b (γ * a * γ⁻¹ * b) + (2 * c) • s) := by
  rw [(((rho_inv_mul_rho g r).1 ℚ).2.2 γ hγ b s).2.2 c a v S ha, mul_nonsing_inv_cancel_right _ _ (det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho hγ b hs))]
omit m1 in
theorem unipotent_conj_blocks_zero (c : ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) : jacobiBlockMatrix γ b s * toSubmodule2 c 0 v S * (jacobiBlockMatrix γ b s)⁻¹ =
    toSubmodule2 c 0 (γ * v + c • b) (S + scaledBoxBudget b (γ * v) + (2 * c) • s) := by
  simp only [unipotent_conj_blocks rho_inv_mul_rho hγ b hs c is_symplectic_lie_zero2, Matrix.mul_zero, Matrix.zero_mul, sub_zero, pairing_zero_right5, smul_zero]
theorem exists_inverse_conjugate_lie_block (hp : ∀ A ∈ 𝔨, IsParabolicInfinitesimal A) (powAct : HasBoundedDuplicationModel (jacobiBlockMatrix γ b s) 𝔨 𝔪) (h : toSubmodule2 c a v S ∈ 𝔪) : ∃ v' S',
    toSubmodule2 c (γ⁻¹ * a * γ) v' S' ∈ 𝔨 ∧ toSubmodule2 c (γ⁻¹ * a * γ) v' S' = (jacobiBlockMatrix γ b s)⁻¹ * toSubmodule2 c a v S * jacobiBlockMatrix γ b s ∧
      (c = 0 → a = 0 → v' = γ⁻¹ * v ∧ (v = 0 → S' = S)) := by
  have hu := det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho hγ b hs)
  have hu' := SymplecticGroup.symplectic_det hγ
  have h1 := (powAct ((jacobiBlockMatrix γ b s)⁻¹ * toSubmodule2 c a v S * jacobiBlockMatrix γ b s)).2 (by rwa [conj_inv_conj3 hu])
  obtain ⟨c', a', v', S', h2, -, e⟩ := (block_condition_iff_decomposition m1).1 (hp _ h1)
  have e1 := conj_inv_conj3 hu (toSubmodule2 c a v S)
  rw [e, unipotent_conj_blocks rho_inv_mul_rho hγ b hs c' h2] at e1
  have e2 : toSubmodule2 c' a' v' S' = toSubmodule2 c a' v' S' :=
    (lie_block_eq_iff _ _ _ _ _ _ _ _ m1).2 ⟨((lie_block_eq_iff _ _ _ _ _ _ _ _ m1).1 e1).1, rfl, rfl, rfl⟩
  have e3 := conj_inv_conj3 hu (toSubmodule2 c a v S)
  rw [e, e2, unipotent_conj_blocks rho_inv_mul_rho hγ b hs c h2, lie_block_eq_iff _ _ _ _ _ _ _ _ m1] at e3
  obtain ⟨-, a1, a2, a3⟩ := e3
  have hConj : γ⁻¹ * a * γ = a' := by
    rw [← a1, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu', nonsing_inv_mul_cancel_left _ _ hu']
  rw [hConj]
  refine ⟨v', S', e2 ▸ e ▸ h1, (e.trans e2).symm, ?_⟩
  rintro rfl rfl
  simp only [a1, Matrix.zero_mul, sub_zero, zero_smul, add_zero, pairing_zero_right5, smul_zero, mul_zero] at a2 a3
  refine ⟨by rw [← a2, nonsing_inv_mul_cancel_left _ _ hu'], fun h0 => ?_⟩
  rwa [a2, h0, pairing_zero_right5, add_zero] at a3

end MixedShimura2.ParabolicLieAlgebraBounds
