/- Reading edition
Writes matrices of size g plus r as three by three block matrices, proves extensionality,
transpose, map and multiplication rules, and characterises symplectic matrices fixing the
low basis vectors as unipotent lifts.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type}
abbrev LowerLeftBlock (g r : ℕ) (R : Type) := Matrix (Fin r) (SymplecticIndex g) R
def hCw (a : MatrixFamily g R) (u v : IsPowerProductForm g r R) (w : LowerLeftBlock g r R) (c S : ReducedFourVertexData r R) (x : LowerLeftBlock g r R) (y d : ReducedFourVertexData r R) : MatrixFamily (g + r) R :=
  reindex (e3 g r) (e3 g r) (fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d))
variable (a a' : MatrixFamily g R) (u v u' v' : IsPowerProductForm g r R) (w w' x x' : LowerLeftBlock g r R) (c S y d c' S' y' d' : ReducedFourVertexData r R)
theorem nineBlock_apply (p q) : hCw a u v w c S x y d (e3 g r p) (e3 g r q) =
    fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d) p q := by
  simp only [hCw, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem ext_reindex {A B : MatrixFamily (g + r) R} (h : ∀ p q, A (e3 g r p) (e3 g r q) = B (e3 g r p) (e3 g r q)) : A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (e3 g r).surjective i
  obtain ⟨q, rfl⟩ := (e3 g r).surjective j
  exact h p q
theorem nineBlock_inj : hCw a u v w c S x y d = hCw a' u' v' w' c' S' x' y' d' ↔
    a = a' ∧ (u = u' ∧ v = v') ∧ (w = w' ∧ x = x') ∧ c = c' ∧ S = S' ∧ y = y' ∧ d = d' := by
  simp only [hCw, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, fromCols_ext_iff, fromRows_ext_iff]
theorem exists_nineBlock (A : MatrixFamily (g + r) R) : ∃ a u v w c S x y d, A = hCw a u v w c S x y d := by
  obtain ⟨B, rfl⟩ := (reindex (e3 g r) (e3 g r)).surjective A
  exact ⟨_, _, _, _, _, _, _, _, _, by
    rw [hCw, fromCols_toCols, fromRows_toRows, fromBlocks_toBlocks B.toBlocks₂₂, fromBlocks_toBlocks]⟩
theorem nineBlock_transpose : (hCw a u v w c S x y d)ᵀ = hCw aᵀ wᵀ xᵀ uᵀ cᵀ yᵀ vᵀ Sᵀ dᵀ := ext_reindex fun p q => by
  rw [transpose_apply, nineBlock_apply, nineBlock_apply]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem nineBlock_map {R' : Type} (f : R → R') : (hCw a u v w c S x y d).map f =
    hCw (a.map f) (u.map f) (v.map f) (w.map f) (c.map f) (S.map f) (x.map f) (y.map f) (d.map f) := ext_reindex fun p q => by
  rw [map_apply, nineBlock_apply, nineBlock_apply]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem topLeft_nineBlock : castBlock (hCw a u v w c S x y d) = a := by
  ext (i | i) (j | j)
  exacts [nineBlock_apply _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inl j)), nineBlock_apply _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inr j)),
    nineBlock_apply _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inl j)), nineBlock_apply _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inr j))]
variable [CommRing R]
theorem nineBlock_mul : hCw a u v w c S x y d * hCw a' u' v' w' c' S' x' y' d' =
    hCw (a * a' + (u * w' + v * x')) (a * u' + (u * c' + v * y')) (a * v' + (u * S' + v * d'))
      (w * a' + (c * w' + S * x')) (w * u' + (c * c' + S * y')) (w * v' + (c * S' + S * d'))
      (x * a' + (y * w' + d * x')) (x * u' + (y * c' + d * y')) (x * v' + (y * S' + d * d')) := ext_reindex fun p q => by
  rw [Matrix.mul_apply, ← (e3 g r).sum_comp, nineBlock_apply]
  simp only [nineBlock_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin r)]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem one_eq_nineBlock : (1 : MatrixFamily (g + r) R) = hCw 1 0 0 0 1 0 0 0 1 := by simp [hCw]
theorem J_eq_nineBlock : J (Fin (g + r)) R = hCw (J (Fin g) R) 0 0 0 0 (-1) 0 1 0 := ext_reindex fun p q => by
  have h : ∀ p q : Fin g ⊕ Fin r, (1 : Matrix (Fin (g + r)) (Fin (g + r)) R) (finSumFinEquiv p) (finSumFinEquiv q) =
      (1 : Matrix _ _ R) p q := fun p q => by simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [← fromBlocks_one] at h
  rw [nineBlock_apply]
  rcases p with (p | p) | p | p <;> rcases q with (q | q) | q | q
  exacts [rfl, congrArg Neg.neg (h (.inl p) (.inl q)), rfl, (congrArg Neg.neg (h (.inl p) (.inr q))).trans neg_zero,
    h (.inl p) (.inl q), rfl, h (.inl p) (.inr q), rfl,
    rfl, (congrArg Neg.neg (h (.inr p) (.inl q))).trans neg_zero, rfl, congrArg Neg.neg (h (.inr p) (.inr q)),
    h (.inr p) (.inl q), rfl, h (.inr p) (.inr q), rfl]
theorem fixes_low_iff : (∀ j, hCw a u v w c S x y d *ᵥ low R g j = low R g j) ↔ u = 0 ∧ c = 1 ∧ y = 0 := by
  have h : ∀ (A : MatrixFamily (g + r) R) j p, (A *ᵥ low R g j) (e3 g r p) = A (e3 g r p) (e3 g r (.inr (.inl j))) :=
    fun A j p => congrFun (mulVec_single_one A _) _
  have h1 : ∀ j, hCw a u v w c S x y d *ᵥ low R g j = low R g j ↔ ∀ p,
      (hCw a u v w c S x y d *ᵥ low R g j) (e3 g r p) = (hCw 1 0 0 0 1 0 0 0 1 *ᵥ low R g j) (e3 g r p) := fun j => by
    rw [← one_eq_nineBlock, one_mulVec, funext_iff, (e3 g r).surjective.forall]
  simp only [h1, h, nineBlock_apply]
  refine ⟨fun h => ⟨Matrix.ext fun i j => h j (.inl i), Matrix.ext fun i j => h j (.inr (.inl i)),
    Matrix.ext fun i j => h j (.inr (.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ j (p | p | p) <;> rfl
theorem symplectic_fixing_low_iff (α : MatrixFamily (g + r) R) : (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
    ∃ a ∈ symplecticGroup (Fin g) R, ∃ v S, Sᵀ = S + vᵀ * J (Fin g) R * v ∧
      α = hCw a 0 v (-(vᵀ * J (Fin g) R * a)) 1 S 0 0 1 := by
  simp only [SymplecticGroup.mem_iff']
  constructor
  · obtain ⟨a, u, v, w, c, S, x, y, d, rfl⟩ := exists_nineBlock α
    rintro ⟨h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := (fixes_low_iff ..).1 h'
    simp only [J_eq_nineBlock, nineBlock_transpose, nineBlock_mul, nineBlock_inj, transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_eq_zero, neg_inj] at h
    obtain ⟨h1, -, ⟨rfl, h2⟩, -, rfl, -, h3⟩ := h
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      neg_zero, add_zero] at h1 h2 h3
    refine ⟨a, h1, v, S, ?_, by rw [eq_neg_of_add_eq_zero_right h2]⟩
    rw [← add_assoc, add_neg_eq_zero] at h3
    rw [← h3, add_comm]
  · rintro ⟨a, h, v, S, hS, rfl⟩
    refine ⟨?_, (fixes_low_iff ..).2 ⟨rfl, rfl, rfl⟩⟩
    simp [J_eq_nineBlock, nineBlock_transpose, nineBlock_mul, nineBlock_inj, h, hS, J_transpose, Matrix.mul_assoc aᵀ _ v]
theorem twisted_form_antisymm : (vᵀ * J (Fin g) R * v)ᵀ = -(vᵀ * J (Fin g) R * v) := by
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
end
theorem unipotent_eq_nineBlock {R : Type} [Field R] (γ : MatrixFamily g R) (b : IsPowerProductForm g r R) (c : ReducedFourVertexData r R) : jacobiBlockMatrix γ b c =
  hCw γ 0 b (-(bᵀ * J (Fin g) R * γ)) 1 (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 0 0 1 := rfl
theorem lie_block_eq_from_blocks {R : Type} [Field R] (t : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) : toSubmodule2 t a v S =
  hCw a 0 v (-(vᵀ * J (Fin g) R)) (-t • 1) S 0 0 (t • 1) := rfl
theorem int_cast_form_product {k : Type} (v : IsPowerProductForm g r ℤ) (X : Matrix (SymplecticIndex g) k ℤ) : (vᵀ * J (Fin g) ℤ * X).map (Int.cast : ℤ → ℚ) =
    (v.map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * X.map (Int.cast : ℤ → ℚ) := by
  have hIndexJ : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [← hIndexJ]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    (congrArg (· * X.map (Int.castRingHom ℚ)) (Matrix.map_mul (f := Int.castRingHom ℚ)))
theorem int_unipotent_cast (a : MatrixFamily g ℤ) (v : IsPowerProductForm g r ℤ) (S : ReducedFourVertexData r ℤ) : intToRat (hCw a 0 v (-(vᵀ * J (Fin g) ℤ * a)) 1 S 0 0 1) =
    jacobiBlockMatrix (intToRat a) (v.map Int.cast) ((2 : ℚ)⁻¹ • (S + S + vᵀ * J (Fin g) ℤ * v).map Int.cast) := by
  rw [intToRat, nineBlock_map, unipotent_eq_nineBlock, Matrix.map_neg _ Int.cast_neg, int_cast_form_product, Matrix.map_add _ Int.cast_add,
    Matrix.map_add _ Int.cast_add, int_cast_form_product]
  simp only [Matrix.map_zero _ Int.cast_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  congr 1
  module

theorem jacobi_lift_statement_holds : JacobiGroupLiftStatement := by
  intro g r
  have h1 : ∀ (R : Type) [Field R] [CharZero R] (α : MatrixFamily (g + r) R),
      (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = jacobiBlockMatrix γ b c := fun R _ _ α => by
    rw [symplectic_fixing_low_iff]
    refine exists_congr fun γ => and_congr_right' (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨S, h, rfl⟩
      refine ⟨S + (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b), ?_, by rw [unipotent_eq_nineBlock, add_sub_cancel_right]⟩
      rw [IsSymm, transpose_add, transpose_smul, twisted_form_antisymm, h]
      module
    · rintro ⟨c, h, rfl⟩
      refine ⟨_, ?_, unipotent_eq_nineBlock γ b c⟩
      rw [transpose_sub, transpose_smul, twisted_form_antisymm, h.eq]
      module
  refine ⟨fun R _ _ => ⟨h1 R, by simp [unipotent_eq_nineBlock, one_eq_nineBlock], fun γ hγ b c => ?_⟩, ?_, fun γ hγ => ?_, fun γ b x hx => ?_⟩
  · have hSymplecticEq := SymplecticGroup.mem_iff'.1 hγ
    have hTransposeMulJMul : γᵀ * (J (Fin g) R * γ) = J (Fin g) R := by rwa [← Matrix.mul_assoc]
    have hSymplecticMulCancel : ∀ {k : Type} (X : Matrix (SymplecticIndex g) k R), γᵀ * (J (Fin g) R * (γ * X)) = J (Fin g) R * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSymplecticEq]
    refine ⟨topLeft_nineBlock .., fun γ' b' c' => ?_, fun t a v S ha => ?_⟩
    · simp only [unipotent_eq_nineBlock, nineBlock_mul, scaledBoxBudget, transpose_add, transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hSymplecticMulCancel, add_zero, zero_add]
      congr 1 <;> module
    · have hu := SymplecticGroup.symplectic_det hγ
      have a1 : γ * a * γ⁻¹ * γ = γ * a := nonsing_inv_mul_cancel_right _ _ hu
      generalize γ * a * γ⁻¹ = a' at a1 ⊢
      have a2 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := by
        have u1 := (isUnit_iff_isUnit_det _).2 hu
        refine u1.mul_left_inj.1 (((isUnit_transpose _).2 u1).mul_right_inj.1 ?_)
        rw [neg_mul, mul_neg, Matrix.mul_assoc (J _ _), a1, hSymplecticMulCancel, Matrix.mul_assoc, ← Matrix.mul_assoc γᵀ,
          ← transpose_mul, a1, transpose_mul, Matrix.mul_assoc, hTransposeMulJMul]
        exact eq_neg_of_add_eq_zero_left ha
      have a3 : ∀ {k : Type} (X : Matrix (SymplecticIndex g) k R), a'ᵀ * (J (Fin g) R * X) = -(J (Fin g) R * (a' * X)) := fun X => by
        rw [← Matrix.mul_assoc, a2, Matrix.neg_mul, Matrix.mul_assoc]
      simp only [unipotent_eq_nineBlock, lie_block_eq_from_blocks, nineBlock_mul, scaledBoxBudget, transpose_add, transpose_sub, transpose_smul, transpose_mul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hTransposeMulJMul, a3, a1, add_zero,
        zero_add]
      congr 1 <;> module
  · refine ⟨⟨⟨⟨{γ | FixesLowVectors γ}, fun {γ δ} h h' j => ?_⟩, fun j => one_mulVec _⟩, fun {γ} h j => ?_⟩, fun _ => Iff.rfl⟩
    · rw [Submonoid.coe_mul, ← mulVec_mulVec, h', h]
    · conv_lhs => rw [← h j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact one_mulVec _
  · obtain ⟨a, ha, v, S, hS, e⟩ := (symplectic_fixing_low_iff γ.1).1 ⟨γ.2, hγ⟩
    have e' := e ▸ int_unipotent_cast a v S
    refine ⟨(h1 ℚ _).2 ⟨_, ?_, _, _, IsSymm.smul (IsSymm.map ?_ _) _, e'⟩, ⟨a, ha⟩, v, _, by rw [e, topLeft_nineBlock], e'⟩
    · have hIndexJ : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have := congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 ha)
      simp only [Matrix.map_mul, hIndexJ] at this
      exact SymplecticGroup.mem_iff'.2 this
    · rw [IsSymm, transpose_add, transpose_add, twisted_form_antisymm, hS]
      abel
  · obtain ⟨K, hK⟩ : ∃ K, K = bᵀ * J (Fin g) ℤ * b := ⟨_, rfl⟩
    have hKSkewEntries : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun (hK ▸ twisted_form_antisymm b : Kᵀ = -K) i) j
    let n : Fin r → Fin r → ℤ := fun i j => -round (x i j + K i j / 2)
    let S : ReducedFourVertexData r ℤ := of fun i j => if i ≤ j then n i j else n j i + K j i
    obtain ⟨p1, p2⟩ := (symplectic_fixing_low_iff _).2 ⟨γ.1, γ.2, b, S, Matrix.ext fun i j => by
      rw [← hK]
      show (if j ≤ i then n j i else n i j + K i j) = (if i ≤ j then n i j else n j i + K j i) + K i j
      have := hKSkewEntries i j
      split_ifs with a1 a2 a2
      · obtain rfl := le_antisymm a1 a2
        omega
      · omega
      · rfl
      · exact absurd (le_of_not_ge a1) a2, rfl⟩
    refine ⟨⟨_, p1⟩, p2, _, int_unipotent_cast _ b S, fun i j => ?_⟩
    rw [← hK]
    simp only [S, n, Matrix.smul_apply, map_apply, Matrix.add_apply, of_apply, smul_eq_mul]
    split_ifs
    · convert abs_sub_round (x i j + K i j / 2) using 2
      push_cast
      ring
    · rw [hKSkewEntries j i, ← hx.apply i j]
      convert abs_sub_round (x j i + K j i / 2) using 2
      push_cast
      ring

end MixedShimura2.ParabolicLieAlgebraBounds
