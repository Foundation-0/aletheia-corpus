/- Reading edition
Reindexes (g+r)-square matrices into blocks and shows that infinitesimally symplectic
matrices fixing the low vectors up to a scalar are exactly block matrices built from a, v,
S, with explicit commutator formulas.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework

set_option autoImplicit false

open Matrix Siegel2

namespace MixedShimura2

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g r : ℕ}

theorem blockIndex_inl_inl (i : Fin g) : e3 g r (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd r i) := rfl
theorem blockIndex_inl_inr (i : Fin g) : e3 g r (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd r i) := rfl
theorem blockIndex_inr_inl (j : Fin r) : e3 g r (Sum.inr (Sum.inl j)) = Sum.inl (Fin.natAdd g j) := rfl
theorem blockIndex_inr_inr (j : Fin r) : e3 g r (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd g j) := rfl

theorem matrixBlock_reindex_apply {R : Type} [Field R] (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (v' : Matrix (Fin r) (SymplecticIndex g) R)
    (S c d : ReducedFourVertexData r R) (x y : SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) :
    matrixBlock a v v' S c d (e3 g r x) (e3 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp [matrixBlock, Matrix.reindex_apply]

theorem ext_of_block_index {R : Type} {A B : MatrixFamily (g + r) R} (h : ∀ x y, A (e3 g r x) (e3 g r y) = B (e3 g r x) (e3 g r y)) :
    A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  obtain ⟨y, rfl⟩ := (e3 g r).surjective j
  exact h x y

theorem blockLie_add_smul {R : Type} [Field R] (c c' t : R) (a a' : MatrixFamily g R) (v v' : IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R) :
    toSubmodule2 c a v S + t • toSubmodule2 c' a' v' S' = toSubmodule2 (c + t * c') (a + t • a') (v + t • v') (S + t • S') := by
  refine ext_of_block_index fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, toSubmodule2, matrixBlock_reindex_apply, smul_eq_mul]
  rcases x with x | x | x <;> rcases y with y | y | y
  all_goals
    try simp [Matrix.one_apply, Matrix.add_mul, Matrix.smul_mul]
  all_goals
    try (split_ifs <;> ring)
  all_goals
    try ring

theorem upperLeft_blockLie {R : Type} [Field R] (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) :
    castBlock (toSubmodule2 c a v S) = a := by
  ext i j
  have hi : Sum.map (Fin.castAdd r) (Fin.castAdd r) i = e3 g r (Sum.inl i) := by rcases i with i | i <;> rfl
  have hj : Sum.map (Fin.castAdd r) (Fin.castAdd r) j = e3 g r (Sum.inl j) := by rcases j with j | j <;> rfl
  simp only [castBlock, Matrix.submatrix_apply, hi, hj, toSubmodule2, matrixBlock_reindex_apply, fromBlocks_apply₁₁]

theorem symplecticPairing_isSymm {R : Type} [Field R] (p q : IsPowerProductForm g r R) : (scaledBoxBudget p q).IsSymm := by
  rw [Matrix.IsSymm, scaledBoxBudget, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, J_transpose]
  first | (simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel) | noncomm_ring

theorem blockLie_inj_iff {R : Type} [Field R] (c c' : R) (a a' : MatrixFamily g R) (v v' : IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R) :
    toSubmodule2 c a v S = toSubmodule2 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := by
  constructor
  · intro h
    have hE : ∀ x y, fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)) x y =
        fromBlocks a' (fromCols 0 v') (fromRows (-(v'ᵀ * J (Fin g) R)) 0) (fromBlocks (-c' • 1) S' 0 (c' • 1)) x y :=
      fun x y => by
        have := congrFun (congrFun h (e3 g r x)) (e3 g r y)
        simpa only [toSubmodule2, matrixBlock_reindex_apply] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
        have := hE (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j))
        simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inl j); simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inr (Sum.inr j)); simpa using this
    · ext i j; have := hE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simpa using this
  · rintro ⟨hc, rfl, rfl, rfl⟩
    rcases hc with hr | rfl
    · subst hr
      refine ext_of_block_index fun x y => ?_
      simp only [toSubmodule2, matrixBlock_reindex_apply]
      rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact x.elim0 | exact y.elim0
    · rfl

theorem mul_block_index_apply {R : Type} [Field R] (A B : MatrixFamily (g + r) R) (x y : SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) :
    (A * B) (e3 g r x) (e3 g r y) = ∑ z : SymplecticIndex g ⊕ (Fin r ⊕ Fin r), A (e3 g r x) (e3 g r z) * B (e3 g r z) (e3 g r y) := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (e3 g r) _ _ fun z => rfl).symm

theorem reindex_mul_reindex {R : Type} [Field R] (X Y : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (e3 g r) (e3 g r) X * reindex (e3 g r) (e3 g r) Y = reindex (e3 g r) (e3 g r) (X * Y) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem reindex_sub_reindex {R : Type} [Field R] (X Y : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (e3 g r) (e3 g r) X - reindex (e3 g r) (e3 g r) Y = reindex (e3 g r) (e3 g r) (X - Y) := by
  ext i j; simp [reindex_apply]

theorem fromCols_zero_mul_fromRows_zero {R : Type} [Field R] (v : IsPowerProductForm g r R) (w : Matrix (Fin r) (SymplecticIndex g) R) :
    fromCols (0 : IsPowerProductForm g r R) v * fromRows w (0 : Matrix (Fin r) (SymplecticIndex g) R) = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem mul_fromCols_zero {R : Type} [Field R] (a : MatrixFamily g R) (v : IsPowerProductForm g r R) :
    a * fromCols (0 : IsPowerProductForm g r R) v = fromCols 0 (a * v) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem fromCols_zero_mul_fromBlocks {R : Type} [Field R] (v : IsPowerProductForm g r R) (P Q D : ReducedFourVertexData r R) :
    fromCols (0 : IsPowerProductForm g r R) v * fromBlocks P Q 0 D = fromCols 0 (v * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromRows_zero_mul {R : Type} [Field R] (w : Matrix (Fin r) (SymplecticIndex g) R) (a : MatrixFamily g R) :
    fromRows w (0 : Matrix (Fin r) (SymplecticIndex g) R) * a = fromRows (w * a) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem fromBlocks_mul_fromRows_zero {R : Type} [Field R] (P Q D : ReducedFourVertexData r R) (w : Matrix (Fin r) (SymplecticIndex g) R) :
    fromBlocks P Q 0 D * fromRows w (0 : Matrix (Fin r) (SymplecticIndex g) R) = fromRows (P * w) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromRows_zero_mul_fromCols_zero {R : Type} [Field R] (w : Matrix (Fin r) (SymplecticIndex g) R) (v : IsPowerProductForm g r R) :
    fromRows w (0 : Matrix (Fin r) (SymplecticIndex g) R) * fromCols (0 : IsPowerProductForm g r R) v = fromBlocks 0 (w * v) 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem blockLie_commutator {R : Type} [Field R] (c c' : R) (a a' : MatrixFamily g R) (v v' : IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R)
    (ha : IsInfinitesimallySymplectic a) (ha' : IsInfinitesimallySymplectic a') :
    toSubmodule2 c a v S * toSubmodule2 c' a' v' S' - toSubmodule2 c' a' v' S' * toSubmodule2 c a v S =
      toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S') := by
  have haSkew : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have haPrimeSkew : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := eq_neg_of_add_eq_zero_left ha'
  have hCombo : -(vᵀ * J (Fin g) R) * a' + (-c) • -(v'ᵀ * J (Fin g) R) -
      (-(v'ᵀ * J (Fin g) R) * a + (-c') • -(vᵀ * J (Fin g) R)) =
      -((a * v' - a' * v + c' • v - c • v')ᵀ * J (Fin g) R) := by
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, haSkew, haPrimeSkew, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul]
    first | module | abel | noncomm_ring
  show reindex (e3 g r) (e3 g r) _ * reindex (e3 g r) (e3 g r) _ - reindex (e3 g r) (e3 g r) _ * reindex (e3 g r) (e3 g r) _ =
    reindex (e3 g r) (e3 g r) _
  rw [reindex_mul_reindex, reindex_mul_reindex, reindex_sub_reindex]
  congr 1
  simp only [fromBlocks_multiply]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [fromCols_zero_mul_fromRows_zero, mul_fromCols_zero, fromCols_zero_mul_fromBlocks, fromRows_zero_mul, fromBlocks_mul_fromRows_zero, fromRows_zero_mul_fromCols_zero, fromBlocks_multiply]
  congr 1
  · ext i j; simp; abel
  · ext i (j | j) <;> simp [Matrix.mul_smul] <;> ring
  · ext (i | i) j
    · have h1 := congrFun (congrFun hCombo i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      simp [Matrix.smul_mul] at h1 ⊢
      linear_combination h1
    · simp
  · ext (i | i) (j | j) <;> simp [scaledBoxBudget, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] <;> ring

theorem blockLie_zero {R : Type} [Field R] : toSubmodule2 (0 : R) (0 : MatrixFamily g R) (0 : IsPowerProductForm g r R) 0 = 0 := by
  refine ext_of_block_index fun x y => ?_
  simp only [toSubmodule2, matrixBlock_reindex_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp

theorem isInfSymplectic_zero {R : Type} [Field R] : IsInfinitesimallySymplectic (0 : MatrixFamily g R) := by simp [IsInfinitesimallySymplectic]

theorem smul_blockLie {R : Type} [Field R] (t c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) :
    t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) := by
  have := blockLie_add_smul 0 c t 0 a 0 v 0 S
  rw [blockLie_zero, zero_add] at this
  rw [this]; simp

theorem fromBlocks_corner_eq_blockLie (S : ReducedFourVertexData r ℚ) :
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 = toSubmodule2 (0 : ℚ) 0 (0 : IsPowerProductForm g r ℚ) S := by
  refine ext_of_block_index fun x y => ?_
  simp only [toSubmodule2, matrixBlock_reindex_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [blockIndex_inl_inl, blockIndex_inl_inr, blockIndex_inr_inl, blockIndex_inr_inr, reindex_apply]

theorem mem_cornerLie_iff (𝔲 : Sub r) (A : MatrixFamily (g + r) ℚ) : A ∈ modular_uniform_below_budget g 𝔲 ↔ ∃ S ∈ 𝔲, A = toSubmodule2 0 0 0 S := by
  let K : LieSubalgebra ℚ (MatrixFamily (g + r) ℚ) :=
    { carrier := {A | ∃ S ∈ 𝔲, A = toSubmodule2 (0 : ℚ) 0 (0 : IsPowerProductForm g r ℚ) S}
      add_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨S + S', add_mem hS hS', ?_⟩
        have := blockLie_add_smul (0 : ℚ) 0 1 (0 : MatrixFamily g ℚ) 0 (0 : IsPowerProductForm g r ℚ) 0 S S'
        simpa using this
      zero_mem' := ⟨0, zero_mem _, blockLie_zero.symm⟩
      smul_mem' := by
        rintro t _ ⟨S, hS, rfl⟩
        refine ⟨t • S, Submodule.smul_mem _ t hS, ?_⟩
        rw [smul_blockLie]; simp
      lie_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨0, zero_mem _, ?_⟩
        rw [Ring.lie_def, blockLie_commutator _ _ _ _ _ _ _ _ isInfSymplectic_zero isInfSymplectic_zero]
        simp [scaledBoxBudget] }
  have hK : modular_uniform_below_budget g 𝔲 = K := by
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨S, hS, fromBlocks_corner_eq_blockLie S⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [← fromBlocks_corner_eq_blockLie]
      exact LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩
  rw [hK]; rfl

theorem mem_mk_and_projections (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) (hT : IsSplitGadget 𝔥 B L) :
    (∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 c a v S) ∧
      baseBlockLieSubalgebra (mk ε 𝔥 B L) = 𝔥 ∧ weight_polynomial_matrix_bound (mk ε 𝔥 B L) = B ∧ two_pow_mono (mk ε 𝔥 B L) = L := by
  obtain ⟨hSkewSym, -, hav, hLast⟩ := hT
  let K : LieSubalgebra ℚ (MatrixFamily (g + r) ℚ) :=
    { carrier := {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 c a v S}
      add_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, hWitness, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨c + c', fun h => by rw [hc h, hc' h, add_zero], a + a', add_mem ha ha', v + v', add_mem hWitness hv',
          S + S', add_mem hS hS', ?_⟩
        have := blockLie_add_smul c c' 1 a a' v v' S S'
        simpa using this
      zero_mem' := ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, blockLie_zero.symm⟩
      smul_mem' := by
        rintro t _ ⟨c, hc, a, ha, v, hWitness, S, hS, rfl⟩
        refine ⟨t * c, fun h => by rw [hc h, mul_zero], t • a, 𝔥.smul_mem t ha, t • v, Submodule.smul_mem _ t hWitness,
          t • S, Submodule.smul_mem _ t hS, ?_⟩
        exact smul_blockLie t c a v S
      lie_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, hWitness, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨0, fun _ => rfl, a * a' - a' * a, ?_, a * v' - a' * v + c' • v - c • v', ?_,
          scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S', ?_, ?_⟩
        · have := 𝔥.lie_mem ha ha'
          rwa [Ring.lie_def] at this
        · exact sub_mem (add_mem (sub_mem (hav a ha v' hv') (hav a' ha' v hWitness)) (Submodule.smul_mem _ _ hWitness))
            (Submodule.smul_mem _ _ hv')
        · exact sub_mem (add_mem (hLast v hWitness v' hv') (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hS')
        · rw [Ring.lie_def]
          exact blockLie_commutator c c' a a' v v' S S' (hSkewSym a ha) (hSkewSym a' ha') }
  have hK : mk ε 𝔥 B L = K := by
    apply le_antisymm
    · exact LieSubalgebra.lieSpan_le.2 fun A hA => hA
    · intro A hA
      exact LieSubalgebra.subset_lieSpan hA
  have hmem : ∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = toSubmodule2 c a v S := by
    intro A; rw [hK]; rfl
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have hSetEq11 : {a | toSubmodule2 (0 : ℚ) a (0 : IsPowerProductForm g r ℚ) 0 ∈ mk ε 𝔥 B L} = (𝔥 : Set (MatrixFamily g ℚ)) := by
      ext a
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', ha', v, -, S, -, h⟩
        rw [(blockLie_inj_iff _ _ _ _ _ _ _ _).1 h |>.2.1]; exact ha'
      · intro ha; exact ⟨0, fun _ => rfl, a, ha, 0, zero_mem _, 0, zero_mem _, rfl⟩
    show LieSubalgebra.lieSpan ℚ _ {a | toSubmodule2 (0 : ℚ) a (0 : IsPowerProductForm g r ℚ) 0 ∈ mk ε 𝔥 B L} = 𝔥
    rw [hSetEq11, LieSubalgebra.lieSpan_eq]
  · have hSetEq11 : {v | toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) v 0 ∈ mk ε 𝔥 B L} = (B : Set (IsPowerProductForm g r ℚ)) := by
      ext v
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', hv', S, -, h⟩
        rw [(blockLie_inj_iff _ _ _ _ _ _ _ _).1 h |>.2.2.1]; exact hv'
      · intro hWitness; exact ⟨0, fun _ => rfl, 0, zero_mem _, v, hWitness, 0, zero_mem _, rfl⟩
    show Submodule.span ℚ {v | toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) v 0 ∈ mk ε 𝔥 B L} = B
    rw [hSetEq11, Submodule.span_eq]
  · have hSetEq11 : {S | toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) (0 : IsPowerProductForm g r ℚ) S ∈ mk ε 𝔥 B L} = (L : Set (ReducedFourVertexData r ℚ)) := by
      ext S
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', -, S', hS', h⟩
        rw [(blockLie_inj_iff _ _ _ _ _ _ _ _).1 h |>.2.2.2]; exact hS'
      · intro hS; exact ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, hS, rfl⟩
    show Submodule.span ℚ {S | toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) (0 : IsPowerProductForm g r ℚ) S ∈ mk ε 𝔥 B L} = L
    rw [hSetEq11, Submodule.span_eq]

def blockJ (g r : ℕ) (R : Type) [Field R] : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks (J (Fin g) R) 0 0 (fromBlocks (0 : ReducedFourVertexData r R) (-1) 1 0)

theorem J_block_index_apply {R : Type} [Field R] (x y : SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) :
    J (Fin (g + r)) R (e3 g r x) (e3 g r y) = blockJ g r R x y := by
  have hIndexNe : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h; simp at this; omega
  have hne' : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j h => hIndexNe i j h.symm
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [blockJ, J, blockIndex_inl_inl, blockIndex_inl_inr, blockIndex_inr_inl, blockIndex_inr_inr, Matrix.one_apply, hIndexNe, hne']

theorem J_eq_reindex_blockJ {R : Type} [Field R] : J (Fin (g + r)) R = reindex (e3 g r) (e3 g r) (blockJ g r R) :=
  ext_of_block_index fun x y => by rw [J_block_index_apply]; simp [reindex_apply]

theorem isInfSymplectic_reindex_iff {R : Type} [Field R] (X : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R) :
    IsInfinitesimallySymplectic (reindex (e3 g r) (e3 g r) X) ↔ Xᵀ * blockJ g r R + blockJ g r R * X = 0 := by
  unfold IsInfinitesimallySymplectic
  rw [J_eq_reindex_blockJ, transpose_reindex, reindex_mul_reindex, reindex_mul_reindex]
  constructor
  · intro h
    have h2 : reindex (e3 g r) (e3 g r) (Xᵀ * blockJ g r R + blockJ g r R * X) = reindex (e3 g r) (e3 g r) 0 := by
      have e0 : (reindex (e3 g r) (e3 g r)) (0 : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R) = 0 := by
        ext i j; simp [reindex_apply]
      rw [e0, ← h]; ext i j; simp [reindex_apply]
    exact (reindex (e3 g r) (e3 g r)).injective h2
  · intro h
    have h2 : reindex (e3 g r) (e3 g r) (Xᵀ * blockJ g r R) + reindex (e3 g r) (e3 g r) (blockJ g r R * X) =
        reindex (e3 g r) (e3 g r) (Xᵀ * blockJ g r R + blockJ g r R * X) := by ext i j; simp [reindex_apply]
    rw [h2, h]; ext i j; simp [reindex_apply]

theorem blockLie_isInfSymplectic {R : Type} [Field R] (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R)
    (ha : IsInfinitesimallySymplectic a) (hS : S.IsSymm) : IsInfinitesimallySymplectic (toSubmodule2 c a v S) := by
  have hIndexJ : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  show IsInfinitesimallySymplectic (reindex (e3 g r) (e3 g r) _)
  rw [isInfSymplectic_reindex_iff, blockJ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  rw [show (0 : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm]
  congr 1
  · simpa [IsInfinitesimallySymplectic] using ha
  · ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      have hJ' : ∀ m, J (Fin g) R m i = -J (Fin g) R i m := fun m => hIndexJ m i
      simp only [hJ', mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm (J (Fin g) R i _)]
      ring
  · ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
  · have hS' : ∀ i j, S j i = S i j := fun i j => by
      have := congrFun (congrFun hS i) j; simpa using this
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hS', eq_comm] <;> ring

theorem mulVec_low_apply {R : Type} [Field R] (M : MatrixFamily (g + r) R) (j : Fin r) (x : SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) :
    (M *ᵥ low R g j) (e3 g r x) = M (e3 g r x) (e3 g r (Sum.inr (Sum.inl j))) := by
  simp [Matrix.mulVec, dotProduct, low, Pi.single_apply, blockIndex_inr_inl]

theorem blockLie_mulVec_low {R : Type} [Field R] (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) (j : Fin r) :
    toSubmodule2 c a v S *ᵥ low R g j = -c • low R g j := by
  funext i
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  rw [mulVec_low_apply, Pi.smul_apply, smul_eq_mul]
  have hl : low R g j (e3 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
    rw [show low R g j = Pi.single (e3 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
    simp only [(e3 g r).injective.eq_iff]
  rw [hl]
  simp only [toSubmodule2, matrixBlock_reindex_apply]
  rcases x with x | x | x <;> simp [Matrix.one_apply, eq_comm] <;> (try (split_ifs <;> simp))

theorem exists_blockLie_of_low_eigen {R : Type} [Field R] (A : MatrixFamily (g + r) R) (c : R) (hA : IsInfinitesimallySymplectic A)
    (hEigen12 : ∀ j, A *ᵥ low R g j = -c • low R g j) : ∃ a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = toSubmodule2 c a v S := by
  have hIndexJ : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  set X : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R := A.submatrix (e3 g r) (e3 g r) with hX
  have hReindex : A = reindex (e3 g r) (e3 g r) X := by ext i j; simp [hX, reindex_apply]
  have hSkewSym : Xᵀ * blockJ g r R + blockJ g r R * X = 0 := (isInfSymplectic_reindex_iff X).1 (hReindex ▸ hA)
  have hcol : ∀ x j, X x (Sum.inr (Sum.inl j)) = if x = Sum.inr (Sum.inl j) then -c else 0 := fun x j => by
    have h1 := congrFun (hEigen12 j) (e3 g r x)
    rw [mulVec_low_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hl : low R g j (e3 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
      rw [show low R g j = Pi.single (e3 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
      simp only [(e3 g r).injective.eq_iff]
    rw [hl] at h1
    simp only [hX, Matrix.submatrix_apply]
    rw [h1]; split_ifs <;> simp
  rw [← Matrix.fromBlocks_toBlocks X, blockJ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add] at hSkewSym
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hSkewSym
  rw [show (0 : Matrix (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) (SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm, Matrix.fromBlocks_inj] at hSkewSym
  obtain ⟨e1, e2, -, hBlock⟩ := hSkewSym
  refine ⟨X.toBlocks₁₁, Matrix.of fun i j => X (Sum.inl i) (Sum.inr (Sum.inr j)),
    Matrix.of fun i j => X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)), e1, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hBlock (Sum.inr i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] at h
    show X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
    linear_combination -h
  · rw [hReindex]
    show reindex (e3 g r) (e3 g r) X = reindex (e3 g r) (e3 g r) _
    congr 1
    ext (x | x | x) (y | y | y)
    · rfl
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inr x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hJ' : ∀ m, J (Fin g) R y m = -J (Fin g) R m y := fun m => hIndexJ y m
      simp only [hJ', mul_neg, neg_mul, Finset.sum_neg_distrib] at h
      simp only [mul_comm (J (Fin g) R _ y)] at h ⊢
      linear_combination -h
    · rw [hcol]
      rcases eq_or_ne x y with rfl | hxy
      · simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      · simp [Matrix.one_apply, hxy, Ne.symm hxy, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inl x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, hcol] at h
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      linear_combination h
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · have h := congrFun (congrFun hBlock (Sum.inl x)) (Sum.inr y)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂, hcol] at h
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      split_ifs at h ⊢ <;> linear_combination -h

theorem lieBlockAlgebraStatement_holds : LieBlockAlgebraStatement := by
  intro g r
  refine ⟨fun R _ c c' t a a' v v' S S' => ⟨blockLie_add_smul c c' t a a' v v' S S', blockLie_inj_iff c c' a a' v v' S S',
    upperLeft_blockLie c a v S, symplecticPairing_isSymm v v', fun ha ha' => blockLie_commutator c c' a a' v v' S S' ha ha'⟩,
    fun R _ A c => ⟨fun h => exists_blockLie_of_low_eigen A c h.1 h.2, ?_⟩, fun 𝔲 A => mem_cornerLie_iff 𝔲 A, fun ε 𝔥 B L hT => mem_mk_and_projections ε 𝔥 B L hT⟩
  rintro ⟨a, v, S, ha, hS, rfl⟩
  exact ⟨blockLie_isInfSymplectic c a v S ha hS, blockLie_mulVec_low c a v S⟩

end MixedShimura2
