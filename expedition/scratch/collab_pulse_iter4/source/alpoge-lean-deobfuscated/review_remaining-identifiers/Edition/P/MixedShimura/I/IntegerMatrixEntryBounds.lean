/- Reading edition
Develops entrywise absolute bounds for integer matrices under algebraic operations and
block constructions, bounds an integral Lie block matrix, and assembles these into a
lattice spanning reduction.
-/

import P.MixedShimura.A.ArcReductionHypothesesAndStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.IntegralBounds
open Matrix MixedShimura2 Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def entriesBoundedBy2 {m n : Type} (K : ℤ) (M : Matrix m n ℤ) : Prop := ∀ i j, |M i j| ≤ K

section
variable {m n p : Type}

theorem intCast_map_mul3 [Fintype n] (M : Matrix m n ℤ) (M' : Matrix n p ℤ) :
    (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem intCast_map_smul (t : ℤ) (M : Matrix m n ℤ) : (t • M).map (Int.cast : ℤ → ℚ) = (t : ℚ) • M.map Int.cast := by
  ext i j; simp
theorem intCast_map_neg (M : Matrix m n ℤ) : (-M).map (Int.cast : ℤ → ℚ) = -M.map Int.cast := by
  ext i j; simp
theorem intCast_map_sub (M M' : Matrix m n ℤ) : (M - M').map (Int.cast : ℤ → ℚ) = M.map Int.cast - M'.map Int.cast := by
  ext i j; simp
theorem intCast_map_transpose (M : Matrix m n ℤ) : Mᵀ.map (Int.cast : ℤ → ℚ) = (M.map Int.cast)ᵀ := by
  ext i j; simp

theorem entriesBoundedBy_mono2 {K K' : ℤ} {M : Matrix m n ℤ} (h : entriesBoundedBy2 K M) (hK : K ≤ K') : entriesBoundedBy2 K' M := fun i j => (h i j).trans hK
theorem entriesBoundedBy_neg {K : ℤ} {M : Matrix m n ℤ} (h : entriesBoundedBy2 K M) : entriesBoundedBy2 K (-M) := fun i j => by simpa using h i j
theorem entriesBoundedBy_transpose {K : ℤ} {M : Matrix m n ℤ} (h : entriesBoundedBy2 K M) : entriesBoundedBy2 K Mᵀ := fun i j => h j i
theorem entriesBoundedBy_add {K K' : ℤ} {M M' : Matrix m n ℤ} (h : entriesBoundedBy2 K M) (h' : entriesBoundedBy2 K' M') : entriesBoundedBy2 (K + K') (M + M') :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem entriesBoundedBy_sub {K K' : ℤ} {M M' : Matrix m n ℤ} (h : entriesBoundedBy2 K M) (h' : entriesBoundedBy2 K' M') : entriesBoundedBy2 (K + K') (M - M') :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))
theorem entriesBoundedBy_smul2 {K T : ℤ} (t : ℤ) {M : Matrix m n ℤ} (h : entriesBoundedBy2 K M) (ht : |t| ≤ T) (hK : 0 ≤ K) : entriesBoundedBy2 (T * K) (t • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul ht (h i j) (abs_nonneg _) ((abs_nonneg _).trans ht)
theorem entriesBoundedBy_mul [Fintype n] {K K' : ℤ} {M : Matrix m n ℤ} {M' : Matrix n p ℤ}
    (h : entriesBoundedBy2 K M) (h' : entriesBoundedBy2 K' M') : entriesBoundedBy2 (Fintype.card n * K * K') (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset n), |M i k * M' k j| ≤ K * K' := fun k _ => by
    rw [abs_mul]; exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem entriesBoundedBy_mul_pow [Fintype n] {Y : ℤ} {a b : ℕ} (hY : 0 ≤ Y) (hn : (Fintype.card n : ℤ) ≤ Y)
    {M : Matrix m n ℤ} {M' : Matrix n p ℤ} (h : entriesBoundedBy2 (Y ^ a) M) (h' : entriesBoundedBy2 (Y ^ b) M') : entriesBoundedBy2 (Y ^ (a + b + 1)) (M * M') :=
  entriesBoundedBy_mono2 (entriesBoundedBy_mul h h') (by
    rw [show Y ^ (a + b + 1) = Y * Y ^ a * Y ^ b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (pow_nonneg hY _)) (pow_nonneg hY _))
theorem entriesBoundedBy_pow_mono {Y : ℤ} {a b : ℕ} (hY : 1 ≤ Y) {M : Matrix m n ℤ} (h : entriesBoundedBy2 (Y ^ a) M) (hab : a ≤ b) : entriesBoundedBy2 (Y ^ b) M :=
  entriesBoundedBy_mono2 h (pow_le_pow_right₀ hY hab)
theorem entriesBoundedBy_add_pow {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : entriesBoundedBy2 (Y ^ a) M) (h' : entriesBoundedBy2 (Y ^ a) M') :
    entriesBoundedBy2 (Y ^ (a + 1)) (M + M') :=
  entriesBoundedBy_mono2 (entriesBoundedBy_add h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem entriesBoundedBy_sub_pow {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : entriesBoundedBy2 (Y ^ a) M) (h' : entriesBoundedBy2 (Y ^ a) M') :
    entriesBoundedBy2 (Y ^ (a + 1)) (M - M') :=
  entriesBoundedBy_mono2 (entriesBoundedBy_sub h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem entriesBoundedBy_smul_pow {Y : ℤ} {a s : ℕ} (hY : 0 ≤ Y) (t : ℤ) (ht : |t| ≤ Y ^ s) {M : Matrix m n ℤ} (h : entriesBoundedBy2 (Y ^ a) M) :
    entriesBoundedBy2 (Y ^ (s + a)) (t • M) := by
  rw [pow_add]; exact entriesBoundedBy_smul2 t h ht (pow_nonneg hY _)
end

section
variable {g r : ℕ}
def intLieBlockMatrix (c : ℤ) (a : MatrixFamily g ℤ) (v : IsPowerProductForm g r ℤ) (S : ReducedFourVertexData r ℤ) : MatrixFamily (g + r) ℤ :=
  reindex (e3 g r) (e3 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
    (fromBlocks (diagonal fun _ => -c) S 0 (diagonal fun _ => c)))
def intAntisymmPairing (p q : IsPowerProductForm g r ℤ) : ReducedFourVertexData r ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem map_int_cast_J : (J (Fin g) ℤ).map (Int.cast : ℤ → ℚ) = J (Fin g) ℚ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem entriesBoundedBy_J : entriesBoundedBy2 1 (J (Fin g) ℤ) := by
  intro i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem intLieBlockMatrix_map (c : ℤ) (a : MatrixFamily g ℤ) (v : IsPowerProductForm g r ℤ) (S : ReducedFourVertexData r ℤ) :
    (intLieBlockMatrix c a v S).map (Int.cast : ℤ → ℚ) = toSubmodule2 (c : ℚ) (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := by
  ext i j
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  obtain ⟨y, rfl⟩ := (e3 g r).surjective j
  simp only [intLieBlockMatrix, toSubmodule2, matrixBlock, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, ← map_int_cast_J, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply] <;> (try split_ifs) <;> simp

theorem intAntisymmPairing_map (p q : IsPowerProductForm g r ℤ) : (intAntisymmPairing p q).map (Int.cast : ℤ → ℚ) = scaledBoxBudget (p.map Int.cast) (q.map Int.cast) := by
  simp only [intAntisymmPairing, scaledBoxBudget, intCast_map_sub, intCast_map_mul3, intCast_map_transpose, map_int_cast_J]
  rfl

section
variable {a b c d : Type}
theorem entriesBoundedBy_fromBlocks2 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} {C : Matrix b c ℤ} {D : Matrix b d ℤ}
    (hA : entriesBoundedBy2 K A) (hB : entriesBoundedBy2 K B) (hC : entriesBoundedBy2 K C) (hD : entriesBoundedBy2 K D) : entriesBoundedBy2 K (fromBlocks A B C D) := by
  intro i j; rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem entriesBoundedBy_fromCols {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} (hA : entriesBoundedBy2 K A) (hB : entriesBoundedBy2 K B) : entriesBoundedBy2 K (fromCols A B) := by
  intro i j; rcases j with j | j
  · exact hA i j
  · exact hB i j
theorem entriesBoundedBy_fromRows {K : ℤ} {A : Matrix a c ℤ} {B : Matrix b c ℤ} (hA : entriesBoundedBy2 K A) (hB : entriesBoundedBy2 K B) : entriesBoundedBy2 K (fromRows A B) := by
  intro i j; rcases i with i | i
  · exact hA i j
  · exact hB i j
theorem entriesBoundedBy_zero2 {K : ℤ} (hK : 0 ≤ K) : entriesBoundedBy2 K (0 : Matrix a c ℤ) := fun i j => by simpa using hK
theorem entriesBoundedBy_diagonal [DecidableEq a] {K x : ℤ} (hK : 0 ≤ K) (hx : |x| ≤ K) : entriesBoundedBy2 K (diagonal fun _ : a => x) := by
  intro i j; rw [diagonal_apply]; split_ifs
  · exact hx
  · simpa using hK
theorem entriesBoundedBy_reindex {K : ℤ} {c' d' : Type} (e : a ≃ c') (f : b ≃ d') {M : Matrix a b ℤ} (h : entriesBoundedBy2 K M) :
    entriesBoundedBy2 K (reindex e f M) := fun i j => h _ _
end

theorem intLieBlockMatrix_bounded {Y : ℤ} {k : ℕ} (hY : 0 ≤ Y) (hg : (2 * g + 1 : ℤ) ≤ Y) {c : ℤ} {a : MatrixFamily g ℤ} {v : IsPowerProductForm g r ℤ} {S : ReducedFourVertexData r ℤ}
    (hc : |c| ≤ Y ^ k) (ha : entriesBoundedBy2 (Y ^ k) a) (hWitness : entriesBoundedBy2 (Y ^ k) v) (hS : entriesBoundedBy2 (Y ^ k) S) : entriesBoundedBy2 (Y ^ (k + 1)) (intLieBlockMatrix c a v S) := by
  have hK : (0 : ℤ) ≤ Y ^ k := pow_nonneg hY k
  have hProductBound := entriesBoundedBy_mul (entriesBoundedBy_transpose hWitness) (entriesBoundedBy_J (g := g))
  have hYPowLeSucc : Y ^ k ≤ Y ^ (k + 1) := by rw [pow_succ]; nlinarith
  have hCardMulPowLeSucc : (Fintype.card (SymplecticIndex g) : ℤ) * Y ^ k * 1 ≤ Y ^ (k + 1) := by
    rw [pow_succ]; simp only [SymplecticIndex, Fintype.card_sum, Fintype.card_fin]; push_cast; nlinarith
  have h0 : (0 : ℤ) ≤ Y ^ (k + 1) := pow_nonneg hY _
  have hc' : |-c| ≤ Y ^ (k + 1) := by rw [abs_neg]; exact hc.trans hYPowLeSucc
  exact entriesBoundedBy_reindex _ _ (entriesBoundedBy_fromBlocks2 (entriesBoundedBy_mono2 ha hYPowLeSucc) (entriesBoundedBy_fromCols (entriesBoundedBy_zero2 h0) (entriesBoundedBy_mono2 hWitness hYPowLeSucc))
    (entriesBoundedBy_fromRows (entriesBoundedBy_neg (entriesBoundedBy_mono2 hProductBound hCardMulPowLeSucc)) (entriesBoundedBy_zero2 h0))
    (entriesBoundedBy_fromBlocks2 (entriesBoundedBy_diagonal h0 hc') (entriesBoundedBy_mono2 hS hYPowLeSucc) (entriesBoundedBy_zero2 h0) (entriesBoundedBy_diagonal h0 (hc.trans hYPowLeSucc))))
end

theorem linear_map_mem_of_span {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (s : Set V) (f : V → W) (T : Submodule ℚ W) (h0 : f 0 = 0) (hAdd2 : ∀ x y, f (x + y) = f x + f y)
    (hSmul8 : ∀ (t : ℚ) x, f (t • x) = t • f x) (hs : ∀ x ∈ s, f x ∈ T) : ∀ x ∈ Submodule.span ℚ s, f x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [h0]; exact T.zero_mem
  | add x y _ _ hx hy => rw [hAdd2]; exact T.add_mem hx hy
  | smul t x _ hx => rw [hSmul8]; exact T.smul_mem t hx

theorem mem_span_bounded_integer {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N' : ℕ} {Z : Matrix m n ℚ} (t : ℚ) (ht : t ≠ 0)
    (hDataZ : Z ∈ U) (B : Matrix m n ℤ) (hB : ∀ i j, |B i j| ≤ (N' : ℤ)) (hMapEq51 : B.map Int.cast = t • Z) :
    Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧ B.map (Int.cast : ℤ → ℚ) = A} := by
  have hmem : t • Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧
      B.map (Int.cast : ℤ → ℚ) = A} :=
    Submodule.subset_span ⟨U.smul_mem t hDataZ, B, hB, hMapEq51⟩
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem antisymmPairing_smul {g r : ℕ} (s s' : ℚ) (p p' : IsPowerProductForm g r ℚ) : scaledBoxBudget (s • p) (s' • p') = (s * s') • scaledBoxBudget p p' := by
  simp only [scaledBoxBudget, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  congr 2 <;> ring

theorem antisymmPairing_zero_right {g r : ℕ} (p : IsPowerProductForm g r ℚ) : scaledBoxBudget p 0 = 0 := by simp [scaledBoxBudget]

theorem infinitesimallySymplectic_zero {g : ℕ} : IsInfinitesimallySymplectic (0 : MatrixFamily g ℚ) := by simp [IsInfinitesimallySymplectic]

theorem card_pow_le_bound (g r N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    (((2 * (g + r) + 2 : ℕ) : ℤ) * ((N : ℤ) + 2)) ^ k ≤ (((N + 2) ^ ((2 * (g + r) + 2 + 1) * 8) : ℕ) : ℤ) := by
  set C := 2 * (g + r) + 2
  have h1 : C < 2 ^ C := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_two_pow2 C
      | exact Nat.lt_pow_self (by norm_num) C
  have h2 : (C : ℤ) ≤ ((N : ℤ) + 2) ^ C := by
    have h3 : (C : ℤ) ≤ 2 ^ C := by exact_mod_cast h1.le
    refine h3.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]) C
  have hN : (1 : ℤ) ≤ (N : ℤ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hY : (C : ℤ) * ((N : ℤ) + 2) ≤ ((N : ℤ) + 2) ^ (C + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hOneLeY7 : (1 : ℤ) ≤ (C : ℤ) * ((N : ℤ) + 2) := by
    have : (1 : ℤ) ≤ C := by simp [C]; omega
    nlinarith
  push_cast
  calc ((C : ℤ) * ((N : ℤ) + 2)) ^ k ≤ ((C : ℤ) * ((N : ℤ) + 2)) ^ 8 := pow_le_pow_right₀ hOneLeY7 hk
    _ ≤ (((N : ℤ) + 2) ^ (C + 1)) ^ 8 := pow_le_pow_left₀ (by linarith) hY 8
    _ = ((N : ℤ) + 2) ^ ((C + 1) * 8) := by rw [← pow_mul]

theorem main_reduction_of_lie_and_jacobi (h1 : MixedShimura2.LieBlockAlgebraStatement) (h2 : MixedShimura2.JacobiGroupLiftStatement) : MixedShimura2.Special2.MainReduction3.ComplexityPropagationStatement := by
  intro g r
  have hRatSpec := (h1 g r).1 ℚ
  have hMkSpec := (h1 g r).2.2.2
  obtain ⟨-, hAddSpec, hZeroSpec⟩ := (h2 g r).1 ℚ
  have hToSubmoduleZero : toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) (0 : IsPowerProductForm g r ℚ) 0 = 0 := by
    have := (hRatSpec 0 0 1 0 0 0 0 0 0).1; simpa using this
  have hSmulToSubmodule : ∀ (t c : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ), t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (hRatSpec 0 c t 0 a 0 v 0 S).1; rw [hToSubmoduleZero, zero_add] at this; simpa using this
  have hAddToSubmodule : ∀ (c c' : ℚ) (a a' : MatrixFamily g ℚ) (v v' : IsPowerProductForm g r ℚ) (S S' : ReducedFourVertexData r ℚ), toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (hRatSpec c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 vectorSpace L 𝔮 hG
    obtain ⟨hqPos3, hqLeN, -, hVEntryBound, hSEntryBound, hSpec, hMemIff15, hSubalgebra, hBLe, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have hNPos7 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have hTwoLeC5 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hYNonneg : 0 ≤ Y := by positivity
    have hOneLeY7 : 1 ≤ Y := by nlinarith
    have hTwoLeY : 2 ≤ Y := by nlinarith
    have hNLeY : (N : ℤ) ≤ Y := by nlinarith
    have hCastQLeN : (q : ℤ) ≤ N := by exact_mod_cast hqLeN
    have hCastQPos : (0 : ℤ) < q := by exact_mod_cast hqPos3
    have hTwiceNLeY : 2 * (N : ℤ) ≤ Y := by nlinarith
    have hTwiceGAddOneLeY : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (SymplecticIndex g) : ℤ) ≤ Y := by
      simp only [SymplecticIndex, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have hJBound : entriesBoundedBy2 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact entriesBoundedBy_J
    have hVZeroBound : entriesBoundedBy2 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (hVEntryBound i j).trans hNLeY
    have hSZeroBound : entriesBoundedBy2 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (hSEntryBound i j).trans hNLeY
    have hRatQNeZero : (q : ℚ) ≠ 0 := by exact_mod_cast hqPos3.ne'
    set b : IsPowerProductForm g r ℚ := MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient q V₀ with hb
    set c : ReducedFourVertexData r ℚ := MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient q S₀ with hc
    have hCastVEqSmul : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient, smul_smul, mul_inv_cancel₀ hRatQNeZero, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient, smul_smul, mul_inv_cancel₀ hRatQNeZero, one_smul]
    obtain ⟨-, hLiftMul, hconj⟩ := hZeroSpec 1 (one_mem _) b c
    have hLiftMulNeg : jacobiBlockMatrix 1 b c * jacobiBlockMatrix 1 (-b) (-c) = 1 := by
      rw [hLiftMul]; simp [scaledBoxBudget, hAddSpec]
    have hNegLiftMul : jacobiBlockMatrix 1 (-b) (-c) * jacobiBlockMatrix 1 b c = 1 := by
      obtain ⟨-, hNegLiftMulSpec, -⟩ := hZeroSpec 1 (one_mem _) (-b) (-c)
      rw [hNegLiftMulSpec]; simp [scaledBoxBudget, hAddSpec]
    have hinv : (jacobiBlockMatrix 1 b c)⁻¹ = jacobiBlockMatrix 1 (-b) (-c) := Matrix.inv_eq_right_inv hLiftMulNeg
    have hφ : ∀ (t : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ), IsInfinitesimallySymplectic a → jacobiBlockMatrix 1 b c * toSubmodule2 t a v S * (jacobiBlockMatrix 1 b c)⁻¹ =
        toSubmodule2 t a (v - a * b + t • b) (S + scaledBoxBudget b v - (2 : ℚ)⁻¹ • scaledBoxBudget b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, hLiftMulNeg, Matrix.mul_one]
      simp
    have hMkMembership := (hMkSpec true 𝔥 vectorSpace L hSpec).1
    have hToSubmoduleMem : ∀ (t : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ), a ∈ 𝔥 → v ∈ vectorSpace → S ∈ L →
        jacobiBlockMatrix 1 b c * toSubmodule2 t a v S * (jacobiBlockMatrix 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha hWitness hS
      exact (hMemIff15 _).1 ((hMkMembership _).2 ⟨t, by simp, a, ha, v, hWitness, S, hS, rfl⟩)
    have hSmallPowerBound : ∀ {k : ℕ} (M : MatrixFamily (g + r) ℤ), k ≤ 8 → entriesBoundedBy2 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (card_pow_le_bound g r N hk)
    have hConjAdd : ∀ P Q : MatrixFamily (g + r) ℚ, jacobiBlockMatrix 1 b c * (P + Q) * (jacobiBlockMatrix 1 b c)⁻¹ =
        jacobiBlockMatrix 1 b c * P * (jacobiBlockMatrix 1 b c)⁻¹ + jacobiBlockMatrix 1 b c * Q * (jacobiBlockMatrix 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : MatrixFamily (g + r) ℚ), jacobiBlockMatrix 1 b c * (t • P) * (jacobiBlockMatrix 1 b c)⁻¹ =
        t • (jacobiBlockMatrix 1 b c * P * (jacobiBlockMatrix 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have hConjZero : jacobiBlockMatrix 1 b c * (0 : MatrixFamily (g + r) ℚ) * (jacobiBlockMatrix 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have hConjCancel : jacobiBlockMatrix 1 b c * (jacobiBlockMatrix 1 (-b) (-c) * A * jacobiBlockMatrix 1 b c) * (jacobiBlockMatrix 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hLiftMulNeg, Matrix.one_mul, Matrix.mul_assoc, hLiftMulNeg, Matrix.mul_one]
    have hInvConjMem : jacobiBlockMatrix 1 (-b) (-c) * A * jacobiBlockMatrix 1 b c ∈ mk true 𝔥 vectorSpace L := (hMemIff15 _).2 (by rw [hConjCancel]; exact hA)
    obtain ⟨t, -, a, ha, v, hWitness, S, hS, hXe⟩ := (hMkMembership _).1 hInvConjMem
    have hToSubmoduleDecomp : toSubmodule2 t a v S = t • toSubmodule2 1 0 0 0 + toSubmodule2 0 a 0 0 + toSubmodule2 0 0 v 0 + toSubmodule2 0 0 0 S := by
      rw [hSmulToSubmodule, hAddToSubmodule, hAddToSubmodule, hAddToSubmodule]; simp
    rw [← hConjCancel, hXe, hToSubmoduleDecomp, hConjAdd, hConjAdd, hConjAdd, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine mem_span_bounded_integer (q : ℚ) hRatQNeZero (hToSubmoduleMem 1 0 0 0 𝔥.zero_mem vectorSpace.zero_mem L.zero_mem) (intLieBlockMatrix q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have hTwiceSBound : entriesBoundedBy2 (Y ^ 2) ((2 : ℤ) • S₀) := entriesBoundedBy_smul_pow hYNonneg 2 (by rw [pow_one]; norm_num; linarith) hSZeroBound
        refine hSmallPowerBound _ (show 3 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY ?_ (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 2)) (entriesBoundedBy_pow_mono hOneLeY7 hVZeroBound (by norm_num)) hTwiceSBound)
        rw [abs_of_pos hCastQPos]; nlinarith
      · rw [intLieBlockMatrix_map, hφ 1 0 0 0 infinitesimallySymplectic_zero, hSmulToSubmodule, hCastVEqSmul, intCast_map_smul, hSc]
        congr 1 <;> simp [scaledBoxBudget] <;> module
    ·
      refine linear_map_mem_of_span _ (fun a => jacobiBlockMatrix 1 b c * toSubmodule2 0 a 0 0 * (jacobiBlockMatrix 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (hSubalgebra ha)
      · beta_reduce; rw [hToSubmoduleZero]; exact hConjZero
      · intro x y; beta_reduce; rw [← hConjAdd, hAddToSubmodule]; simp
      · intro s x; beta_reduce; rw [← conj_smul, hSmulToSubmodule]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have hAZeroBound : entriesBoundedBy2 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans hNLeY
      refine mem_span_bounded_integer (2 * (q : ℚ) ^ 2) (by positivity) (hToSubmoduleMem 0 _ 0 0 ha₀ vectorSpace.zero_mem L.zero_mem)
        (intLieBlockMatrix 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-intAntisymmPairing V₀ (A₀ * V₀))) ?_ ?_
      · have hAVBound : entriesBoundedBy2 (Y ^ 3) (A₀ * V₀) := entriesBoundedBy_mul_pow hYNonneg hcard hAZeroBound hVZeroBound
        have hBounded21 : entriesBoundedBy2 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := entriesBoundedBy_pow_mono hOneLeY7 (entriesBoundedBy_smul_pow hYNonneg _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) hAZeroBound : entriesBoundedBy2 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : entriesBoundedBy2 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := entriesBoundedBy_neg (entriesBoundedBy_pow_mono hOneLeY7 (entriesBoundedBy_smul_pow hYNonneg _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) hAVBound : entriesBoundedBy2 (Y ^ (1 + 3)) _) (by norm_num))
        have hNotMemPow : entriesBoundedBy2 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hAVBound) hJBound) hVZeroBound
        have hProductBound15 : entriesBoundedBy2 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hVZeroBound) hJBound) hAVBound
        have hNegPairingBound : entriesBoundedBy2 (Y ^ 7) (-intAntisymmPairing V₀ (A₀ * V₀)) := entriesBoundedBy_neg (entriesBoundedBy_sub_pow hTwoLeY hNotMemPow hProductBound15)
        exact hSmallPowerBound _ (show 8 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY (by simp; positivity) hBounded21 h2' hNegPairingBound)
      · rw [intLieBlockMatrix_map, hφ 0 _ 0 0 (hSpec.1 _ ha₀), hSmulToSubmodule, intCast_map_smul, intCast_map_neg, intCast_map_smul, intCast_map_mul3, intCast_map_neg,
          intAntisymmPairing_map, intCast_map_mul3, hCastVEqSmul]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [antisymmPairing_smul, antisymmPairing_zero_right]; push_cast; module
    ·
      refine linear_map_mem_of_span _ (fun v => jacobiBlockMatrix 1 b c * toSubmodule2 0 0 v 0 * (jacobiBlockMatrix 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (hBLe hWitness)
      · beta_reduce; rw [hToSubmoduleZero]; exact hConjZero
      · intro x y; beta_reduce; rw [← hConjAdd, hAddToSubmodule]; simp
      · intro s x; beta_reduce; rw [← conj_smul, hSmulToSubmodule]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have hVOneBound : entriesBoundedBy2 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans hNLeY
      refine mem_span_bounded_integer (q : ℚ) hRatQNeZero (hToSubmoduleMem 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (intLieBlockMatrix 0 0 ((q : ℤ) • V₁) (intAntisymmPairing V₀ V₁)) ?_ ?_
      · have hBounded21 : entriesBoundedBy2 (Y ^ 5) ((q : ℤ) • V₁) := entriesBoundedBy_pow_mono hOneLeY7 (entriesBoundedBy_smul_pow hYNonneg _ (by
          rw [pow_one, abs_of_pos hCastQPos]; linarith) hVOneBound : entriesBoundedBy2 (Y ^ (1 + 1)) _) (by norm_num)
        have hNotMemPow : entriesBoundedBy2 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hVOneBound) hJBound) hVZeroBound
        have hProductBound15 : entriesBoundedBy2 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hVZeroBound) hJBound) hVOneBound
        exact hSmallPowerBound _ (show 6 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY (by simp; positivity) (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 5)) hBounded21
          (entriesBoundedBy_sub_pow hTwoLeY hNotMemPow hProductBound15))
      · rw [intLieBlockMatrix_map, hφ 0 0 _ 0 infinitesimallySymplectic_zero, hSmulToSubmodule, intCast_map_smul, intAntisymmPairing_map, hCastVEqSmul]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), antisymmPairing_smul]; simp [scaledBoxBudget]
    ·
      refine linear_map_mem_of_span _ (fun S => jacobiBlockMatrix 1 b c * toSubmodule2 0 0 0 S * (jacobiBlockMatrix 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [hToSubmoduleZero]; exact hConjZero
      · intro x y; beta_reduce; rw [← hConjAdd, hAddToSubmodule]; simp
      · intro s x; beta_reduce; rw [← conj_smul, hSmulToSubmodule]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have hSTwoBound : entriesBoundedBy2 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans hNLeY
      refine mem_span_bounded_integer 1 one_ne_zero (hToSubmoduleMem 0 0 0 _ 𝔥.zero_mem vectorSpace.zero_mem hS₁) (intLieBlockMatrix 0 0 0 S₂) ?_ ?_
      · exact hSmallPowerBound _ (show 2 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY (by rw [abs_zero]; exact pow_nonneg hYNonneg _) (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 1))
          (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 1)) hSTwoBound)
      · rw [intLieBlockMatrix_map, hφ 0 0 0 _ infinitesimallySymplectic_zero, one_smul]; simp [scaledBoxBudget]
  ·
    intro N γ 𝔮 targetSpace hγ hGammaInvBound2 hMemIff15 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have hNPos7 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have hTwoLeC5 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hYNonneg : 0 ≤ Y := by positivity
    have hNLeY : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (SymplecticIndex (g + r)) : ℤ) ≤ Y := by
      simp only [SymplecticIndex, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have hGammaYBound : entriesBoundedBy2 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLeY
    have hGammaInvYBound : entriesBoundedBy2 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := hGammaInvBound2 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLeY
    have hDataZ : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hCastInvMulGamma : intToRat γ⁻¹.1 * intToRat γ.1 = 1 := by
      rw [show intToRat γ⁻¹.1 * intToRat γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (intCast_map_mul3 _ _).symm, hDataZ]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have hCastGammaMulInv : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := by
      rw [show intToRat γ.1 * intToRat γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (intCast_map_mul3 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (intToRat γ.1)⁻¹ = intToRat γ⁻¹.1 := Matrix.inv_eq_left_inv hCastInvMulGamma
    intro A hA
    have hA' : intToRat γ.1 * A * (intToRat γ.1)⁻¹ ∈ targetSpace.toSubmodule := (hMemIff15 A).1 hA
    have hGammaConjCancel : intToRat γ⁻¹.1 * (intToRat γ.1 * A * (intToRat γ.1)⁻¹) * intToRat γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hCastInvMulGamma, Matrix.one_mul, Matrix.mul_assoc, hCastInvMulGamma, Matrix.mul_one]
    rw [← hGammaConjCancel]
    refine linear_map_mem_of_span _ (fun X => intToRat γ⁻¹.1 * X * intToRat γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have hBYBound : entriesBoundedBy2 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans hNLeY
      refine mem_span_bounded_integer 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (hMemIff15 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hCastGammaMulInv, Matrix.one_mul, Matrix.mul_assoc, hCastGammaMulInv, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard hGammaInvYBound hBYBound) hGammaYBound i j
        exact hb.trans (card_pow_le_bound g r N (by norm_num))
      · rw [one_smul, intCast_map_mul3, intCast_map_mul3]; rfl
end MixedShimura2.IntegralBounds
