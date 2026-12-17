/- Reading edition
Establishes transfer of endomorphism conjugation stability across related representations,
direct sums, and finite powers, and transports compatible forms to powers using block
matrices.
-/

import Mathlib
import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false

namespace TorsionPoints2.P.EndomorphismStability
open TorsionPoints2 Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mem_hom_iff {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (intMatrixCast4 ℝ a * L.j = L'.j * intMatrixCast4 ℝ a ∧ ∀ s ∈ Δ, intMatrixCast4 ProfiniteIntegers a * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers a) := Iff.rfl

theorem mem_hom_bot_iff {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ intMatrixCast4 ℝ a * L.j = L'.j * intMatrixCast4 ℝ a := by
  rw [mem_hom_iff]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem int_matrix_cast_nsmul2 {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : intMatrixCast4 R (n • a) = n • intMatrixCast4 R a := by
  ext; simp

theorem intMatrixCast_one5 {R : Type} [Ring R] : intMatrixCast4 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem rho_mul_rho_inv2 (L : LatticeRepresentationData Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem real_matrix_nsmul_cancel {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem profinite_matrix_nsmul_cancel (base_input_of_profinite_integers : ProfiniteIntegerLaws) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ProfiniteIntegers) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (base_input_of_profinite_integers.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem exists_int_nsmul_of_cast_nsmul (base_input_of_profinite_integers : ProfiniteIntegerLaws) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n ProfiniteIntegers) (h : intMatrixCast4 ProfiniteIntegers a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => base_input_of_profinite_integers.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [intMatrixCast4, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem conj_stable_of_isogeny (base_input_of_profinite_integers : ProfiniteIntegerLaws) (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ) (hI : IsometricMatch L L') (hN : TorsionMatrixCompatibility L' L') : TorsionMatrixCompatibility L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have hDeltaNe : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • intMatrixCast4 ℚ T') * intMatrixCast4 ℚ T = 1 := by
      rw [Matrix.smul_mul, ← int_matrix_cast_mul, hT', int_matrix_cast_nsmul2, intMatrixCast_one5, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ hDeltaNe, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← int_matrix_cast_mul] at h2
    have h3 : intMatrixCast4 ℚ (T * T') = intMatrixCast4 ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [int_matrix_cast_nsmul2, intMatrixCast_one5, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ hDeltaNe, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [intMatrixCast4, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], intMatrixCast4 R T' * intMatrixCast4 R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← int_matrix_cast_mul, hT', int_matrix_cast_nsmul2, intMatrixCast_one5]
  have e2 : ∀ (R : Type) [Ring R], intMatrixCast4 R T * intMatrixCast4 R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← int_matrix_cast_mul, hTT', int_matrix_cast_nsmul2, intMatrixCast_one5]
  have hJComm : intMatrixCast4 ℝ T * L.j = L'.j * intMatrixCast4 ℝ T := (mem_hom_iff.1 hT).1
  have hRhoComm : ∀ s, intMatrixCast4 ProfiniteIntegers T * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers T := fun s => (mem_hom_iff.1 hT).2 s (Subgroup.mem_top s)
  have hJCommInv : intMatrixCast4 ℝ T' * L'.j = L.j * intMatrixCast4 ℝ T' := by
    apply real_matrix_nsmul_cancel δ hδ
    calc δ • (intMatrixCast4 ℝ T' * L'.j) = intMatrixCast4 ℝ T' * L'.j * (intMatrixCast4 ℝ T * intMatrixCast4 ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = intMatrixCast4 ℝ T' * (intMatrixCast4 ℝ T * L.j) * intMatrixCast4 ℝ T' := by rw [hJComm]; simp only [Matrix.mul_assoc]
      _ = (intMatrixCast4 ℝ T' * intMatrixCast4 ℝ T) * L.j * intMatrixCast4 ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * intMatrixCast4 ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [mem_hom_bot_iff] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [mem_hom_bot_iff, int_matrix_cast_mul, int_matrix_cast_mul]
    simp only [Matrix.mul_assoc]
    rw [hJCommInv, ← Matrix.mul_assoc (intMatrixCast4 ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (intMatrixCast4 ℝ T) L.j, hJComm]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have hMem := mem_hom_bot_iff.1 hb'
  have key : intMatrixCast4 ProfiniteIntegers (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * intMatrixCast4 ProfiniteIntegers a) := by
    rw [int_matrix_cast_mul, int_matrix_cast_mul]
    calc intMatrixCast4 ProfiniteIntegers T' * intMatrixCast4 ProfiniteIntegers b' * intMatrixCast4 ProfiniteIntegers T * L.ρ s = intMatrixCast4 ProfiniteIntegers T' * (intMatrixCast4 ProfiniteIntegers b' * L'.ρ s) * intMatrixCast4 ProfiniteIntegers T := by
          simp only [Matrix.mul_assoc, hRhoComm]
      _ = intMatrixCast4 ProfiniteIntegers T' * (L'.ρ s * intMatrixCast4 ProfiniteIntegers (T * a * T')) * intMatrixCast4 ProfiniteIntegers T := by rw [hbs]
      _ = (intMatrixCast4 ProfiniteIntegers T' * (L'.ρ s * intMatrixCast4 ProfiniteIntegers T)) * intMatrixCast4 ProfiniteIntegers a * (intMatrixCast4 ProfiniteIntegers T' * intMatrixCast4 ProfiniteIntegers T) := by
          rw [int_matrix_cast_mul, int_matrix_cast_mul]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * intMatrixCast4 ProfiniteIntegers a) := by
          rw [← hRhoComm, ← Matrix.mul_assoc (intMatrixCast4 ProfiniteIntegers T'), e1 ProfiniteIntegers]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hConj : intMatrixCast4 ProfiniteIntegers (T' * b' * T) = (δ * δ) • (L.ρ s * intMatrixCast4 ProfiniteIntegers a * L.ρ s⁻¹) := by
    calc intMatrixCast4 ProfiniteIntegers (T' * b' * T) = intMatrixCast4 ProfiniteIntegers (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [rho_mul_rho_inv2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := exists_int_nsmul_of_cast_nsmul base_input_of_profinite_integers (δ * δ) _ _ hConj
  have hc0 : intMatrixCast4 ℝ (T' * b' * T) * L.j = L.j * intMatrixCast4 ℝ (T' * b' * T) := by
    rw [int_matrix_cast_mul, int_matrix_cast_mul]
    simp only [Matrix.mul_assoc]
    rw [hJComm, ← Matrix.mul_assoc (intMatrixCast4 ℝ b'), hMem, Matrix.mul_assoc, ← Matrix.mul_assoc (intMatrixCast4 ℝ T'), hJCommInv]
    simp only [Matrix.mul_assoc]
  refine ⟨c, mem_hom_bot_iff.2 ?_, ?_⟩
  · apply real_matrix_nsmul_cancel (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← int_matrix_cast_nsmul2, ← hc]
    exact hc0
  · apply profinite_matrix_nsmul_cancel base_input_of_profinite_integers (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, int_matrix_cast_nsmul2, Matrix.smul_mul]

theorem conj_stable_sum (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ) (h1 : TorsionMatrixCompatibility L L) (h2 : TorsionMatrixCompatibility L L') (h3 : TorsionMatrixCompatibility L' L) (h4 : TorsionMatrixCompatibility L' L') :
    TorsionMatrixCompatibility (L.sum2 L') (L.sum2 L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.sum2 L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.sum2 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [mem_hom_bot_iff, hj] at ha
  simp only [intMatrixCast4, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (mem_hom_bot_iff.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (mem_hom_bot_iff.2 hB)
  obtain ⟨C', hC', hCSpec⟩ := h2 s C (mem_hom_bot_iff.2 hC)
  obtain ⟨D', hD', hDSpec⟩ := h4 s D (mem_hom_bot_iff.2 hD)
  refine ⟨fromBlocks A' B' C' D', mem_hom_bot_iff.2 ?_, ?_⟩
  · rw [hj]
    simp only [intMatrixCast4, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨mem_hom_bot_iff.1 hA', mem_hom_bot_iff.1 hB', mem_hom_bot_iff.1 hC', mem_hom_bot_iff.1 hD'⟩
  · rw [hr]
    simp only [intMatrixCast4, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, hCSpec, hDSpec⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def matrixBlock {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem matrix_ext_of_blocks {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, matrixBlock X p q = matrixBlock Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem block_diagonal_mul_block {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    matrixBlock (blockDiagonal B * X) p q = B p * matrixBlock X p q := by
  ext i i'
  simp only [matrixBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem block_mul_block_diagonal {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    matrixBlock (X * blockDiagonal B) p q = matrixBlock X p q * B q := by
  ext i i'
  simp only [matrixBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem block_int_matrix_cast {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    matrixBlock (intMatrixCast4 R X) p q = intMatrixCast4 R (matrixBlock X p q) := by
  ext; rfl

theorem pow_complex_structure (L : LatticeRepresentationData Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem pow_representation (L : LatticeRepresentationData Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem conj_stable_pow (L : LatticeRepresentationData Γ ι) (h : TorsionMatrixCompatibility L L) : TorsionMatrixCompatibility (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [mem_hom_bot_iff, pow_complex_structure] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * intMatrixCast4 ProfiniteIntegers (matrixBlock a p q) = intMatrixCast4 ProfiniteIntegers b * L.ρ s := by
    intro p q
    refine h s _ (mem_hom_bot_iff.2 ?_)
    have := congrArg (fun X => matrixBlock X p q) ha
    simpa only [block_mul_block_diagonal, block_diagonal_mul_block, block_int_matrix_cast] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have hEq : ∀ p q, matrixBlock a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', mem_hom_bot_iff.2 ?_, ?_⟩
  · rw [pow_complex_structure]
    refine matrix_ext_of_blocks fun p q => ?_
    rw [block_mul_block_diagonal, block_diagonal_mul_block, block_int_matrix_cast, hEq]
    exact mem_hom_bot_iff.1 (hb p q)
  · rw [pow_representation]
    refine matrix_ext_of_blocks fun p q => ?_
    rw [block_mul_block_diagonal, block_diagonal_mul_block, block_int_matrix_cast, block_int_matrix_cast, hEq]
    exact hbs p q

theorem compatible_form_pow (χ : Γ → ProfiniteIntegers) (L : LatticeRepresentationData Γ ι) (h : ArithmeticCompatibleForms χ L) : ArithmeticCompatibleForms χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [pow_complex_structure, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have hAntisymm : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using hAntisymm i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [pow_complex_structure, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : intMatrixCast4 ProfiniteIntegers (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => intMatrixCast4 ProfiniteIntegers E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, pow_representation, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end TorsionPoints2.P.EndomorphismStability

theorem TorsionPoints2.P.stability_properties_of_base (base_input_of_profinite_integers : TorsionPoints2.ProfiniteIntegerLaws) (hPointBound11 : TorsionPoints2.HomSaturationAndIsometricMatchLaws) : TorsionPoints2.EndomorphismStability := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨TorsionPoints2.P.EndomorphismStability.conj_stable_of_isogeny base_input_of_profinite_integers L L', TorsionPoints2.P.EndomorphismStability.conj_stable_sum L L',
    fun μ _ _ => ⟨TorsionPoints2.P.EndomorphismStability.conj_stable_pow L, fun χ => TorsionPoints2.P.EndomorphismStability.compatible_form_pow χ L⟩⟩
