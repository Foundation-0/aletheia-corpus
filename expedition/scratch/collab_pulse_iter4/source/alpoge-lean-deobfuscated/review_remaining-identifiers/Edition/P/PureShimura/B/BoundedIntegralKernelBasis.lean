/- Reading edition
Uses Hadamard-type determinant and adjugate bounds together with the projector diag(det
AAᵀ) − Aᵀ adj(AAᵀ) A to produce integer kernel bases and denominators polynomially bounded
in the coefficient size.
-/

import Mathlib
import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
set_option autoImplicit false

noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix

lemma ratCast_apply {n : ℕ} (v : Vec2 n ℤ) (i : Fin n) : matrixCentralizer v i = (v i : ℚ) := rfl
lemma realCast_apply {n : ℕ} (v : Vec2 n ℤ) (i : Fin n) : frameZeroSet v i = (v i : ℝ) := rfl

lemma ratCast_dot {n : ℕ} (u w : Vec2 n ℤ) : matrixCentralizer u ⬝ᵥ matrixCentralizer w = ((u ⬝ᵥ w : ℤ) : ℚ) := by
  simp [dotProduct, ratCast_apply]

lemma dot_eq_zero_of_mem_span {n : ℕ} {κ : Type} (s : κ → Vec2 n ℤ) (w z : Vec2 n ℤ)
    (hw : matrixCentralizer w ∈ Submodule.span ℚ (Set.range (fun k => matrixCentralizer (s k))))
    (hz : ∀ k, z ⬝ᵥ s k = 0) : z ⬝ᵥ w = 0 := by
  have key : ∀ u ∈ Submodule.span ℚ (Set.range (fun k => matrixCentralizer (s k))), matrixCentralizer z ⬝ᵥ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [ratCast_dot, hz k, Int.cast_zero]
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have := key _ hw
  rw [ratCast_dot] at this
  exact_mod_cast this

lemma eq_zero_of_linIndep_comb {n : ℕ} {κ : Type} [Fintype κ] (s : κ → Vec2 n ℤ)
    (hli : LinearIndependent ℚ (fun k => matrixCentralizer (s k))) (y : κ → ℤ)
    (hy : ∀ i, ∑ k, s k i * y k = 0) : y = 0 := by
  have h3 : ∑ k, (y k : ℚ) • matrixCentralizer (s k) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ratCast_apply, Pi.zero_apply]
    have := hy i
    have e : (∑ k, (y k : ℚ) * (s k i : ℚ)) = ((∑ k, s k i * y k : ℤ) : ℚ) := by
      push_cast
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e, this, Int.cast_zero]
  have h4 := Fintype.linearIndependent_iff.mp hli (fun k => (y k : ℚ)) h3
  ext k
  exact_mod_cast h4 k

lemma abs_det_le_factorial_pow {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx : ∀ i j, |M i j| ≤ x) : |M.det| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hx
  simpa [nsmul_eq_mul] using this

lemma abs_adjugate_le4 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : κ) :
    |M.adjugate i j| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  rw [Matrix.adjugate_apply]
  apply abs_det_le_factorial_pow
  intro p q
  by_cases hp : p = j
  · subst hp
    rw [Matrix.updateRow_self]
    by_cases hq : q = i
    · subst hq; simp [hx1]
    · simp [Pi.single_apply, hq]; linarith
  · rw [Matrix.updateRow_ne hp]; exact hx p q

lemma abs_mul_entry_le6 {ι κ μ : Type} [Fintype κ] (P : Matrix ι κ ℤ) (Q : Matrix κ μ ℤ) (x y : ℤ)
    (hP : ∀ i j, |P i j| ≤ x) (hQ : ∀ i j, |Q i j| ≤ y) (i : ι) (j : μ) :
    |(P * Q) i j| ≤ (Fintype.card κ : ℤ) * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, P i k * Q k j| ≤ ∑ k, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, x * y := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))
    _ = (Fintype.card κ : ℤ) * (x * y) := by simp

lemma factorial_le_pow2 {k n : ℕ} {X : ℤ} (hk : k ≤ n) (hNLeX4 : (n : ℤ) ≤ X) (hX : 1 ≤ X) :
    ((k.factorial : ℕ) : ℤ) ≤ X ^ n := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : (k : ℤ) ^ k ≤ X ^ k := pow_le_pow_left₀ (by positivity) ((by exact_mod_cast hk : (k : ℤ) ≤ n).trans hNLeX4) k
  have h3 : X ^ k ≤ X ^ n := pow_le_pow_right₀ hX hk
  calc ((k.factorial : ℕ) : ℤ) ≤ ((k ^ k : ℕ) : ℤ) := by exact_mod_cast h1
    _ = (k : ℤ) ^ k := by push_cast; rfl
    _ ≤ X ^ n := h2.trans h3

lemma gram_quadratic_eq_dot2 {κ m : Type} [Fintype κ] [Fintype m] (A : Matrix κ m ℤ) (y : κ → ℤ) :
    y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y A (Aᵀ *ᵥ y), Matrix.mulVec_transpose]

lemma mul_projector_eq_zero2 {κ m : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (A : Matrix κ m ℤ) :
    A * (Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A) = 0 := by
  rw [Matrix.mul_sub]
  have e1 : A * (Aᵀ * (A * Aᵀ).adjugate * A) = ((A * Aᵀ) * (A * Aᵀ).adjugate) * A := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  ext k i
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    mul_comm, sub_self]

lemma projector_mulVec_of_kernel2 {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : Matrix κ (Fin n) ℤ)
    (x : Vec2 n ℝ) (hAx : (A.map (Int.castRingHom ℝ)) *ᵥ x = 0) :
    ((Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A).map
      (Int.castRingHom ℝ)) *ᵥ x = (((A * Aᵀ).det : ℤ) : ℝ) • x := by
  rw [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, Matrix.mulVec_zero,
    sub_zero]
  ext i
  simp [Matrix.mulVec_diagonal]

lemma exists_bounded_denominator3 {n : ℕ} (R : Set (Vec2 n ℤ)) (v : Fin n → Vec2 n ℤ)
    (hOrthogonal9 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0) (K : SquareMatrix n ℤ) (hK : Kᵀ = K)
    (hnd : ∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0)
    (Y Z : ℤ) (hYNonneg : 0 ≤ Y) (hZNonneg11 : 0 ≤ Z) (hWitness : ∀ j i, |v j i| ≤ Y) (hKBound5 : ∀ i j, |K i j| ≤ Z) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n ∧
      ∀ a : Vec2 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0 := by
  classical
  obtain ⟨μ, rankIndex, hInj, hSpanEq14, hSpan2⟩ := exists_linearIndependent' ℚ (fun j : Fin n => matrixCentralizer (v j))
  haveI : Finite μ := Finite.of_injective rankIndex hInj
  letI : Fintype μ := Fintype.ofFinite μ
  have hCentralizerLI : LinearIndependent ℚ (fun u => matrixCentralizer (v (rankIndex u))) := hSpan2
  have hCardLe : Fintype.card μ ≤ n := by simpa using hCentralizerLI.fintype_card_le_finrank
  set Q : Matrix (Fin n) μ ℤ := Matrix.of fun i u => v (rankIndex u) i with hQ
  set matrixGrowthAtLevel : Matrix μ μ ℤ := Qᵀ * K * Q with hGJ
  have hOrthAll : ∀ z : Vec2 n ℤ, (∀ u, z ⬝ᵥ v (rankIndex u) = 0) → ∀ j, z ⬝ᵥ v j = 0 := by
    intro z hz j
    have hmem : matrixCentralizer (v j) ∈ Submodule.span ℚ (Set.range (fun u => matrixCentralizer (v (rankIndex u)))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun j : Fin n => matrixCentralizer (v j))) ⟨j, rfl⟩
      rw [← hSpanEq14] at h
      exact h
    exact dot_eq_zero_of_mem_span (fun u => v (rankIndex u)) (v j) z hmem hz
  have hsym : ∀ x w : Vec2 n ℤ, x ⬝ᵥ K *ᵥ w = (K *ᵥ x) ⬝ᵥ w := by
    intro x w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK]
  have hQR : ∀ y : μ → ℤ, ∀ r ∈ R, r ⬝ᵥ (Q *ᵥ y) = 0 := by
    intro y r hr
    rw [Matrix.dotProduct_mulVec]
    have : r ᵥ* Q = 0 := by
      ext u
      simpa [Matrix.vecMul, dotProduct, hQ] using hOrthogonal9 r hr (rankIndex u)
    rw [this, zero_dotProduct]
  have hQtMulVec : ∀ z : Vec2 n ℤ, ∀ u, (Qᵀ *ᵥ z) u = z ⬝ᵥ v (rankIndex u) := by
    intro z u
    simp [Matrix.mulVec, dotProduct, hQ, mul_comm]
  have hKOrth : ∀ z : Vec2 n ℤ, Qᵀ *ᵥ (K *ᵥ z) = 0 → ∀ j, z ⬝ᵥ K *ᵥ v j = 0 := by
    intro z hz j
    rw [hsym]
    apply hOrthAll
    intro u
    rw [← hQtMulVec, hz, Pi.zero_apply]
  have hDetNe : matrixGrowthAtLevel.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hx0 : Q *ᵥ y = 0 := by
      apply hnd
      · exact hQR y
      · apply hKOrth
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        exact hy
    apply hy0
    apply eq_zero_of_linIndep_comb (fun u => v (rankIndex u)) hCentralizerLI y
    intro i
    have := congrFun hx0 i
    simpa [Matrix.mulVec, dotProduct, hQ] using this
  set N : ℕ := matrixGrowthAtLevel.det.natAbs with hN
  have hNEqAbs : (N : ℤ) = |matrixGrowthAtLevel.det| := by rw [hN]; exact Int.natCast_natAbs _
  refine ⟨N, Int.natAbs_pos.mpr hDetNe, ?_, ?_⟩
  · have h1 : ∀ i q, |(Qᵀ * K) i q| ≤ (n : ℤ) * (Y * Z) := by
      intro i q
      have := abs_mul_entry_le6 Qᵀ K Y Z (fun i p => by simpa [hQ] using hWitness (rankIndex i) p) hKBound5 i q
      simpa using this
    have h2 : ∀ i w, |matrixGrowthAtLevel i w| ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by
      intro i w
      have := abs_mul_entry_le6 (Qᵀ * K) Q _ Y h1 (fun p u => by simpa [hQ] using hWitness (rankIndex u) p) i w
      simpa [hGJ] using this
    have he0 : 0 ≤ (n : ℤ) * ((n : ℤ) * (Y * Z) * Y) := by positivity
    have hdb := abs_det_le_factorial_pow matrixGrowthAtLevel ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1)
      (fun i w => (h2 i w).trans (by linarith))
    rw [hNEqAbs]
    have hf : (((Fintype.card μ).factorial : ℕ) : ℤ) ≤ (n.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hCardLe
    have hp : ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ ≤
        ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n := pow_le_pow_right₀ (by linarith) hCardLe
    calc |matrixGrowthAtLevel.det| ≤ (((Fintype.card μ).factorial : ℕ) : ℤ) *
          ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ Fintype.card μ := hdb
      _ ≤ (n.factorial : ℤ) * ((n : ℤ) * ((n : ℤ) * (Y * Z) * Y) + 1) ^ n :=
          mul_le_mul hf hp (by positivity) (by positivity)
  · intro a
    set w : μ → ℤ := Qᵀ *ᵥ (K *ᵥ a) with hw
    set ε : ℤ := if 0 < matrixGrowthAtLevel.det then 1 else -1 with hε
    have hDetMul : ε * matrixGrowthAtLevel.det = (N : ℤ) := by
      rw [hNEqAbs, hε]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hDetNe)]; ring
    set y : μ → ℤ := ε • (matrixGrowthAtLevel.adjugate *ᵥ w) with hy
    have hMulVecEq : matrixGrowthAtLevel *ᵥ y = (N : ℤ) • w := by
      rw [hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, hDetMul]
    have hComposite : Qᵀ *ᵥ (K *ᵥ (Q *ᵥ y)) = (N : ℤ) • w := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact hMulVecEq
    refine ⟨Q *ᵥ y, hQR y, ?_⟩
    apply hKOrth
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hComposite, ← hw]
    ext u
    simp

lemma factorial_bound_le_pow (n : ℕ) (X : ℤ) (hX : 2 ≤ X) (hNLeX4 : (n : ℤ) ≤ X) :
    ((n.factorial : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1) ^ n
      ≤ X ^ (8 * n ^ 2 + 15 * n) := by
  have hX1 : 1 ≤ X := by linarith
  have hXNonneg22 : 0 ≤ X := by linarith
  have hf : ((n.factorial : ℕ) : ℤ) ≤ X ^ n := factorial_le_pow2 le_rfl hNLeX4 hX1
  have hPowBound : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) + 1 ≤ X ^ (8 * n + 14) := by
    have a1 : (n : ℤ) * ((n : ℤ) * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) ≤
        X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) := by gcongr
    have a2 : X * (X * (X ^ (4 * n + 5) * X) * X ^ (4 * n + 5)) = X ^ (8 * n + 13) := by ring
    have a3 : 1 ≤ X ^ (8 * n + 13) := one_le_pow₀ hX1
    have hPowSplit : X ^ (8 * n + 14) = X * X ^ (8 * n + 13) := by ring
    rw [a2] at a1
    rw [hPowSplit]
    nlinarith
  calc _ ≤ X ^ n * (X ^ (8 * n + 14)) ^ n :=
        mul_le_mul hf (pow_le_pow_left₀ (by positivity) hPowBound n) (by positivity) (by positivity)
    _ = X ^ (8 * n ^ 2 + 15 * n) := by rw [← pow_mul, ← pow_add]; ring_nf

theorem bounded_integral_kernel2 : boundedIntegralKernelStatement := by
  intro n
  refine ⟨(8 * n ^ 2 + 15 * n + 5) * (n + 2), fun B R hR => ?_⟩
  classical
  set L : ℤ := (B : ℤ) + 2 with hL
  set X : ℤ := ((n : ℤ) + 1) * L with hXDef15
  have hL2 : 2 ≤ L := by rw [hL]; have : (0 : ℤ) ≤ B := by positivity
                         linarith
  have hX2 : 2 ≤ X := by rw [hXDef15]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hXNonneg22 : 0 ≤ X := by linarith
  have hNLeX4 : (n : ℤ) ≤ X := by rw [hXDef15]; nlinarith
  have hBX : (B : ℤ) ≤ X := by rw [hXDef15]; nlinarith
  have hXLePow : X ≤ L ^ (n + 2) := by
    have h1 : (n : ℤ) + 1 ≤ L ^ (n + 1) := by
      have a : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have b : ((2 : ℤ)) ^ (n + 1) ≤ L ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
      have a' : ((n : ℤ) + 1) < 2 ^ (n + 1) := by exact_mod_cast a
      linarith
    rw [hXDef15, pow_succ]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hPowLe : ∀ e, e ≤ 8 * n ^ 2 + 15 * n + 5 → X ^ e ≤ ((B + 2 : ℕ) : ℤ) ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by
    intro e he
    have : ((B + 2 : ℕ) : ℤ) = L := by rw [hL]; push_cast; ring
    rw [this]
    calc X ^ e ≤ X ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_right₀ hX1 he
      _ ≤ (L ^ (n + 2)) ^ (8 * n ^ 2 + 15 * n + 5) := pow_le_pow_left₀ hXNonneg22 hXLePow _
      _ = L ^ ((8 * n ^ 2 + 15 * n + 5) * (n + 2)) := by rw [← pow_mul, mul_comm]
  clear_value X L
  have hRFinite : R.Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-(B : ℤ)) B)
      (fun _ => Set.finite_Icc _ _))
    intro r hr
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp (hR r hr i)
  haveI : Finite R := hRFinite.to_subtype
  obtain ⟨κ, a, ha, hSpan, hli⟩ := exists_linearIndependent' ℚ (fun r : R => matrixCentralizer (r : Vec2 n ℤ))
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → Vec2 n ℤ := fun k => ((a k : R) : Vec2 n ℤ) with hrSq
  have hrrMem : ∀ k, rr k ∈ R := fun k => (a k).2
  have hLinIndep : LinearIndependent ℚ (fun k => matrixCentralizer (rr k)) := hli
  have hCardLe2 : Fintype.card κ ≤ n := by
    have := hLinIndep.fintype_card_le_finrank
    simpa using this
  have hCardLeX : ((Fintype.card κ : ℕ) : ℤ) ≤ X := (by exact_mod_cast hCardLe2 : ((Fintype.card κ : ℕ) : ℤ) ≤ n).trans hNLeX4
  set A : Matrix κ (Fin n) ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have hDNeZero : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← gram_quadratic_eq_dot2 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply eq_zero_of_linIndep_comb rr hLinIndep y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  set Pm : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with hPm
  set v : Fin n → Vec2 n ℤ := fun j i => Pm i j with hWitness
  have hAPm : A * Pm = 0 := mul_projector_eq_zero2 A
  have hOrth : ∀ k j, rr k ⬝ᵥ v j = 0 := by
    intro k j
    have := congrFun (congrFun hAPm k) j
    simpa [Matrix.mul_apply, dotProduct, hA, hWitness] using this
  have hOrthogonal9 : ∀ r ∈ R, ∀ j, r ⬝ᵥ v j = 0 := by
    intro r hr j
    have hmem : matrixCentralizer r ∈ Submodule.span ℚ (Set.range (fun k => matrixCentralizer (rr k))) := by
      have h := Submodule.subset_span (R := ℚ) (s := Set.range (fun r : R => matrixCentralizer (r : Vec2 n ℤ))) ⟨⟨r, hr⟩, rfl⟩
      rw [← hSpan] at h
      exact h
    rw [dotProduct_comm]
    exact dot_eq_zero_of_mem_span rr r (v j) hmem (fun k => by rw [dotProduct_comm]; exact hOrth k j)
  have hAbsLe : ∀ k i, |A k i| ≤ X := fun k i => (hR _ (hrrMem k) i).trans (by exact_mod_cast hBX)
  have hTransAbsLe : ∀ i k, |Aᵀ i k| ≤ X := fun i k => hAbsLe k i
  have hHAbsLe : ∀ k l, |H k l| ≤ X ^ 3 := by
    intro k l
    calc |H k l| ≤ (n : ℤ) * (X * X) := by
          have := abs_mul_entry_le6 A Aᵀ X X hAbsLe hTransAbsLe k l
          simpa using this
      _ ≤ X * (X * X) := by gcongr
      _ = X ^ 3 := by ring
  have hOneLeCube : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hPowMulLe : ∀ e, X ^ e * (X ^ 3) ^ Fintype.card κ ≤ X ^ (e + 3 * n) := by
    intro e
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hadj : ∀ k l, |H.adjugate k l| ≤ X ^ (4 * n) := by
    intro k l
    calc |H.adjugate k l| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ :=
          abs_adjugate_le4 H _ hOneLeCube hHAbsLe k l
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_pow2 hCardLe2 hNLeX4 hX1
      _ ≤ X ^ (n + 3 * n) := hPowMulLe n
      _ = X ^ (4 * n) := by ring_nf
  have hdb : |d| ≤ X ^ (4 * n) := by
    calc |d| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (X ^ 3) ^ Fintype.card κ := abs_det_le_factorial_pow H _ hHAbsLe
      _ ≤ X ^ n * (X ^ 3) ^ Fintype.card κ := by
          gcongr; exact factorial_le_pow2 hCardLe2 hNLeX4 hX1
      _ ≤ X ^ (n + 3 * n) := hPowMulLe n
      _ = X ^ (4 * n) := by ring_nf
  have hM1 : ∀ i l, |(Aᵀ * H.adjugate) i l| ≤ X ^ (4 * n + 2) := by
    intro i l
    calc |(Aᵀ * H.adjugate) i l| ≤ (Fintype.card κ : ℤ) * (X * X ^ (4 * n)) :=
          abs_mul_entry_le6 _ _ _ _ hTransAbsLe hadj i l
      _ ≤ X * (X * X ^ (4 * n)) := by gcongr
      _ = X ^ (4 * n + 2) := by ring
  have hM2 : ∀ i j, |(Aᵀ * H.adjugate * A) i j| ≤ X ^ (4 * n + 4) := by
    intro i j
    calc |(Aᵀ * H.adjugate * A) i j| ≤ (Fintype.card κ : ℤ) * (X ^ (4 * n + 2) * X) :=
          abs_mul_entry_le6 _ _ _ _ hM1 hAbsLe i j
      _ ≤ X * (X ^ (4 * n + 2) * X) := by gcongr
      _ = X ^ (4 * n + 4) := by ring
  have hPb : ∀ i j, |Pm i j| ≤ X ^ (4 * n + 5) := by
    intro i j
    have hdiag : |Matrix.diagonal (fun _ : Fin n => d) i j| ≤ X ^ (4 * n + 4) := by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        exact hdb.trans (pow_le_pow_right₀ hX1 (by omega))
      · simp only [Matrix.diagonal_apply_ne _ hij, abs_zero]; positivity
    calc |Pm i j| ≤ |Matrix.diagonal (fun _ : Fin n => d) i j| + |(Aᵀ * H.adjugate * A) i j| := by
          rw [hPm, Matrix.sub_apply]; exact abs_sub _ _
      _ ≤ X ^ (4 * n + 4) + X ^ (4 * n + 4) := add_le_add hdiag (hM2 i j)
      _ ≤ X * X ^ (4 * n + 4) := by nlinarith [pow_nonneg hXNonneg22 (4 * n + 4)]
      _ = X ^ (4 * n + 5) := by ring
  have hvb : ∀ j i, |v j i| ≤ X ^ (4 * n + 5) := fun j i => hPb i j
  refine ⟨v, fun j => ⟨fun i => ?_, fun r hr => hOrthogonal9 r hr j⟩, ?_, ?_⟩
  ·
    have := (hvb j i).trans (hPowLe (4 * n + 5) (by nlinarith))
    rw [hL]
    exact_mod_cast this
  ·
    intro x hx
    set f := Int.castRingHom ℝ
    have hAx : (A.map f) *ᵥ x = 0 := by
      ext k
      have := hx (rr k) (hrrMem k)
      simpa [Matrix.mulVec, dotProduct, hA, realCast_apply, f] using this
    have hPx : (Pm.map f) *ᵥ x = (d : ℝ) • x := projector_mulVec_of_kernel2 A x hAx
    have hsum : ∑ j, x j • frameZeroSet (v j) = (Pm.map f) *ᵥ x := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, realCast_apply, hWitness, f, mul_comm]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hDNeZero
    have : x = (d : ℝ)⁻¹ • ∑ j, x j • frameZeroSet (v j) := by
      rw [hsum, hPx, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro K hKBound5 hK hnd
    obtain ⟨N, hNPos, hNBound2, hNSpec⟩ := exists_bounded_denominator3 R v hOrthogonal9 K hK hnd (X ^ (4 * n + 5)) X (by positivity) hXNonneg22
      hvb (fun i j => (hKBound5 i j).trans hBX)
    refine ⟨N, hNPos, ?_, hNSpec⟩
    have hfin := factorial_bound_le_pow n X hX2 hNLeX4
    have := (hNBound2.trans hfin).trans (hPowLe (8 * n ^ 2 + 15 * n) (by omega))
    exact_mod_cast this

end PureShimura2.SubdataAndModularForms
