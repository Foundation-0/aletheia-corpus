import ZilberPink.Shimura.SiegelSpace.SymplecticBasis

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.PS
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def IsIntegralRatMatrix (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def zm (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem isIntegralMatrix_intCast (A : Matrix a b ℤ) : IsIntegralRatMatrix (zm A) := fun i j => ⟨A i j, rfl⟩
theorem IsIntegralRatMatrix.ex {A : Matrix a b ℚ} (h : IsIntegralRatMatrix A) : ∃ B, zm B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem IsIntegralRatMatrix.add {A B : Matrix a b ℚ} (h : IsIntegralRatMatrix A) (h' : IsIntegralRatMatrix B) : IsIntegralRatMatrix (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem IsIntegralRatMatrix.sub {A B : Matrix a b ℚ} (h : IsIntegralRatMatrix A) (h' : IsIntegralRatMatrix B) : IsIntegralRatMatrix (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem IsIntegralRatMatrix.neg {A : Matrix a b ℚ} (h : IsIntegralRatMatrix A) : IsIntegralRatMatrix (-A) := fun i j => neg_mem (h i j)
theorem IsIntegralRatMatrix.tr {A : Matrix a b ℚ} (h : IsIntegralRatMatrix A) : IsIntegralRatMatrix Aᵀ := fun i j => h j i
theorem IsIntegralRatMatrix.sm {A : Matrix a b ℚ} (h : IsIntegralRatMatrix A) (e : c → a) (f : d → b) : IsIntegralRatMatrix (A.submatrix e f) := fun _ _ => h _ _
theorem IsIntegralRatMatrix.smul {A : Matrix a b ℚ} (h : IsIntegralRatMatrix A) (n : ℕ) : IsIntegralRatMatrix ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem IsIntegralRatMatrix.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : IsIntegralRatMatrix A) (h' : IsIntegralRatMatrix B) : IsIntegralRatMatrix (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem IsIntegralRatMatrix.kr {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : IsIntegralRatMatrix A) (h' : IsIntegralRatMatrix B) : IsIntegralRatMatrix (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem isIntegralRatMatrix_zero : IsIntegralRatMatrix (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem isIntegralMatrix_one [DecidableEq a] : IsIntegralRatMatrix (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem isIntegralMatrix_fromBlocks {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : IsIntegralRatMatrix A) (h2 : IsIntegralRatMatrix B)
    (h3 : IsIntegralRatMatrix C) (h4 : IsIntegralRatMatrix D) : IsIntegralRatMatrix (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem exists_isIntegralMatrix_nat_smul [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ IsIntegralRatMatrix ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact isIntegralMatrix_intCast _
theorem intCastMatrix_mul [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : zm (A * B) = zm A * zm B := by
  ext i j; simp [zm, mul_apply]
theorem intMatrixCast_one [DecidableEq a] : zm (1 : Matrix a a ℤ) = 1 := by ext i j; simp [zm, one_apply]
theorem intMatrixCast_add (A B : Matrix a b ℤ) : zm (A + B) = zm A + zm B := by ext i j; simp [zm]
theorem intCastMatrix_neg (A : Matrix a b ℤ) : zm (-A) = -zm A := by ext i j; simp [zm]
theorem intMatrixCast_nsmul (n : ℕ) (A : Matrix a b ℤ) : zm (n • A) = (n : ℚ) • zm A := by
  ext i j; rw [zm, zm, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem intCastMatrix_inj {A B : Matrix a b ℤ} (h : zm A = zm B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem intCastMatrix_symplecticJ [DecidableEq a] : zm (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, zm, one_apply]
theorem kronecker_transpose_eq {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_integral_symplectic_basis (E E' : Matrix ι ι ℚ) (z : IsIntegralRatMatrix E) (z' : IsIntegralRatMatrix E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), IsIntegralRatMatrix P ∧ IsIntegralRatMatrix P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := exists_integral_symplectic_basis₂ E E' (intCastMatrix_inj (by rw [intCastMatrix_neg, ← h]; rfl)) (intCastMatrix_inj (by rw [intCastMatrix_mul, hi, intMatrixCast_one]))
  exact ⟨G, zm P, zm P', isIntegralMatrix_intCast _, isIntegralMatrix_intCast _, by rw [← intCastMatrix_mul, a, intMatrixCast_one], by rw [← intCastMatrix_mul, b, intMatrixCast_one],
    by rw [← intCastMatrix_symplecticJ, ← c, intCastMatrix_mul, intCastMatrix_mul]; rfl⟩

theorem four (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, IsIntegralRatMatrix I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨zm !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], isIntegralMatrix_intCast _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [zm, mul_apply, Fin.sum_univ_four] <;> ring

abbrev K8 := Fin 4 ⊕ Fin 4
theorem eight (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix K8 K8 ℚ, (IsIntegralRatMatrix p₁ ∧ IsIntegralRatMatrix p₂ ∧ IsIntegralRatMatrix q₁ ∧ IsIntegralRatMatrix q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, i1, i2⟩ := four s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨isIntegralMatrix_fromBlocks isIntegralMatrix_one isIntegralRatMatrix_zero z isIntegralRatMatrix_zero, isIntegralMatrix_fromBlocks isIntegralRatMatrix_zero isIntegralRatMatrix_zero isIntegralRatMatrix_zero isIntegralMatrix_one, isIntegralMatrix_fromBlocks isIntegralMatrix_one isIntegralRatMatrix_zero isIntegralRatMatrix_zero isIntegralRatMatrix_zero,
      isIntegralMatrix_fromBlocks isIntegralRatMatrix_zero isIntegralRatMatrix_zero z.neg isIntegralMatrix_one⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, i1]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, i2]; simp [add_smul]

theorem zarhin_trick_integral_matrices (S S' : Matrix ι ι ℚ) (z : IsIntegralRatMatrix S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × K8) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × K8) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix K8 K8 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, IsIntegralRatMatrix x → IsIntegralRatMatrix (S * x * S') → IsIntegralRatMatrix (Q' * (x ⊗ₖ (1 : Matrix K8 K8 ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), IsIntegralRatMatrix p ∧ IsIntegralRatMatrix i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix K8 K8 ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × K8) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × K8) ℚ) (q₁ p₂ : Matrix K8 K8 ℚ),
          (IsIntegralRatMatrix R ∧ IsIntegralRatMatrix R' ∧ IsIntegralRatMatrix q₁ ∧ IsIntegralRatMatrix p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix K8 K8 ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, zn⟩ := exists_isIntegralMatrix_nat_smul S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨z1, z2, z3, z4⟩, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := eight s
  generalize ((s + 1 : ℕ) : ℚ) = n at zn t6 t7
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, t3, t4, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, t5, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, kronecker_transpose_eq, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', t6,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, kronecker_transpose_eq, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', t7,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, r3, r4, r5⟩ := exists_integral_symplectic_basis (Pᵀ * (S ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix K8 K8 ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((isIntegralMatrix_one.neg.mul zn).kr z3).add (isIntegralMatrix_one.neg.kr (z1.tr.mul z2))).add
      (isIntegralMatrix_one.kr (z2.tr.mul z1))).add (z.kr (z2.tr.mul z2)))
    (by rw [e2]; exact (((z.tr.kr (z3.mul z3.tr)).add (isIntegralMatrix_one.kr (z3.mul z4.tr))).add
      (isIntegralMatrix_one.neg.kr (z4.mul z3.tr))).add (zn.kr z2))
    (by
      have : (-S) ⊗ₖ (1 : Matrix K8 K8 ℚ) = -(S ⊗ₖ (1 : Matrix K8 K8 ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, kronecker_transpose_eq, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix K8 K8 ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 x2 => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.sm _ _, r2.sm _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, z3, z2⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, r3, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, r4]
  · rw [← r5, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((x2.kr z3).add (x1.kr z2))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, r3, one_mul, Matrix.mul_assoc, r3, mul_one]
    ext i j; simp [t8, t9]

theorem lat (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end ShimuraZilberPink.PS
