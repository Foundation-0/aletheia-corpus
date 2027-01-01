import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: the three polynomial recursions

For system data `T : ℚ[X]`, `B : Matrix (Fin n) (Fin n) ℚ[X]` (think `T f' = B f`):

* `chudH T B m` — the matrices `H_0 = 1`, `H_{m+1} = T H_m' - m T' H_m + H_m B`
  (so that `f^{(m)} = (H_m / T ^ m) f`);
* `chudY T B a U j` — the level-`a` sequence of a vector `U`:
  `Y_0 = U`, `Y_{j+1} = T Y_j' - (a + j) T' Y_j - B Y_j`;
* `chudPsi T a k U` — `Ψ_{a,0}(U) = U`, `Ψ_{a,k+1}(U) = T Ψ_{a,k}(U)' - (a + k) T' Ψ_{a,k}(U)`;
* `chudZ T B P h = Y^{0,P}_h / h!`, the matrices `chudYmat`, `chudZmat` with columns
  `Y_0, …, Y_{n-1}` resp. `Z_0, …, Z_{n-1}`, and `chudKmat` (the right-hand side of the
  normalised iterate identity).

Basic API: unfolding lemmas, `ℚ`-linearity of `chudPsi`, the shift lemma `chudY_shift`, the
degree bound `chudY_natDegree_le` and the determinant of `chudZmat`.
-/

open Polynomial Matrix

namespace Ising3D

variable {n : ℕ}

/-! ### The matrices `H_m` -/

/-- `H_0 = 1`, `H_{m+1} = T H_m' - m T' H_m + H_m B` (entrywise derivative). -/
noncomputable def chudH (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) :
    ℕ → Matrix (Fin n) (Fin n) ℚ[X]
  | 0 => 1
  | m + 1 => T • (chudH T B m).map (⇑(derivative : ℚ[X] →ₗ[ℚ] ℚ[X]))
      - ((m : ℚ[X]) * derivative T) • chudH T B m + chudH T B m * B

/-- `H_0 = 1`. -/
@[simp] theorem chudH_zero (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) : chudH T B 0 = 1 := rfl

/-- The recursion for `H_m`, matrix form. -/
theorem chudH_succ (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (m : ℕ) :
    chudH T B (m + 1) = T • (chudH T B m).map (⇑(derivative : ℚ[X] →ₗ[ℚ] ℚ[X]))
      - ((m : ℚ[X]) * derivative T) • chudH T B m + chudH T B m * B := rfl

/-- The recursion for `H_m`, entrywise. -/
theorem chudH_succ_apply (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (m : ℕ) (a b : Fin n) :
    chudH T B (m + 1) a b = T * derivative (chudH T B m a b)
      - (m : ℚ[X]) * derivative T * chudH T B m a b + ∑ k, chudH T B m a k * B k b := by
  rw [chudH_succ]
  simp [Matrix.mul_apply]

/-! ### The level-`a` sequences `Y^{a,U}_j` -/

/-- `Y_0 = U`, `Y_{j+1} = T Y_j' - (a + j) T' Y_j - B Y_j` (componentwise derivative). -/
noncomputable def chudY (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a : ℕ)
    (U : Fin n → ℚ[X]) : ℕ → Fin n → ℚ[X]
  | 0 => U
  | j + 1 => fun i ↦ T * derivative (chudY T B a U j i)
      - ((a + j : ℕ) : ℚ[X]) * derivative T * chudY T B a U j i - (B *ᵥ chudY T B a U j) i

/-- `Y_0 = U`. -/
@[simp] theorem chudY_zero (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a : ℕ)
    (U : Fin n → ℚ[X]) : chudY T B a U 0 = U := rfl

/-- The recursion for `Y_j`, componentwise. -/
theorem chudY_succ_apply (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a : ℕ)
    (U : Fin n → ℚ[X]) (j : ℕ) (i : Fin n) :
    chudY T B a U (j + 1) i = T * derivative (chudY T B a U j i)
      - ((a + j : ℕ) : ℚ[X]) * derivative T * chudY T B a U j i
      - ∑ k, B i k * chudY T B a U j k := rfl

/-- **Shift lemma.** The level-`(a + j)` sequence of `Y^{a,U}_j` is the tail of the level-`a`
sequence of `U`. -/
theorem chudY_shift (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a j : ℕ)
    (U : Fin n → ℚ[X]) (k : ℕ) :
    chudY T B (a + j) (chudY T B a U j) k = chudY T B a U (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    rw [← Nat.add_assoc, chudY_succ_apply, chudY_succ_apply, ih, Nat.add_assoc]

/-- **Degree bound (A1).** If `natDegree T ≤ t`, `natDegree B_ij ≤ t` and `natDegree U_i ≤ D`
then `natDegree Y^{a,U}_{j,i} ≤ D + j t`. -/
theorem chudY_natDegree_le (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) {t : ℕ}
    (ht : T.natDegree ≤ t) (hBt : ∀ i j, (B i j).natDegree ≤ t) (a : ℕ) (U : Fin n → ℚ[X])
    {D : ℕ} (hU : ∀ i, (U i).natDegree ≤ D) (j : ℕ) (i : Fin n) :
    (chudY T B a U j i).natDegree ≤ D + j * t := by
  induction j generalizing i with
  | zero => simpa using hU i
  | succ j ih =>
    rw [chudY_succ_apply, Nat.succ_mul]
    have hY := ih i
    have hd := natDegree_derivative_le (chudY T B a U j i)
    have hdT := natDegree_derivative_le T
    have h1 : (T * derivative (chudY T B a U j i)).natDegree ≤ D + (j * t + t) :=
      natDegree_mul_le.trans (by omega)
    have h2 : (((a + j : ℕ) : ℚ[X]) * derivative T * chudY T B a U j i).natDegree
        ≤ D + (j * t + t) := by
      refine natDegree_mul_le.trans ?_
      have h3 : (((a + j : ℕ) : ℚ[X]) * derivative T).natDegree ≤ t := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast]
        omega
      omega
    have h3 : (∑ k, B i k * chudY T B a U j k).natDegree ≤ D + (j * t + t) := by
      refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ natDegree_mul_le.trans ?_
      have := hBt i k
      have := ih k
      omega
    exact (natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le h1 h2)) h3)

/-! ### The operators `Ψ_{a,k}` -/

/-- `Ψ_{a,0}(U) = U`, `Ψ_{a,k+1}(U) = T Ψ_{a,k}(U)' - (a + k) T' Ψ_{a,k}(U)`. -/
noncomputable def chudPsi (T : ℚ[X]) (a : ℕ) : ℕ → ℚ[X] → ℚ[X]
  | 0, U => U
  | k + 1, U => T * derivative (chudPsi T a k U)
      - ((a + k : ℕ) : ℚ[X]) * derivative T * chudPsi T a k U

/-- `Ψ_{a,0}(U) = U`. -/
@[simp] theorem chudPsi_zero (T : ℚ[X]) (a : ℕ) (U : ℚ[X]) : chudPsi T a 0 U = U := rfl

/-- The recursion for `Ψ_{a,k}`. -/
theorem chudPsi_succ (T : ℚ[X]) (a k : ℕ) (U : ℚ[X]) :
    chudPsi T a (k + 1) U = T * derivative (chudPsi T a k U)
      - ((a + k : ℕ) : ℚ[X]) * derivative T * chudPsi T a k U := rfl

/-- `Ψ_{a,k}` is additive. -/
theorem chudPsi_add (T : ℚ[X]) (a k : ℕ) (U V : ℚ[X]) :
    chudPsi T a k (U + V) = chudPsi T a k U + chudPsi T a k V := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chudPsi_succ, chudPsi_succ, chudPsi_succ, ih, derivative_add]; ring

/-- `Ψ_{a,k}` commutes with rational scalars. -/
theorem chudPsi_smul (T : ℚ[X]) (a k : ℕ) (r : ℚ) (U : ℚ[X]) :
    chudPsi T a k (r • U) = r • chudPsi T a k U := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chudPsi_succ, chudPsi_succ, ih, derivative_smul]
    simp only [smul_eq_C_mul]
    ring

/-- `Ψ_{a,k}(0) = 0`. -/
@[simp] theorem chudPsi_zero_right (T : ℚ[X]) (a k : ℕ) : chudPsi T a k 0 = 0 := by
  simpa using chudPsi_smul T a k 0 0

/-- `Ψ_{a,k}` commutes with finite sums. -/
theorem chudPsi_sum {ι : Type*} (T : ℚ[X]) (a k : ℕ) (s : Finset ι) (U : ι → ℚ[X]) :
    chudPsi T a k (∑ x ∈ s, U x) = ∑ x ∈ s, chudPsi T a k (U x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, chudPsi_add, ih]

/-! ### Normalised iterates and the Padé matrices -/

/-- The normalised iterate `Z_h = Y^{0,P}_h / h!` (component `i`). -/
noncomputable def chudZ (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X])
    (h : ℕ) (i : Fin n) : ℚ[X] :=
  ((h.factorial : ℚ))⁻¹ • chudY T B 0 P h i

/-- `Z_0 = P`. -/
@[simp] theorem chudZ_zero (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X])
    (i : Fin n) : chudZ T B P 0 i = P i := by
  simp [chudZ]

/-- The matrix with columns `Y^{0,P}_0, …, Y^{0,P}_{n-1}`. -/
noncomputable def chudYmat (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X]) :
    Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j ↦ chudY T B 0 P j i

/-- The matrix with columns `Z_0, …, Z_{n-1}`. -/
noncomputable def chudZmat (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X]) :
    Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j ↦ chudZ T B P j i

/-- Entries of `chudYmat`. -/
@[simp] theorem chudYmat_apply (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (P : Fin n → ℚ[X]) (i j : Fin n) : chudYmat T B P i j = chudY T B 0 P j i := rfl

/-- Entries of `chudZmat`. -/
@[simp] theorem chudZmat_apply (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (P : Fin n → ℚ[X]) (i j : Fin n) : chudZmat T B P i j = chudZ T B P j i := rfl

/-- `det Zmat = (∏_j 1 / j!) det Ymat`. -/
theorem chudZmat_det (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X]) :
    (chudZmat T B P).det =
      (∏ j : Fin n, C (((j : ℕ).factorial : ℚ))⁻¹) * (chudYmat T B P).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [chudZ, smul_eq_C_mul]

/-- `det Zmat ≠ 0` iff `det Ymat ≠ 0`. -/
theorem chudZmat_det_ne_zero_iff (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (P : Fin n → ℚ[X]) : (chudZmat T B P).det ≠ 0 ↔ (chudYmat T B P).det ≠ 0 := by
  rw [chudZmat_det, mul_ne_zero_iff, and_iff_right]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [Ne, C_eq_zero, inv_eq_zero]
  exact_mod_cast (j : ℕ).factorial_ne_zero

/-- The matrix `K_m` of the normalised iterate identity `(H_m / m!) Zmat = K_m`: its column `i`
is `Σ_{j ≤ m} (-1)^j C(i+j, j) Ψ_{i+j, m-j}(Z_{i+j}) / (m-j)!`. -/
noncomputable def chudKmat (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X])
    (m : ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun r i ↦ ∑ j ∈ Finset.range (m + 1),
    ((-1 : ℚ) ^ j * (((i : ℕ) + j).choose j : ℚ) * (((m - j).factorial : ℚ))⁻¹) •
      chudPsi T ((i : ℕ) + j) (m - j) (chudZ T B P ((i : ℕ) + j) r)

/-- Entries of `chudKmat`. -/
theorem chudKmat_apply (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X])
    (m : ℕ) (r i : Fin n) :
    chudKmat T B P m r i = ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ j * (((i : ℕ) + j).choose j : ℚ) * (((m - j).factorial : ℚ))⁻¹) •
        chudPsi T ((i : ℕ) + j) (m - j) (chudZ T B P ((i : ℕ) + j) r) := rfl

end Ising3D
