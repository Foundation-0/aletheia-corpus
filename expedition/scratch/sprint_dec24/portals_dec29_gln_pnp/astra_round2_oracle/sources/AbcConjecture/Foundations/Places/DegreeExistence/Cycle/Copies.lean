module

public import AbcConjecture.Foundations.Places.DegreeExistence.Cycle.Isomorphism
public import AbcConjecture.Foundations.Places.DegreeExistence.Preparation

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
namespace DegreeCycle
variable {A : Arith} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev blockDiagonalPow (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem act_blockDiagonalPow (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    act A.M.W (intCastMatrix₂ ℚ (blockDiagonalPow n t)) x (k, j) = act A.M.W (intCastMatrix₂ ℚ t) (fun i => x (i, j)) k := by
  simp [act_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem img_blockDiagonalPow (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : img (blockDiagonalPow n t) (copies n S) = copies n (img t S) :=
  sub_ext fun x => by
    simp only [mem_map, mem_pi]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (act_blockDiagonalPow n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [act_blockDiagonalPow]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem blockDiagonalPow_injective (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (blockDiagonalPow n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem log_abs_blockDiagonalPow_le (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : blockDiagonalPow n t p q ≠ 0) : Real.log |(blockDiagonalPow n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem sumLogRowSupport_blockDiagonalPow (n : ℕ) (t : Matrix κ ι ℤ) : sumLogRowSupport (blockDiagonalPow n t) = n * sumLogRowSupport t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => blockDiagonalPow n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold sumLogRowSupport
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem eTotalTorsion_perm {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.eTotalTorsion t' (perm e S) = A.eTotalTorsion t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, eTotalTorsion, tauAtE_perm]

theorem tauE_fromBlocks_directSum (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.eTotalTorsion (Matrix.fromBlocks t 0 0 t') (subDirectSum S S') = A.eTotalTorsion t S + A.eTotalTorsion t' S' := by
  simp only [eTotalTorsion, tauAtE_fromBlocks_osum, mul_add, ENNReal.tsum_add]

theorem eTotalTorsion_blockDiagonalPow (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.eTotalTorsion (blockDiagonalPow n t) (copies n S) = n * A.eTotalTorsion t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.tauAtE ℓ (blockDiagonalPow 0 t) (copies 0 S) = 0 :=
      tauAtE_split ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [eTotalTorsion, h]
  | succ n ih =>
    have h := eTotalTorsion_perm (succEquiv ι n) (succEquiv κ n) (t := Matrix.fromBlocks t 0 0 (blockDiagonalPow n t))
      (t' := blockDiagonalPow (n + 1) t) ?_ (subDirectSum S (copies n S))
    · rw [perm_succEquiv fun _ => S, tauE_fromBlocks_directSum, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [succEquiv, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem word_copies (n : ℕ) {S : A.M.Sub ι} (h : A.Word S) : A.Word (copies n S) := word_pi fun _ => h

theorem Iso.closable {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Iso S S') {α s : ℝ} (hs : A.Closable S α s) :
    A.Closable S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.perm e

theorem closable_copies_of_closable_copies_img {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.Word S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.Closable (copies n (img g S)) (α - r) s) :
    A.Closable (copies n S) α (s + n * A.tau g S - n * sumLogRowSupport g) := by
  rw [← img_blockDiagonalPow] at h
  have := Closable.gate (α := α) (blockDiagonalPow_injective n hg) (fun p q hpq => (log_abs_blockDiagonalPow_le n hr p q hpq).trans (by simp)) h
  rwa [eTotalTorsion_blockDiagonalPow, sumLogRowSupport_blockDiagonalPow, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← tau_eq (eTotalTorsion_ne_top g hS)] at this

def cutCopies (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  perm (Equiv.sumProdDistrib ι κ (Fin n)) (copies n S)

theorem iso_cutCopies (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : Iso (copies n S) (cutCopies n S) := ⟨_, rfl⟩

theorem word_cutCopies (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Word S) : A.Word (cutCopies n S) :=
  word_map _ (word_copies n h)

theorem mem_cutCopies (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (cutCopies n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [cutCopies, mem_perm, mem_pi]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem flat_cutCopies (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (cutCopies n S) = copies n (flat S) :=
  sub_ext fun x => by simp only [mem_flat, mem_cutCopies, mem_pi]

theorem sharp_cutCopies (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : sharp (cutCopies n S) = copies n (sharp S) :=
  sub_ext fun x => by
    simp only [mem_sharp, mem_cutCopies, mem_pi]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem tau_cutCopies (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.Word S) :
    A.tau (fstProjMatrix _ _) (cutCopies n S) = n * A.tau (fstProjMatrix ι κ) S := by
  rw [tau_eq (eTotalTorsion_ne_top _ (word_cutCopies n h)), tau_eq (eTotalTorsion_ne_top _ h), cutCopies,
    eTotalTorsion_perm _ (.refl _) (t := blockDiagonalPow n (fstProjMatrix ι κ)), eTotalTorsion_blockDiagonalPow, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [fstProjMatrix, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [fstProjMatrix, Matrix.blockDiagonal_apply]

end DegreeCycle
end Arith
end AbcFoundations
