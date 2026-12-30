import Door29.Rank

/-! # Independent coordinate rows selected by pivoting -/
namespace Door25.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (add_neg_cancel sub_eq_zero_iff)
variable {K : Type} [Field K] {n m : Nat}

theorem select_rows {n m : Nat} {A : Mat K m n} (h : Independent A) :
    ∃ b : Fin n → Fin m, Independent (fun i => A (b i)) := by
  induction n generalizing m with
  | zero => exact ⟨Fin.elim0, fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := exists_pivot h
    cases m with
    | zero => exact Fin.elim0 p
    | succ m =>
      obtain ⟨b, hb⟩ := ih (pivot_independent h p hp)
      let f : Fin (n+1) → Fin (m+1) := Fin.cases p (fun i => omitRow p (b i))
      refine ⟨f, ?_⟩
      intro x hx
      let z := fun i : Fin (m+1) => fsum (fun j : Fin n => A i j.succ * x j.succ)
      have e (i : Fin (n+1)) : A (f i) 0 * x 0 + z (f i) = 0 := hx i
      have ep : A p 0 * x 0 + z p = 0 := e 0
      have hy (i : Fin n) : mv (fun j => pivotTail A p (b j)) (fun j => x j.succ) i = 0 := by
        let k := omitRow p (b i)
        have ek : A k 0 * x 0 + z k = 0 := e i.succ
        have en (a b : K) (he : a+b=0) : b = -a := by
          rw [← AddCommGroup.add_right_inj a, he, add_neg_cancel]
        have et : z k - A k 0 * (A p 0)⁻¹ * z p = 0 := by
          rw [en _ _ ep, en _ _ ek, mul_neg, ← mul_assoc, mul_assoc (A k 0), inv_mul_cancel hp,
            mul_one, sub_eq_zero_iff]
        simp only [mv, pivotTail, sub_eq_add_neg, right_distrib, neg_mul, mul_assoc,
          fsum_add, fsum_neg, fsum_mul_left]
        simpa only [z, k, sub_eq_add_neg, mul_assoc] using et
      have ht (j : Fin n) : x j.succ = 0 := hb _ hy j
      have h0 : x 0 = 0 := by
        simp only [z, ht, mul_zero, fsum_zero, add_zero] at ep
        exact (of_mul_eq_zero ep).resolve_left hp
      exact Fin.cases h0 ht

theorem extract_rows {A : Mat K m n} (h : Independent A) :
    ∃ b : Fin n → Fin m, (∀ i j, b i = b j → i = j) ∧ Independent (fun i => A (b i)) := by
  obtain ⟨b, hb⟩ := select_rows h
  obtain ⟨C, hc⟩ := hb.left_inverse
  have he := saturated_inverse hc
  refine ⟨b, ?_, hb⟩
  intro i j hbij
  apply Classical.byContradiction
  intro hne
  have e : (ident i j : K) = ident j j := by
    rw [← he]
    simp only [mm, hbij]
  simp only [ident, hne, ite_false, ite_true] at e
  exact zero_ne_one e

end Door25.LA
