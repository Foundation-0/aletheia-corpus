import Door29.Deletion
import Door29.Dual
import Door29.SplitL

/-!
# Rank at least 17 for split multiplication

The matrices a, y, x contain respectively the first forms, second forms
and output vectors, one summand per row. All square roots may be taken in
the coefficient field after extending scalars. No bound on the intermediate
ranks or the selected restrictions is assumed.
-/

namespace Door25.Lower

open Lean.Grind Semiring CommSemiring Ring
open Door25.LA Door25.Pivot

attribute [local instance] Ring.intCast

variable {K : Type} [Field K] {m d : Nat}
variable {a x y : Mat K m 8}

/-- First slot, second slot, output, in that order. -/
def SplitExpansion (a x y : Mat K m 8) : Prop :=
  ∀ i j k : Fin 8, (Int.cast (splitLCoeff i k j) : K) =
    fsum (fun s => a s i * (x s k * y s j))

theorem split_expands (h : SplitExpansion a x y) (w : V K 8) :
    splitL w = slice x y (mv a w) := by
  apply Sq.ext
  intro k j
  unfold SplitExpansion at h
  simp only [splitL, slice, sumSq, atom, h, mv, ← fsum_mul_left, ← fsum_mul_right]
  rw [fsum_comm (fun i s => w i * (a s i * (x s k * y s j)))]
  apply congrArg fsum
  funext s
  apply congrArg fsum
  funext i
  rw [← mul_assoc, mul_comm (w i)]

theorem first_independent (h : SplitExpansion a x y) : Independent a := by
  intro w hw
  apply splitL_zero
  rw [split_expands h]
  apply Sq.ext
  intro k j
  simp only [slice, sumSq, atom, hw, zero_mul, fsum_zero, Sq.val_zero]

def signature8 (i : Fin 8) : K := if i.val < 4 then 1 else -1

theorem signature_sq (i : Fin 8) : signature8 i * signature8 i = (1 : K) := by
  unfold signature8
  split <;> simp only [one_mul, neg_mul, AddCommGroup.neg_neg]

variable [IsCharP K 0]

theorem split_frame (h : SplitExpansion a x y) (w : Fin d → V K 8)
    (orth : ∀ i j, q (w i) (w j) = ident i j) :
    SliceFrame x y (fun i => mv a (w i)) (fun i => splitD (w i)) := by
  constructor
  · intro i
    rw [← split_expands h]
    apply split_left
    rw [orth, ident, ite_eq_left rfl]
  · intro i
    rw [← split_expands h]
    apply split_right
    rw [orth, ident, ite_eq_left rfl]
  · intro i j ne
    rw [← split_expands h, ← split_expands h]
    apply split_cross
    rw [orth, ident, ite_eq_right ne]

/-- The chosen basis indices correspond to actual terms: removing all
of them preserves every slice on the resulting frame. -/
theorem restrict_split (h : SplitExpansion a x y) (sq : ∀ z : K, ∃ r, r*r = z)
    {b : Fin 8 → Fin m} (basis : Independent (fun i => a (b i))) {s : List (Fin 8)}
    (p : Projects (gram (dualGram signature8 (fun i => a (b i)))) s)
    (hd : s.length + d ≤ 8) :
    ∃ (x' y' : Mat K (outside (s.map b)).length 8)
      (a' : Fin d → Fin (outside (s.map b)).length → K) (D : Fin d → Sq K 8),
      SliceFrame x' y' a' D := by
  obtain ⟨w, kills, orth⟩ := dual_frame signature_sq basis sq p hd
  have full := split_frame h w orth
  have zero (i : Fin d) (j : Fin m) (hj : j ∈ s.map b) : mv a (w i) j = 0 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact kills i k hk
  exact ⟨_, _, _, _, erase_frame full (s.map b) zero⟩

/-- Over every quadratically closed characteristic-zero field, every
entrywise split multiplication algorithm has at least seventeen terms. -/
theorem split_rank (sq : ∀ z : K, ∃ r, r*r = z) (h : SplitExpansion a x y) : 17 ≤ m := by
  obtain ⟨b, inj, basis⟩ := extract_rows (first_independent h)
  have sym := dual_symm signature8 (fun i => a (b i))
  have inv := dual_independent signature_sq basis
  obtain ⟨s, nd, sizes, p, _, _⟩ := gram_stops _ sym inv
  have count := outside_length (nodup_map inj nd)
  rw [List.length_map] at count
  rcases sizes with ⟨h4, _⟩ | ⟨h5, _⟩
  · obtain ⟨_, _, _, _, frame⟩ := restrict_split (d := 4) h sq basis p (by omega)
    have := frame4_price frame sq
    omega
  · obtain ⟨_, _, _, _, frame⟩ := restrict_split (d := 3) h sq basis p (by omega)
    have := frame3_price frame
    omega

end Door25.Lower
