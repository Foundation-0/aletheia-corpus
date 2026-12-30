import Door29.Gram
import Door29.Dimension
import Door29.Trace

/-!
## Frames in a nondegenerate restriction

Fewer than n equations leave a nonzero solution. Each new unit vector
supplies one more equation. Projection preserves nondegeneracy.
-/
namespace Door25.Pivot
open Door25.LA Lean.Grind Semiring Ring CommSemiring Field
open AddCommGroup (sub_self)
open AddCommMonoid (zero_add)

variable {K : Type} [Field K] {n d : Nat} {G : Mat K n n}

def annihilator (B : V K n → V K n → K) (l : List (V K n)) (x : V K n) :=
  ∀ y ∈ l, B x y = 0

theorem has_vector {l : List (V K n)} (reg : Regular (gram G)) (hl : l.length < n) :
    ∃ x, annihilator (gram G) l x ∧ ∃ i, x i ≠ 0 := by
  let A : Mat K l.length n := fun i => mv G l[i]
  apply Classical.byContradiction
  intro h
  have hi : Independent A := by
    intro x hx j
    apply Classical.byContradiction
    intro hj
    refine h ⟨x, ?_, j, hj⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    rw [reg.symm, gram]
    have hh := hx ⟨i,hi⟩
    simp only [A, mv, mul_comm (x _)] at hh ⊢
    exact hh
  exact Nat.not_le_of_lt hl (independent_le hi)

theorem scale_pair (G : Mat K n n) (x y : V K n) (c : K) :
    gram G (fun i => c * x i) y = c * gram G x y := by
  simp only [gram, mv_scale, mul_left_comm _ c, fsum_mul_left]

theorem extend_regular (reg : Regular (gram G)) {l : List (V K n)}
    (nd : Nondegenerate (gram G) (annihilator (gram G) l))
    {v : V K n} (hv : annihilator (gram G) l v) (h : gram G v v = 1) :
    Nondegenerate (gram G) (annihilator (gram G) (v :: l)) := by
  intro x hx rad
  apply nd x (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  intro y hy
  have hz : annihilator (gram G) (v :: l) (clear y (gram G y v) v) := by
    intro z hz
    cases List.mem_cons.mp hz with
    | inl he => rw [he, reg.row, h, mul_one, sub_self]
    | inr hm => rw [clear_orth reg _ _ _ _ (hv z hm), hy z hm]
  have hh := rad _ hz
  rw [reg.symm, clear_orth reg _ _ _ _
    ((reg.symm v x).trans (hx v List.mem_cons_self)), reg.symm] at hh
  exact hh

variable [IsCharP K 0]

theorem has_unit (sq : ∀ a : K, ∃ b, b*b = a) {l : List (V K n)}
    (reg : Regular (gram G)) (nd : Nondegenerate (gram G) (annihilator (gram G) l))
    (hl : l.length < n) :
    ∃ v, annihilator (gram G) l v ∧ gram G v v = 1 := by
  have ex : ∃ x, annihilator (gram G) l x ∧ gram G x x ≠ 0 := by
    apply Classical.byContradiction
    intro he
    have zero (x) (hx : annihilator (gram G) l x) : gram G x x = 0 :=
      Classical.byContradiction (fun h => he ⟨x,hx,h⟩)
    obtain ⟨x,hx,i,hi⟩ := has_vector reg hl
    apply hi
    apply nd x hx _ i
    intro y hy
    have hc : annihilator (gram G) l (clear x 1 y) := by
      intro z hz
      rw [clear_orth reg _ _ _ _ (hy z hz),hx z hz]
    have ht := zero _ hc
    rw [reg.row, reg.symm x, reg.row, reg.symm y (clear _ _ _), reg.row,
        zero _ hx, zero _ hy, reg.symm y x, one_mul, one_mul, one_mul, sub_zero,
        AddCommGroup.sub_eq_zero_iff, sub_eq_add_neg, zero_add] at ht
    exact Lower.neg_fixed_zero ht.symm
  obtain ⟨x,hx,hq⟩ := ex
  obtain ⟨b,hb⟩ := sq (gram G x x)⁻¹
  refine ⟨fun i => b * x i, ?_, ?_⟩
  · intro z hz
    rw [scale_pair, hx z hz, mul_zero]
  · rw [scale_pair, reg.symm, scale_pair, ← mul_assoc, hb, inv_mul_cancel hq]

theorem units (sq : ∀ a : K, ∃ b, b*b = a)
    (reg : Regular (gram G)) {l : List (V K n)}
    (nd : Nondegenerate (gram G) (annihilator (gram G) l))
    (hd : l.length + d ≤ n) :
    ∃ w : Fin d → V K n, (∀ i, annihilator (gram G) l (w i)) ∧
      ∀ i j, gram G (w i) (w j) = ident i j := by
  induction d generalizing l with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨v,hv,h⟩ := has_unit sq reg nd (by omega)
    obtain ⟨u,hu,e⟩ := ih (extend_regular reg nd hv h) (by simp; omega)
    refine ⟨Fin.cases v u, ?_, ?_⟩
    · exact Fin.cases hv (fun i y hy => hu i y (List.mem_cons_of_mem _ hy))
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simpa [ident] using h
      · rename_i j
        simpa [ident, Ne.symm (Fin.succ_ne_zero j)] using
          ((reg.symm v (u j)).trans (hu j v List.mem_cons_self))
      · rename_i i
        simpa [ident, Fin.succ_ne_zero] using hu i v List.mem_cons_self
      · rename_i i j
        simpa [ident] using e i j

theorem orthonormal {s : List (Fin n)} (sq : ∀ a : K, ∃ b, b*b = a)
    (reg : Regular (gram G)) (p : Projects (gram G) s) (hd : s.length + d ≤ n) :
    ∃ w : Fin d → V K n, (∀ i, Orth (gram G) s (w i)) ∧
      ∀ i j, gram G (w i) (w j) = ident i j := by
  have h : Orth (gram G) s = annihilator (gram G) (s.map axis) := by
    funext x
    simp [Orth, annihilator]
  rw [h]
  have nd := complement_regular reg p
  rw [h] at nd
  exact units sq reg nd (by simpa using hd)

end Door25.Pivot
