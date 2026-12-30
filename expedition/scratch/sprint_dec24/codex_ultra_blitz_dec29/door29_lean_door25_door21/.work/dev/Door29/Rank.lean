import Door29.Dimension

/-!
# Rank factorizations over a field

Construct a maximal family of independent image vectors. Its coefficient
matrix has a right inverse, since the family came from the image.
-/

namespace Door25.LA

open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (add_neg_cancel neg_neg)

variable {K : Type} [Field K] {n m p r : Nat}

def withHead (x : Fin n → K) (A : Mat K n m) : Mat K n (m+1) :=
  fun i => Fin.cases (x i) (A i)

theorem extend {A : Mat K n m} (hA : Independent A)
    {x : Fin n → K} (hx : ¬∃ y, mv A y = x) : Independent (withHead x A) := by
  intro z hz
  let y : Fin m → K := fun j => z j.succ
  have e (i : Fin n) : x i * z 0 + mv A y i = 0 := by
    have hi := hz i
    simp only [mv, withHead, fsum, Fin.cases_zero, Fin.cases_succ] at hi
    exact hi
  have h0 : z 0 = 0 := by
    apply Classical.byContradiction
    intro hne
    apply hx
    refine ⟨fun j => -(z 0)⁻¹ * y j, ?_⟩
    funext i
    have t : mv A y i = -(x i * z 0) := by
      rw [← AddCommGroup.add_right_inj (x i * z 0), e, add_neg_cancel]
    rw [mv_scale, t, neg_mul, mul_neg, neg_neg, mul_left_comm, inv_mul_cancel hne, mul_one]
  have hy (i : Fin n) : mv A y i = 0 := by
    have t := e i
    rw [h0, mul_zero, zero_add] at t
    exact t
  exact Fin.cases h0 (hA y hy)

theorem Independent.cancel {A : Mat K n m} (hA : Independent A)
    {B C : Mat K m p} (h : mm A B = mm A C) : B = C := by
  funext i j
  have e : mv A (fun k => B k j) = mv A (fun k => C k j) :=
    funext (fun k => congrFun (congrFun h k) j)
  exact congrFun (hA.injective e) i

theorem Independent.left_inverse {m : Nat} {A : Mat K n m} (hA : Independent A) :
    ∃ B : Mat K m n, mm B A = ident := by
  by_cases hs : ∀ x, ∃ y, mv A y = x
  · obtain ⟨f, hf⟩ := Classical.axiomOfChoice hs
    let B : Mat K m n := fun i j => f (fun k => ident k j) i
    have h : mm A B = ident := by
      funext i j
      exact congrFun (hf (fun k => ident k j)) i
    refine ⟨B, hA.cancel ?_⟩
    rw [← mm_assoc, h, ident_mm, mm_ident]
  · obtain ⟨x, hx⟩ := Classical.not_forall.mp hs
    have h' := extend hA hx
    obtain ⟨B, hB⟩ := Independent.left_inverse (A := withHead x A) h'
    refine ⟨fun i => B i.succ, ?_⟩
    funext i j
    have e := congrFun (congrFun hB i.succ) j.succ
    simpa only [mm, withHead, Fin.cases_succ, ident, Fin.succ_inj] using e
termination_by n - m
decreasing_by
  have := independent_le h'
  omega

theorem maximal_image {r : Nat} (A : Mat K n m) (F : Mat K m r) (hi : Independent (mm A F)) :
    ∃ (d : Nat) (C : Mat K m d), Independent (mm A C) ∧ ∀ x, ∃ y, mv (mm A C) y = mv A x := by
  by_cases hs : ∀ x, ∃ y, mv (mm A F) y = mv A x
  · exact ⟨r, F, hi, hs⟩
  · obtain ⟨x, hx⟩ := Classical.not_forall.mp hs
    have h : mm A (withHead x F) = withHead (mv A x) (mm A F) := by
      funext i j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [mm, withHead, Fin.cases_zero, mv]
      · simp only [mm, withHead, Fin.cases_succ]
    have hi' : Independent (mm A (withHead x F)) := h.symm ▸ extend hi hx
    exact maximal_image A (withHead x F) hi'
termination_by n - r
decreasing_by
  have := independent_le hi'
  omega

theorem rank_factorization (A : Mat K n m) :
    ∃ (r : Nat) (X : Mat K n r) (Y : Mat K r m) (C : Mat K m r),
      A = mm X Y ∧ Independent X ∧ mm Y C = ident := by
  let O : Mat K m 0 := fun _ _ => 0
  obtain ⟨r, C, hX, hs⟩ := maximal_image A O (fun _ _ i => Fin.elim0 i)
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hs
  let X := mm A C
  let Y : Mat K r m := fun i j => f (fun k => ident k j) i
  have h : mm X Y = A := by
    funext i j
    exact (congrFun (hf (fun k => ident k j)) i).trans (fsum_ident_right (A i) j)
  refine ⟨r, X, Y, C, h.symm, hX, hX.cancel ?_⟩
  change mm X (mm Y C) = mm X ident
  rw [← mm_assoc, h, mm_ident]

def transpose (A : Mat K n m) : Mat K m n := fun i j => A j i

theorem transpose_mm (A : Mat K n m) (B : Mat K m p) :
    transpose (mm A B) = mm (transpose B) (transpose A) := by
  funext i j
  simp only [transpose, mm, mul_comm (A j _)]

theorem transpose_ident : transpose (ident : Mat K n n) = ident := by
  funext i j
  exact ident_symm j i

omit [Field K] in
theorem transpose_transpose (A : Mat K n m) : transpose (transpose A) = A := rfl

theorem transpose_right_inverse {A : Mat K n m} (hi : Independent (transpose A)) :
    ∃ B : Mat K m n, mm A B = ident := by
  obtain ⟨C, hC⟩ := hi.left_inverse
  exact ⟨transpose C, by rw [← transpose_transpose A, ← transpose_mm, hC, transpose_ident]⟩

end Door25.LA
