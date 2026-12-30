import Door29.Flatten

/-! # Two rank-one pieces for a simple term of the exterior flattening -/

namespace Door25.Lower
open Lean.Grind Semiring CommSemiring Ring Field
open Door25.LA
open AddCommGroup (neg_zero neg_neg neg_add add_neg_cancel)
open AddCommMonoid (zero_add)

variable {K : Type} [Field K] {n : Nat}

def TwoPieces (M : Mat K n n) : Prop :=
  ∃ u v w z : Fin n → K, ∀ i j, M i j = u i * v j + w i * z j

def minor2 (a b c d : K) := a * d + -(b * c)

theorem minor_diag (a b : K) : minor2 a b a b = 0 := by
  rw [minor2, mul_comm b a, add_neg_cancel]

theorem minor_flip (a b c d : K) : minor2 a b c d = -minor2 c d a b := by
  simp only [minor2, neg_add, neg_neg, mul_comm, add_comm]

/-- The three minors of a two-column matrix realize any skew form in
dimension three, including when the chosen pivot is zero. -/
theorem skew_factors (a b c : K) :
    ∃ u v w p q r : K,
      minor2 u p v q = c ∧ minor2 u p w r = -b ∧ minor2 v q w r = a := by
  by_cases h : c = 0
  · refine ⟨-b, a, 0, 0, 0, 1, ?_⟩
    simp only [minor2, zero_mul, mul_zero, mul_one, neg_zero, add_zero, h, and_self]
  · refine ⟨c, 0, -a, 0, 1, -b/c, ?_⟩
    simp only [minor2, zero_mul, mul_one, one_mul, neg_zero, neg_neg, add_zero,
      zero_add, mul_comm c (_ / _), div_mul_cancel h, and_self]

def vector3 (u v w : K) (x : Fin n → K) : Fin (three n) → K :=
  Fin.addCases (motive := fun _ => K)
    (Fin.addCases (motive := fun _ => K) (fun i => u * x i) (fun i => v * x i))
    (fun i => w * x i)

def atom (x y : Fin n → K) (c : K) : Sq K n :=
  ⟨fun i j => c * (x i * y j)⟩

theorem piece_entry (u p v q x y : K) :
    u*x*(q*y) + -(p*x*(v*y)) = minor2 u p v q * (x*y) := by
  rw [minor2, right_distrib, neg_mul]
  simp only [mul_comm, mul_left_comm]

theorem koszul_two (x y : Fin n → K) (a b c : K) :
    TwoPieces (flat (koszul (atom x y a) (atom x y b) (atom x y c))) := by
  obtain ⟨u,v,w,p,q,r,uv,uw,vw⟩ := skew_factors a b c
  have vu : minor2 v q u p = -c := (minor_flip _ _ _ _).trans (congrArg Neg.neg uv)
  have wu : minor2 w r u p = b := by rw [minor_flip, uw, neg_neg]
  have wv : minor2 w r v q = -a := (minor_flip _ _ _ _).trans (congrArg Neg.neg vw)
  refine ⟨vector3 u v w x, vector3 p q r y, (fun i => -vector3 p q r x i), vector3 u v w y, ?_⟩
  apply three_cases
  all_goals
    intro i
    apply three_cases
    all_goals
      intro j
      simp only [flat, vector3, ix, iy, iz, concatRows, concatCols,
        Fin.addCases_left, Fin.addCases_right, koszul, Sq.val_zero, Sq.val_neg, atom,
        piece_entry, minor_diag, uv, uw, vw, vu, wu, wv, zero_mul, neg_mul]

theorem two_left {M : Mat K n n} (h : TwoPieces M) (A : Mat K n n) :
    TwoPieces (mm A M) := by
  obtain ⟨u,v,w,z,e⟩ := h
  refine ⟨mv A u, v, mv A w, z, ?_⟩
  intro i j
  simp only [mm, e, left_distrib, ← mul_assoc, fsum_add, fsum_mul_right, mv]

end Door25.Lower
