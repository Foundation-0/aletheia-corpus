
/-! =========================================================================
    SECTION 2: GAUSSIAN INTEGERS Z[i] & ARBITRARY-DIMENSION COMPLEX MATRICES
    ========================================================================= -/

structure ZI where
  re : Int
  im : Int

def ziZero : ZI := { re := 0, im := 0 }
def ziOne : ZI := { re := 1, im := 0 }
def ziTwo : ZI := { re := 2, im := 0 }
def ziI : ZI := { re := 0, im := 1 }

def ziAdd (x y : ZI) : ZI := { re := x.re + y.re, im := x.im + y.im }
def ziSub (x y : ZI) : ZI := { re := x.re - y.re, im := x.im - y.im }
def ziNeg (x : ZI) : ZI := { re := -x.re, im := -x.im }
def ziMul (x y : ZI) : ZI := { re := x.re * y.re - x.im * y.im, im := x.re * y.im + x.im * y.re }
def ziConj (x : ZI) : ZI := { re := x.re, im := -x.im }
def ziNormSq (x : ZI) : Int := x.re * x.re + x.im * x.im

theorem zi_ext {x y : ZI} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x with
  | mk xr xi =>
    cases y with
    | mk yr yi =>
      cases hr
      cases hi
      rfl

theorem ziAdd_comm (x y : ZI) : ziAdd x y = ziAdd y x :=
  zi_ext (iadd_comm x.re y.re) (iadd_comm x.im y.im)

theorem ziAdd_assoc (x y z : ZI) : ziAdd (ziAdd x y) z = ziAdd x (ziAdd y z) :=
  zi_ext (iadd_assoc x.re y.re z.re) (iadd_assoc x.im y.im z.im)

theorem ziAdd_zero (x : ZI) : ziAdd x ziZero = x :=
  zi_ext (iadd_zero x.re) (iadd_zero x.im)

theorem ziZero_add (x : ZI) : ziAdd ziZero x = x :=
  zi_ext (izero_add x.re) (izero_add x.im)

theorem ziAdd_neg_right (x : ZI) : ziAdd x (ziNeg x) = ziZero :=
  zi_ext (iadd_neg_right x.re) (iadd_neg_right x.im)

theorem ziSub_eq_add_neg (x y : ZI) : ziSub x y = ziAdd x (ziNeg y) :=
  zi_ext (isub_eq x.re y.re) (isub_eq x.im y.im)

theorem ziSub_self (x : ZI) : ziSub x x = ziZero :=
  zi_ext (isub_self x.re) (isub_self x.im)

theorem ziNeg_neg (x : ZI) : ziNeg (ziNeg x) = x :=
  zi_ext (ineg_neg x.re) (ineg_neg x.im)

theorem ziNeg_add (x y : ZI) : ziNeg (ziAdd x y) = ziAdd (ziNeg x) (ziNeg y) :=
  zi_ext (ineg_add x.re y.re) (ineg_add x.im y.im)

theorem ziMul_comm (x y : ZI) : ziMul x y = ziMul y x := by
  apply zi_ext
  · show x.re * y.re - x.im * y.im = y.re * x.re - y.im * x.im
    rw [imul_comm x.re y.re, imul_comm x.im y.im]
  · show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re
    rw [imul_comm x.re y.im, imul_comm x.im y.re, iadd_comm]

theorem ziMul_assoc (x y z : ZI) : ziMul (ziMul x y) z = ziMul x (ziMul y z) := by
  apply zi_ext
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))) (PExpr.var 4))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.var 5)))
      (PExpr.sub
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))
        (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4)))))
      rfl rfl
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.add
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))) (PExpr.var 5))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.var 4)))
      (PExpr.add
        (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5)))))
      rfl rfl

theorem ziMul_add (x y z : ZI) : ziMul x (ziAdd y z) = ziAdd (ziMul x y) (ziMul x z) := by
  apply zi_ext
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 2) (PExpr.var 4)))
        (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.var 3) (PExpr.var 5))))
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
      rfl rfl
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 3) (PExpr.var 5)))
        (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.var 2) (PExpr.var 4))))
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))))
      rfl rfl

theorem ziAdd_mul (x y z : ZI) : ziMul (ziAdd x y) z = ziAdd (ziMul x z) (ziMul y z) := by
  rw [ziMul_comm, ziMul_add, ziMul_comm z x, ziMul_comm z y]

theorem ziMul_zero (x : ZI) : ziMul x ziZero = ziZero := by
  apply zi_ext
  · show x.re * 0 - x.im * 0 = 0
    rw [imul_zero, imul_zero, isub_self]
  · show x.re * 0 + x.im * 0 = 0
    rw [imul_zero, imul_zero, iadd_zero]

theorem ziZero_mul (x : ZI) : ziMul ziZero x = ziZero := by
  rw [ziMul_comm, ziMul_zero]

theorem ziMul_one (x : ZI) : ziMul x ziOne = x := by
  apply zi_ext
  · show x.re * 1 - x.im * 0 = x.re
    rw [imul_one, imul_zero, isub_eq]
    change x.re + (0 : Int) = x.re
    exact iadd_zero x.re
  · show x.re * 0 + x.im * 1 = x.im
    rw [imul_zero, imul_one, izero_add]

theorem ziOne_mul (x : ZI) : ziMul ziOne x = x := by
  rw [ziMul_comm, ziMul_one]

theorem ziTwo_mul (x : ZI) : ziMul ziTwo x = ziAdd x x := by
  apply zi_ext
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.sub (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.mul (PExpr.lit 0) (PExpr.var 1)))
      (PExpr.add (PExpr.var 0) (PExpr.var 0))
      rfl rfl
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.add (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.mul (PExpr.lit 0) (PExpr.var 0)))
      (PExpr.add (PExpr.var 1) (PExpr.var 1))
      rfl rfl

theorem ziMul_neg (x y : ZI) : ziMul x (ziNeg y) = ziNeg (ziMul x y) := by
  apply zi_ext
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 2))) (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.var 3))))
      (PExpr.neg (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
      rfl rfl
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 3))) (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.var 2))))
      (PExpr.neg (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
      rfl rfl

theorem ziNeg_mul (x y : ZI) : ziMul (ziNeg x) y = ziNeg (ziMul x y) := by
  rw [ziMul_comm, ziMul_neg, ziMul_comm y x]

theorem ziConj_invol (x : ZI) : ziConj (ziConj x) = x :=
  zi_ext rfl (ineg_neg x.im)

theorem ziConj_add (x y : ZI) : ziConj (ziAdd x y) = ziAdd (ziConj x) (ziConj y) :=
  zi_ext rfl (ineg_add x.im y.im)

theorem ziConj_neg (x : ZI) : ziConj (ziNeg x) = ziNeg (ziConj x) :=
  zi_ext rfl rfl

theorem ziConj_sub (x y : ZI) : ziConj (ziSub x y) = ziSub (ziConj x) (ziConj y) := by
  rw [ziSub_eq_add_neg, ziConj_add, ziConj_neg, ← ziSub_eq_add_neg]

theorem ziConj_mul (x y : ZI) : ziConj (ziMul x y) = ziMul (ziConj x) (ziConj y) := by
  apply zi_ext
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.neg (PExpr.var 3))))
      rfl rfl
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.neg (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 3))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.var 2)))
      rfl rfl

theorem ziMul_conj_eq_normSq (x : ZI) : ziMul (ziConj x) x = { re := ziNormSq x, im := 0 } := by
  apply zi_ext
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.var 1)))
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      rfl rfl
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.var 0)))
      (PExpr.lit 0)
      rfl rfl

theorem ziNormSq_mul (x y : ZI) : ziNormSq (ziMul x y) = ziNormSq x * ziNormSq y := by
  unfold ziNormSq ziMul
  exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
    (PExpr.add
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
      (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
    (PExpr.mul
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 3))))
    rfl rfl

theorem ziNormSq_nonneg (x : ZI) : 0 ≤ ziNormSq x := by
  unfold ziNormSq
  have h := iadd_le_iadd_af (isq_nonneg_af x.re) (isq_nonneg_af x.im)
  rw [iadd_zero] at h
  exact h

/-- Complex finite sum over ZI. -/
def cFinSum : Nat → (Nat → ZI) → ZI
  | 0, _ => ziZero
  | Nat.succ n, f => ziAdd (cFinSum n f) (f n)

theorem cFinSum_ext (n : Nat) (f g : Nat → ZI) (h : ∀ i, i < n → f i = g i) :
    cFinSum n f = cFinSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cFinSum_zero (n : Nat) : cFinSum n (fun _ => ziZero) = ziZero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih, ziAdd_zero]

theorem cFinSum_add (n : Nat) (f g : Nat → ZI) :
    cFinSum n (fun i => ziAdd (f i) (g i)) = ziAdd (cFinSum n f) (cFinSum n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih]
    apply zi_ext
    · exact iadd_four_swap _ _ _ _
    · exact iadd_four_swap _ _ _ _

theorem cFinSum_neg (n : Nat) (f : Nat → ZI) :
    cFinSum n (fun i => ziNeg (f i)) = ziNeg (cFinSum n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih, ziNeg_add]

theorem cFinSum_sub (n : Nat) (f g : Nat → ZI) :
    cFinSum n (fun i => ziSub (f i) (g i)) = ziSub (cFinSum n f) (cFinSum n g) := by
  have h1 : cFinSum n (fun i => ziSub (f i) (g i)) = cFinSum n (fun i => ziAdd (f i) (ziNeg (g i))) :=
    cFinSum_ext n _ _ (fun i _ => ziSub_eq_add_neg (f i) (g i))
  rw [h1, cFinSum_add, cFinSum_neg, ← ziSub_eq_add_neg]

theorem cFinSum_conj (n : Nat) (f : Nat → ZI) :
    ziConj (cFinSum n f) = cFinSum n (fun i => ziConj (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ziConj_add, ih]

theorem cFinSum_scale_left (n : Nat) (c : ZI) (f : Nat → ZI) :
    ziMul c (cFinSum n f) = cFinSum n (fun i => ziMul c (f i)) := by
  induction n with
  | zero => exact ziMul_zero c
  | succ k ih =>
    unfold cFinSum
    rw [ziMul_add, ih]

theorem cFinSum_scale_right (n : Nat) (c : ZI) (f : Nat → ZI) :
    ziMul (cFinSum n f) c = cFinSum n (fun i => ziMul (f i) c) := by
  induction n with
  | zero => exact ziZero_mul c
  | succ k ih =>
    unfold cFinSum
    rw [ziAdd_mul, ih]

theorem cFinSum_swap (m n : Nat) (f : Nat → Nat → ZI) :
    cFinSum m (fun i => cFinSum n (fun j => f i j)) =
    cFinSum n (fun j => cFinSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (cFinSum_zero n).symm
  | succ k ih =>
    show ziAdd (cFinSum k (fun i => cFinSum n (fun j => f i j))) (cFinSum n (fun j => f k j)) =
         cFinSum n (fun j => ziAdd (cFinSum k (fun i => f i j)) (f k j))
    rw [ih, ← cFinSum_add]

theorem cFinSum_delta (n k : Nat) (f : Nat → ZI) (hk : k < n) :
    cFinSum n (fun i => if Nat.beq i k then f i else ziZero) = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    show ziAdd (cFinSum m (fun i => if Nat.beq i k then f i else ziZero))
               (if Nat.beq m k then f m else ziZero) = f k
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      rw [heq, nat_beq_self_af]
      have h0 : cFinSum m (fun i => if Nat.beq i m then f i else ziZero) = ziZero := by
        have h1 : cFinSum m (fun i => if Nat.beq i m then f i else ziZero) =
            cFinSum m (fun _ => ziZero) :=
          cFinSum_ext m _ _ (fun i hi => by rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hi)]; rfl)
        rw [h1, cFinSum_zero]
      rw [h0]
      change ziAdd ziZero (f m) = f m
      exact ziZero_add (f m)
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_gt hlt), ih hlt]
      change ziAdd (f k) ziZero = f k
      exact ziAdd_zero (f k)

abbrev CVec := Nat → ZI
abbrev CMat := Nat → Nat → ZI

def cEye : CMat := fun i j => if Nat.beq i j then ziOne else ziZero
def cZeroMat : CMat := fun _ _ => ziZero
def cMatAdd (A B : CMat) : CMat := fun i j => ziAdd (A i j) (B i j)
def cMatSub (A B : CMat) : CMat := fun i j => ziSub (A i j) (B i j)
def cMatNeg (A : CMat) : CMat := fun i j => ziNeg (A i j)
def cMatScale (c : ZI) (A : CMat) : CMat := fun i j => ziMul c (A i j)
def cMatT (A : CMat) : CMat := fun i j => A j i
def cMatH (A : CMat) : CMat := fun i j => ziConj (A j i)
def cMatMul (d : Nat) (A B : CMat) : CMat :=
  fun i j => cFinSum d (fun k => ziMul (A i k) (B k j))
def cMatVec (d : Nat) (A : CMat) (x : CVec) : CVec :=
  fun i => cFinSum d (fun j => ziMul (A i j) (x j))
def cInner (d : Nat) (x y : CVec) : ZI :=
  cFinSum d (fun i => ziMul (ziConj (x i)) (y i))

theorem cMatMul_ext_left (d : Nat) (A A' B : CMat)
    (h : ∀ i k, i < d → k < d → A i k = A' i k) (i j : Nat) (hi : i < d) :
    cMatMul d A B i j = cMatMul d A' B i j := by
  unfold cMatMul
  exact cFinSum_ext d _ _ (fun k hk => congrArg (fun t => ziMul t (B k j)) (h i k hi hk))

theorem cMatMul_ext_right (d : Nat) (A B B' : CMat)
    (h : ∀ k j, k < d → j < d → B k j = B' k j) (i j : Nat) (hj : j < d) :
    cMatMul d A B i j = cMatMul d A B' i j := by
  unfold cMatMul
  exact cFinSum_ext d _ _ (fun k hk => congrArg (fun t => ziMul (A i k) t) (h k j hk hj))

theorem cMatMul_assoc (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d (cMatMul d A B) C i j = cMatMul d A (cMatMul d B C) i j := by
  unfold cMatMul
  have hL : cFinSum d (fun k => ziMul (cFinSum d (fun m => ziMul (A i m) (B m k))) (C k j)) =
      cFinSum d (fun k => cFinSum d (fun m => ziMul (ziMul (A i m) (B m k)) (C k j))) :=
    cFinSum_ext d _ _ (fun k _ => cFinSum_scale_right d (C k j) (fun m => ziMul (A i m) (B m k)))
  have hR : cFinSum d (fun m => ziMul (A i m) (cFinSum d (fun k => ziMul (B m k) (C k j)))) =
      cFinSum d (fun m => cFinSum d (fun k => ziMul (A i m) (ziMul (B m k) (C k j)))) :=
    cFinSum_ext d _ _ (fun m _ => cFinSum_scale_left d (A i m) (fun k => ziMul (B m k) (C k j)))
  rw [hL, hR, cFinSum_swap]
  apply cFinSum_ext
  intro m _
  apply cFinSum_ext
  intro k _
  exact ziMul_assoc (A i m) (B m k) (C k j)

theorem cMatMul_add_left (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d (cMatAdd A B) C i j = cMatAdd (cMatMul d A C) (cMatMul d B C) i j := by
  unfold cMatMul cMatAdd
  rw [← cFinSum_add]
  exact cFinSum_ext d _ _ (fun k _ => ziAdd_mul (A i k) (B i k) (C k j))

theorem cMatMul_add_right (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d A (cMatAdd B C) i j = cMatAdd (cMatMul d A B) (cMatMul d A C) i j := by
  unfold cMatMul cMatAdd
  rw [← cFinSum_add]
  exact cFinSum_ext d _ _ (fun k _ => ziMul_add (A i k) (B k j) (C k j))

theorem cMatMul_sub_left (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d (cMatSub A B) C i j = cMatSub (cMatMul d A C) (cMatMul d B C) i j := by
  unfold cMatMul cMatSub
  rw [← cFinSum_sub]
  apply cFinSum_ext
  intro k _
  rw [ziSub_eq_add_neg, ziAdd_mul, ziNeg_mul, ← ziSub_eq_add_neg]

theorem cMatMul_sub_right (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d A (cMatSub B C) i j = cMatSub (cMatMul d A B) (cMatMul d A C) i j := by
  unfold cMatMul cMatSub
  rw [← cFinSum_sub]
  apply cFinSum_ext
  intro k _
  rw [ziSub_eq_add_neg, ziMul_add, ziMul_neg, ← ziSub_eq_add_neg]

theorem cMatMul_eye_left (d : Nat) (A : CMat) (i j : Nat) (hi : i < d) :
    cMatMul d cEye A i j = A i j := by
  unfold cMatMul cEye
  have h1 : cFinSum d (fun k => ziMul (if Nat.beq i k then ziOne else ziZero) (A k j)) =
      cFinSum d (fun k => if Nat.beq k i then A k j else ziZero) := by
    apply cFinSum_ext
    intro k _
    cases hbi : Nat.beq i k with
    | true =>
      have heq := nat_beq_true_eq_af hbi
      rw [heq, nat_beq_self_af]
      change ziMul ziOne (A k j) = A k j
      exact ziOne_mul (A k j)
    | false =>
      have hne : k ≠ i := fun heq => by rw [heq, nat_beq_self_af] at hbi; exact Bool.noConfusion hbi
      rw [nat_beq_false_of_ne_af hne]
      change ziMul ziZero (A k j) = ziZero
      exact ziZero_mul (A k j)
  rw [h1, cFinSum_delta d i (fun k => A k j) hi]

theorem cMatMul_eye_right (d : Nat) (A : CMat) (i j : Nat) (hj : j < d) :
    cMatMul d A cEye i j = A i j := by
  unfold cMatMul cEye
  have h1 : cFinSum d (fun k => ziMul (A i k) (if Nat.beq k j then ziOne else ziZero)) =
      cFinSum d (fun k => if Nat.beq k j then A i k else ziZero) := by
    apply cFinSum_ext
    intro k _
    cases hbk : Nat.beq k j with
    | true =>
      change ziMul (A i k) ziOne = A i k
      exact ziMul_one (A i k)
    | false =>
      change ziMul (A i k) ziZero = ziZero
      exact ziMul_zero (A i k)
  rw [h1, cFinSum_delta d j (fun k => A i k) hj]

theorem cMatH_mul (d : Nat) (A B : CMat) (i j : Nat) :
    cMatH (cMatMul d A B) i j = cMatMul d (cMatH B) (cMatH A) i j := by
  unfold cMatH cMatMul
  rw [cFinSum_conj]
  apply cFinSum_ext
  intro k _
  rw [ziConj_mul, ziMul_comm]

theorem cMatT_mul (d : Nat) (A B : CMat) (i j : Nat) :
    cMatT (cMatMul d A B) i j = cMatMul d (cMatT B) (cMatT A) i j := by
  unfold cMatT cMatMul
  apply cFinSum_ext
  intro k _
  exact ziMul_comm (A j k) (B k i)

theorem cMatH_eye (i j : Nat) : cMatH cEye i j = cEye i j := by
  unfold cMatH cEye
  cases hji : Nat.beq j i with
  | true =>
    have heq := nat_beq_true_eq_af hji
    rw [heq, nat_beq_self_af]
    rfl
  | false =>
    have hne : i ≠ j := fun heq => by rw [heq, nat_beq_self_af] at hji; exact Bool.noConfusion hji
    rw [nat_beq_false_of_ne_af hne]
    rfl

theorem cInner_matVec_adjoint (d : Nat) (A : CMat) (x y : CVec) :
    cInner d x (cMatVec d A y) = cInner d (cMatVec d (cMatH A) x) y := by
  unfold cInner cMatVec cMatH
  have hL : cFinSum d (fun i => ziMul (ziConj (x i)) (cFinSum d (fun j => ziMul (A i j) (y j)))) =
      cFinSum d (fun i => cFinSum d (fun j => ziMul (ziConj (x i)) (ziMul (A i j) (y j)))) :=
    cFinSum_ext d _ _ (fun i _ => cFinSum_scale_left d (ziConj (x i)) (fun j => ziMul (A i j) (y j)))
  have hR : cFinSum d (fun j => ziMul (ziConj (cFinSum d (fun i => ziMul (ziConj (A i j)) (x i)))) (y j)) =
      cFinSum d (fun j => cFinSum d (fun i => ziMul (ziMul (A i j) (ziConj (x i))) (y j))) := by
    apply cFinSum_ext
    intro j _
    rw [cFinSum_conj, cFinSum_scale_right]
    apply cFinSum_ext
    intro i _
    rw [ziConj_mul, ziConj_invol]
  rw [hL, hR, cFinSum_swap]
  apply cFinSum_ext
  intro j _
  apply cFinSum_ext
  intro i _
  rw [← ziMul_assoc, ziMul_comm (ziConj (x i)) (A i j)]

theorem cMatVec_mul_assoc (d : Nat) (A B : CMat) (x : CVec) (i : Nat) :
    cMatVec d (cMatMul d A B) x i = cMatVec d A (cMatVec d B x) i := by
  unfold cMatVec cMatMul
  have hL : cFinSum d (fun j => ziMul (cFinSum d (fun k => ziMul (A i k) (B k j))) (x j)) =
      cFinSum d (fun j => cFinSum d (fun k => ziMul (ziMul (A i k) (B k j)) (x j))) :=
    cFinSum_ext d _ _ (fun j _ => cFinSum_scale_right d (x j) (fun k => ziMul (A i k) (B k j)))
  have hR : cFinSum d (fun k => ziMul (A i k) (cFinSum d (fun j => ziMul (B k j) (x j)))) =
      cFinSum d (fun k => cFinSum d (fun j => ziMul (A i k) (ziMul (B k j) (x j)))) :=
    cFinSum_ext d _ _ (fun k _ => cFinSum_scale_left d (A i k) (fun j => ziMul (B k j) (x j)))
  rw [hL, hR, cFinSum_swap]
  apply cFinSum_ext
  intro k _
  apply cFinSum_ext
  intro j _
  exact ziMul_assoc (A i k) (B k j) (x j)


/-! =========================================================================
    SECTION 3: ARBITRARY-DIMENSION MATRIX CAYLEY TRANSFORM & COMPLEX SCHUR
    COMPLEMENT PASSIVITY / UNITARITY / RECIPROCITY THEOREMS
    ========================================================================= -/

/-- Exact core quadratic Cayley identity in arbitrary dimension d:
    (I + Y^H)(I + Y) - (I - Y^H)(I - Y) = 2(Y + Y^H). -/
theorem cayley_core_hermitian_identity (d : Nat) (Y : CMat) (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatSub
      (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y))
      (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) i j =
    cMatScale ziTwo (cMatAdd Y (cMatH Y)) i j := by
  change ziSub
    (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y) i j)
    (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y) i j) =
    ziMul ziTwo (ziAdd (Y i j) (cMatH Y i j))
  rw [cMatMul_add_left, cMatMul_sub_left]
  change ziSub
    (ziAdd (cMatMul d cEye (cMatAdd cEye Y) i j) (cMatMul d (cMatH Y) (cMatAdd cEye Y) i j))
    (ziSub (cMatMul d cEye (cMatSub cEye Y) i j) (cMatMul d (cMatH Y) (cMatSub cEye Y) i j)) =
    ziMul ziTwo (ziAdd (Y i j) (cMatH Y i j))
  rw [cMatMul_add_right, cMatMul_add_right, cMatMul_sub_right, cMatMul_sub_right]
  change ziSub
    (ziAdd (ziAdd (cMatMul d cEye cEye i j) (cMatMul d cEye Y i j))
           (ziAdd (cMatMul d (cMatH Y) cEye i j) (cMatMul d (cMatH Y) Y i j)))
    (ziSub (ziSub (cMatMul d cEye cEye i j) (cMatMul d cEye Y i j))
           (ziSub (cMatMul d (cMatH Y) cEye i j) (cMatMul d (cMatH Y) Y i j))) =
    ziMul ziTwo (ziAdd (Y i j) (cMatH Y i j))
  rw [cMatMul_eye_left d cEye i j hi, cMatMul_eye_left d Y i j hi, cMatMul_eye_right d (cMatH Y) i j hj, ziTwo_mul]
  apply zi_ext
  · exact cert_poly_eq 4
      (mkEnv [(cEye i j).re, (Y i j).re, (cMatH Y i j).re, (cMatMul d (cMatH Y) Y i j).re])
      (PExpr.sub
        (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 2) (PExpr.var 3)))
        (PExpr.sub (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 2) (PExpr.var 3))))
      (PExpr.add (PExpr.add (PExpr.var 1) (PExpr.var 2)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl
  · exact cert_poly_eq 4
      (mkEnv [(cEye i j).im, (Y i j).im, (cMatH Y i j).im, (cMatMul d (cMatH Y) Y i j).im])
      (PExpr.sub
        (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 2) (PExpr.var 3)))
        (PExpr.sub (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 2) (PExpr.var 3))))
      (PExpr.add (PExpr.add (PExpr.var 1) (PExpr.var 2)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl

/-- Arbitrary-dimension impedance-admittance Cayley commutation:
    when Y*Z = I, (I + Y)(Z - I) == (I - Y)(Z + I). -/
theorem cayley_impedance_admittance_bridge (d : Nat) (Y Z : CMat)
    (hYZ : ∀ i j, i < d → j < d → cMatMul d Y Z i j = cEye i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatMul d (cMatAdd cEye Y) (cMatSub Z cEye) i j =
      cMatMul d (cMatSub cEye Y) (cMatAdd Z cEye) i j := by
  rw [cMatMul_add_left, cMatMul_sub_left]
  change ziAdd (cMatMul d cEye (cMatSub Z cEye) i j) (cMatMul d Y (cMatSub Z cEye) i j) =
         ziSub (cMatMul d cEye (cMatAdd Z cEye) i j) (cMatMul d Y (cMatAdd Z cEye) i j)
  rw [cMatMul_sub_right, cMatMul_sub_right, cMatMul_add_right, cMatMul_add_right]
  change ziAdd (ziSub (cMatMul d cEye Z i j) (cMatMul d cEye cEye i j))
               (ziSub (cMatMul d Y Z i j) (cMatMul d Y cEye i j)) =
         ziSub (ziAdd (cMatMul d cEye Z i j) (cMatMul d cEye cEye i j))
               (ziAdd (cMatMul d Y Z i j) (cMatMul d Y cEye i j))
  rw [cMatMul_eye_left d Z i j hi, cMatMul_eye_left d cEye i j hi, cMatMul_eye_right d Y i j hj, hYZ i j hi hj]
  apply zi_ext
  · exact cert_poly_eq 3 (mkEnv [(Z i j).re, (cEye i j).re, (Y i j).re])
      (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
      (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl
  · exact cert_poly_eq 3 (mkEnv [(Z i j).im, (cEye i j).im, (Y i j).im])
      (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
      (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl

/-- Left/right Cayley commutation in arbitrary dimension d:
    when Ainv*(I + Y) = I and (I + Y)*Ainv = I, Ainv*(I - Y) == (I - Y)*Ainv. -/
theorem cayley_left_right_comm (d : Nat) (Y Ainv : CMat)
    (hInvL : ∀ i j, i < d → j < d → cMatMul d Ainv (cMatAdd cEye Y) i j = cEye i j)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatMul d Ainv (cMatSub cEye Y) i j = cMatMul d (cMatSub cEye Y) Ainv i j := by
  have hsplit : ∀ r c, r < d → c < d → cMatSub cEye Y r c = cMatSub (cMatScale ziTwo cEye) (cMatAdd cEye Y) r c := by
    intro r c _ _
    change ziSub (cEye r c) (Y r c) = ziSub (ziMul ziTwo (cEye r c)) (ziAdd (cEye r c) (Y r c))
    rw [ziTwo_mul]
    apply zi_ext
    · exact cert_poly_eq 2 (mkEnv [(cEye r c).re, (Y r c).re])
        (PExpr.sub (PExpr.var 0) (PExpr.var 1))
        (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.var 0) (PExpr.var 1)))
        rfl rfl
    · exact cert_poly_eq 2 (mkEnv [(cEye r c).im, (Y r c).im])
        (PExpr.sub (PExpr.var 0) (PExpr.var 1))
        (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.var 0) (PExpr.var 1)))
        rfl rfl
  have hL : cMatMul d Ainv (cMatSub cEye Y) i j = cMatSub (cMatScale ziTwo Ainv) cEye i j := by
    rw [cMatMul_ext_right d Ainv _ _ hsplit i j hj, cMatMul_sub_right]
    change ziSub (cMatMul d Ainv (cMatScale ziTwo cEye) i j) (cMatMul d Ainv (cMatAdd cEye Y) i j) =
           ziSub (cMatScale ziTwo Ainv i j) (cEye i j)
    rw [hInvL i j hi hj]
    have hsc : cMatMul d Ainv (cMatScale ziTwo cEye) i j = cMatScale ziTwo Ainv i j := by
      unfold cMatMul cMatScale
      have h2 : cFinSum d (fun k => ziMul (Ainv i k) (ziMul ziTwo (cEye k j))) =
          cFinSum d (fun k => ziMul ziTwo (ziMul (Ainv i k) (cEye k j))) :=
        cFinSum_ext d _ _ (fun k _ => by rw [← ziMul_assoc, ziMul_comm (Ainv i k) ziTwo, ziMul_assoc])
      rw [h2, ← cFinSum_scale_left]
      exact congrArg (fun t => ziMul ziTwo t) (cMatMul_eye_right d Ainv i j hj)
    rw [hsc]
  have hR : cMatMul d (cMatSub cEye Y) Ainv i j = cMatSub (cMatScale ziTwo Ainv) cEye i j := by
    rw [cMatMul_ext_left d _ _ Ainv hsplit i j hi, cMatMul_sub_left]
    change ziSub (cMatMul d (cMatScale ziTwo cEye) Ainv i j) (cMatMul d (cMatAdd cEye Y) Ainv i j) =
           ziSub (cMatScale ziTwo Ainv i j) (cEye i j)
    rw [hInvR i j hi hj]
    have hsc : cMatMul d (cMatScale ziTwo cEye) Ainv i j = cMatScale ziTwo Ainv i j := by
      unfold cMatMul cMatScale
      have h2 : cFinSum d (fun k => ziMul (ziMul ziTwo (cEye i k)) (Ainv k j)) =
          cFinSum d (fun k => ziMul ziTwo (ziMul (cEye i k) (Ainv k j))) :=
        cFinSum_ext d _ _ (fun k _ => ziMul_assoc ziTwo (cEye i k) (Ainv k j))
      rw [h2, ← cFinSum_scale_left]
      exact congrArg (fun t => ziMul ziTwo t) (cMatMul_eye_left d Ainv i j hi)
    rw [hsc]
  rw [hL, hR]

theorem cMatH_add (A B : CMat) (i j : Nat) :
    cMatH (cMatAdd A B) i j = cMatAdd (cMatH A) (cMatH B) i j :=
  ziConj_add (A j i) (B j i)

theorem cMatH_sub (A B : CMat) (i j : Nat) :
    cMatH (cMatSub A B) i j = cMatSub (cMatH A) (cMatH B) i j :=
  ziConj_sub (A j i) (B j i)

/-- Universal arbitrary-dimension Cayley Unitarity Defect Identity:
    if (I + Y) * Ainv = I and S = (I - Y) * Ainv, then
    I - S^H S = 2 * Ainv^H * (Y + Y^H) * Ainv. -/
theorem cayley_unitarity_defect_identity (d : Nat) (Y Ainv : CMat)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatSub cEye (cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv)) i j =
      cMatMul d (cMatH Ainv) (cMatMul d (cMatScale ziTwo (cMatAdd Y (cMatH Y))) Ainv) i j := by
  have h1 : cMatMul d (cMatH Ainv) (cMatMul d (cMatScale ziTwo (cMatAdd Y (cMatH Y))) Ainv) i j =
      cMatSub
        (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv))
        (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv)) i j := by
    have hcore : ∀ r c, r < d → c < d →
        cMatMul d (cMatScale ziTwo (cMatAdd Y (cMatH Y))) Ainv r c =
        cMatSub
          (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv)
          (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv) r c := by
      intro r c hr _
      rw [← cMatMul_sub_left]
      exact cMatMul_ext_left d _ _ Ainv (fun a b ha hb => (cayley_core_hermitian_identity d Y a b ha hb).symm) r c hr
    rw [cMatMul_ext_right d (cMatH Ainv) _ _ hcore i j hj, cMatMul_sub_right]
  rw [h1]
  have hFirst : cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv) i j = cEye i j := by
    have hR : ∀ a b, a < d → b < d →
        cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv a b =
        cMatAdd cEye (cMatH Y) a b := by
      intro a b _ hb
      rw [cMatMul_assoc]
      rw [cMatMul_ext_right d (cMatAdd cEye (cMatH Y)) (cMatMul d (cMatAdd cEye Y) Ainv) cEye hInvR a b hb]
      exact cMatMul_eye_right d (cMatAdd cEye (cMatH Y)) a b hb
    rw [cMatMul_ext_right d (cMatH Ainv) _ _ hR i j hj]
    have hH : cMatMul d (cMatH Ainv) (cMatAdd cEye (cMatH Y)) i j =
        cMatH (cMatMul d (cMatAdd cEye Y) Ainv) i j := by
      rw [cMatH_mul]
      apply cMatMul_ext_right d (cMatH Ainv) _ _ (fun a b _ _ => by
        rw [cMatH_add]; unfold cMatAdd; rw [cMatH_eye]) i j hj
    rw [hH]
    unfold cMatH
    rw [hInvR j i hj hi]
    exact cMatH_eye i j
  have hSecond : cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv) i j =
      cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv) i j := by
    have hR : ∀ a b, a < d → b < d →
        cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv a b =
        cMatMul d (cMatSub cEye (cMatH Y)) (cMatMul d (cMatSub cEye Y) Ainv) a b :=
      fun a b _ _ => cMatMul_assoc d _ _ _ a b
    rw [cMatMul_ext_right d (cMatH Ainv) _ _ hR i j hj]
    rw [← cMatMul_assoc]
    apply cMatMul_ext_left d _ _ (cMatMul d (cMatSub cEye Y) Ainv) (fun a b _ _ => by
      rw [cMatH_mul]
      exact cMatMul_ext_right d (cMatH Ainv) _ _ (fun r c _ _ => by rw [cMatH_sub]; unfold cMatSub; rw [cMatH_eye]) a b (by exact ‹_›)) i j hi
  change ziSub (cEye i j)
      (cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv) i j) =
    ziSub
      (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv) i j)
      (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv) i j)
  rw [hFirst, hSecond]

/-- Lossless anti-Hermitian admittance (Y + Y^H = 0) implies exact unitary Cayley S^H S = I in arbitrary d. -/
theorem cayley_lossless_unitary (d : Nat) (Y Ainv : CMat)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (hLossless : ∀ i j, i < d → j < d → cMatAdd Y (cMatH Y) i j = ziZero)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatSub cEye (cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv)) i j = ziZero := by
  rw [cayley_unitarity_defect_identity d Y Ainv hInvR i j hi hj]
  unfold cMatMul cMatScale
  have h1 : cFinSum d (fun k => ziMul (cMatH Ainv i k)
      (cFinSum d (fun m => ziMul (ziMul ziTwo (cMatAdd Y (cMatH Y) k m)) (Ainv m j)))) =
      cFinSum d (fun _ => ziZero) := by
    apply cFinSum_ext
    intro k hk
    have hinner : cFinSum d (fun m => ziMul (ziMul ziTwo (cMatAdd Y (cMatH Y) k m)) (Ainv m j)) =
        cFinSum d (fun _ => ziZero) := by
      apply cFinSum_ext
      intro m hm
      rw [hLossless k m hk hm, ziMul_zero, ziZero_mul]
    rw [hinner, cFinSum_zero, ziMul_zero]
  rw [h1, cFinSum_zero]

/-- Reciprocal admittance (Y = Y^T, Ainv = Ainv^T) implies reciprocal scattering S = S^T in arbitrary d. -/
theorem cayley_reciprocal_symmetric (d : Nat) (Y Ainv : CMat)
    (hInvL : ∀ i j, i < d → j < d → cMatMul d Ainv (cMatAdd cEye Y) i j = cEye i j)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (hYT : ∀ i j, i < d → j < d → cMatT Y i j = Y i j)
    (hAT : ∀ i j, i < d → j < d → cMatT Ainv i j = Ainv i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatT (cMatMul d (cMatSub cEye Y) Ainv) i j = cMatMul d (cMatSub cEye Y) Ainv i j := by
  rw [cMatT_mul]
  have hT_sub : ∀ a b, a < d → b < d → cMatT (cMatSub cEye Y) a b = cMatSub cEye Y a b := by
    intro a b ha hb
    unfold cMatT cMatSub cEye
    rw [show Y b a = cMatT Y a b from rfl, hYT a b ha hb]
    cases hba : Nat.beq b a with
    | true =>
      have heq := nat_beq_true_eq_af hba
      rw [heq, nat_beq_self_af]
    | false =>
      have hne : a ≠ b := fun heq => by rw [heq, nat_beq_self_af] at hba; exact Bool.noConfusion hba
      rw [nat_beq_false_of_ne_af hne]
  rw [cMatMul_ext_left d (cMatT Ainv) Ainv (cMatT (cMatSub cEye Y)) hAT i j hi]
  rw [cMatMul_ext_right d Ainv (cMatT (cMatSub cEye Y)) (cMatSub cEye Y) hT_sub i j hj]
  exact cayley_left_right_comm d Y Ainv hInvL hInvR i j hi hj

/-- Complex Schur complement preserves reciprocity (Y_eff = Y_eff^T) in arbitrary block dimensions. -/
theorem schur_preserves_reciprocity (q : Nat) (Ypp Ypi Yip YiiInv : CMat)
    (hPP : ∀ i j, cMatT Ypp i j = Ypp i j)
    (hPI : ∀ i k, cMatT Ypi k i = Yip k i)
    (hIP : ∀ k j, cMatT Yip j k = Ypi j k)
    (hII : ∀ k m, k < q → m < q → cMatT YiiInv k m = YiiInv k m)
    (i j : Nat) :
    cMatT (cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip))) i j =
      cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j := by
  unfold cMatT cMatSub
  rw [show Ypp j i = cMatT Ypp i j from rfl, hPP i j]
  apply congrArg (fun t => ziSub (Ypp i j) t)
  show cMatT (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j = cMatMul q Ypi (cMatMul q YiiInv Yip) i j
  rw [cMatT_mul]
  have hM : cMatMul q (cMatT (cMatMul q YiiInv Yip)) (cMatT Ypi) i j =
      cMatMul q (cMatMul q (cMatT Yip) (cMatT YiiInv)) (cMatT Ypi) i j := by
    unfold cMatMul
    exact cFinSum_ext q _ _ (fun k _ => congrArg (fun t => ziMul t (cMatT Ypi k j)) (cMatT_mul q YiiInv Yip i k))
  rw [hM, cMatMul_assoc]
  unfold cMatMul
  apply cFinSum_ext
  intro k hk
  rw [hIP k i]
  apply congrArg (fun t => ziMul (Ypi i k) t)
  apply cFinSum_ext
  intro m hm
  rw [hII k m hk hm, hPI j m]

/-- Complex Schur complement preserves lossless anti-Hermiticity (Y_eff + Y_eff^H = 0). -/
theorem schur_preserves_lossless (q : Nat) (Ypp Ypi Yip YiiInv : CMat)
    (hPP : ∀ i j, cMatH Ypp i j = cMatNeg Ypp i j)
    (hPI : ∀ k i, cMatH Ypi k i = cMatNeg Yip k i)
    (hIP : ∀ i k, cMatH Yip i k = cMatNeg Ypi i k)
    (hII : ∀ k m, k < q → m < q → cMatH YiiInv k m = cMatNeg YiiInv k m)
    (i j : Nat) :
    cMatH (cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip))) i j =
      cMatNeg (cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip))) i j := by
  rw [cMatH_sub]
  change ziSub (cMatH Ypp i j) (cMatH (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j) =
         ziNeg (ziSub (Ypp i j) (cMatMul q Ypi (cMatMul q YiiInv Yip) i j))
  rw [hPP i j]
  have hterm : cMatH (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j =
      cMatNeg (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j := by
    rw [cMatH_mul]
    have hM : cMatMul q (cMatH (cMatMul q YiiInv Yip)) (cMatH Ypi) i j =
        cMatMul q (cMatMul q (cMatH Yip) (cMatH YiiInv)) (cMatH Ypi) i j := by
      unfold cMatMul
      exact cFinSum_ext q _ _ (fun k _ => congrArg (fun t => ziMul t (cMatH Ypi k j)) (cMatH_mul q YiiInv Yip i k))
    rw [hM, cMatMul_assoc]
    unfold cMatMul cMatNeg
    rw [← cFinSum_neg]
    apply cFinSum_ext
    intro k hk
    rw [hIP i k]
    unfold cMatNeg
    rw [ziNeg_mul]
    apply congrArg ziNeg
    apply congrArg (fun t => ziMul (Ypi i k) t)
    apply cFinSum_ext
    intro m hm
    rw [hII k m hk hm, hPI m j]
    unfold cMatNeg
    rw [ziNeg_mul, ziMul_neg, ziNeg_neg]
  rw [hterm]
  unfold cMatNeg
  rw [ziSub_eq_add_neg, ziSub_eq_add_neg, ziNeg_add]

/-- Scalar 1-port complex Cayley defect: |(1+g)+ib|^2 - |(1-g)-ib|^2 == 4*g!
    Lossless (g=0) iff |S|^2 = 1; passive (g>0) iff |S|^2 < 1. -/
theorem scalar_cayley_unitarity_defect (g b : Int) :
    ziNormSq { re := 1 + g, im := b } - ziNormSq { re := 1 - g, im := -b } = 4 * g := by
  unfold ziNormSq
  exact cert_poly_eq 2 (mkEnv [g, b])
    (PExpr.sub
      (PExpr.add (PExpr.mul (PExpr.add (PExpr.lit 1) (PExpr.var 0)) (PExpr.add (PExpr.lit 1) (PExpr.var 0)))
        (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.add (PExpr.mul (PExpr.sub (PExpr.lit 1) (PExpr.var 0)) (PExpr.sub (PExpr.lit 1) (PExpr.var 0)))
        (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.neg (PExpr.var 1)))))
    (PExpr.mul (PExpr.lit 4) (PExpr.var 0))
    rfl rfl

theorem scalar_cayley_unitary_iff_lossless (g b : Int) :
    ziNormSq { re := 1 + g, im := b } = ziNormSq { re := 1 - g, im := -b } ↔ g = 0 := by
  constructor
  · intro h
    have hsub : 4 * g = 0 := by
      rw [← scalar_cayley_unitarity_defect g b, h, isub_self]
    cases g with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hpos : (1 : Int) ≤ 4 * Int.ofNat (k' + 1) :=
          int_mul_pos_of_pos ((izdiff_le_iff_nonneg 1 4).2 ⟨3, rfl⟩)
            ((izdiff_le_iff_nonneg 1 (Int.ofNat (k' + 1))).2 ⟨k', by rw [Nat.add_comm k' 1]; rfl⟩)
        rw [hsub] at hpos
        rcases (izdiff_le_iff_nonneg 1 0).1 hpos with ⟨m, hm⟩
        have hm' : Int.ofNat 0 = Int.ofNat (1 + m) := hm
        have hn : 0 = 1 + m := Int.ofNat.inj hm'
        rw [Nat.add_comm 1 m] at hn
        exact False.elim (Nat.noConfusion hn)
    | negSucc k =>
      have hpos : (1 : Int) ≤ 4 * Int.ofNat (k + 1) :=
        int_mul_pos_of_pos ((izdiff_le_iff_nonneg 1 4).2 ⟨3, rfl⟩)
          ((izdiff_le_iff_nonneg 1 (Int.ofNat (k + 1))).2 ⟨k, by rw [Nat.add_comm k 1]; rfl⟩)
      have hneg : -(4 * Int.negSucc k) = 4 * Int.ofNat (k + 1) := by
        rw [← imul_neg]
        rfl
      rw [hsub] at hneg
      have hz : 4 * Int.ofNat (k + 1) = 0 := hneg.symm
      rw [hz] at hpos
      rcases (izdiff_le_iff_nonneg 1 0).1 hpos with ⟨m, hm⟩
      have hm' : Int.ofNat 0 = Int.ofNat (1 + m) := hm
      have hn : 0 = 1 + m := Int.ofNat.inj hm'
      rw [Nat.add_comm 1 m] at hn
      exact False.elim (Nat.noConfusion hn)
  · intro hg
    rw [hg]
    have hsub := scalar_cayley_unitarity_defect 0 b
    rw [imul_zero] at hsub
    exact isub_eq_zero_iff.1 hsub


/-! =========================================================================
    SECTION 4: EXACT 2-NODE FOSTER REACTANCE RESIDUE SUM RULE & SLOPE BOUND
    ========================================================================= -/

/-- Universal 2x2 Foster adjugate linearity: adj(w1^2 C - L*) - adj(w2^2 C - L*) == (w1^2 - w2^2) adj(C).
    Dividing by det(C)*(w1^2 - w2^2) yields sum_k (-2i) Res_{w_k} Z == C^{-1} for EVERY 2-node LC network! -/
theorem foster_2x2_adj_sum_rule_00 (_c00 _c01 c11 _l00 _l01 l11 w1sq w2sq : Int) :
    (w1sq * c11 - l11) - (w2sq * c11 - l11) = (w1sq - w2sq) * c11 :=
  cert_poly_eq 4 (mkEnv [c11, l11, w1sq, w2sq])
    (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 0)) (PExpr.var 1))
      (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.var 1)))
    (PExpr.mul (PExpr.sub (PExpr.var 2) (PExpr.var 3)) (PExpr.var 0))
    rfl rfl

theorem foster_2x2_adj_sum_rule_01 (c01 l01 w1sq w2sq : Int) :
    (-(w1sq * c01 - l01)) - (-(w2sq * c01 - l01)) = (w1sq - w2sq) * (-c01) :=
  cert_poly_eq 4 (mkEnv [c01, l01, w1sq, w2sq])
    (PExpr.sub (PExpr.neg (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 0)) (PExpr.var 1)))
      (PExpr.neg (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.var 1))))
    (PExpr.mul (PExpr.sub (PExpr.var 2) (PExpr.var 3)) (PExpr.neg (PExpr.var 0)))
    rfl rfl

theorem foster_2x2_adj_sum_rule_11 (c00 l00 w1sq w2sq : Int) :
    (w1sq * c00 - l00) - (w2sq * c00 - l00) = (w1sq - w2sq) * c00 :=
  foster_2x2_adj_sum_rule_00 c00 0 c00 l00 0 l00 w1sq w2sq

/-- Exact coupled 2-node Foster witness C=[[5,-3],[-3,5]], L*=[[17,-15],[-15,17]], poles w1^2=1, w2^2=4. -/
theorem foster_witness_detC_eq_16 : (5 : Int) * 5 - (-3) * (-3) = 16 := rfl

theorem foster_witness_pole1_det_zero :
    (1 * 5 - 17 : Int) * (1 * 5 - 17) - (1 * (-3) - (-15)) * (1 * (-3) - (-15)) = 0 := rfl

theorem foster_witness_pole2_det_zero :
    (4 * 5 - 17 : Int) * (4 * 5 - 17) - (4 * (-3) - (-15)) * (4 * (-3) - (-15)) = 0 := rfl

theorem foster_witness_M1_rank1 : (4 : Int) * 4 - 4 * 4 = 0 := rfl

theorem foster_witness_M2_rank1 : (1 : Int) * 1 - (-1) * (-1) = 0 := rfl

theorem foster_witness_sum_rule_Cinv :
    (4 : Int) + 1 = 5 ∧ (4 : Int) + (-1) = 3 := ⟨rfl, rfl⟩

/-- Foster reactance slope term positivity: for residue r >= 0, r * (w_k^2 + w^2) >= 0 everywhere. -/
theorem foster_reactance_slope_term_nonneg (r wk w : Int) (hr : 0 ≤ r) :
    0 ≤ r * (wk * wk + w * w) := by
  have hsum := iadd_le_iadd_af (isq_nonneg_af wk) (isq_nonneg_af w)
  rw [iadd_zero] at hsum
  exact imul_nonneg_af hr hsum


/-! =========================================================================
    SECTION 5: EXACT 0-PI QUBIT MODE DECOUPLING (det M = 2) &
    CLOSED-FORM FABRICATION-ASYMMETRY LEAKAGE LAW
    ========================================================================= -/

/-- Exact 0-pi coordinate map M = [[1,1,0],[0,1,1],[1,0,1]] has determinant 2. -/
theorem zero_pi_det_M_eq_2 :
    (1 : Int) * (1 * 1 - 1 * 0) - 1 * (0 * 1 - 1 * 1) + 0 * (0 * 0 - 1 * 1) = 2 := rfl

/-- Symbolic (M^T C M) entries for arbitrary (C1, C2, CJ1, CJ2). -/
def zpiCMode (C1 C2 CJ1 CJ2 : Int) (r c : Nat) : Int :=
  let Cn : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => CJ1 + C2
    | 0, 1 => -C2
    | 1, 0 => -C2
    | 1, 1 => C2 + CJ2
    | 1, 2 => -CJ2
    | 2, 1 => -CJ2
    | 2, 2 => CJ2 + C1
    | _, _ => 0
  let M : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1
    | _, _ => 0
  finSum 3 (fun a => M a r * finSum 3 (fun b => Cn a b * M b c))

def zpiLMode (g1 g2 : Int) (r c : Nat) : Int :=
  let Ln : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => g2
    | 0, 2 => -g2
    | 1, 1 => g1
    | 2, 0 => -g2
    | 2, 2 => g2
    | _, _ => 0
  let M : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1
    | _, _ => 0
  finSum 3 (fun a => M a r * finSum 3 (fun b => Ln a b * M b c))

theorem zero_pi_C_mode_00 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 0 0 = C1 + C2 + CJ1 + CJ2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 1)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 0))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 0))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.add (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 3))
    rfl rfl

theorem zero_pi_C_mode_01 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 0 1 = CJ1 - CJ2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 1)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 0)))))
    (PExpr.sub (PExpr.var 2) (PExpr.var 3))
    rfl rfl

theorem zero_pi_C_mode_02 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 0 2 = C1 - C2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 0)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.sub (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_C_mode_11 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 1 1 = CJ1 + CJ2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 1)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 0)))))
    (PExpr.add (PExpr.var 2) (PExpr.var 3))
    rfl rfl

theorem zero_pi_C_mode_12 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 1 2 = 0 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 0)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_C_mode_22 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 2 2 = C1 + C2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 0)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 0)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.add (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_L_mode_00 (g1 g2 : Int) : zpiLMode g1 g2 0 0 = 0 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 0))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 0))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 0))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_L_mode_01 (g1 g2 : Int) : zpiLMode g1 g2 0 1 = 0 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_L_mode_02 (g1 g2 : Int) : zpiLMode g1 g2 0 2 = 0 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_L_mode_11 (g1 g2 : Int) : zpiLMode g1 g2 1 1 = g1 + g2 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))))
    (PExpr.add (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_L_mode_12 (g1 g2 : Int) : zpiLMode g1 g2 1 2 = g1 - g2 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.sub (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_L_mode_22 (g1 g2 : Int) : zpiLMode g1 g2 2 2 = g1 + g2 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 0)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.add (PExpr.var 0) (PExpr.var 1))
    rfl rfl

/-- Exact symmetric 0-pi mode decoupling when C1=C2=C, CJ1=CJ2=CJ, g1=g2=g. -/
theorem zero_pi_symmetric_exact_decoupling (C CJ g : Int) :
    zpiCMode C C CJ CJ 0 1 = 0 ∧ zpiCMode C C CJ CJ 0 2 = 0 ∧ zpiCMode C C CJ CJ 1 2 = 0 ∧
    zpiLMode g g 0 0 = 0 ∧ zpiLMode g g 0 1 = 0 ∧ zpiLMode g g 0 2 = 0 ∧ zpiLMode g g 1 2 = 0 := by
  rw [zero_pi_C_mode_01, zero_pi_C_mode_02, zero_pi_C_mode_12,
      zero_pi_L_mode_00, zero_pi_L_mode_01, zero_pi_L_mode_02, zero_pi_L_mode_12,
      isub_self, isub_self, isub_self]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact determinant of asymmetric 0-pi mode capacitance matrix C_mode (cleared eps = p/q):
    det(q * C_mode) = 8 * C * CJ * (C + CJ) * q * (q^2 - p^2). -/
theorem zero_pi_asym_det_C_mode (C CJ p q : Int) :
    let m00 := 2 * (C + CJ) * q
    let m01 := 2 * CJ * p
    let m02 := 2 * C * p
    let m11 := 2 * CJ * q
    let m22 := 2 * C * q
    m00 * (m11 * m22) - m01 * (m01 * m22) + m02 * (-(m02 * m11)) =
      8 * C * CJ * (C + CJ) * q * (q * q - p * p) := by
  let eC := PExpr.var 0
  let eJ := PExpr.var 1
  let eP := PExpr.var 2
  let eQ := PExpr.var 3
  let m00 := PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.add eC eJ)) eQ
  let m01 := PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eP
  let m02 := PExpr.mul (PExpr.mul (PExpr.lit 2) eC) eP
  let m11 := PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eQ
  let m22 := PExpr.mul (PExpr.mul (PExpr.lit 2) eC) eQ
  exact cert_poly_eq 4 (mkEnv [C, CJ, p, q])
    (PExpr.add
      (PExpr.sub (PExpr.mul m00 (PExpr.mul m11 m22)) (PExpr.mul m01 (PExpr.mul m01 m22)))
      (PExpr.mul m02 (PExpr.neg (PExpr.mul m02 m11))))
    (PExpr.mul
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 8) eC) eJ) (PExpr.add eC eJ)) eQ)
      (PExpr.sub (PExpr.mul eQ eQ) (PExpr.mul eP eP)))
    rfl rfl

/-- Exact factored cofactors of asymmetric 0-pi mode capacitance matrix C_mode. -/
theorem zero_pi_cof00_factor (C CJ q : Int) :
    (2 * CJ * q) * (2 * C * q) = 4 * C * CJ * (q * q) :=
  cert_poly_eq 3 (mkEnv [C, CJ, q])
    (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.var 2))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 2)))
    (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.var 0)) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
    rfl rfl

theorem zero_pi_cof02_factor (C CJ p q : Int) :
    -((2 * CJ * q) * (2 * C * p)) = -(4 * C * CJ * p * q) :=
  cert_poly_eq 4 (mkEnv [C, CJ, p, q])
    (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.var 3))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 2))))
    (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.var 0)) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 3)))
    rfl rfl

theorem zero_pi_cof22_factor (C CJ p q : Int) :
    (2 * (C + CJ) * q) * (2 * CJ * q) - (2 * CJ * p) * (2 * CJ * p) =
      4 * CJ * (C * (q * q) + CJ * (q * q - p * p)) := by
  let eC := PExpr.var 0
  let eJ := PExpr.var 1
  let eP := PExpr.var 2
  let eQ := PExpr.var 3
  exact cert_poly_eq 4 (mkEnv [C, CJ, p, q])
    (PExpr.sub
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.add eC eJ)) eQ) (PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eQ))
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eP) (PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eP)))
    (PExpr.mul (PExpr.mul (PExpr.lit 4) eJ)
      (PExpr.add (PExpr.mul eC (PExpr.mul eQ eQ)) (PExpr.mul eJ (PExpr.sub (PExpr.mul eQ eQ) (PExpr.mul eP eP)))))
    rfl rfl

/-- Exact closed-form 0-pi kinetic leakage k_{theta,zeta}^2 == C*eps^2 / (C + CJ*(1 - eps^2))
    proved symbolically over Int (cleared eps = p/q)! -/
theorem zero_pi_k_tz_sq_closed_form (C CJ p q : Int) :
    let m00 := 2 * (C + CJ) * q
    let m01 := 2 * CJ * p
    let m02 := 2 * C * p
    let m11 := 2 * CJ * q
    let m22 := 2 * C * q
    let cof00 := m11 * m22
    let cof02 := -(m11 * m02)
    let cof22 := m00 * m11 - m01 * m01
    (cof02 * cof02) * (C * (q * q) + CJ * (q * q - p * p)) =
      (cof00 * cof22) * (C * (p * p)) := by
  show ((-(2 * CJ * q * (2 * C * p))) * (-(2 * CJ * q * (2 * C * p)))) * (C * (q * q) + CJ * (q * q - p * p)) =
       (((2 * CJ * q) * (2 * C * q)) * ((2 * (C + CJ) * q) * (2 * CJ * q) - (2 * CJ * p) * (2 * CJ * p))) * (C * (p * p))
  rw [zero_pi_cof00_factor, zero_pi_cof02_factor, zero_pi_cof22_factor]
  let eA := PExpr.var 0
  let eB := PExpr.var 1
  let eP := PExpr.var 2
  let eQ := PExpr.var 3
  let eS := PExpr.var 4
  exact cert_poly_eq 5 (mkEnv [C, CJ, p, q, C * (q * q) + CJ * (q * q - p * p)])
    (PExpr.mul
      (PExpr.mul
        (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) eA) eB) eP) eQ))
        (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) eA) eB) eP) eQ)))
      eS)
    (PExpr.mul
      (PExpr.mul
        (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) eA) eB) (PExpr.mul eQ eQ))
        (PExpr.mul (PExpr.mul (PExpr.lit 4) eB) eS))
      (PExpr.mul eA (PExpr.mul eP eP)))
    rfl rfl

/-- Exact algebraic equivalence for fabrication tolerance certification:
    k_tz^2 <= k_max^2  iff  eps^2 <= (C+CJ) k_max^2 / (C + CJ k_max^2) (cleared denominators!). -/
theorem zero_pi_tolerance_inversion_algebra (C CJ p2 q2 kn kd : Int) :
    (C * p2) * kd - kn * (C * q2 + CJ * (q2 - p2)) =
      p2 * (C * kd + CJ * kn) - q2 * ((C + CJ) * kn) := by
  let eC := PExpr.var 0
  let eJ := PExpr.var 1
  let eP2 := PExpr.var 2
  let eQ2 := PExpr.var 3
  let eKn := PExpr.var 4
  let eKd := PExpr.var 5
  exact cert_poly_eq 6 (mkEnv [C, CJ, p2, q2, kn, kd])
    (PExpr.sub (PExpr.mul (PExpr.mul eC eP2) eKd)
      (PExpr.mul eKn (PExpr.add (PExpr.mul eC eQ2) (PExpr.mul eJ (PExpr.sub eQ2 eP2)))))
    (PExpr.sub
      (PExpr.mul eP2 (PExpr.add (PExpr.mul eC eKd) (PExpr.mul eJ eKn)))
      (PExpr.mul eQ2 (PExpr.mul (PExpr.add eC eJ) eKn)))
    rfl rfl

/-- Exact 1% fabrication witness (C=10, CJ=1, L=5, eps=1/100): k_tz^2 = 10/109999, L_pz = -40/9999. -/
theorem zero_pi_witness_1pct_k_tz_sq :
    (10 : Int) * (1 * 1) = 10 ∧ (10 : Int) * (100 * 100) + 1 * (100 * 100 - 1 * 1) = 109999 := ⟨rfl, rfl⟩

theorem zero_pi_witness_1pct_L_pz :
    -(2 : Int) * 1 * 100 = -200 ∧ (5 : Int) * (100 * 100 - 1 * 1) = 5 * 9999 := ⟨rfl, rfl⟩


/-! =========================================================================
    SECTION 6: CAVES QUANTUM-LIMIT NOISE BOUND (595/199), FRIIS CASCADE
    DOMINANCE, AND SQL EQUIPARTITION EXCESS
    ========================================================================= -/

/-- Caves quantum-limit variance ratio at G=100, n_warm=2 vs n_vac=0 equals exact 595/199. -/
theorem caves_witness_G100_nb2_595_over_199 :
    (199 : Int) * (100 + 99 * 5) = 595 * (100 + 99 * 1) := rfl

/-- Caves bound monotonicity: thermal idler n_b >= 0 strictly/weakly adds noise above vacuum half-photon limit. -/
theorem caves_thermal_ge_vacuum (G nb : Int) (hG : 1 ≤ G) (hnb : 0 ≤ nb) :
    (G - 1) * 1 ≤ (G - 1) * (1 + 2 * nb) := by
  apply ile_of_sub_nonneg
  have hsub : (G - 1) * (1 + 2 * nb) - (G - 1) * 1 = (G - 1) * (2 * nb) :=
    cert_poly_eq 2 (mkEnv [G, nb])
      (PExpr.sub (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.lit 1)) (PExpr.add (PExpr.lit 1) (PExpr.mul (PExpr.lit 2) (PExpr.var 1))))
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.lit 1)) (PExpr.lit 1)))
      (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.lit 1)) (PExpr.mul (PExpr.lit 2) (PExpr.var 1)))
      rfl rfl
  rw [hsub]
  have hg0 : 0 ≤ G - 1 := by
    rcases (izdiff_le_iff_nonneg 1 G).1 hG with ⟨k, hk⟩
    apply (izdiff_le_iff_nonneg 0 (G - 1)).2
    exists k
    rw [izero_add, hk, isub_eq, iadd_comm (1 : Int) (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
  have h2nb : 0 ≤ 2 * nb := imul_nonneg_af ((izdiff_le_iff_nonneg 0 2).2 ⟨2, rfl⟩) hnb
  exact imul_nonneg_af hg0 h2nb

/-- Friis first-stage gain dominance (cleared denominators):
    if 0 <= A_down and g1 <= g1', then (A1*g1' + A_down)*g1 <= (A1*g1 + A_down)*g1'. -/
theorem friis_first_stage_gain_dominance (A1 Adown g1 g1' : Int)
    (hAd : 0 ≤ Adown) (hg : g1 ≤ g1') :
    (A1 * g1' + Adown) * g1 ≤ (A1 * g1 + Adown) * g1' := by
  apply ile_of_sub_nonneg
  have hsub : (A1 * g1 + Adown) * g1' - (A1 * g1' + Adown) * g1 = Adown * (g1' - g1) :=
    cert_poly_eq 4 (mkEnv [A1, Adown, g1, g1'])
      (PExpr.sub
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 1)) (PExpr.var 3))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.var 1)) (PExpr.var 2)))
      (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.var 3) (PExpr.var 2)))
      rfl rfl
  rw [hsub]
  have hdiff : 0 ≤ g1' - g1 := by
    rcases (izdiff_le_iff_nonneg g1 g1').1 hg with ⟨k, hk⟩
    apply (izdiff_le_iff_nonneg 0 (g1' - g1)).2
    exists k
    rw [izero_add, hk, isub_eq, iadd_comm g1 (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
  exact imul_nonneg_af hAd hdiff

theorem friis_cold_hemt_A_tot_exact :
    (1 : Int) * 5 + 2 * 5 + 6 * 10 + 6 = 81 := rfl

/-- Universal Standard Quantum Limit (SQL) equipartition excess identity:
    for measurement detuning k = a/b > 0, (a^2 + b^2) - 2ab = (a - b)^2 >= 0,
    with exact equality iff a = b (k = 1, unique SQL optimum). -/
theorem sql_equipartition_excess_identity (a b : Int) :
    (a * a + b * b) - 2 * a * b = (a - b) * (a - b) :=
  cert_poly_eq 2 (mkEnv [a, b])
    (PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 1)))
    (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem sql_equipartition_lower_bound (a b : Int) :
    2 * a * b ≤ a * a + b * b := by
  apply ile_of_sub_nonneg
  rw [sql_equipartition_excess_identity]
  exact isq_nonneg_af (a - b)

theorem sql_optimum_unique_iff (a b : Int) :
    a * a + b * b = 2 * a * b ↔ a = b := by
  constructor
  · intro h
    have h0 : (a - b) * (a - b) = 0 := by
      rw [← sql_equipartition_excess_identity, h, isub_self]
    exact isub_eq_zero_iff.1 (int_eq_zero_of_sq_zero h0)
  · intro hab
    rw [hab]
    exact cert_poly_eq 1 (mkEnv [b])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 0))
      rfl rfl

end QhwCayleySchurZeroPi

