import Init

/-
Left skew braces, the set-theoretic Yang-Baxter map, the additive-commutator
obstruction to involutivity, and the charge-defect torsion of the order-6 and
order-8 witnesses.
-/

namespace SkewBraceTorsion

/-! ## Exhaustive finite checks -/

def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  Fin.foldr n (fun i acc => p i && acc) true

theorem allFin_eq_true_iff {n : Nat} (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
      constructor
      · intro _ i
        exact Fin.elim0 i
      · intro _
        simp [allFin, Fin.foldr_zero]
  | succ n ih =>
      unfold allFin
      rw [Fin.foldr_succ, Bool.and_eq_true_iff]
      have ih' := ih (fun i => p i.succ)
      constructor
      · intro h i
        rcases h with ⟨h0, hrest⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0
        · exact (ih'.mp hrest) j
      · intro h
        exact ⟨h 0, ih'.mpr (fun j => h j.succ)⟩

def allTriples (n : Nat) (p : Fin n → Fin n → Fin n → Bool) : Bool :=
  allFin n fun a => allFin n fun b => allFin n fun c => p a b c

theorem allTriples_spec {n : Nat} (p : Fin n → Fin n → Fin n → Bool)
    (h : allTriples n p = true) (a b c : Fin n) : p a b c = true := by
  have ha := (allFin_eq_true_iff (fun a => allFin n fun b => allFin n fun c => p a b c)).mp h a
  have hb := (allFin_eq_true_iff (fun b => allFin n fun c => p a b c)).mp ha b
  exact (allFin_eq_true_iff (fun c => p a b c)).mp hb c

def agree {n : Nat} (f g : Fin n → Int) : Bool :=
  allFin n fun i => decide (f i = g i)

theorem agree_pointwise {n : Nat} {f g : Fin n → Int} (h : agree f g = true) :
    ∀ i, f i = g i := by
  intro i
  exact of_decide_eq_true ((allFin_eq_true_iff _).mp h i)

theorem agree_ext {n : Nat} {f g : Fin n → Int} (h : agree f g = true) : f = g :=
  funext (agree_pointwise h)

/-! ## Groups -/

structure GOps (α : Type) where
  mul : α → α → α
  one : α
  inv : α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

namespace GOps

variable {α : Type} (G : GOps α)

theorem mul_inv (a : α) : G.mul a (G.inv a) = G.one := by
  have hInv : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.inv_mul (G.inv a)
  calc
    G.mul a (G.inv a)
        = G.mul G.one (G.mul a (G.inv a)) := by rw [← G.one_mul (G.mul a (G.inv a))]
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [hInv]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) := by rw [G.mul_assoc]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by
          rw [← G.mul_assoc (G.inv a) a (G.inv a)]
    _ = G.mul (G.inv (G.inv a)) (G.mul G.one (G.inv a)) := by rw [G.inv_mul a]
    _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.one_mul]
    _ = G.one := hInv

theorem right_cancel {a b c : α} (h : G.mul b a = G.mul c a) : b = c := by
  have h1 : G.mul (G.mul b a) (G.inv a) = G.mul (G.mul c a) (G.inv a) := by rw [h]
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem left_cancel {a b c : α} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) (G.mul a c) := by rw [h]
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

theorem inv_inv (a : α) : G.inv (G.inv a) = a :=
  G.right_cancel (a := G.inv a) (by rw [G.inv_mul (G.inv a), G.mul_inv a])

theorem inv_one : G.inv G.one = G.one :=
  G.right_cancel (a := G.one) (by rw [G.inv_mul, G.one_mul])

theorem inv_mul_mul (a b : α) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply G.right_cancel (a := G.mul a b)
  calc
    G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)
        = G.mul (G.inv b) (G.mul (G.inv a) (G.mul a b)) := by rw [G.mul_assoc]
    _ = G.mul (G.inv b) (G.mul (G.mul (G.inv a) a) b) := by
          rw [← G.mul_assoc (G.inv a) a b]
    _ = G.mul (G.inv b) (G.mul G.one b) := by rw [G.inv_mul a]
    _ = G.mul (G.inv b) b := by rw [G.one_mul]
    _ = G.one := G.inv_mul b
    _ = G.mul (G.inv (G.mul a b)) (G.mul a b) := by rw [← G.inv_mul (G.mul a b)]

theorem neg_zero_add : G.mul (G.inv G.one) G.one = G.one := G.inv_mul G.one

end GOps

/-! ## Cyclic groups -/

def cycMul (n : Nat) [NeZero n] (a b : Fin n) : Fin n :=
  Fin.ofNat n (a.val + b.val)

def cycInv (n : Nat) [NeZero n] (a : Fin n) : Fin n :=
  Fin.ofNat n (n - a.val)

def cycOne (n : Nat) [NeZero n] : Fin n :=
  Fin.ofNat n 0

theorem cycMul_assoc (n : Nat) [NeZero n] (a b c : Fin n) :
    cycMul n (cycMul n a b) c = cycMul n a (cycMul n b c) := by
  apply Fin.ext
  show ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem cycOne_mul (n : Nat) [NeZero n] (a : Fin n) : cycMul n (cycOne n) a = a := by
  apply Fin.ext
  show (0 + a.val) % n = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

theorem cycMul_one (n : Nat) [NeZero n] (a : Fin n) : cycMul n a (cycOne n) = a := by
  apply Fin.ext
  show (a.val + 0) % n = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

theorem cycInv_mul (n : Nat) [NeZero n] (a : Fin n) : cycMul n (cycInv n a) a = cycOne n := by
  apply Fin.ext
  show ((n - a.val) % n + a.val) % n = 0
  have hn : 0 < n := pos_of_neZero n
  have ha : a.val ≤ n := Nat.le_of_lt a.isLt
  cases Nat.eq_zero_or_pos a.val with
  | inl hz =>
      simp [hz, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
  | inr hp =>
      have hlt : n - a.val < n := Nat.sub_lt hn hp
      rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel ha, Nat.mod_self]

def cycGroup (n : Nat) [NeZero n] : GOps (Fin n) where
  mul := cycMul n
  one := cycOne n
  inv := cycInv n
  mul_assoc := cycMul_assoc n
  one_mul := cycOne_mul n
  mul_one := cycMul_one n
  inv_mul := cycInv_mul n

theorem cycMul_comm (n : Nat) [NeZero n] (a b : Fin n) : cycMul n a b = cycMul n b a := by
  apply Fin.ext
  show (a.val + b.val) % n = (b.val + a.val) % n
  rw [Nat.add_comm]

/-! ## Skew braces -/

structure SkewBrace (α : Type) where
  addG : GOps α
  mulG : GOps α
  dist : ∀ a b c,
    mulG.mul a (addG.mul b c) =
      addG.mul (addG.mul (mulG.mul a b) (addG.inv a)) (mulG.mul a c)

namespace SkewBrace

variable {α : Type} (B : SkewBrace α)

def add (x y : α) : α := B.addG.mul x y
def neg (x : α) : α := B.addG.inv x
def zero : α := B.addG.one
def mul (x y : α) : α := B.mulG.mul x y
def inv (x : α) : α := B.mulG.inv x
def one : α := B.mulG.one

theorem add_assoc (a b c : α) : B.add (B.add a b) c = B.add a (B.add b c) :=
  B.addG.mul_assoc a b c

theorem zero_add (a : α) : B.add B.zero a = a := B.addG.one_mul a
theorem add_zero (a : α) : B.add a B.zero = a := B.addG.mul_one a
theorem neg_add (a : α) : B.add (B.neg a) a = B.zero := B.addG.inv_mul a
theorem add_neg (a : α) : B.add a (B.neg a) = B.zero := B.addG.mul_inv a
theorem add_left_cancel {a b c : α} (h : B.add a b = B.add a c) : b = c := B.addG.left_cancel h
theorem add_right_cancel {a b c : α} (h : B.add b a = B.add c a) : b = c := B.addG.right_cancel h
theorem neg_neg (a : α) : B.neg (B.neg a) = a := B.addG.inv_inv a
theorem neg_zero : B.neg B.zero = B.zero := B.addG.inv_one

theorem mul_assoc (a b c : α) : B.mul (B.mul a b) c = B.mul a (B.mul b c) :=
  B.mulG.mul_assoc a b c

theorem one_mul (a : α) : B.mul B.one a = a := B.mulG.one_mul a
theorem mul_one (a : α) : B.mul a B.one = a := B.mulG.mul_one a
theorem inv_mul (a : α) : B.mul (B.inv a) a = B.one := B.mulG.inv_mul a
theorem mul_inv (a : α) : B.mul a (B.inv a) = B.one := B.mulG.mul_inv a
theorem mul_left_cancel {a b c : α} (h : B.mul a b = B.mul a c) : b = c := B.mulG.left_cancel h
theorem mul_right_cancel {a b c : α} (h : B.mul b a = B.mul c a) : b = c := B.mulG.right_cancel h

theorem dist_assoc (a b c : α) :
    B.mul a (B.add b c) = B.add (B.add (B.mul a b) (B.neg a)) (B.mul a c) :=
  B.dist a b c

theorem mul_zero (a : α) : B.mul a B.zero = a := by
  have hdist : B.mul a (B.add B.zero B.zero) =
      B.add (B.add (B.mul a B.zero) (B.neg a)) (B.mul a B.zero) := B.dist a B.zero B.zero
  rw [B.add_zero] at hdist
  set x := B.mul a B.zero
  have hxeq : x = B.add (B.add x (B.neg a)) x := hdist
  have h0 : B.zero = B.add (B.neg a) x := by
    apply B.add_left_cancel (a := x)
    calc
      B.add x B.zero = x := B.add_zero x
      _ = B.add (B.add x (B.neg a)) x := hxeq
      _ = B.add x (B.add (B.neg a) x) := by rw [← B.add_assoc x (B.neg a) x]
  have hxa : a = x := by
    calc
      a = B.add a B.zero := (B.add_zero a).symm
      _ = B.add a (B.add (B.neg a) x) := by rw [h0]
      _ = B.add (B.add a (B.neg a)) x := by rw [← B.add_assoc a (B.neg a) x]
      _ = B.add B.zero x := by rw [B.add_neg a]
      _ = x := B.zero_add x
  exact hxa.symm

/-- The additive and circle identities are the same element. -/
theorem zero_eq_one : B.zero = B.one :=
  B.mul_left_cancel (a := B.one) (by rw [B.mul_zero B.one, B.mul_one B.one])

/-- `λ_a(b) = -a + (a ∘ b)`. -/
def lam (a b : α) : α := B.add (B.neg a) (B.mul a b)

theorem mul_eq_add_lam (a b : α) : B.mul a b = B.add a (B.lam a b) := by
  unfold lam
  calc
    B.mul a b = B.add B.zero (B.mul a b) := (B.zero_add _).symm
    _ = B.add (B.add a (B.neg a)) (B.mul a b) := by rw [← B.add_neg a]
    _ = B.add a (B.add (B.neg a) (B.mul a b)) := by rw [B.add_assoc]

theorem lam_zero_right (a : α) : B.lam a B.zero = B.zero := by
  unfold lam
  rw [B.mul_zero a, B.neg_add a]

theorem lam_add (a b c : α) :
    B.lam a (B.add b c) = B.add (B.lam a b) (B.lam a c) := by
  unfold lam
  rw [B.dist_assoc]
  calc
    B.add (B.neg a) (B.add (B.add (B.mul a b) (B.neg a)) (B.mul a c))
        = B.add (B.add (B.neg a) (B.add (B.mul a b) (B.neg a))) (B.mul a c) := by
          rw [← B.add_assoc (B.neg a) (B.add (B.mul a b) (B.neg a)) (B.mul a c)]
    _ = B.add (B.add (B.add (B.neg a) (B.mul a b)) (B.neg a)) (B.mul a c) := by
          rw [← B.add_assoc (B.neg a) (B.mul a b) (B.neg a)]
    _ = B.add (B.add (B.neg a) (B.mul a b)) (B.add (B.neg a) (B.mul a c)) := by
          rw [B.add_assoc (B.add (B.neg a) (B.mul a b)) (B.neg a) (B.mul a c)]

theorem lam_neg (a b : α) : B.lam a (B.neg b) = B.neg (B.lam a b) := by
  apply B.add_right_cancel (a := B.lam a b)
  calc
    B.add (B.lam a (B.neg b)) (B.lam a b)
        = B.lam a (B.add (B.neg b) b) := (B.lam_add a (B.neg b) b).symm
    _ = B.lam a B.zero := by rw [B.neg_add b]
    _ = B.zero := B.lam_zero_right a
    _ = B.add (B.neg (B.lam a b)) (B.lam a b) := (B.neg_add (B.lam a b)).symm

theorem lam_comp (a b c : α) : B.lam (B.mul a b) c = B.lam a (B.lam b c) := by
  apply B.add_left_cancel (a := B.mul a b)
  calc
    B.add (B.mul a b) (B.lam (B.mul a b) c)
        = B.mul (B.mul a b) c := (B.mul_eq_add_lam (B.mul a b) c).symm
    _ = B.mul a (B.mul b c) := (B.mul_assoc a b c).symm
    _ = B.mul a (B.add b (B.lam b c)) := by rw [B.mul_eq_add_lam b c]
    _ = B.add (B.add (B.mul a b) (B.neg a)) (B.mul a (B.lam b c)) := B.dist_assoc a b _
    _ = B.add (B.add (B.mul a b) (B.neg a)) (B.add a (B.lam a (B.lam b c))) := by
          rw [B.mul_eq_add_lam a (B.lam b c)]
    _ = B.add (B.mul a b) (B.add (B.neg a) (B.add a (B.lam a (B.lam b c)))) := by
          rw [← B.add_assoc (B.mul a b) (B.neg a) (B.add a (B.lam a (B.lam b c)))]
    _ = B.add (B.mul a b) (B.add (B.add (B.neg a) a) (B.lam a (B.lam b c))) := by
          rw [← B.add_assoc (B.neg a) a (B.lam a (B.lam b c))]
    _ = B.add (B.mul a b) (B.add B.zero (B.lam a (B.lam b c))) := by rw [B.neg_add a]
    _ = B.add (B.mul a b) (B.lam a (B.lam b c)) := by rw [B.zero_add]

/-- `λ` sends the circle identity to the identity automorphism. -/
theorem lam_one (b : α) : B.lam B.one b = b := by
  have h0 : B.lam B.zero b = b := by
    unfold lam
    rw [B.neg_zero, B.zero_add, B.zero_eq_one, B.one_mul]
  rw [← B.zero_eq_one]
  exact h0

theorem lam_left_inv (a b : α) : B.lam a (B.lam (B.inv a) b) = b := by
  rw [← B.lam_comp a (B.inv a), B.mul_inv, B.lam_one]

theorem lam_right_inv (a b : α) : B.lam (B.inv a) (B.lam a b) = b := by
  rw [← B.lam_comp (B.inv a) a, B.inv_mul, B.lam_one]

theorem lam_surjective (a : α) (z : α) : ∃ y, B.lam a y = z :=
  ⟨B.lam (B.inv a) z, B.lam_left_inv a z⟩

/-- First and second components of the set-theoretic solution. -/
def r1 (x y : α) : α := B.lam x y

def r2 (x y : α) : α := B.mul (B.inv (B.lam x y)) (B.mul x y)

def r (x y : α) : α × α := (B.r1 x y, B.r2 x y)

theorem r2_section (x y : α) : B.mul (B.lam x y) (B.r2 x y) = B.mul x y := by
  unfold r2
  rw [← B.mul_assoc (B.lam x y) (B.inv (B.lam x y)) (B.mul x y), B.mul_inv, B.one_mul]

theorem r_square_fst (x y : α) :
    (B.r (B.r x y).1 (B.r x y).2).1 =
      B.add (B.neg (B.lam x y)) (B.add x (B.lam x y)) := by
  show B.lam (B.lam x y) (B.r2 x y) = B.add (B.neg (B.lam x y)) (B.add x (B.lam x y))
  unfold lam
  rw [B.r2_section x y, B.mul_eq_add_lam x y]

theorem r_square_snd (x y : α) :
    (B.r (B.r x y).1 (B.r x y).2).2 =
      B.mul (B.inv (B.lam (B.lam x y) (B.r2 x y))) (B.mul x y) := by
  show B.r2 (B.lam x y) (B.r2 x y) =
    B.mul (B.inv (B.lam (B.lam x y) (B.r2 x y))) (B.mul x y)
  unfold r2
  rw [B.r2_section x y]

theorem defect_comm (x z : α) :
    B.add (B.neg z) (B.add x z) = x ↔ B.add x z = B.add z x := by
  constructor
  · intro h
    have h1 : B.add z (B.add (B.neg z) (B.add x z)) = B.add z x := by
      rw [h]
    rw [← B.add_assoc z (B.neg z) (B.add x z), B.neg_add z, B.zero_add] at h1
    exact h1
  · intro h
    rw [h, ← B.add_assoc (B.neg z) z x, B.neg_add z, B.zero_add]

def additiveAbelian : Prop := ∀ a b : α, B.add a b = B.add b a

def involutive : Prop := ∀ x y : α, B.r (B.r x y).1 (B.r x y).2 = (x, y)

def commutator (a b : α) : α :=
  B.add (B.add (B.add a b) (B.neg a)) (B.neg b)

theorem commutator_eq_zero_iff (a b : α) :
    B.commutator a b = B.zero ↔ B.add a b = B.add b a := by
  constructor
  · intro h
    have hc : B.add (B.add a b) (B.neg a) = b := by
      apply B.add_right_cancel (a := B.neg b)
      rw [h, B.add_neg b]
    calc
      B.add a b = B.add (B.add (B.add a b) (B.neg a)) a := by
        rw [← B.add_assoc (B.add a b) (B.neg a) a, B.neg_add a, B.add_zero]
      _ = B.add b a := by rw [hc]
  · intro h
    show B.add (B.add (B.add a b) (B.neg a)) (B.neg b) = B.zero
    rw [h, ← B.add_assoc b a (B.neg a), B.add_neg a, B.add_zero, B.add_neg b]

/-- Involutivity of `r` is exactly vanishing of additive commutators. -/
theorem involutive_iff_additiveAbelian : B.involutive ↔ B.additiveAbelian := by
  constructor
  · intro hInv a z
    let y0 := B.lam (B.inv a) z
    have hz : B.lam a y0 = z := B.lam_left_inv a z
    have hin : B.r (B.r a y0).1 (B.r a y0).2 = (a, y0) := hInv a y0
    have hfst : B.add (B.neg (B.lam a y0)) (B.add a (B.lam a y0)) = a := by
      have hproj : (B.r (B.r a y0).1 (B.r a y0).2).1 = a := by rw [hin]
      rw [B.r_square_fst a y0] at hproj
      exact hproj
    rw [hz] at hfst
    exact (B.defect_comm a z).mp hfst
  · intro hab x y
    have hfst : (B.r (B.r x y).1 (B.r x y).2).1 = x := by
      rw [B.r_square_fst, (B.defect_comm x (B.lam x y)).mpr (hab x (B.lam x y))]
    have hsec : (B.r (B.r x y).1 (B.r x y).2).2 = y := by
      rw [B.r_square_snd, hfst, ← B.mul_assoc (B.inv x) x y, B.inv_mul, B.one_mul]
    apply Prod.ext
    · exact hfst
    · exact hsec

theorem involutive_iff_commutators_vanish :
    B.involutive ↔ ∀ a b : α, B.commutator a b = B.zero := by
  rw [B.involutive_iff_additiveAbelian]
  constructor
  · intro hab a b
    exact (B.commutator_eq_zero_iff a b).mpr (hab a b)
  · intro h a b
    exact (B.commutator_eq_zero_iff a b).mp (h a b)

/-- Left-hand side of the braid equation on a triple. -/
def braidLeft (x y z : α) : α × α × α :=
  let p := B.r x y
  let q := B.r p.2 z
  let s := B.r p.1 q.1
  (s.1, s.2, q.2)

/-- Right-hand side of the braid equation on a triple. -/
def braidRight (x y z : α) : α × α × α :=
  let p := B.r y z
  let q := B.r x p.1
  let s := B.r q.2 p.2
  (q.1, s.1, s.2)

theorem braidLeft_components (x y z : α) :
    B.braidLeft x y z =
      (B.lam (B.lam x y) (B.lam (B.r2 x y) z),
       B.r2 (B.lam x y) (B.lam (B.r2 x y) z),
       B.r2 (B.r2 x y) z) := by
  rfl

theorem braidRight_components (x y z : α) :
    B.braidRight x y z =
      (B.lam x (B.lam y z),
       B.lam (B.r2 x (B.lam y z)) (B.r2 y z),
       B.r2 (B.r2 x (B.lam y z)) (B.r2 y z)) := by
  rfl

/-- The skew-brace map satisfies the set-theoretic Yang-Baxter equation. -/
theorem yang_baxter (x y z : α) : B.braidLeft x y z = B.braidRight x y z := by
  let alpha := B.lam x y
  let beta := B.r2 x y
  let gamma := B.lam y z
  let delta := B.r2 y z
  let eps := B.lam x gamma
  let zeta := B.r2 x gamma
  let eta := B.lam beta z
  have hmul_ab : B.mul alpha beta = B.mul x y := B.r2_section x y
  have h1 : B.lam alpha eta = eps := by
    calc
      B.lam alpha eta = B.lam alpha (B.lam beta z) := rfl
      _ = B.lam (B.mul alpha beta) z := (B.lam_comp alpha beta z).symm
      _ = B.lam (B.mul x y) z := by rw [hmul_ab]
      _ = B.lam x (B.lam y z) := B.lam_comp x y z
      _ = eps := rfl
  have hconj : B.lam gamma delta = B.add (B.neg gamma) (B.add y gamma) := by
    show B.add (B.neg gamma) (B.mul gamma delta) = B.add (B.neg gamma) (B.add y gamma)
    rw [B.r2_section y z, B.mul_eq_add_lam y z]
  have htransport : B.lam (B.mul x gamma) delta = B.add (B.neg eps) (B.add alpha eps) := by
    calc
      B.lam (B.mul x gamma) delta = B.lam x (B.lam gamma delta) := B.lam_comp x gamma delta
      _ = B.lam x (B.add (B.neg gamma) (B.add y gamma)) := by rw [hconj]
      _ = B.add (B.lam x (B.neg gamma)) (B.lam x (B.add y gamma)) := B.lam_add x _ _
      _ = B.add (B.lam x (B.neg gamma)) (B.add (B.lam x y) (B.lam x gamma)) := by
            rw [B.lam_add x y gamma]
      _ = B.add (B.neg (B.lam x gamma)) (B.add alpha eps) := by
            rw [B.lam_neg x gamma]
  have hpref : B.mul alpha eta = B.mul eps (B.lam zeta delta) := by
    calc
      B.mul alpha eta = B.add alpha (B.lam alpha eta) := B.mul_eq_add_lam alpha eta
      _ = B.add alpha eps := by rw [h1]
      _ = B.add eps (B.add (B.neg eps) (B.add alpha eps)) := by
            rw [← B.add_assoc eps (B.neg eps) (B.add alpha eps), B.neg_add eps, B.zero_add]
      _ = B.add eps (B.lam (B.mul x gamma) delta) := by rw [htransport]
      _ = B.add eps (B.lam (B.mul eps zeta) delta) := by rw [B.r2_section x gamma]
      _ = B.add eps (B.lam eps (B.lam zeta delta)) := by rw [B.lam_comp eps zeta delta]
      _ = B.mul eps (B.lam zeta delta) := (B.mul_eq_add_lam eps (B.lam zeta delta)).symm
  have h2 : B.r2 alpha eta = B.lam zeta delta := by
    calc
      B.r2 alpha eta = B.mul (B.inv (B.lam alpha eta)) (B.mul alpha eta) := by
        unfold r2; rfl
      _ = B.mul (B.inv eps) (B.mul eps (B.lam zeta delta)) := by rw [h1, hpref]
      _ = B.lam zeta delta := by
        rw [← B.mul_assoc (B.inv eps) eps (B.lam zeta delta), B.inv_mul, B.one_mul]
  have hL : B.mul (B.mul alpha eta) (B.r2 beta z) = B.mul x (B.mul y z) := by
    calc
      B.mul (B.mul alpha eta) (B.r2 beta z)
          = B.mul alpha (B.mul eta (B.r2 beta z)) := by rw [B.mul_assoc]
      _ = B.mul alpha (B.mul beta z) := by rw [B.r2_section beta z]
      _ = B.mul (B.mul alpha beta) z := by rw [← B.mul_assoc alpha beta z]
      _ = B.mul (B.mul x y) z := by rw [hmul_ab]
      _ = B.mul x (B.mul y z) := B.mul_assoc x y z
  have hR : B.mul (B.mul eps (B.lam zeta delta)) (B.r2 zeta delta) =
      B.mul x (B.mul y z) := by
    calc
      B.mul (B.mul eps (B.lam zeta delta)) (B.r2 zeta delta)
          = B.mul eps (B.mul (B.lam zeta delta) (B.r2 zeta delta)) := by rw [B.mul_assoc]
      _ = B.mul eps (B.mul zeta delta) := by rw [B.r2_section zeta delta]
      _ = B.mul (B.mul eps zeta) delta := by rw [← B.mul_assoc eps zeta delta]
      _ = B.mul (B.mul x gamma) delta := by rw [B.r2_section x gamma]
      _ = B.mul x (B.mul gamma delta) := by rw [B.mul_assoc]
      _ = B.mul x (B.mul y z) := by rw [B.r2_section y z]
  have h3 : B.r2 beta z = B.r2 zeta delta := by
    have hEq := hL.trans hR.symm
    rw [hpref] at hEq
    exact B.mul_left_cancel hEq
  calc
    B.braidLeft x y z
        = (B.lam alpha eta, B.r2 alpha eta, B.r2 beta z) := by
          rfl
    _ = (eps, B.lam zeta delta, B.r2 zeta delta) := by rw [h1, h2, h3]
    _ = B.braidRight x y z := by rfl

end SkewBrace
