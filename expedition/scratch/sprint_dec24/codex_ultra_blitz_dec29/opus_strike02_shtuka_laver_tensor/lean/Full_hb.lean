import Init
set_option maxHeartbeats 0

namespace LaverRank
open Lean.Grind

section Frame
variable {K : Type} [Field K]

abbrev Vec (K : Type) (n : Nat) := Fin n → K

/-- Additive linearity of a scalar form. -/
def IsLin {n : Nat} (f : Vec K n → K) : Prop :=
  ∀ (u v : Vec K n) (t : K), f (fun i => u i + t * v i) = f u + t * f v

/-- Additive linearity of a coordinate map. -/
def IsLinMap {n m : Nat} (L : Vec K n → Vec K m) : Prop :=
  ∀ (u v : Vec K n) (t : K), L (fun i => u i + t * v i) = fun j => L u j + t * L v j

abbrev Tri (K : Type) (a b c : Nat) := Vec K a → Vec K b → Vec K c → K

/-- A length-`r` sum of products of three linear forms. -/
inductive CP {a b c : Nat} : Nat → Tri K a b c → Prop where
  | zero : CP 0 (fun _ _ _ => 0)
  | term {r : Nat} {T : Tri K a b c} (f : Vec K a → K) (g : Vec K b → K) (h : Vec K c → K)
      (hf : IsLin f) (hg : IsLin g) (hh : IsLin h) (rest : CP r T) :
      CP (r+1) (fun x y z => f x * g y * h z + T x y z)

theorem CP.congr {a b c r : Nat} {T U : Tri K a b c} (h : CP r T) (e : T = U) : CP r U := e ▸ h

/-- Cyclic rotation of the three legs. -/
theorem CP.rot {a b c r : Nat} {T : Tri K a b c} (h : CP r T) :
    CP r (fun y z x => T x y z) := by
  induction h with
  | zero => exact CP.zero
  | @term r T f g h hf hg hh _ ih =>
    refine (CP.term g h f hg hh hf ih).congr ?_
    funext y z x
    grind

/-- Exchange of the first two legs. -/
theorem CP.swap {a b c r : Nat} {T : Tri K a b c} (h : CP r T) :
    CP r (fun y x z => T x y z) := by
  induction h with
  | zero => exact CP.zero
  | @term r T f g h hf hg hh _ ih =>
    refine (CP.term g f h hg hf hh ih).congr ?_
    funext y x z
    grind

theorem IsLin.comp {n m : Nat} {f : Vec K m → K} {L : Vec K n → Vec K m}
    (hf : IsLin f) (hL : IsLinMap L) : IsLin (fun x => f (L x)) := by
  intro u v t
  show f (L (fun i => u i + t * v i)) = f (L u) + t * f (L v)
  rw [hL u v t]
  exact hf (L u) (L v) t

/-- Linear change of coordinates on the first leg. -/
theorem CP.pre {a a' b c r : Nat} {T : Tri K a b c} (h : CP r T)
    (L : Vec K a' → Vec K a) (hL : IsLinMap L) : CP r (fun x y z => T (L x) y z) := by
  induction h with
  | zero => exact CP.zero
  | @term r T f g h hf hg hh _ ih =>
    exact CP.term (fun x => f (L x)) g h (hf.comp hL) hg hh ih

def head (K : Type) [Field K] (n : Nat) : Vec K (n+1) := fun i => if i = 0 then 1 else 0

def pad (x : Vec K n) : Vec K (n+1) := Fin.cases 0 x

theorem pad_lin : IsLinMap (pad (K := K) (n := n)) := by
  intro u v t
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · show (0 : K) = 0 + t * 0
    grind
  · rfl

/-- Elimination of one term whose form is nonzero on the head vector. -/
theorem eliminate {n : Nat} (f : Vec K (n+1) → K) (hf : IsLin f) (nz : f (head K n) ≠ 0) :
    ∃ s : Vec K n → Vec K (n+1), IsLinMap s ∧ (∀ x (i : Fin n), s x i.succ = x i) ∧
      ∀ x, f (s x) = 0 := by
  let e := head K n
  let s : Vec K n → Vec K (n+1) := fun x i => pad x i + (-(f (pad x) / f e)) * e i
  have fs : ∀ x, f (s x) = 0 := by
    intro x
    show f (fun i => pad x i + (-(f (pad x) / f e)) * e i) = 0
    rw [hf]
    have := Field.div_mul_cancel (x := f (pad x)) nz
    grind
  refine ⟨s, ?_, ?_, fs⟩
  · intro u v t
    funext i
    show pad (fun i => u i + t * v i) i + (-(f (pad (fun i => u i + t * v i)) / f e)) * e i =
      (pad u i + (-(f (pad u) / f e)) * e i) + t * (pad v i + (-(f (pad v) / f e)) * e i)
    rw [pad_lin u v t, hf]
    simp only [Field.div_eq_mul_inv]
    grind
  · intro x i
    show pad x i.succ + (-(f (pad x) / f e)) * e i.succ = x i
    have he : e i.succ = 0 := by simp [e, head, Fin.succ_ne_zero]
    rw [he]
    show x i + (-(f (pad x) / f e)) * 0 = x i
    grind

theorem pivot {n b c r : Nat} {T : Tri K (n+1) b c} (h : CP r T)
    (nz : ¬ ∀ y z, T (head K n) y z = 0) :
    ∃ s : Vec K n → Vec K (n+1), IsLinMap s ∧ (∀ x (i : Fin n), s x i.succ = x i) ∧
      ∃ k, r = k+1 ∧ CP k (fun x y z => T (s x) y z) := by
  induction h with
  | zero => exact (nz fun _ _ => rfl).elim
  | @term k T f g h hf hg hh rest ih =>
    by_cases z : f (head K n) = 0
    · have tn : ¬ ∀ y z, T (head K n) y z = 0 := by
        intro e
        apply nz
        intro y w
        show f (head K n) * g y * h w + T (head K n) y w = 0
        rw [z, e]
        grind
      obtain ⟨s, sl, st, l, el, cp⟩ := ih tn
      exact ⟨s, sl, st, l+1, by rw [el], CP.term (fun x => f (s x)) g h (hf.comp sl) hg hh cp⟩
    · obtain ⟨s, sl, st, kill⟩ := eliminate f hf z
      refine ⟨s, sl, st, k, rfl, (rest.pre s sl).congr ?_⟩
      funext x y w
      show T (s x) y w = f (s x) * g y * h w + T (s x) y w
      rw [kill]
      grind

/-- The flattening lower bound: a separating first leg forces `n ≤ r`. -/
theorem flat_lower {n b c r : Nat} {T : Tri K n b c} (h : CP r T)
    (sep : ∀ x, (∀ y z, T x y z = 0) → ∀ i, x i = 0) : n ≤ r := by
  induction n generalizing r with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have nz : ¬ ∀ y z, T (head K m) y z = 0 := by
      intro e
      have h0 := sep _ e 0
      have h1 : head K m 0 = (1 : K) := by simp [head]
      exact Field.zero_ne_one (h1.symm.trans h0).symm
    obtain ⟨s, _, st, k, rfl, cp⟩ := pivot h nz
    exact Nat.succ_le_succ (ih cp fun x e i => (st x i).symm.trans (sep _ e i.succ))

/-- Remaining coordinates after killing the first `k`. -/
def lift : (k : Nat) → Fin n → Fin (n+k)
  | 0, i => i
  | k+1, i => (lift k i).succ

theorem lift_val : ∀ (k : Nat) (i : Fin n), (lift k i).val = i.val + k
  | 0, _ => rfl
  | k+1, i => by
    show (lift k i).val + 1 = i.val + (k+1)
    rw [lift_val k i]; omega

/-- Iterated substitution: if the first leg is separating on the first `k`
    coordinates, then `k` terms can be removed while keeping the last `n`. -/
theorem kill {b c : Nat} : ∀ (k : Nat) {n r : Nat} {T : Tri K (n+k) b c}, CP r T →
    (∀ v : Vec K (n+k), (∀ i : Fin n, v (lift k i) = 0) → (∃ i, v i ≠ 0) →
      ¬ ∀ y z, T v y z = 0) →
    ∃ s : Vec K n → Vec K (n+k), IsLinMap s ∧ (∀ x (i : Fin n), s x (lift k i) = x i) ∧
      ∃ r', r = r' + k ∧ CP r' (fun x y z => T (s x) y z)
  | 0, n, r, T, h, _ => ⟨fun x => x, fun _ _ _ => rfl, fun _ _ => rfl, r, rfl, h⟩
  | k+1, n, r, T, h, sep => by
    have nz : ¬ ∀ y z, T (head K (n+k)) y z = 0 := by
      apply sep
      · intro i
        show head K (n+k) (lift k i).succ = 0
        simp [head, Fin.succ_ne_zero]
      · exact ⟨0, by
          show head K (n+k) 0 ≠ 0
          rw [show head K (n+k) 0 = 1 by simp [head]]
          exact fun e => Field.zero_ne_one e.symm⟩
    obtain ⟨s1, l1, t1, r1, e1, cp1⟩ := pivot h nz
    have sep' : ∀ v : Vec K (n+k), (∀ i : Fin n, v (lift k i) = 0) → (∃ i, v i ≠ 0) →
        ¬ ∀ y z, T (s1 v) y z = 0 := by
      intro v hv ⟨j, hj⟩
      apply sep (s1 v)
      · intro i
        show s1 v (lift k i).succ = 0
        rw [t1]; exact hv i
      · exact ⟨j.succ, by rw [t1]; exact hj⟩
    obtain ⟨s2, l2, t2, r2, e2, cp2⟩ := kill k cp1 sep'
    refine ⟨fun x => s1 (s2 x), ?_, ?_, r2, ?_, cp2⟩
    · intro u v t
      show s1 (s2 fun i => u i + t * v i) = _
      rw [l2]
      exact l1 (s2 u) (s2 v) t
    · intro x i
      show s1 (s2 x) (lift k i).succ = x i
      rw [t1, t2]
    · rw [e1, e2]; omega

end Frame

/-! ## The free linearization of the width-3 Laver table -/
section Laver3
variable {K : Type} [Field K]

/-- Finite sums, unfolded from the left. -/
def fsum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + fsum n (fun i => f i.succ)

/-- Label `k` is the element `k+1` of the ordinary Laver table `A₃` on `{1,…,8}`. -/
def lvN : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 3
  | 0, 2 => 5
  | 0, 3 => 7
  | 0, 4 => 1
  | 0, 5 => 3
  | 0, 6 => 5
  | 0, 7 => 7
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 6
  | 1, 3 => 7
  | 1, 4 => 2
  | 1, 5 => 3
  | 1, 6 => 6
  | 1, 7 => 7
  | 2, 0 => 3
  | 2, 1 => 7
  | 2, 2 => 3
  | 2, 3 => 7
  | 2, 4 => 3
  | 2, 5 => 7
  | 2, 6 => 3
  | 2, 7 => 7
  | 3, 0 => 4
  | 3, 1 => 5
  | 3, 2 => 6
  | 3, 3 => 7
  | 3, 4 => 4
  | 3, 5 => 5
  | 3, 6 => 6
  | 3, 7 => 7
  | 4, 0 => 5
  | 4, 1 => 7
  | 4, 2 => 5
  | 4, 3 => 7
  | 4, 4 => 5
  | 4, 5 => 7
  | 4, 6 => 5
  | 4, 7 => 7
  | 5, 0 => 6
  | 5, 1 => 7
  | 5, 2 => 6
  | 5, 3 => 7
  | 5, 4 => 6
  | 5, 5 => 7
  | 5, 6 => 6
  | 5, 7 => 7
  | 6, 0 => 7
  | 6, 1 => 7
  | 6, 2 => 7
  | 6, 3 => 7
  | 6, 4 => 7
  | 6, 5 => 7
  | 6, 6 => 7
  | 6, 7 => 7
  | 7, 0 => 0
  | 7, 1 => 1
  | 7, 2 => 2
  | 7, 3 => 3
  | 7, 4 => 4
  | 7, 5 => 5
  | 7, 6 => 6
  | 7, 7 => 7
  | _, _ => 0

def lv (p q : Fin 8) : Fin 8 := ⟨lvN p.val q.val % 8, Nat.mod_lt _ (by decide)⟩

/-- `a ⋆ 1 = a + 1` (with `8 ⋆ 1 = 1`) and `a ⋆ (b+1) = (a ⋆ b) ⋆ (a+1)`: Laver's recursion,
    which determines the table uniquely. -/
theorem lv_recursion : (∀ p : Fin 8, lv p 0 = p + 1) ∧
    ∀ p q : Fin 8, q ≠ 7 → lv p (q + 1) = lv (lv p q) (p + 1) := by decide

theorem lv_left_distributive : ∀ a b c : Fin 8, lv a (lv b c) = lv (lv a b) (lv a c) := by decide

theorem lv_identity_row : ∀ q : Fin 8, lv 7 q = q := by decide

/-- Every row other than the identity row has period dividing 4. -/
theorem lv_period : ∀ p q : Fin 8, p ≠ 7 → lv p (q + 4) = lv p q := by decide

/-- Outputs `2, 3, 5` occur only at `(1,1), (2,1), (4,1)`. -/
theorem lv_column_one_only : ∀ p q : Fin 8, p ≠ 7 →
    (lv p q = 1 → p = 0 ∧ (q = 0 ∨ q = 4)) ∧ (lv p q = 2 → p = 1 ∧ (q = 0 ∨ q = 4)) ∧
    (lv p q = 4 → p = 3 ∧ (q = 0 ∨ q = 4)) := by decide

/-- The trilinear form of `μ(b_p, b_q) = b_{p ⋆ q}`. -/
def LT (x y w : Vec K 8) : K := fsum 8 fun p => fsum 8 fun q => x p * y q * w (lv p q)

theorem LT_expand (x y w : Vec K 8) : LT x y w =
  ((x 0 * y 0 * w 1 + (x 0 * y 1 * w 3 + (x 0 * y 2 * w 5 + (x 0 * y 3 * w 7 + (x 0 * y 4 * w 1 + (x 0 * y 5 * w 3 + (x 0 * y 6 * w 5 + (x 0 * y 7 * w 7 + 0)))))))) + ((x 1 * y 0 * w 2 + (x 1 * y 1 * w 3 + (x 1 * y 2 * w 6 + (x 1 * y 3 * w 7 + (x 1 * y 4 * w 2 + (x 1 * y 5 * w 3 + (x 1 * y 6 * w 6 + (x 1 * y 7 * w 7 + 0)))))))) + ((x 2 * y 0 * w 3 + (x 2 * y 1 * w 7 + (x 2 * y 2 * w 3 + (x 2 * y 3 * w 7 + (x 2 * y 4 * w 3 + (x 2 * y 5 * w 7 + (x 2 * y 6 * w 3 + (x 2 * y 7 * w 7 + 0)))))))) + ((x 3 * y 0 * w 4 + (x 3 * y 1 * w 5 + (x 3 * y 2 * w 6 + (x 3 * y 3 * w 7 + (x 3 * y 4 * w 4 + (x 3 * y 5 * w 5 + (x 3 * y 6 * w 6 + (x 3 * y 7 * w 7 + 0)))))))) + ((x 4 * y 0 * w 5 + (x 4 * y 1 * w 7 + (x 4 * y 2 * w 5 + (x 4 * y 3 * w 7 + (x 4 * y 4 * w 5 + (x 4 * y 5 * w 7 + (x 4 * y 6 * w 5 + (x 4 * y 7 * w 7 + 0)))))))) + ((x 5 * y 0 * w 6 + (x 5 * y 1 * w 7 + (x 5 * y 2 * w 6 + (x 5 * y 3 * w 7 + (x 5 * y 4 * w 6 + (x 5 * y 5 * w 7 + (x 5 * y 6 * w 6 + (x 5 * y 7 * w 7 + 0)))))))) + ((x 6 * y 0 * w 7 + (x 6 * y 1 * w 7 + (x 6 * y 2 * w 7 + (x 6 * y 3 * w 7 + (x 6 * y 4 * w 7 + (x 6 * y 5 * w 7 + (x 6 * y 6 * w 7 + (x 6 * y 7 * w 7 + 0)))))))) + ((x 7 * y 0 * w 0 + (x 7 * y 1 * w 1 + (x 7 * y 2 * w 2 + (x 7 * y 3 * w 3 + (x 7 * y 4 * w 4 + (x 7 * y 5 * w 5 + (x 7 * y 6 * w 6 + (x 7 * y 7 * w 7 + 0)))))))) + 0)))))))) := rfl

/-- **Upper bound.** Thirteen products with coefficients `0, ±1`. -/
theorem laver3_upper : CP 13 (LT (K := K)) := by
  refine ((CP.term (fun x : Vec K 8 => (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7)) (fun y : Vec K 8 => (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7)) (fun w : Vec K 8 => w 7)
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 3) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 2) (fun w : Vec K 8 => (w 2 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 1) (fun w : Vec K 8 => (w 1 - w 5))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 7) (fun y : Vec K 8 => y 0) (fun w : Vec K 8 => (w 0 - w 4))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 0 + x 1)) (fun y : Vec K 8 => (y 1 + y 5)) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 3 + x 7)) (fun y : Vec K 8 => (y 1 + y 5)) (fun w : Vec K 8 => (w 5 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 0 + x 4)) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 5 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 1 + x 3 + x 5 + x 7)) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 6 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 2) (fun y : Vec K 8 => (y 0 + y 2 + y 4 + y 6)) (fun w : Vec K 8 => (w 3 - w 7))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 0) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 1 - w 5))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => x 1) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 2 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      (CP.term (fun x : Vec K 8 => (x 3 + x 7)) (fun y : Vec K 8 => (y 0 + y 4)) (fun w : Vec K 8 => (w 4 - w 6))
      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)
      CP.zero)))))))))))))).congr ?_
  funext x y w
  rw [LT_expand]
  grind

/-- Coordinates `(d₀,…,d₃,s₀,…,s₃)` on the second input: `y_j = s_j - d_j`, `y_{j+4} = d_j`. -/
def Φ (v : Vec K 8) : Vec K 8 := fun i =>
  match i with
  | ⟨0, _⟩ => v 4 - v 0
  | ⟨1, _⟩ => v 5 - v 1
  | ⟨2, _⟩ => v 6 - v 2
  | ⟨3, _⟩ => v 7 - v 3
  | ⟨4, _⟩ => v 0
  | ⟨5, _⟩ => v 1
  | ⟨6, _⟩ => v 2
  | _ => v 3

theorem Φ_lin : IsLinMap (Φ (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|_|n, h⟩ <;> simp only [Φ] <;> grind

/-- Rows `1,…,7` on columns `1,…,4`: independent of the coordinates `d`. -/
def T0 (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) : K :=
  fsum 7 fun p => fsum 4 fun j =>
    x p * v j * w (lv ⟨p.val, by omega⟩ ⟨j.val, by omega⟩)

theorem T0_expand (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) : T0 x v w =
  ((x 0 * v 0 * w 1 + (x 0 * v 1 * w 3 + (x 0 * v 2 * w 5 + (x 0 * v 3 * w 7 + 0)))) + ((x 1 * v 0 * w 2 + (x 1 * v 1 * w 3 + (x 1 * v 2 * w 6 + (x 1 * v 3 * w 7 + 0)))) + ((x 2 * v 0 * w 3 + (x 2 * v 1 * w 7 + (x 2 * v 2 * w 3 + (x 2 * v 3 * w 7 + 0)))) + ((x 3 * v 0 * w 4 + (x 3 * v 1 * w 5 + (x 3 * v 2 * w 6 + (x 3 * v 3 * w 7 + 0)))) + ((x 4 * v 0 * w 5 + (x 4 * v 1 * w 7 + (x 4 * v 2 * w 5 + (x 4 * v 3 * w 7 + 0)))) + ((x 5 * v 0 * w 6 + (x 5 * v 1 * w 7 + (x 5 * v 2 * w 6 + (x 5 * v 3 * w 7 + 0)))) + ((x 6 * v 0 * w 7 + (x 6 * v 1 * w 7 + (x 6 * v 2 * w 7 + (x 6 * v 3 * w 7 + 0)))) + 0))))))) := rfl

/-- Drop the identity row. -/
def ι (x : Vec K 7) : Vec K 8 := fun i =>
  match i with
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3
  | ⟨4, _⟩ => x 4
  | ⟨5, _⟩ => x 5
  | ⟨6, _⟩ => x 6
  | _ => 0

theorem ι_lin : IsLinMap (ι (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|_|n, h⟩ <;> simp only [ι] <;> grind

/-- Output coordinates reordered: first the outputs `2, 3, 5`, then `1, 4, 6, 7, 8`. -/
def Ψ (u : Vec K 8) : Vec K 8 := fun i =>
  match i with
  | ⟨0, _⟩ => u 3
  | ⟨1, _⟩ => u 0
  | ⟨2, _⟩ => u 1
  | ⟨3, _⟩ => u 4
  | ⟨4, _⟩ => u 2
  | ⟨5, _⟩ => u 5
  | ⟨6, _⟩ => u 6
  | _ => u 7

theorem Ψ_lin : IsLinMap (Ψ (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|_|n, h⟩ <;> simp only [Ψ] <;> grind

/-- Rows `7, 3, 5, 6, 1, 4` (row `2` omitted). -/
def κ (z : Vec K 6) : Vec K 7 := fun i =>
  match i with
  | ⟨0, _⟩ => z 4
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => z 1
  | ⟨3, _⟩ => z 5
  | ⟨4, _⟩ => z 2
  | ⟨5, _⟩ => z 3
  | _ => z 0

theorem κ_lin : IsLinMap (κ (K := K)) := by
  intro u v t
  funext i
  rcases i with ⟨_|_|_|_|_|_|_|n, h⟩ <;> simp only [κ] <;> grind

def ev (n : Nat) (j : Fin n) : Vec K n := fun i => if i = j then 1 else 0

theorem lift_cover {n k : Nat} (i : Fin (n+k)) (h : k ≤ i.val) :
    i = lift k ⟨i.val - k, by omega⟩ := by
  apply Fin.ext
  rw [lift_val]
  show i.val = i.val - k + k
  omega

/-- Stage 1: the slices along `d` are `x₈ ⊗ (e_{j+4} - e_j)`, hence separating. -/
theorem stage1_sep (v : Vec K (4+4)) (hv : ∀ i : Fin 4, v (lift 4 i) = 0)
    (nz : ∃ i, v i ≠ 0) : ¬ ∀ w x, LT x (Φ v) w = 0 := by
  intro all
  obtain ⟨i, hi⟩ := nz
  have small : i.val < 4 := by
    apply Classical.byContradiction
    intro big
    exact hi ((congrArg v (lift_cover i (by omega))).trans (hv _))
  have e0 := all (ev 8 4) (ev 8 7)
  have e1 := all (ev 8 5) (ev 8 7)
  have e2 := all (ev 8 6) (ev 8 7)
  have e3 := all (ev 8 7) (ev 8 7)
  simp only [LT_expand, ev, Φ] at e0 e1 e2 e3
  rcases i with ⟨_|_|_|_|n, h⟩
  · exact hi (by simp at e0; grind)
  · exact hi (by simp at e1; grind)
  · exact hi (by simp at e2; grind)
  · exact hi (by simp at e3; grind)
  · omega

/-- Stage 2: deleting the identity row leaves `T0`, whatever the killed coordinates were. -/
theorem stage2_eq (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) (u : Vec K 8)
    (hu : ∀ j : Fin 4, u (lift 4 j) = v j) : LT (ι x) (Φ u) w = T0 x v w := by
  have h0 : u 4 = v 0 := hu 0
  have h1 : u 5 = v 1 := hu 1
  have h2 : u 6 = v 2 := hu 2
  have h3 : u 7 = v 3 := hu 3
  rw [LT_expand, T0_expand]
  simp only [ι, Φ]
  grind

/-- Stage 3: the output slices for `2, 3, 5` are `x₁s₁, x₂s₁, x₄s₁`, hence separating. -/
theorem stage3_sep (u : Vec K (5+3)) (hu : ∀ i : Fin 5, u (lift 3 i) = 0)
    (nz : ∃ i, u i ≠ 0) : ¬ ∀ (x : Vec K 7) (v : Vec K 4), T0 x v (Ψ u) = 0 := by
  intro all
  obtain ⟨i, hi⟩ := nz
  have small : i.val < 3 := by
    apply Classical.byContradiction
    intro big
    exact hi ((congrArg u (lift_cover i (by omega))).trans (hu _))
  have e0 := all (ev 7 0) (ev 4 0)
  have e1 := all (ev 7 1) (ev 4 0)
  have e2 := all (ev 7 3) (ev 4 0)
  simp only [T0_expand, ev, Ψ] at e0 e1 e2
  rcases i with ⟨_|_|_|n, h⟩
  · exact hi (by simp at e0; grind)
  · exact hi (by simp at e1; grind)
  · exact hi (by simp at e2; grind)
  · omega

/-- Stage 4: rows `7, 3, 5, 6, 1, 4` remain independent for every complement. -/
theorem stage4_sep (s : Vec K 5 → Vec K (5+3)) (hs : ∀ x (i : Fin 5), s x (lift 3 i) = x i)
    (z : Vec K 6) (zero : ∀ (ω : Vec K 5) (v : Vec K 4), T0 (κ z) v (Ψ (s ω)) = 0) :
    ∀ i, z i = 0 := by
  have tail : ∀ (ω : Vec K 5), s ω 3 = ω 0 ∧ s ω 4 = ω 1 ∧ s ω 5 = ω 2 ∧ s ω 6 = ω 3 ∧
      s ω 7 = ω 4 := fun ω => ⟨hs ω 0, hs ω 1, hs ω 2, hs ω 3, hs ω 4⟩
  obtain ⟨a3, a4, a5, a6, a7⟩ := tail (ev 5 1)
  obtain ⟨b3, b4, b5, b6, b7⟩ := tail (ev 5 2)
  obtain ⟨c3, c4, c5, c6, c7⟩ := tail (ev 5 3)
  obtain ⟨d3, d4, d5, d6, d7⟩ := tail (ev 5 4)
  have za1 := zero (ev 5 1) (ev 4 1)
  have zb1 := zero (ev 5 2) (ev 4 1)
  have za0 := zero (ev 5 1) (ev 4 0)
  have zb0 := zero (ev 5 2) (ev 4 0)
  have zc0 := zero (ev 5 3) (ev 4 0)
  have zd0 := zero (ev 5 4) (ev 4 0)
  simp only [T0_expand, ev, Ψ, κ] at za1 zb1 za0 zb0 zc0 zd0
  simp only [ev] at a3 a4 a5 a6 a7 b3 b4 b5 b6 b7 c3 c4 c5 c6 c7 d3 d4 d5 d6 d7
  simp at za1 zb1 za0 zb0 zc0 zd0 a3 a4 a5 a6 a7 b3 b4 b5 b6 b7 c3 c4 c5 c6 c7 d3 d4 d5 d6 d7
  have z4 : z 4 = 0 := by grind
  have z5 : z 5 = 0 := by grind
  have z1 : z 1 = 0 := by grind
  have z2 : z 2 = 0 := by grind
  have z3 : z 3 = 0 := by grind
  have z0 : z 0 = 0 := by grind
  intro i
  rcases i with ⟨_|_|_|_|_|_|n, h⟩
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · omega

/-- **Lower bound.** Any decomposition of the width-3 Laver tensor has at least 13 terms. -/
theorem laver3_lower {r : Nat} (h : CP r (LT (K := K))) : 13 ≤ r := by
  -- stage 1: second input first, in coordinates `(d, s)`
  have c1 : CP r (fun (v : Vec K (4+4)) (w : Vec K 8) (x : Vec K 8) => LT x (Φ v) w) :=
    h.rot.pre Φ Φ_lin
  obtain ⟨s4, l4, t4, r1, e1, cp1⟩ := kill 4 c1 stage1_sep
  -- stage 2: first input first, identity row deleted
  have c2 : CP r1 (fun (x : Vec K 7) (v : Vec K 4) (w : Vec K 8) => T0 x v w) := by
    refine (cp1.rot.rot.pre ι ι_lin).congr ?_
    funext x v w
    exact stage2_eq x v w (s4 v) (t4 v)
  -- stage 3: output first, coordinates `2, 3, 5` killed
  have c3 : CP r1 (fun (u : Vec K (5+3)) (x : Vec K 7) (v : Vec K 4) => T0 x v (Ψ u)) :=
    c2.rot.rot.pre Ψ Ψ_lin
  obtain ⟨s3, l3, t3, r2, e2, cp2⟩ := kill 3 c3 stage3_sep
  -- stage 4: six independent rows
  have c4 : CP r2 (fun (z : Vec K 6) (ω : Vec K 5) (v : Vec K 4) => T0 (κ z) v (Ψ (s3 ω))) := by
    refine (cp2.rot.pre κ κ_lin).congr ?_
    rfl
  have six : 6 ≤ r2 := flat_lower (cp2.rot.pre κ κ_lin) fun z e => stage4_sep s3 t3 z
    fun ω v => e ω v
  omega

/-- **Exact rank.** Over every field the width-3 Laver tensor has rank exactly 13. -/
theorem laver3_rank : CP 13 (LT (K := K)) ∧ ∀ r, CP r (LT (K := K)) → 13 ≤ r :=
  ⟨laver3_upper, fun _ h => laver3_lower h⟩

end Laver3

end LaverRank
