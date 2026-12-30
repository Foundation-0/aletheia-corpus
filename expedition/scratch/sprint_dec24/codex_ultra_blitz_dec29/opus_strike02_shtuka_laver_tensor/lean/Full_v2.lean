import Init

namespace LaverRank
open Lean.Grind

section Frame
variable {K : Type} [Field K]

abbrev Vec (K : Type) (n : Nat) := Fin n → K

def IsLin {n : Nat} (f : Vec K n → K) : Prop :=
  ∀ (u v : Vec K n) (t : K), f (fun i => u i + t * v i) = f u + t * f v

def IsLinMap {n m : Nat} (L : Vec K n → Vec K m) : Prop :=
  ∀ (u v : Vec K n) (t : K), L (fun i => u i + t * v i) = fun j => L u j + t * L v j

abbrev Tri (K : Type) (a b c : Nat) := Vec K a → Vec K b → Vec K c → K

inductive CP {a b c : Nat} : Nat → Tri K a b c → Prop where
  | zero : CP 0 (fun _ _ _ => 0)
  | term {r : Nat} {T : Tri K a b c} (f : Vec K a → K) (g : Vec K b → K) (h : Vec K c → K)
      (hf : IsLin f) (hg : IsLin g) (hh : IsLin h) (rest : CP r T) :
      CP (r+1) (fun x y z => f x * g y * h z + T x y z)

theorem CP.congr {a b c r : Nat} {T U : Tri K a b c} (h : CP r T) (e : T = U) : CP r U := e ▸ h

theorem CP.rot {a b c r : Nat} {T : Tri K a b c} (h : CP r T) :
    CP r (fun y z x => T x y z) := by
  induction h with
  | zero => exact CP.zero
  | @term r T f g h hf hg hh _ ih =>
    refine (CP.term g h f hg hh hf ih).congr ?_
    funext y z x
    grind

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

def lift : (k : Nat) → Fin n → Fin (n+k)
  | 0, i => i
  | k+1, i => (lift k i).succ

theorem lift_val : ∀ (k : Nat) (i : Fin n), (lift k i).val = i.val + k
  | 0, _ => rfl
  | k+1, i => by
    show (lift k i).val + 1 = i.val + (k+1)
    rw [lift_val k i]; omega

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

section Laver3
variable {K : Type} [Field K]

def fsum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + fsum n (fun i => f i.succ)

def lvN : Nat → Nat → Nat
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 5 | 0, 3 => 7
  | 0, 4 => 1 | 0, 5 => 3 | 0, 6 => 5 | 0, 7 => 7
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 6 | 1, 3 => 7
  | 1, 4 => 2 | 1, 5 => 3 | 1, 6 => 6 | 1, 7 => 7
  | 2, 0 => 3 | 2, 1 => 7 | 2, 2 => 3 | 2, 3 => 7
  | 2, 4 => 3 | 2, 5 => 7 | 2, 6 => 3 | 2, 7 => 7
  | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 6 | 3, 3 => 7
  | 3, 4 => 4 | 3, 5 => 5 | 3, 6 => 6 | 3, 7 => 7
  | 4, 0 => 5 | 4, 1 => 7 | 4, 2 => 5 | 4, 3 => 7
  | 4, 4 => 5 | 4, 5 => 7 | 4, 6 => 5 | 4, 7 => 7
  | 5, 0 => 6 | 5, 1 => 7 | 5, 2 => 6 | 5, 3 => 7
  | 5, 4 => 6 | 5, 5 => 7 | 5, 6 => 6 | 5, 7 => 7
  | 6, 0 => 7 | 6, 1 => 7 | 6, 2 => 7 | 6, 3 => 7
  | 6, 4 => 7 | 6, 5 => 7 | 6, 6 => 7 | 6, 7 => 7
  | 7, 0 => 0 | 7, 1 => 1 | 7, 2 => 2 | 7, 3 => 3
  | 7, 4 => 4 | 7, 5 => 5 | 7, 6 => 6 | 7, 7 => 7
  | _, _ => 0

def lv (p q : Fin 8) : Fin 8 := ⟨lvN p.val q.val % 8, Nat.mod_lt _ (by decide)⟩

theorem lv_recursion : (∀ p : Fin 8, lv p 0 = p + 1) ∧
    ∀ p q : Fin 8, q ≠ 7 → lv p (q + 1) = lv (lv p q) (p + 1) := by decide

theorem lv_left_distributive : ∀ a b c : Fin 8, lv a (lv b c) = lv (lv a b) (lv a c) := by decide

theorem lv_identity_row : ∀ q : Fin 8, lv 7 q = q := by decide

theorem lv_period : ∀ p q : Fin 8, p ≠ 7 → lv p (q + 4) = lv p q := by decide

theorem lv_column_one_only : ∀ p q : Fin 8, p ≠ 7 →
    (lv p q = 1 → p = 0 ∧ (q = 0 ∨ q = 4)) ∧ (lv p q = 2 → p = 1 ∧ (q = 0 ∨ q = 4)) ∧
    (lv p q = 4 → p = 3 ∧ (q = 0 ∨ q = 4)) := by decide

def LT (x y w : Vec K 8) : K := fsum 8 fun p => fsum 8 fun q => x p * y q * w (lv p q)

def ev (n : Nat) (j : Fin n) : Vec K n := fun i => if i = j then 1 else 0

/-! ### Helper lemmas for finite sums -/

theorem fsum_zero {n : Nat} : fsum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum, ih, Semiring.add_zero]

theorem fsum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => rw [fsum, fsum, Semiring.mul_zero]
  | succ n ih => rw [fsum, fsum, ih, Semiring.left_distrib]

theorem fsum_ev_mul {n : Nat} (j : Fin n) (g : Fin n → K) :
    fsum n (fun i => (ev (K := K) n j) i * g i) = g j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [fsum]
    refine Fin.cases ?_ (fun k => ?_) j
    · have hhead : (ev (K := K) (n+1) (0 : Fin (n+1))) 0 = (1 : K) := by simp [ev]
      have htail : ∀ i : Fin n, (ev (K := K) (n+1) (0 : Fin (n+1))) i.succ = (0 : K) := by
        intro i; dsimp [ev]; rw [ite_eq_right (α := K) (Fin.succ_ne_zero i)]
      rw [hhead]
      have hzero : (fun i : Fin n => (ev (K := K) (n+1) (0 : Fin (n+1))) i.succ * g i.succ) = (fun _ => (0 : K)) := by
        funext i; rw [htail i, Semiring.zero_mul]
      rw [hzero, fsum_zero]
      grind
    · have hhead : (ev (K := K) (n+1) k.succ) 0 = (0 : K) := by
        dsimp [ev]; exact ite_eq_right (α := K) (Fin.succ_ne_zero k).symm
      have htail : ∀ i : Fin n, (ev (K := K) (n+1) k.succ) i.succ = (ev (K := K) n k) i := by
        intro i
        dsimp [ev]
        by_cases h : i = k
        · subst h; simp
        · have hne : i.succ ≠ k.succ := by
            intro hEq; apply h; exact Fin.succ_inj.mp hEq
          rw [ite_eq_right (α := K) hne, ite_eq_right (α := K) h]
      rw [hhead]
      have hzero : (fun i : Fin n => (ev (K := K) (n+1) k.succ) i.succ * g i.succ) =
                  (fun i : Fin n => (ev (K := K) n k) i * g i.succ) := by
        funext i; rw [htail i]
      rw [hzero]
      rw [Semiring.zero_mul]
      rw [ih k (fun i => g i.succ)]
      grind

/-! ### Evaluation of LT and T0 at basis vectors -/

theorem LT_ev_ev (p q : Fin 8) (w : Vec K 8) : LT (ev (K := K) 8 p) (ev (K := K) 8 q) w = w (lv p q) := by
  rw [LT]
  have hinner : ∀ p' : Fin 8, (fsum 8 fun q' => (ev (K := K) 8 p) p' * (ev (K := K) 8 q) q' * w (lv p' q')) =
      (ev (K := K) 8 p) p' * (fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q')) := by
    intro p'
    calc
      fsum 8 (fun q' => (ev (K := K) 8 p) p' * (ev (K := K) 8 q) q' * w (lv p' q'))
          = fsum 8 (fun q' => (ev (K := K) 8 p) p' * ((ev (K := K) 8 q) q' * w (lv p' q'))) := by
            refine congrArg (fsum 8) (funext fun q' => ?_)
            rw [Semiring.mul_assoc]
      _ = (ev (K := K) 8 p) p' * (fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q')) := by
            rw [fsum_mul_left]
  have houter : (fun p' : Fin 8 => fsum 8 fun q' => (ev (K := K) 8 p) p' * (ev (K := K) 8 q) q' * w (lv p' q')) =
      (fun p' : Fin 8 => (ev (K := K) 8 p) p' * (fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q'))) := by
    funext p'; rw [hinner p']
  rw [houter]
  rw [fsum_ev_mul p (fun p' => fsum 8 fun q' => (ev (K := K) 8 q) q' * w (lv p' q'))]
  rw [fsum_ev_mul q (fun q' => w (lv p q'))]

/-- LT with identity row (p=7) on leg 1 and basis vector on leg 3 picks out `y r`. -/
theorem LT_ev7_ev (y : Vec K 8) (r : Fin 8) : LT (ev (K := K) 8 7) y (ev (K := K) 8 r) = y r := by
  rw [LT]
  have hinner : ∀ p' : Fin 8, (fsum 8 fun q => (ev (K := K) 8 7) p' * y q * (ev (K := K) 8 r) (lv p' q)) =
      (ev (K := K) 8 7) p' * (fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q)) := by
    intro p'
    calc
      fsum 8 (fun q => (ev (K := K) 8 7) p' * y q * (ev (K := K) 8 r) (lv p' q))
          = fsum 8 (fun q => (ev (K := K) 8 7) p' * (y q * (ev (K := K) 8 r) (lv p' q))) := by
            refine congrArg (fsum 8) (funext fun q => ?_)
            rw [Semiring.mul_assoc]
      _ = (ev (K := K) 8 7) p' * (fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q)) := by
            rw [fsum_mul_left]
  have houter : (fun p' : Fin 8 => fsum 8 fun q => (ev (K := K) 8 7) p' * y q * (ev (K := K) 8 r) (lv p' q)) =
      (fun p' : Fin 8 => (ev (K := K) 8 7) p' * (fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q))) := by
    funext p'; rw [hinner p']
  rw [houter]
  rw [fsum_ev_mul 7 (fun p' => fsum 8 fun q => y q * (ev (K := K) 8 r) (lv p' q))]
  -- now: fsum 8 fun q => y q * (ev 8 r) (lv 7 q)
  have hlv : (fun q : Fin 8 => y q * (ev (K := K) 8 r) (lv 7 q)) =
            (fun q : Fin 8 => y q * (ev (K := K) 8 r) q) := by
    funext q; rw [lv_identity_row q]
  rw [hlv]
  -- now: fsum 8 fun q => y q * (ev 8 r) q = fsum 8 fun q => (ev 8 r) q * y q
  have hcomm : (fun q : Fin 8 => y q * (ev (K := K) 8 r) q) =
              (fun q : Fin 8 => (ev (K := K) 8 r) q * y q) := by
    funext q; rw [CommSemiring.mul_comm]
  rw [hcomm]
  rw [fsum_ev_mul r y]

end Laver3
end LaverRank
