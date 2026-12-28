import CodingHomology.Code
/-
Sums over all binary vectors of length `n`, and the number of vectors of a given weight.
-/
namespace CodingHomology

/-- One more entry in front. -/
def cons {α : Type} {n : Nat} (a : α) (v : Fin n → α) : Fin (n + 1) → α := Fin.cases a v

theorem cons_eta {α : Type} {n : Nat} (x : Fin (n + 1) → α) : cons (x 0) (fun i => x i.succ) = x :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

theorem cons_inj {α : Type} {n : Nat} {a b : α} {v w : Fin n → α} : cons a v = cons b w ↔ a = b ∧ v = w :=
  ⟨fun h => ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩, fun h => by rw [h.1, h.2]⟩

theorem cons_add {n : Nat} (a b : F2) (v w : Vec F2 n) : cons a v + cons b w = cons (a + b) (v + w) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- Sum over all binary vectors. -/
def total {R : Type} [CommSemiring R] : {n : Nat} → (Vec F2 n → R) → R
  | 0, f => f 0
  | _ + 1, f => total (fun v => f (cons 0 v)) + total fun v => f (cons 1 v)

section Total
variable {R : Type} [CommSemiring R] {n m : Nat}

theorem total_congr {f g : Vec F2 n → R} (h : ∀ v, f v = g v) : total f = total g := by rw [funext h]

theorem total_zero : total (fun _ : Vec F2 n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_add (f g : Vec F2 n → R) : total (fun v => f v + g v) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_mul_left (c : R) (f : Vec F2 n → R) : total (fun v => c * f v) = c * total f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_mul_right (c : R) (f : Vec F2 n → R) : total (fun v => f v * c) = total f * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

theorem total_comm (f : Vec F2 n → Vec F2 m → R) :
    total (fun v => total (f v)) = total fun w => total fun v => f v w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, total_add]

theorem total_psum (f : Vec F2 n → Nat → R) (k : Nat) :
    total (fun v => psum (f v) k) = psum (fun i => total fun v => f v i) k := by
  induction k with
  | zero => simp only [psum, total_zero]
  | succ k ih => simp only [psum, total_add, ih]

theorem total_sum (f : Vec F2 n → Fin m → R) : total (fun v => sum (f v)) = sum fun i => total fun v => f v i := by
  induction m with
  | zero => simp only [sum, total_zero]
  | succ m ih => simp only [sum, total_add, ih]

/-- Adding a fixed vector permutes the binary vectors. -/
theorem total_translate (w : Vec F2 n) (f : Vec F2 n → R) : total (fun v => f (v + w)) = total f := by
  induction n with
  | zero => exact congrArg f (funext fun i => i.elim0)
  | succ n ih =>
    have h : ∀ a v, cons a v + w = cons (a + w 0) (v + fun i => w i.succ) := fun a v => by
      rw [← cons_add, cons_eta]
    simp only [total, h]
    rw [ih _ fun v => f (cons (0 + w 0) v), ih _ fun v => f (cons (1 + w 0) v)]
    rcases F2.cases (w 0) with e | e <;> rw [e]
    · rfl
    · rw [show (0 + 1 : F2) = 1 from rfl, show (1 + 1 : F2) = 0 from rfl]; grind

/-- Picking one vector. -/
theorem total_pick (w : Vec F2 n) (f : Vec F2 n → R) : total (fun v => if v = w then f v else 0) = f w := by
  induction n with
  | zero =>
    have : (0 : Vec F2 0) = w := funext fun i => i.elim0
    subst this; exact ite_eq_left rfl
  | succ n ih =>
    have h : ∀ a v, (cons a v = w) = (a = w 0 ∧ v = fun i => w i.succ) := fun a v => by
      conv => lhs; rw [← cons_eta w]
      exact propext cons_inj
    simp only [total, h]
    have h2 : ∀ a, total (fun v => if a = w 0 ∧ v = (fun i => w i.succ) then f (cons a v) else 0)
        = if a = w 0 then f w else 0 := by
      intro a
      by_cases e : a = w 0
      · simp only [e, true_and]
        rw [ih _ fun v => f (cons (w 0) v), cons_eta, ite_eq_left trivial]
      · simp only [e, false_and, ite_false, total_zero]
    rw [h2, h2]
    rcases F2.cases (w 0) with e | e <;> rw [e]
    · rw [ite_eq_left rfl, ite_eq_right (by decide)]; grind
    · rw [ite_eq_right (by decide), ite_eq_left rfl]; grind
end Total

section Order
variable {n : Nat}

theorem total_const (c : Nat) : total (fun _ : Vec F2 n => c) = 2 ^ n * c := by
  induction n with
  | zero => simp only [total]; omega
  | succ n ih => simp only [total, ih, Nat.pow_succ]; grind

theorem total_le {f g : Vec F2 n → Nat} (h : ∀ v, f v ≤ g v) : total f ≤ total g := by
  induction n with
  | zero => exact h _
  | succ n ih => exact Nat.add_le_add (ih fun v => h _) (ih fun v => h _)

/-- Two sums with ordered terms are equal iff all terms are. -/
theorem total_eq_iff {f g : Vec F2 n → Nat} (h : ∀ v, f v ≤ g v) : total f = total g ↔ ∀ v, f v = g v := by
  refine ⟨fun e => ?_, total_congr⟩
  induction n with
  | zero => intro v; have : v = 0 := funext fun i => i.elim0
            rw [this]; exact e
  | succ n ih =>
    simp only [total] at e
    have h0 := total_le fun v => h (cons 0 v)
    have h1 := total_le fun v => h (cons 1 v)
    intro v
    rw [← cons_eta v]
    rcases F2.cases (v 0) with e' | e' <;> rw [e']
    · exact ih (fun v => h (cons 0 v)) (by omega) _
    · exact ih (fun v => h (cons 1 v)) (by omega) _

theorem term_le_total (f : Vec F2 n → Nat) (w : Vec F2 n) : f w ≤ total f := by
  have h1 := total_pick w f
  rw [← h1]
  exact total_le fun v => by split <;> omega
end Order

/-! ### Counting -/

/-- The number of binary vectors with the property `p`. -/
def count {n : Nat} (p : Vec F2 n → Prop) [DecidablePred p] : Nat := total fun v => if p v then 1 else 0

/-- Binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- The number of binary vectors of length `n` and weight at most `t`. -/
def ball (n t : Nat) : Nat := psum (choose n) (t + 1)

section Count
variable {n : Nat}

theorem count_congr {p q : Vec F2 n → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ v, p v ↔ q v) :
    count p = count q := total_congr fun v => by simp only [h v]

theorem count_le (p : Vec F2 n → Prop) [DecidablePred p] : count p ≤ 2 ^ n := by
  have := total_le (f := fun v => if p v then 1 else 0) (g := fun _ => 1) fun v => by split <;> omega
  rwa [total_const, Nat.mul_one] at this

theorem wt_cons (a : F2) (v : Vec F2 n) : wt (cons a v) = (if a = 0 then 0 else 1) + wt v := rfl

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    show choose n k + choose n (k + 1) = 0
    rw [ih (by omega), ih (by omega)]

/-- `n choose k` counts the vectors of weight `k`. -/
theorem count_weight (n k : Nat) : count (fun v : Vec F2 n => wt v = k) = choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    have e0 : ∀ v : Vec F2 n, wt (cons 0 v) = wt v := fun v => by rw [wt_cons, ite_eq_left rfl, Nat.zero_add]
    have e1 : ∀ v : Vec F2 n, wt (cons 1 v) = 1 + wt v := fun v => by rw [wt_cons, ite_eq_right (by decide)]
    unfold count at *
    simp only [total, e0, e1]
    cases k with
    | zero =>
      have h0 := ih 0
      rw [choose_zero] at h0 ⊢
      have : total (fun v : Vec F2 n => if 1 + wt v = 0 then 1 else 0) = 0 := by
        refine (total_congr fun v => ?_).trans total_zero
        exact ite_eq_right (c := 1 + wt v = 0) (by omega)
      rw [this]; exact h0
    | succ k =>
      show _ = choose n k + choose n (k + 1)
      rw [← ih k, ← ih (k + 1), Nat.add_comm]
      congr 1
      exact total_congr fun v => by simp only [show (1 + wt v = k + 1) = (wt v = k) from propext (by omega)]

theorem ind_psum (w t : Nat) : (if w < t then 1 else 0) = psum (fun i => if w = i then 1 else 0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [psum, ← ih]
    split <;> split <;> split <;> omega

/-- `ball n t` counts the vectors of weight at most `t`. -/
theorem count_ball (n t : Nat) : count (fun v : Vec F2 n => wt v ≤ t) = ball n t := by
  unfold count ball
  have h : ∀ v : Vec F2 n, (if wt v ≤ t then 1 else 0) = psum (fun i => if wt v = i then 1 else 0) (t + 1) := fun v => by
    rw [← ind_psum]; congr 1; exact propext Nat.lt_succ_iff.symm
  rw [total_congr h, total_psum]
  exact psum_congr fun k _ => count_weight n k

theorem f2_sub {n : Nat} (x y : Vec F2 n) : x - y = x + y := by funext i; simp only [sub_at, add_at]; grind

/-- `ball n t` counts the vectors at distance at most `t` from any vector. -/
theorem count_near (c : Vec F2 n) (t : Nat) : count (fun v => dist v c ≤ t) = ball n t := by
  rw [← count_ball]
  unfold count
  rw [← total_translate c fun v => if wt v ≤ t then 1 else 0]
  exact total_congr fun v => by show (if wt (v - c) ≤ t then 1 else 0) = _; rw [f2_sub]

/-- Rows of Pascal's triangle add up to powers of 2. -/
theorem ball_full (n : Nat) : ball n n = 2 ^ n := by
  rw [← count_ball]
  unfold count
  rw [total_congr (g := fun _ => 1) fun v => ite_eq_left (wt_le v), total_const, Nat.mul_one]

theorem ball_pos (n t : Nat) : 0 < ball n t := by
  rw [← count_ball]
  have := term_le_total (fun v : Vec F2 n => if wt v ≤ t then 1 else 0) 0
  simp only [wt_zero, Nat.zero_le, ite_true] at this
  exact this

theorem ball_mono {n s t : Nat} (h : s ≤ t) : ball n s ≤ ball n t := by
  rw [← count_ball, ← count_ball]
  exact total_le fun v => by split <;> split <;> omega
end Count

/-! ### All binary vectors as a list -/

/-- All binary vectors of length `n`. -/
def vectors : (n : Nat) → List (Vec F2 n)
  | 0 => [0]
  | n + 1 => (vectors n).map (cons 0) ++ (vectors n).map (cons 1)

theorem mem_vectors {n : Nat} (v : Vec F2 n) : v ∈ vectors n := by
  induction n with
  | zero => exact List.mem_singleton.2 (funext fun i => i.elim0)
  | succ n ih =>
    rw [← cons_eta v]
    unfold vectors
    rcases F2.cases (v 0) with e | e <;> rw [e]
    · exact List.mem_append_left _ (List.mem_map_of_mem (ih _))
    · exact List.mem_append_right _ (List.mem_map_of_mem (ih _))

theorem length_vectors (n : Nat) : (vectors n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vectors, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem nodup_vectors (n : Nat) : (vectors n).Nodup := by
  induction n with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih =>
    unfold vectors List.Nodup
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact ih.imp fun h e => h (cons_inj.1 e).2
    · rw [List.pairwise_map]; exact ih.imp fun h e => h (cons_inj.1 e).2
    · intro a ha b hb e
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hb
      exact absurd (cons_inj.1 e).1 (by decide)

instance {n : Nat} (p : Vec F2 n → Prop) [DecidablePred p] : Decidable (∀ v, p v) :=
  decidable_of_iff (∀ v ∈ vectors n, p v) ⟨fun h v => h v (mem_vectors v), fun h v _ => h v⟩

instance {n : Nat} (p : Vec F2 n → Prop) [DecidablePred p] : Decidable (∃ v, p v) :=
  decidable_of_iff (∃ v ∈ vectors n, p v) ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, mem_vectors v, h⟩⟩

end CodingHomology
