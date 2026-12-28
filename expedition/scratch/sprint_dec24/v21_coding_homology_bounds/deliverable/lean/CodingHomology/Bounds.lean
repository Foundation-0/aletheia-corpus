import CodingHomology.Cube
/-
Upper bounds on the size of a binary code with a given distance (Singleton, Hamming, Plotkin), and the lower bound of
Gilbert and Varshamov with the greedy code that attains it. Codes are lists of words; linear codes are a special case.
-/
namespace CodingHomology

/-- Any two words of the list are at distance at least `d`. -/
def Separated {n : Nat} (d : Nat) (C : List (Vec F2 n)) : Prop := C.Pairwise fun x y => d ≤ dist x y

instance {n d : Nat} (C : List (Vec F2 n)) : Decidable (Separated d C) := by unfold Separated; infer_instance

/-- Sum over a list. -/
def lsum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + lsum f l

section Lists
variable {α β : Type}

theorem lsum_const (c : Nat) (l : List α) : lsum (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp only [lsum, List.length_nil]; omega
  | cons a l ih => simp only [lsum, ih, List.length_cons, Nat.succ_mul]; omega

theorem lsum_add (f g : α → Nat) (l : List α) : lsum (fun a => f a + g a) l = lsum f l + lsum g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum, ih]; omega

theorem lsum_congr {f g : α → Nat} {l : List α} (h : ∀ a ∈ l, f a = g a) : lsum f l = lsum g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum]; rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem lsum_le {f g : α → Nat} {l : List α} (h : ∀ a ∈ l, f a ≤ g a) : lsum f l ≤ lsum g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem lsum_sum {m : Nat} (f : α → Fin m → Nat) (l : List α) : lsum (fun a => sum (f a)) l = sum fun i => lsum (fun a => f a i) l := by
  induction l with
  | nil => exact sum_zero.symm
  | cons a l ih => simp only [lsum, ih, sum_add]

theorem total_lsum {n : Nat} (f : Vec F2 n → α → Nat) (l : List α) :
    total (fun v => lsum (f v) l) = lsum (fun a => total fun v => f v a) l := by
  induction l with
  | nil => exact total_zero
  | cons a l ih => simp only [lsum, total_add, ih]

theorem lsum_pos {f : α → Nat} {l : List α} : 0 < lsum f l ↔ ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp only [lsum]; exact ⟨fun h => absurd h (by omega), fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | cons a l ih =>
    simp only [lsum, List.mem_cons]
    constructor
    · intro h
      by_cases h0 : 0 < f a
      · exact ⟨a, .inl rfl, h0⟩
      · obtain ⟨b, hb, h1⟩ := ih.1 (by omega); exact ⟨b, .inr hb, h1⟩
    · rintro ⟨b, rfl | hb, h1⟩
      · omega
      · have := ih.2 ⟨b, hb, h1⟩; omega

/-- If a property excludes itself between any two members, at most one member has it. -/
theorem lsum_le_one {p : α → Prop} [DecidablePred p] {l : List α} (h : l.Pairwise fun a b => ¬ (p a ∧ p b)) :
    lsum (fun a => if p a then 1 else 0) l ≤ 1 := by
  induction l with
  | nil => simp only [lsum]; omega
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    simp only [lsum]
    by_cases ha : p a
    · have : lsum (fun b => if p b then 1 else 0) l = 0 := by
        rw [lsum_congr (g := fun _ => 0) fun b hb => ite_eq_right fun hp => h.1 b hb ⟨ha, hp⟩, lsum_const]; omega
      rw [ite_eq_left ha, this]; omega
    · rw [ite_eq_right ha]; have := ih h.2; omega
end Lists

/-! ### Linear codes as lists -/

section Linear
variable {n k d : Nat}

/-- The words of a code with a basis, as a list of `2 ^ k` words. -/
def words (B : Mat F2 n k) : List (Vec F2 n) := (vectors k).map (mv B)

theorem length_words (B : Mat F2 n k) : (words B).length = 2 ^ k := by
  unfold words; rw [List.length_map, length_vectors]

theorem mem_words {B : Mat F2 n k} {v : Vec F2 n} : v ∈ words B ↔ Im B v := by
  unfold words; rw [List.mem_map]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, mem_vectors x, h⟩⟩

/-- A linear code of dimension `k` and distance at least `d` is a list of `2 ^ k` words with separation `d`. -/
theorem linear_list {C : Vec F2 n → Prop} (hC : Subspace C) (hk : HasDim C k) (hd : DistGe C d) :
    ∃ L : List (Vec F2 n), L.length = 2 ^ k ∧ Separated d L ∧ ∀ v, v ∈ L ↔ C v := by
  obtain ⟨B, hB, h⟩ := hk
  refine ⟨words B, length_words B, ?_, fun v => mem_words.trans (h v).symm⟩
  unfold Separated words
  rw [List.pairwise_map]
  refine (nodup_vectors k).imp fun {x y} hne => ?_
  exact (distGe_iff hC).1 hd _ _ ((h _).2 ⟨x, rfl⟩) ((h _).2 ⟨y, rfl⟩) fun e => hne (hB.eq e)

end Linear

/-! ### The Singleton bound -/

section Singleton
variable {n d : Nat}

theorem nodup_length {n : Nat} {L : List (Vec F2 n)} (h : L.Nodup) : L.length ≤ 2 ^ n := by
  have h1 : ∀ v : Vec F2 n, lsum (fun c => if v = c then 1 else 0) L ≤ 1 := fun v =>
    lsum_le_one (h.imp fun hne ⟨e1, e2⟩ => hne (e1.symm.trans e2))
  have h2 := total_le h1
  rw [total_const, total_lsum, lsum_congr (g := fun _ => 1) fun c _ => total_pick c fun _ => 1, lsum_const] at h2
  omega

/-- **The Singleton bound.** Words at distance at least `d` stay different after `d - 1` entries are removed. -/
theorem singleton_bound {C : List (Vec F2 n)} (h : Separated d C) (h1 : 1 ≤ d) (h2 : d ≤ n + 1) :
    C.length ≤ 2 ^ (n + 1 - d) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + (d - 1) := ⟨n - (d - 1), by omega⟩
  have e : a + (d - 1) + 1 - d = a := by omega
  rw [e, ← List.length_map (f := left (m := a) (n := d - 1))]
  refine nodup_length ?_
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {x y} hd e => ?_) h
  have h3 : dist x y = wt (left (x - y)) + wt (right (x - y)) := by
    rw [← wt_join, join_left_right]; rfl
  have h4 : left (x - y) = (0 : Vec F2 a) := by
    show left x - left y = 0
    rw [e, vec_sub_self]
  have h5 := wt_le (right (x - y))
  rw [h4, wt_zero] at h3
  omega

/-- The Singleton bound `k + d ≤ n + 1` for linear codes over any field. -/
theorem singleton_linear {K : Type} [Field K] [DecidableEq K] {C : Vec K n → Prop} {k : Nat} (h : IsCode C k d) :
    k + d ≤ n + 1 := by
  obtain ⟨_, ⟨B, hB, hC⟩, hd, c, hc, hc0, rfl⟩ := h
  apply Nat.le_of_not_lt
  intro hlt
  have hw := wt_le c
  -- a combination of the basis that vanishes on the first k - 1 places
  obtain ⟨a, b, rfl, hk⟩ : ∃ a b, n = a + b ∧ k = a + 1 := ⟨k - 1, n + 1 - k, by have := hB.le; omega, by omega⟩
  obtain ⟨x, hx, h0⟩ := wide_kernel (show a < k by omega) fun i : Fin a => B ⟨i.val, by omega⟩
  have h1 := hd _ ((hC _).2 ⟨x, rfl⟩) fun e => hx (hB x e)
  have h2 : wt (mv B x) = wt (left (mv B x)) + wt (right (mv B x)) := by rw [← wt_join, join_left_right]
  have h3 : left (mv B x) = (0 : Vec K a) := h0
  have h4 := wt_le (right (mv B x))
  rw [h3, wt_zero] at h2
  omega
end Singleton

/-! ### The Hamming bound -/

section Hamming
variable {n d t : Nat}

/-- Balls of radius `t` around words at distance at least `2 t + 1` do not meet. -/
theorem near_one {C : List (Vec F2 n)} (h : Separated (2 * t + 1) C) (v : Vec F2 n) :
    lsum (fun c => if dist v c ≤ t then 1 else 0) C ≤ 1 := by
  refine lsum_le_one (List.Pairwise.imp (fun {x y} hd ⟨h1, h2⟩ => ?_) h)
  have := dist_triangle x v y
  rw [dist_comm x v] at this; omega

theorem ball_sum (C : List (Vec F2 n)) (t : Nat) :
    total (fun v => lsum (fun c => if dist v c ≤ t then 1 else 0) C) = C.length * ball n t := by
  rw [total_lsum]
  exact (lsum_congr fun c _ => count_near c t).trans (lsum_const _ C)

/-- **The Hamming bound.** -/
theorem hamming_bound {C : List (Vec F2 n)} (h : Separated (2 * t + 1) C) : C.length * ball n t ≤ 2 ^ n := by
  rw [← ball_sum]
  have := total_le (near_one h)
  rwa [total_const, Nat.mul_one] at this

/-- **Perfect codes.** The Hamming bound is an equality iff every vector is within distance `t` of some word. -/
theorem perfect_iff {C : List (Vec F2 n)} (h : Separated (2 * t + 1) C) :
    C.length * ball n t = 2 ^ n ↔ ∀ v, ∃ c ∈ C, dist v c ≤ t := by
  have h1 := total_eq_iff (near_one h)
  rw [total_const, Nat.mul_one, ball_sum] at h1
  rw [h1]
  refine forall_congr' fun v => ?_
  have h2 := near_one h v
  have h3 := lsum_pos (f := fun c => if dist v c ≤ t then 1 else 0) (l := C)
  constructor
  · intro e
    obtain ⟨c, hc, h4⟩ := h3.1 (by omega)
    refine ⟨c, hc, ?_⟩
    split at h4
    · assumption
    · omega
  · rintro ⟨c, hc, h4⟩
    have := h3.2 ⟨c, hc, by rw [ite_eq_left h4]; omega⟩
    omega

/-- The Hamming bound for linear codes. -/
theorem hamming_linear {C : Vec F2 n → Prop} {k : Nat} (h : IsCode C k d) (hd : 2 * t + 1 ≤ d) :
    2 ^ k * ball n t ≤ 2 ^ n := by
  obtain ⟨L, h1, h2, _⟩ := linear_list h.subspace h.dim h.dist.1
  rw [← h1]
  exact hamming_bound (List.Pairwise.imp (fun h => Nat.le_trans hd h) h2)
end Hamming

/-! ### The Plotkin bound -/

section Plotkin
variable {n d : Nat}

/-- Sum of the distances over all ordered pairs. -/
def distances (C : List (Vec F2 n)) : Nat := lsum (fun x => lsum (fun y => dist x y) C) C

theorem distances_ge {C : List (Vec F2 n)} (h : Separated d C) : C.length * (C.length - 1) * d ≤ distances C := by
  induction C with
  | nil => simp only [List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
  | cons a C ih =>
    unfold Separated at h
    rw [List.pairwise_cons] at h
    have h1 := ih h.2
    have h2 : C.length * d ≤ lsum (fun y => dist a y) C := by
      rw [← lsum_const]; exact lsum_le h.1
    have h3 : lsum (fun x => dist x a) C = lsum (fun y => dist a y) C := lsum_congr fun x _ => dist_comm x a
    have h4 : distances (a :: C) = dist a a + lsum (fun y => dist a y) C + (lsum (fun x => dist x a) C + distances C) := by
      unfold distances; simp only [lsum]; rw [lsum_add]
    rw [h4, h3, dist_self, List.length_cons, Nat.add_sub_cancel]
    cases hC : C.length with
    | zero => simp only [Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
    | succ m =>
      rw [hC, Nat.add_sub_cancel] at h1
      rw [hC] at h2
      have : (m + 1 + 1) * (m + 1) * d = (m + 1) * m * d + 2 * ((m + 1) * d) := by grind
      omega

/-- The words with entry 1 at place `i`. -/
def ones (C : List (Vec F2 n)) (i : Fin n) : Nat := lsum (fun x => if x i = 0 then 0 else 1) C

theorem ones_le (C : List (Vec F2 n)) (i : Fin n) : ones C i ≤ C.length := by
  have := lsum_le (l := C) (f := fun x => if x i = 0 then 0 else 1) (g := fun _ => 1) fun x _ => by split <;> omega
  rw [lsum_const] at this; unfold ones; omega

theorem differ (a b : F2) : (if a - b = 0 then 0 else 1) = if a = 0 then (if b = 0 then 0 else 1) else if b = 0 then 1 else 0 := by
  rcases F2.cases a with e1 | e1 <;> rcases F2.cases b with e2 | e2 <;> subst e1 <;> subst e2 <;> decide

theorem distances_eq (C : List (Vec F2 n)) :
    distances C = sum fun i => 2 * (ones C i * (C.length - ones C i)) := by
  unfold distances dist wt
  rw [lsum_congr fun x _ => lsum_sum (fun y i => if (x - y) i = 0 then 0 else 1) C,
    lsum_sum fun x i => lsum (fun y => if (x - y) i = 0 then 0 else 1) C]
  refine sum_congr fun i => ?_
  have inner : ∀ x : Vec F2 n, ∀ L : List (Vec F2 n), lsum (fun y => if (x - y) i = 0 then 0 else 1) L
      = if x i = 0 then ones L i else L.length - ones L i := by
    intro x L
    induction L with
    | nil => simp only [lsum, ones, List.length_nil]; split <;> rfl
    | cons y L ih =>
      have h1 := ones_le L i
      have h2 : ones (y :: L) i = (if y i = 0 then 0 else 1) + ones L i := rfl
      have h3 : (if (x - y) i = 0 then 0 else 1) = if x i = 0 then (if y i = 0 then 0 else 1) else if y i = 0 then 1 else 0 :=
        differ (x i) (y i)
      simp only [lsum, ih, h2, h3, List.length_cons]
      split <;> split <;> omega
  rw [lsum_congr fun x _ => inner x C]
  have outer : ∀ a b : Nat, ∀ L : List (Vec F2 n), lsum (fun x => if x i = 0 then a else b) L
      = (L.length - ones L i) * a + ones L i * b := by
    intro a b L
    induction L with
    | nil => simp only [lsum, ones, List.length_nil, Nat.zero_sub, Nat.zero_mul]
    | cons y L ih =>
      have h1 := ones_le L i
      have h2 : ones (y :: L) i = (if y i = 0 then 0 else 1) + ones L i := rfl
      simp only [lsum, ih, h2, List.length_cons]
      split
      · rw [Nat.zero_add, Nat.succ_sub h1, Nat.succ_mul]; omega
      · rw [Nat.add_comm 1, Nat.add_sub_add_right, Nat.succ_mul]; omega
  rw [outer, Nat.mul_comm (C.length - ones C i)]; omega

theorem product_le (z w : Nat) : 4 * (z * w) ≤ (z + w) * (z + w) := by
  rcases Nat.le_total z w with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h; grind

theorem product_odd (z w m : Nat) (h : z + w = 2 * m + 1) : z * w ≤ m * (m + 1) := by
  rcases Nat.le_total z w with h1 | h1
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨f, rfl⟩ : ∃ f, e = 2 * f + 1 := ⟨m - z, by omega⟩
    have : m = z + f := by omega
    subst this; grind
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨f, rfl⟩ : ∃ f, e = 2 * f + 1 := ⟨m - w, by omega⟩
    have : m = w + f := by omega
    subst this; grind

theorem mul_cancel {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := Nat.le_of_mul_le_mul_left h hc

/-- **The Plotkin bound.** For `n < 2 d` a code has at most `2 ⌊d / (2 d - n)⌋` words. The condition `d ≤ n` only
excludes the code with a single word and a meaningless distance. -/
theorem plotkin_bound {C : List (Vec F2 n)} (h : Separated d C) (h1 : n < 2 * d) (h2 : d ≤ n) :
    C.length ≤ 2 * (d / (2 * d - n)) := by
  have lower := distances_ge h
  rw [distances_eq] at lower
  obtain ⟨g, hg⟩ : ∃ g, 2 * d = n + g := ⟨2 * d - n, by omega⟩
  have hg0 : 0 < g := by omega
  have hgn : 2 * d - n = g := by omega
  rw [hgn]
  have goal : ∀ m, m * g ≤ d → m ≤ d / g := fun m hm => (Nat.le_div_iff_mul_le hg0).2 hm
  rcases Nat.mod_two_eq_zero_or_one C.length with hM | hM
  · obtain ⟨m, hm⟩ : ∃ m, C.length = 2 * m := ⟨C.length / 2, by omega⟩
    have upper : sum (fun i => 2 * (ones C i * (C.length - ones C i))) ≤ n * (2 * (m * m)) := by
      rw [← sum_const]
      refine sum_le fun i => ?_
      have h3 := product_le (ones C i) (C.length - ones C i)
      have h4 := ones_le C i
      rw [show ones C i + (C.length - ones C i) = 2 * m by omega] at h3
      have : 2 * m * (2 * m) = 4 * (m * m) := by grind
      omega
    have h5 := Nat.le_trans lower upper
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · rw [hm]
      refine Nat.mul_le_mul_left 2 (goal m ?_)
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [hm, show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at h5
      have h6 : (2 * j + 1) * d ≤ n * (j + 1) := by
        refine mul_cancel (c := 2 * (j + 1)) (by omega) ?_
        have e1 : 2 * (j + 1) * ((2 * j + 1) * d) = 2 * (j + 1) * (2 * j + 1) * d := by grind
        have e2 : 2 * (j + 1) * (n * (j + 1)) = n * (2 * ((j + 1) * (j + 1))) := by grind
        omega
      have e3 : (2 * j + 1) * d + d = (j + 1) * (2 * d) := by grind
      rw [hg] at e3
      have e4 : (j + 1) * (n + g) = n * (j + 1) + (j + 1) * g := by grind
      omega
  · obtain ⟨m, hm⟩ : ∃ m, C.length = 2 * m + 1 := ⟨C.length / 2, by omega⟩
    have upper : sum (fun i => 2 * (ones C i * (C.length - ones C i))) ≤ n * (2 * (m * (m + 1))) := by
      rw [← sum_const]
      refine sum_le fun i => ?_
      have h4 := ones_le C i
      have h3 := product_odd (ones C i) (C.length - ones C i) m (by omega)
      omega
    have h5 := Nat.le_trans lower upper
    have h7 : m + 1 ≤ d / g := by
      refine goal _ ?_
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; omega
      · rw [hm, Nat.add_sub_cancel] at h5
        have h6 : (2 * m + 1) * d ≤ n * (m + 1) := by
          refine mul_cancel (c := 2 * m) (by omega) ?_
          have e1 : 2 * m * ((2 * m + 1) * d) = (2 * m + 1) * (2 * m) * d := by grind
          have e2 : 2 * m * (n * (m + 1)) = n * (2 * (m * (m + 1))) := by grind
          omega
        have e3 : (2 * m + 1) * d + d = (m + 1) * (2 * d) := by grind
        rw [hg] at e3
        have e4 : (m + 1) * (n + g) = n * (m + 1) + (m + 1) * g := by grind
        omega
    omega

/-- The Plotkin bound for linear codes. -/
theorem plotkin_linear {C : Vec F2 n → Prop} {k : Nat} (h : IsCode C k d) (h1 : n < 2 * d) :
    2 ^ k ≤ 2 * (d / (2 * d - n)) := by
  obtain ⟨L, h2, h3, _⟩ := linear_list h.subspace h.dim h.dist.1
  obtain ⟨_, c, _, _, hc⟩ := h.dist
  rw [← h2]
  exact plotkin_bound h3 h1 (hc ▸ wt_le c)

/-- Past half the length a linear code has at most `2 n` words. -/
theorem past_half {C : Vec F2 n → Prop} {k : Nat} (h : IsCode C k d) (h1 : n < 2 * d) : 2 ^ k ≤ 2 * n := by
  have h2 := plotkin_linear h h1
  have h3 := Nat.div_le_self d (2 * d - n)
  obtain ⟨_, c, _, _, hc⟩ := h.dist
  have := wt_le c
  omega

theorem square_lt_pow (k : Nat) : k * k < 2 ^ k + 2 := by
  have h4 : ∀ j, (j + 4) * (j + 4) ≤ 2 ^ (j + 4) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      have : (j + 1 + 4) * (j + 1 + 4) + (j * j + 6 * j + 7) = 2 * ((j + 4) * (j + 4)) := by grind
      have e : 2 ^ (j + 1 + 4) = 2 * 2 ^ (j + 4) := by rw [show j + 1 + 4 = (j + 4) + 1 by omega, Nat.pow_succ]; omega
      omega
  by_cases h : k < 4
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have := h4 j; omega

/-- **No linear rate past half the length.** A linear code with `n < 2 d` and rate at least `1 / q` has length at most
`2 q q + q`. So no rate above 0 survives for long codes. -/
theorem no_rate_past_half {C : Vec F2 n → Prop} {k q : Nat} (h : IsCode C k d) (h1 : n < 2 * d) (hq : n ≤ q * k) :
    n ≤ 2 * (q * q) + q := by
  have h2 := past_half h h1
  have h3 := square_lt_pow k
  have h4 : k ≤ 2 * q + 1 := by
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨e, rfl⟩ : ∃ e, k = 2 * q + 2 + e := ⟨k - (2 * q + 2), by omega⟩
    have : (2 * q + 2 + e) * (2 * q + 2 + e) = 2 * (q * (2 * q + 2 + e)) + (2 + e) * (2 * q + 2 + e) := by grind
    have h5 : 2 * 2 ≤ (2 + e) * (2 * q + 2 + e) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h5 := Nat.mul_le_mul_left q h4
  have : q * (2 * q + 1) = 2 * (q * q) + q := by grind
  omega
end Plotkin

/-! ### The Gilbert-Varshamov bound -/

section Greedy
variable {n d : Nat}

/-- Go through a list and keep each word that is at distance at least `d` from all words kept so far. -/
def greedyOn (d : Nat) : List (Vec F2 n) → List (Vec F2 n) → List (Vec F2 n)
  | [], kept => kept
  | v :: rest, kept => greedyOn d rest (if ∀ c ∈ kept, d ≤ dist v c then v :: kept else kept)

/-- The greedy code: all vectors in order, each kept if it is far from those before it. -/
def greedy (n d : Nat) : List (Vec F2 n) := greedyOn d (vectors n) []

theorem greedyOn_separated (l kept : List (Vec F2 n)) (h : Separated d kept) : Separated d (greedyOn d l kept) := by
  induction l generalizing kept with
  | nil => exact h
  | cons v rest ih =>
    refine ih _ ?_
    split
    · rename_i hv; exact List.pairwise_cons.2 ⟨hv, h⟩
    · exact h

theorem greedyOn_keeps (l kept : List (Vec F2 n)) (c : Vec F2 n) (h : c ∈ kept) : c ∈ greedyOn d l kept := by
  induction l generalizing kept with
  | nil => exact h
  | cons v rest ih =>
    refine ih _ ?_
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

theorem greedyOn_covers (l kept : List (Vec F2 n)) (hd : 1 ≤ d) (v : Vec F2 n) (h : v ∈ l) :
    ∃ c ∈ greedyOn d l kept, dist v c < d := by
  induction l generalizing kept with
  | nil => exact absurd h List.not_mem_nil
  | cons w rest ih =>
    unfold greedyOn
    rcases List.mem_cons.1 h with rfl | h
    · by_cases hv : ∀ c ∈ kept, d ≤ dist v c
      · rw [ite_eq_left hv]
        exact ⟨v, greedyOn_keeps _ _ _ List.mem_cons_self, by rw [dist_self]; omega⟩
      · obtain ⟨c, hc⟩ := Classical.not_forall.1 hv
        obtain ⟨hc, h1⟩ := Classical.not_imp.1 hc
        rw [ite_eq_right hv]
        exact ⟨c, greedyOn_keeps _ _ _ hc, by omega⟩
    · exact ih _ h

/-- Balls of radius `t` that cover everything are at least `2 ^ n / ball n t` in number. -/
theorem covering_bound {C : List (Vec F2 n)} {t : Nat} (h : ∀ v, ∃ c ∈ C, dist v c ≤ t) : 2 ^ n ≤ C.length * ball n t := by
  rw [← ball_sum]
  have h1 : ∀ v : Vec F2 n, 1 ≤ lsum (fun c => if dist v c ≤ t then 1 else 0) C := fun v => by
    obtain ⟨c, hc, h2⟩ := h v
    exact lsum_pos.2 ⟨c, hc, by rw [ite_eq_left h2]; omega⟩
  have := total_le h1
  rwa [total_const, Nat.mul_one] at this

theorem greedy_separated (n d : Nat) : Separated d (greedy n d) := greedyOn_separated _ _ List.Pairwise.nil

/-- **The Gilbert-Varshamov bound.** The greedy code has separation `d`, and the balls of radius `d - 1` around its words
cover the space. -/
theorem gilbert_varshamov (n : Nat) (hd : 1 ≤ d) : 2 ^ n ≤ (greedy n d).length * ball n (d - 1) := by
  refine covering_bound fun v => ?_
  obtain ⟨c, hc, h⟩ := greedyOn_covers (d := d) (vectors n) [] hd v (mem_vectors v)
  exact ⟨c, hc, by omega⟩

/-- The same with the quotient rounded up. -/
theorem gilbert_varshamov_ceil (n : Nat) (hd : 1 ≤ d) :
    (2 ^ n + ball n (d - 1) - 1) / ball n (d - 1) ≤ (greedy n d).length := by
  have h1 := gilbert_varshamov n hd
  have h2 := ball_pos n (d - 1)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h2, Nat.succ_mul]
  omega
end Greedy

end CodingHomology
