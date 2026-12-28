import CodingHomology.MacWilliams
/-
Binary codes that meet the Singleton bound `k + d = n + 1` are the trivial ones: distance 1, distance 2 or dimension 1.
Repetition codes, parity codes and the whole space show that all three cases occur.
-/
namespace CodingHomology

section Trivial
variable {n k d : Nat}

/-- The vector that is 0 on the places in `T` and 1 elsewhere. -/
def off (T : Fin n → Bool) : Vec F2 n := fun i => if T i then 0 else 1

/-- A code of dimension `a + 1` has a nonzero word that vanishes on any `a` given places. -/
theorem vanishing_word {C : Vec F2 n → Prop} {a : Nat} (hC : HasDim C (a + 1))
    (p : Fin a → Fin n) : ∃ c, C c ∧ c ≠ 0 ∧ (∀ i, c (p i) = 0) := by
  obtain ⟨B, hB, h⟩ := hC
  obtain ⟨x, hx, h0⟩ := wide_kernel (Nat.lt_succ_self a) fun i => B (p i)
  exact ⟨mv B x, (h _).2 ⟨x, rfl⟩, fun e => hx (hB x e), fun i => congrFun h0 i⟩

/-- A vector of length `a + b` that vanishes on `a` given places and has weight at least `b` is 1 on all others. -/
theorem full_outside {a b : Nat} {c : Vec F2 (a + b)} (hw : b ≤ wt c) (T : Fin (a + b) → Bool)
    (hT : sum (fun i => if T i then 1 else 0) = a) (h0 : ∀ i, T i = true → c i = 0) : c = off T := by
  have h1 : ∀ i, (if c i = 0 then 0 else 1) + (if T i then 1 else 0) ≤ 1 := fun i => by
    by_cases h : T i = true
    · rw [ite_eq_left (h0 i h), ite_eq_left h]; omega
    · rw [ite_eq_right h]; split <;> omega
  -- the sum of these terms is the largest possible, so every term is 1
  have h2 : ∀ (m : Nat) (f : Fin m → Nat), (∀ i, f i ≤ 1) → m ≤ sum f → ∀ i, f i = 1 := by
    intro m f
    induction m with
    | zero => intro _ _ i; exact i.elim0
    | succ m ih =>
      intro hf hs
      have h3 := sum_le (f := fun i => f i.succ) (g := fun _ => 1) fun i => hf i.succ
      rw [sum_const] at h3
      have h4 : sum f = f 0 + sum fun i => f i.succ := rfl
      have h5 := hf 0
      exact Fin.cases (by omega) (ih _ (fun i => hf i.succ) (by omega))
  have h3 := h2 _ _ h1 (by
    rw [sum_add, hT]
    have : wt c = sum fun i => if c i = 0 then 0 else 1 := rfl
    omega)
  funext i
  unfold off
  have := h3 i
  by_cases h : T i = true
  · rw [ite_eq_left h]; exact h0 i h
  · rw [ite_eq_right h] at this ⊢
    split at this
    · omega
    · rename_i hc; exact F2.ne_zero.1 hc

/-- The number of the first `a` places. -/
theorem count_first (m : Nat) {a : Nat} (h : a ≤ m) : sum (fun i : Fin m => if i.val < a then 1 else 0) = a := by
  induction m generalizing a with
  | zero => simp only [sum]; omega
  | succ m ih =>
    cases a with
    | zero => rw [sum_congr (g := fun _ => 0) fun i => ite_eq_right (by omega), sum_zero]
    | succ a =>
      have h1 := ih (a := a) (by omega)
      have h2 : (fun i : Fin m => if i.succ.val < a + 1 then 1 else 0) = fun i : Fin m => if i.val < a then 1 else 0 :=
        funext fun i => by simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
      show (if (0 : Fin (m + 1)).val < a + 1 then 1 else 0) + sum (fun i : Fin m => if i.succ.val < a + 1 then 1 else 0) = _
      rw [h2, h1, ite_eq_left (show (0 : Fin (m + 1)).val < a + 1 by show 0 < a + 1; omega)]; omega

/-- **Binary codes that meet the Singleton bound are trivial**: the distance is at most 2, or the dimension is 1. -/
theorem binary_mds {C : Vec F2 n → Prop} (h : IsCode C k d) (hk : 1 ≤ k) (e : k + d = n + 1) : d = 1 ∨ d = 2 ∨ d = n := by
  obtain ⟨sC, hC, hd, c, hc, hc0, hcd⟩ := h
  have hpos := wt_pos hc0
  by_cases h1 : k = 1
  · exact .inr (.inr (by omega))
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = b + 1 := ⟨d - 1, by omega⟩
  obtain rfl : n = (a + 1) + (b + 1) := by omega
  -- the first a + 1 places, and the first a places together with place a + 1
  have word : ∀ T : Fin (a + 1 + (b + 1)) → Bool, sum (fun i => if T i then 1 else 0) = a + 1 →
      ∀ p : Fin (a + 1) → Fin (a + 1 + (b + 1)), (∀ i, T i = true → ∃ j, p j = i) → C (off T) := by
    intro T hT p hp
    obtain ⟨w, hw, hw0, h2⟩ := vanishing_word hC p
    rw [← full_outside (hd w hw hw0) T hT fun i hi => by obtain ⟨j, rfl⟩ := hp i hi; exact h2 j]
    exact hw
  let T1 : Fin (a + 1 + (b + 1)) → Bool := fun i => decide (i.val < a + 1)
  let T2 : Fin (a + 1 + (b + 1)) → Bool := fun i => decide (i.val < a ∨ i.val = a + 1)
  have c1 : C (off T1) := by
    refine word T1 ?_ (fun j => ⟨j.val, by omega⟩) fun i hi => ⟨⟨i.val, of_decide_eq_true hi⟩, rfl⟩
    have := count_first (a + 1 + (b + 1)) (a := a + 1) (by omega)
    refine (sum_congr fun i => ?_).trans this
    simp only [T1, decide_eq_true_eq]
  have c2 : C (off T2) := by
    refine word T2 ?_ (fun j => ⟨if j.val < a then j.val else a + 1, by split <;> omega⟩) fun i hi => ?_
    · have h3 : ∀ i : Fin (a + 1 + (b + 1)), (if T2 i then 1 else 0)
          = (if i.val < a then 1 else 0) + if (⟨a + 1, by omega⟩ : Fin (a + 1 + (b + 1))) = i then 1 else 0 := fun i => by
        simp only [T2, decide_eq_true_eq, Fin.ext_iff]
        split <;> split <;> split <;> omega
      rw [sum_congr h3, sum_add, count_first _ (by omega), sum_single ⟨a + 1, by omega⟩, ite_eq_left rfl]
      intro j hj; exact ite_eq_right fun e => hj e.symm
    · have hi := of_decide_eq_true hi
      by_cases h4 : i.val < a
      · exact ⟨⟨i.val, by omega⟩, Fin.ext (by simp only [ite_eq_left h4])⟩
      · exact ⟨⟨a, by omega⟩, Fin.ext (by
          show (if a < a then a else a + 1) = i.val
          rw [ite_eq_right (Nat.lt_irrefl a)]; omega)⟩
  -- their sum has weight 2
  have h5 : off T1 - off T2 = unit ⟨a, by omega⟩ + unit ⟨a + 1, by omega⟩ := by
    funext i
    simp only [off, sub_at, add_at, unit, T1, T2, decide_eq_true_eq, Fin.ext_iff]
    by_cases h6 : i.val < a
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; decide
    · by_cases h7 : i.val = a
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; decide
      · by_cases h8 : i.val = a + 1
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; decide
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; decide
  have h6 := hd _ (sC.sub c1 c2) (by
    rw [h5]; intro e
    have := congrFun e ⟨a, by omega⟩
    rw [add_at, unit_self, unit_ne fun e => absurd (Fin.ext_iff.1 e) (by show ¬ a + 1 = a; omega)] at this
    have h9 : ¬ (1 + 0 : F2) = 0 := by decide
    exact h9 this)
  have h7 := wt_add_le (unit ⟨a, by omega⟩ : Vec F2 (a + 1 + (b + 1))) (unit ⟨a + 1, by omega⟩)
  rw [h5] at h6
  rw [wt_unit, wt_unit] at h7
  omega

/-- There is no binary `[4, 2, 3]` code. -/
theorem no_binary_423 (C : Vec F2 4 → Prop) : ¬ IsCode C 2 3 := by
  intro h
  rcases binary_mds h (by omega) (by omega) with h | h | h <;> omega

/-- Not even an unrestricted binary code with 4 words of length 4 has distance 3. -/
theorem no_four_words {L : List (Vec F2 4)} (h : Separated 3 L) : L.length ≤ 3 := by
  have h1 := hamming_bound (t := 1) h
  have h2 : ball 4 1 = 5 := by decide
  rw [h2] at h1; omega
end Trivial

/-! ### The three trivial families, over any field -/

section Families
variable {K : Type} [Field K] [DecidableEq K]

/-- The whole space is an `[n, n, 1]` code. -/
theorem whole_space (n : Nat) (hn : 1 ≤ n) : IsCode (fun _ : Vec K n => True) n 1 where
  subspace := ⟨trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
  dim := hasDim_all
  dist := ⟨fun _ _ h => wt_pos h, unit ⟨0, hn⟩, trivial, fun e => by
    have := wt_unit (K := K) (⟨0, hn⟩ : Fin n)
    rw [e, wt_zero] at this; omega, wt_unit _⟩

/-- The repetition code: all entries equal. -/
def Constant {n : Nat} (v : Vec K n) : Prop := ∃ a, v = fun _ => a

/-- The repetition code is an `[n, 1, n]` code. -/
theorem repetition (n : Nat) (hn : 1 ≤ n) : IsCode (Constant : Vec K n → Prop) 1 n where
  subspace :=
    ⟨⟨0, rfl⟩, by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, rfl⟩⟩
  dim := by
    have e : ∀ x : Vec K 1, mv (fun (_ : Fin n) (_ : Fin 1) => (1 : K)) x = fun _ => x 0 := fun x => by
      funext i; show 1 * x 0 + 0 = x 0; grind
    refine ⟨fun _ _ => 1, fun x hx => ?_, fun v => ⟨?_, ?_⟩⟩
    · rw [e] at hx; funext j
      have := congrFun hx ⟨0, hn⟩
      rwa [show j = 0 from Fin.ext (by omega)]
    · rintro ⟨a, rfl⟩; exact ⟨fun _ => a, e _⟩
    · rintro ⟨x, rfl⟩; exact ⟨x 0, e x⟩
  dist := by
    have e : ∀ a : K, a ≠ 0 → wt (fun _ : Fin n => a) = n := fun a ha => by
      unfold wt; rw [sum_congr (g := fun _ => 1) fun _ => ite_eq_right ha, sum_const, Nat.mul_one]
    refine ⟨?_, fun _ => 1, ⟨1, rfl⟩, fun h => one_ne_zero (K := K) (congrFun h ⟨0, hn⟩), e 1 one_ne_zero⟩
    rintro _ ⟨a, rfl⟩ h0
    rw [e a fun h => h0 (funext fun _ => h)]; exact Nat.le_refl _

/-- The vectors with sum 0. -/
def SumZero {n : Nat} (v : Vec K n) : Prop := sum v = 0

omit [DecidableEq K] in
theorem sumZero_ker {n : Nat} (v : Vec K n) : SumZero v ↔ Ker (fun (_ : Fin 1) (_ : Fin n) => (1 : K)) v := by
  have e : ∀ i, mv (fun (_ : Fin 1) (_ : Fin n) => (1 : K)) v i = sum v := fun i => sum_congr fun j => by grind
  constructor
  · intro h; funext i; rw [e]; exact h
  · intro h; have := congrFun h 0; rwa [e] at this

/-- The parity code is an `[n, n - 1, 2]` code. -/
theorem parity (n : Nat) (hn : 2 ≤ n) : IsCode (SumZero : Vec K n → Prop) (n - 1) 2 where
  subspace := by
    have : (SumZero : Vec K n → Prop) = Ker _ := funext fun v => propext (sumZero_ker v)
    rw [this]; exact ker_subspace _
  dim := by
    refine (HasDim.congr sumZero_ker).2 (ker_dim ?_)
    exact rank_tr (A := fun (_ : Fin n) (_ : Fin 1) => (1 : K)) ((Injective.rank fun x hx => by
      funext j
      have := congrFun hx ⟨0, by omega⟩
      have e : 1 * x 0 + 0 = 0 := this
      rw [show j = 0 from Fin.ext (by omega)]; simp only [zero_at]; grind))
  dist := by
    constructor
    · intro c hc h0
      apply Nat.le_of_not_lt
      intro hlt
      have h1 := wt_pos h0
      obtain ⟨i, hi⟩ := exists_entry h0
      -- a vector of weight 1 has the sum c i
      have h2 : ∀ j, j ≠ i → c j = 0 := fun j hj => Classical.byContradiction fun h => by
        have := two_terms_le_sum (fun i => if c i = 0 then 0 else 1) hj
        rw [ite_eq_right h, ite_eq_right hi] at this
        have : 1 + 1 ≤ wt c := this
        omega
      exact hi (by rw [← sum_single i c h2]; exact hc)
    · let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have hij : j ≠ i := fun e => by have := Fin.ext_iff.1 e; exact absurd this (by show ¬ (1 : Nat) = 0; omega)
      have h3 : (unit i - unit j : Vec K n) i = 1 := by
        rw [sub_at, unit_self, unit_ne hij]; grind
      have h0 : (unit i - unit j : Vec K n) ≠ 0 := fun e => one_ne_zero (K := K) (by rw [← h3, e]; rfl)
      refine ⟨unit i - unit j, ?_, h0, Nat.le_antisymm ?_ ?_⟩
      · show sum (fun l => (unit i : Vec K n) l - (unit j : Vec K n) l) = 0
        rw [sum_sub, sum_unit, sum_unit]; grind
      · have := wt_sub_le (unit i : Vec K n) (unit j)
        rwa [wt_unit, wt_unit] at this
      · have := two_terms_le_sum (fun l => if (unit i - unit j : Vec K n) l = 0 then 0 else 1) hij
        have h4 : (unit i - unit j : Vec K n) j ≠ 0 := by
          rw [sub_at, unit_self, unit_ne fun e => hij e.symm]
          intro h; exact one_ne_zero (K := K) (by grind)
        rw [ite_eq_right h4, h3, ite_eq_right one_ne_zero] at this
        exact this
end Families

/-- **Which binary codes meet the Singleton bound.** For `1 ≤ k ≤ n` there is a binary `[n, k, n + 1 - k]` code iff
`k = 1`, `k = n - 1` or `k = n`. -/
theorem binary_mds_iff {n k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ n) :
    (∃ C : Vec F2 n → Prop, IsCode C k (n + 1 - k)) ↔ k = 1 ∨ k + 1 = n ∨ k = n := by
  constructor
  · rintro ⟨C, h⟩
    rcases binary_mds h h1 (by omega) with h | h | h <;> omega
  · intro h
    by_cases e1 : k = 1
    · subst e1; exact ⟨_, by have := repetition (K := F2) n h2; rwa [show n + 1 - 1 = n by omega]⟩
    · rcases h with h | h | h
      · exact absurd h e1
      · subst h; exact ⟨_, by have := parity (K := F2) (k + 1) (by omega); rwa [show k + 1 + 1 - k = 2 by omega]⟩
      · subst h; exact ⟨_, by have := whole_space (K := F2) k h1; rwa [show k + 1 - k = 1 by omega]⟩

/-! ### Odd repetition codes are perfect -/

/-- The two words of the binary repetition code. -/
def twoWords (n : Nat) : List (Vec F2 n) := [fun _ => 0, fun _ => 1]

/-- **Odd repetition codes are perfect**: every vector of length `2 t + 1` is within distance `t` of a constant one. -/
theorem repetition_perfect (t : Nat) :
    Separated (2 * t + 1) (twoWords (2 * t + 1)) ∧ (twoWords (2 * t + 1)).length * ball (2 * t + 1) t = 2 ^ (2 * t + 1) := by
  have flip : ∀ {n : Nat} (v : Vec F2 n), wt v + wt (v - fun _ => 1) = n := by
    intro n v
    unfold wt; rw [← sum_add]
    refine (sum_congr (g := fun _ => 1) fun i => ?_).trans (by rw [sum_const, Nat.mul_one])
    have h : ∀ a : F2, (if a = 0 then 0 else 1) + (if a - 1 = 0 then 0 else 1) = 1 := fun a => by
      rcases F2.cases a with e | e <;> subst e <;> decide
    exact h (v i)
  have sep : Separated (2 * t + 1) (twoWords (2 * t + 1)) := by
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.1 hy]
    have h1 := flip (0 : Vec F2 (2 * t + 1))
    rw [wt_zero] at h1
    show 2 * t + 1 ≤ wt ((0 : Vec F2 (2 * t + 1)) - fun _ => 1)
    omega
  refine ⟨sep, (perfect_iff sep).2 fun v => ?_⟩
  have h1 := flip v
  by_cases h : wt v ≤ t
  · refine ⟨fun _ => 0, List.mem_cons_self, ?_⟩
    show wt (v - (0 : Vec F2 (2 * t + 1))) ≤ t
    rwa [vec_sub_zero]
  · exact ⟨fun _ => 1, List.mem_cons_of_mem _ List.mem_cons_self, by unfold dist; omega⟩

end CodingHomology
