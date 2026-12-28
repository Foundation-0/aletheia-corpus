import OrderLatticeCombinatorics.Chains

/-!
# The LYM inequality and Sperner's theorem

A family of subsets is a list of predicates without repetition. The LYM inequality is proved in
integers. The induction removes one element `x` at a time, which is the count of maximal chains
sorted by the last element they pick up.
-/

namespace OrderLatticeCombinatorics

universe u

/-- The factorial. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The binomial coefficient, by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem factorial_pos : ∀ n, 0 < factorial n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factorial_pos n)

theorem choose_eq_zero : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose, choose_eq_zero (Nat.lt_of_succ_lt_succ h), choose_eq_zero (Nat.lt_of_succ_lt h)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose, choose_self n, choose_eq_zero (Nat.lt_succ_self n)]

/-- `C(n, k) * k! * (n - k)! = n!`. -/
theorem choose_mul_factorial : ∀ {n k : Nat}, k ≤ n →
    choose n k * (factorial k * factorial (n - k)) = factorial n
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by simp [choose, factorial]
  | n + 1, k + 1, h => by
    have h1 := choose_mul_factorial (n := n) (k := k) (by omega)
    rw [choose, show n + 1 - (k + 1) = n - k by omega]
    by_cases hk : k = n
    · subst hk
      rw [choose_eq_zero (Nat.lt_succ_self k), choose_self, Nat.sub_self]
      simp [factorial]
    · have h2 := choose_mul_factorial (n := n) (k := k + 1) (by omega)
      have e : n - k = (n - (k + 1)) + 1 := by omega
      have e2 : factorial (n - k) = (n - k) * factorial (n - (k + 1)) := by
        rw [e, factorial]
      calc (choose n k + choose n (k + 1)) * (factorial (k + 1) * factorial (n - k))
          = (k + 1) * (choose n k * (factorial k * factorial (n - k))) +
            (n - k) * (choose n (k + 1) * (factorial (k + 1) * factorial (n - (k + 1)))) := by
              rw [Nat.add_mul]
              congr 1
              · rw [factorial]; ac_rfl
              · rw [e2]; ac_rfl
        _ = factorial (n + 1) := by
              rw [h1, h2, ← Nat.add_mul, factorial]; congr 1; omega

/-- Moving towards the middle does not increase `k! * (n - k)!`. -/
theorem factorial_step {n k : Nat} (h : 2 * k + 1 ≤ n) :
    factorial (k + 1) * factorial (n - (k + 1)) ≤ factorial k * factorial (n - k) := by
  have e : n - k = (n - (k + 1)) + 1 := by omega
  rw [e, factorial, factorial, show n - (k + 1) + 1 = n - k by omega]
  have := Nat.mul_le_mul_right (factorial k * factorial (n - (k + 1))) (show k + 1 ≤ n - k by omega)
  calc (k + 1) * factorial k * factorial (n - (k + 1))
      = (k + 1) * (factorial k * factorial (n - (k + 1))) := by ac_rfl
    _ ≤ (n - k) * (factorial k * factorial (n - (k + 1))) := this
    _ = factorial k * ((n - k) * factorial (n - (k + 1))) := by ac_rfl

/-- The product `k! * (n - k)!` is smallest in the middle. -/
theorem factorial_middle {n k : Nat} (h : k ≤ n) :
    factorial (n / 2) * factorial (n - n / 2) ≤ factorial k * factorial (n - k) := by
  have low : ∀ d k, k + d = n / 2 →
      factorial (n / 2) * factorial (n - n / 2) ≤ factorial k * factorial (n - k) := by
    intro d
    induction d with
    | zero => intro k e; rw [Nat.add_zero] at e; rw [e]; exact Nat.le_refl _
    | succ d ih => intro k e; exact Nat.le_trans (ih (k + 1) (by omega)) (factorial_step (by omega))
  by_cases hk : k ≤ n / 2
  · exact low (n / 2 - k) k (by omega)
  · by_cases hk' : n - k ≤ n / 2
    · have := low (n / 2 - (n - k)) (n - k) (by omega)
      rw [show n - (n - k) = k by omega, Nat.mul_comm (factorial (n - k))] at this
      exact this
    · omega

/-- The middle binomial coefficient is the largest. -/
theorem choose_le_middle (n k : Nat) : choose n k ≤ choose n (n / 2) := by
  by_cases h : k ≤ n
  · have h1 := choose_mul_factorial h
    have h2 := choose_mul_factorial (Nat.div_le_self n 2)
    have hpos := Nat.mul_pos (factorial_pos (n / 2)) (factorial_pos (n - n / 2))
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    rw [h2, ← h1]
    exact Nat.mul_le_mul_left _ (factorial_middle h)
  · rw [choose_eq_zero (Nat.lt_of_not_le h)]; exact Nat.zero_le _

/-! ## The LYM inequality -/

section LYM
variable {α : Type u} [Fintype α]

/-- A family of subsets in which no member contains another. -/
def IsAntichainFamily (F : List (α → Prop)) : Prop :=
  F.Nodup ∧ ∀ A B, A ∈ F → B ∈ F → (∀ x, A x → B x) → A = B

open Classical in
/-- **LYM on a ground set.** If all members of an antichain `F` lie in a set `X` with `n` elements,
the sum of `|A|! * (n - |A|)!` over `F` is at most `n!`. -/
theorem lym_on : ∀ (n : Nat) (X : α → Prop), card X = n → ∀ F : List (α → Prop),
    IsAntichainFamily F → (∀ A, A ∈ F → ∀ x, A x → X x) →
    (F.map fun A => factorial (card A) * factorial (n - card A)).sum ≤ factorial n := by
  intro n
  induction n with
  | zero =>
    intro X hX F hF hsub
    -- the only member is the empty set
    have h0 : ∀ A, A ∈ F → A = fun _ => False := fun A hA => funext fun x => propext
      ⟨fun h => absurd (card_pos.2 ⟨x, hsub A hA x h⟩) (by omega), False.elim⟩
    have hlen : F.length ≤ 1 := hF.1.length_le_of_subset (l₂ := [fun _ => False])
      fun A hA => List.mem_singleton.2 (h0 A hA)
    have hs : (F.map fun A => factorial (card A) * factorial (0 - card A)).sum ≤ F.length * 1 := by
      rw [← list_sum_const F 1]
      refine list_sum_mono fun A hA => ?_
      rw [h0 A hA, card_empty fun _ h => h]
      exact Nat.le_refl _
    exact Nat.le_trans hs (by simpa [factorial] using hlen)
  | succ n ih =>
    intro X hX F hF hsub
    by_cases hXF : X ∈ F
    · have h1 : ∀ A, A ∈ F → A = X := fun A hA => hF.2 A X hA hXF (hsub A hA)
      have hlen : F.length ≤ 1 := hF.1.length_le_of_subset (l₂ := [X])
        fun A hA => List.mem_singleton.2 (h1 A hA)
      have hs : (F.map fun A => factorial (card A) * factorial (n + 1 - card A)).sum ≤
          F.length * factorial (n + 1) := by
        rw [← list_sum_const F]
        refine list_sum_mono fun A hA => ?_
        rw [h1 A hA, hX, Nat.sub_self]
        simp [factorial]
      exact Nat.le_trans hs (by simpa using Nat.mul_le_mul_right (factorial (n + 1)) hlen)
    · -- sort by an element `x` of `X` that is missing from the member
      obtain ⟨l, hl, hlc, hlX⟩ := exists_list X
      let w : (α → Prop) → Nat := fun A => factorial (card A) * factorial (n - card A)
      have hproper : ∀ A, A ∈ F → card A ≤ n := by
        intro A hA
        have : ∃ x, X x ∧ ¬ A x := by
          apply Classical.byContradiction
          intro hn
          refine hXF (?_ : X ∈ F)
          have : A = X := funext fun x => propext ⟨hsub A hA x, fun hx =>
            Classical.byContradiction fun h => hn ⟨x, hx, h⟩⟩
          exact this ▸ hA
        obtain ⟨x, hx, hxA⟩ := this
        have := card_lt (hsub A hA) hx hxA
        omega
      have hmiss : ∀ A, A ∈ F → factorial (card A) * factorial (n + 1 - card A) =
          (l.map fun x => if A x then 0 else w A).sum := by
        intro A hA
        have h1 := hproper A hA
        have h2 : (l.map fun x => if A x then 0 else w A).sum =
            w A * (l.map fun x => if ¬ A x then 1 else 0).sum := by
          rw [← list_sum_mul]
          exact list_sum_congr fun x _ => by by_cases h : A x <;> simp [h]
        have h3 : (l.map fun x => if ¬ A x then 1 else 0).sum = n + 1 - card A := by
          rw [← list_length_filter l fun x => ¬ A x]
          have h4 : card (fun x => X x ∧ ¬ A x) = (l.filter fun x => decide (¬ A x)).length :=
            card_eq_length (hl.filter _) fun x => by simp [List.mem_filter, hlX]
          have h5 := card_split X A
          have h6 : card (fun x => X x ∧ A x) = card A :=
            card_congr fun x => ⟨And.right, fun h => ⟨hsub A hA x h, h⟩⟩
          omega
        rw [h2, h3, show n + 1 - card A = (n - card A) + 1 by omega, factorial]
        simp only [w]
        ac_rfl
      rw [list_sum_congr hmiss, list_sum_comm]
      -- each `x` contributes at most `n!` by induction on `X` without `x`
      have hstep : ∀ x, x ∈ l → (F.map fun A => if A x then 0 else w A).sum ≤ factorial n := by
        intro x hx
        have hXx := (hlX x).1 hx
        have hc := card_erase hXx
        have hi := ih (fun y => X y ∧ y ≠ x) (by omega) (F.filter fun A => decide (¬ A x))
          ⟨hF.1.filter _, fun A B hA hB => hF.2 A B (List.mem_filter.1 hA).1 (List.mem_filter.1 hB).1⟩
          fun A hA y hy => ⟨hsub A (List.mem_filter.1 hA).1 y hy, fun e =>
            of_decide_eq_true (List.mem_filter.1 hA).2 (e ▸ hy)⟩
        refine Nat.le_trans (Nat.le_of_eq ?_) hi
        clear hi
        induction F with
        | nil => rfl
        | cons A F ihF =>
          have ihF := ihF ⟨(List.nodup_cons.1 hF.1).2, fun A B hA hB =>
            hF.2 A B (.tail _ hA) (.tail _ hB)⟩ (fun A hA => hsub A (.tail _ hA))
            (fun h => hXF (.tail _ h)) (fun A hA => hproper A (.tail _ hA))
            fun A hA => hmiss A (.tail _ hA)
          by_cases h : A x
          · simp only [List.map_cons, List.sum_cons, h, ↓reduceIte, Nat.zero_add, ihF, not_true,
              decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
          · simp only [List.map_cons, List.sum_cons, h, ↓reduceIte, ihF, not_false_eq_true,
              decide_true, List.filter_cons_of_pos, w]
      refine Nat.le_trans (list_sum_mono hstep) (Nat.le_of_eq ?_)
      rw [list_sum_const, hlc, hX, factorial]

variable (α) in
/-- **The LYM inequality** for subsets of a finite type with `n` elements, cross-multiplied:
the sum of `|A|! * (n - |A|)!` over an antichain is at most `n!`. -/
theorem lym (F : List (α → Prop)) (hF : IsAntichainFamily F) :
    (F.map fun A => factorial (card A) * factorial (size α - card A)).sum ≤ factorial (size α) :=
  lym_on _ (fun _ => True) card_univ F hF fun _ _ _ _ => trivial

/-- **Sperner's theorem.** An antichain of subsets of an `n`-element set has at most
`C(n, n / 2)` members. -/
theorem sperner (F : List (α → Prop)) (hF : IsAntichainFamily F) :
    F.length ≤ choose (size α) (size α / 2) := by
  have h1 := lym α F hF
  have h2 := choose_mul_factorial (Nat.div_le_self (size α) 2)
  have hpos := Nat.mul_pos (factorial_pos (size α / 2)) (factorial_pos (size α - size α / 2))
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [h2, ← list_sum_const F]
  exact Nat.le_trans (list_sum_mono fun A _ => factorial_middle (card_le_size A)) h1

end LYM

/-! ## The Boolean lattice as a finite poset -/

/-- All subsets of the members of a list. -/
def subsets {α : Type u} : List α → List (α → Prop)
  | [] => [fun _ => False]
  | a :: l => subsets l ++ (subsets l).map fun A x => A x ∨ x = a

theorem mem_subsets {α : Type u} {l : List α} {A : α → Prop} :
    A ∈ subsets l ↔ ∀ x, A x → x ∈ l := by
  induction l generalizing A with
  | nil =>
    simp only [subsets, List.mem_singleton, List.not_mem_nil]
    exact ⟨fun h x hx => by rw [h] at hx; exact hx, fun h => funext fun x => propext ⟨h x, False.elim⟩⟩
  | cons a l ih =>
    simp only [subsets, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (h | ⟨B, hB, rfl⟩) x hx
      · exact .inr (ih.1 h x hx)
      · exact hx.symm.imp id (ih.1 hB x)
    · intro h
      by_cases ha : A a
      · refine .inr ⟨fun x => A x ∧ x ≠ a, ih.2 fun x hx => (h x hx.1).resolve_left hx.2, ?_⟩
        exact funext fun x => propext ⟨fun hx => hx.elim And.left (· ▸ ha), fun hx =>
          (Classical.em (x = a)).elim .inr fun e => .inl ⟨hx, e⟩⟩
      · exact .inl (ih.2 fun x hx => (h x hx).resolve_left fun e => ha (e ▸ hx))

theorem nodup_subsets {α : Type u} {l : List α} (h : l.Nodup) : (subsets l).Nodup := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    have hnot : ∀ A, A ∈ subsets l → ¬ A a := fun A hA ha => h.1 (mem_subsets.1 hA a ha)
    refine List.nodup_append.2 ⟨ih h.2, nodup_map_of_inj (ih h.2) fun A B hA hB e => ?_, ?_⟩
    · funext x
      by_cases hx : x = a
      · subst hx; exact propext ⟨fun h => absurd h (hnot A hA), fun h => absurd h (hnot B hB)⟩
      · have := congrFun e x
        simpa [hx] using this
    · rintro A hA B hB rfl
      obtain ⟨C, _, rfl⟩ := List.mem_map.1 hB
      exact hnot _ hA (.inr rfl)

/-- The subsets of a finite type form a finite type. -/
instance {α : Type u} [Fintype α] : Fintype (α → Prop) :=
  ⟨subsets Fintype.elems, nodup_subsets Fintype.nodup, fun _ => mem_subsets.2 fun x _ =>
    Fintype.complete x⟩

theorem length_subsets {α : Type u} (l : List α) : (subsets l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [subsets, List.length_append, List.length_map, ih, List.length_cons]; omega

/-- The Boolean lattice on `n` elements has `2 ^ n` elements. -/
theorem size_subsets (α : Type u) [Fintype α] : size (α → Prop) = 2 ^ size α := length_subsets _

/-- An `n`-element set has `C(n, k)` subsets with `k` elements. -/
theorem card_layer (α : Type u) [Fintype α] (k : Nat) :
    card (fun A : α → Prop => card A = k) = choose (size α) k := by
  classical
  have key : ∀ (l : List α), l.Nodup → ∀ k,
      ((subsets l).filter fun A => decide (card A = k)).length = choose l.length k := by
    intro l
    induction l with
    | nil =>
      intro _ k
      have : card (fun _ : α => False) = 0 := card_empty fun _ h => h
      cases k <;> simp [subsets, this, choose]
    | cons a l ih =>
      intro h k
      rw [List.nodup_cons] at h
      have hins : ∀ A, A ∈ subsets l → card (fun x => A x ∨ x = a) = card A + 1 := fun A hA =>
        card_insert (s := A) fun ha => h.1 (mem_subsets.1 hA a ha)
      have hmap : ((subsets l).map fun A x => A x ∨ x = a).filter (fun A => decide (card A = k)) =
          ((subsets l).filter fun A => decide (card A + 1 = k)).map fun A x => A x ∨ x = a := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun A hA => ?_
        simp only [Function.comp, hins A hA]
      rw [subsets, List.filter_append, List.length_append, hmap, List.length_map, ih h.2]
      cases k with
      | zero => simp [choose]
      | succ k =>
        simp only [Nat.add_right_cancel_iff, List.length_cons, choose]
        rw [ih h.2, Nat.add_comm]
  rw [card_eq_length (l := (subsets Fintype.elems).filter fun A : α → Prop => decide (card A = k))
    ((nodup_subsets Fintype.nodup).filter _) fun A => ?_, key _ Fintype.nodup k]
  · rfl
  · rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨mem_subsets.2 fun x _ => Fintype.complete x, h⟩⟩

/-- The subsets with `k` elements form an antichain. -/
theorem layer_antichain (α : Type u) [Fintype α] (k : Nat) :
    IsAntichain fun A : α → Prop => card A = k := by
  intro A B hA hB h
  exact funext fun x => propext ⟨h x, eq_of_card_le h (Nat.le_of_eq (hB.trans hA.symm)) x⟩

/-- **Sperner's theorem with sharpness.** The width of the Boolean lattice is `C(n, n / 2)`. The
middle layer attains it. -/
theorem width_boolean (α : Type u) [Fintype α] :
    width (α → Prop) = choose (size α) (size α / 2) := by
  refine greatest_eq ⟨⟨_, layer_antichain α (size α / 2), card_layer α _⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨F, hF, hl, hm⟩ := exists_list c
  exact hl ▸ sperner F ⟨hF, fun A B hA hB => hc A B ((hm A).1 hA) ((hm B).1 hB)⟩

/-- By Dilworth's theorem the Boolean lattice splits into `C(n, n / 2)` chains and no fewer. -/
theorem chainCover_boolean (α : Type u) [Fintype α] :
    chainCoverNumber (α → Prop) = choose (size α) (size α / 2) :=
  (dilworth _).trans (width_boolean α)

/-- Every full layer has LYM sum exactly `n!`, so the inequality is sharp in every layer. -/
theorem lym_layer_sharp (α : Type u) [Fintype α] {k : Nat} (hk : k ≤ size α) :
    ∃ F : List (α → Prop), IsAntichainFamily F ∧ (∀ A, A ∈ F ↔ card A = k) ∧
      (F.map fun A => factorial (card A) * factorial (size α - card A)).sum = factorial (size α) := by
  obtain ⟨F, hF, hl, hm⟩ := exists_list fun A : α → Prop => card A = k
  refine ⟨F, ⟨hF, fun A B hA hB => layer_antichain α k A B ((hm A).1 hA) ((hm B).1 hB)⟩, hm, ?_⟩
  rw [list_sum_congr (g := fun _ => factorial k * factorial (size α - k)) fun A hA => by
    rw [(hm A).1 hA], list_sum_const, hl, card_layer, choose_mul_factorial hk]

end OrderLatticeCombinatorics
