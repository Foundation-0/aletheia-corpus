import CodingHomology.Tanner
/-
Matroids on a finite set, their circuits, and the matroid of the columns of a matrix.
-/
namespace CodingHomology

/-! ### Finite sets of places -/

/-- A subset of the places `0, ..., n - 1`. -/
abbrev Places (n : Nat) := Fin n → Bool

/-- The number of members. -/
def card {n : Nat} (s : Places n) : Nat := sum fun i => if s i then 1 else 0

/-- Inclusion. -/
def Sub {n : Nat} (s t : Places n) : Prop := ∀ i, s i = true → t i = true

/-- One more member. -/
def add {n : Nat} (s : Places n) (e : Fin n) : Places n := fun i => s i || decide (i = e)

/-- One member less. -/
def drop {n : Nat} (s : Places n) (e : Fin n) : Places n := fun i => s i && !decide (i = e)

section Sets
variable {n : Nat} {s t : Places n} {e i : Fin n}

theorem add_iff : add s e i = true ↔ s i = true ∨ i = e := by
  unfold add; rw [Bool.or_eq_true, decide_eq_true_eq]

theorem drop_iff : drop s e i = true ↔ s i = true ∧ i ≠ e := by
  unfold drop; rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

theorem set_ext (h : ∀ i, s i = true ↔ t i = true) : s = t := funext fun i => Bool.eq_iff_iff.2 (h i)

theorem card_mono (h : Sub s t) : card s ≤ card t := sum_le fun i => by
  by_cases hs : s i = true
  · rw [ite_eq_left hs, ite_eq_left (h i hs)]; omega
  · rw [ite_eq_right hs]; omega

theorem card_le (s : Places n) : card s ≤ n := by
  have := sum_le (f := fun i => if s i then 1 else 0) (g := fun _ => 1) fun i => by split <;> omega
  rwa [sum_const, Nat.mul_one] at this

theorem card_add (h : s e = false) : card (add s e) = card s + 1 := by
  have h1 : card (add s e) = sum fun i => (if s i then 1 else 0) + if e = i then 1 else 0 := by
    refine sum_congr fun i => ?_
    by_cases he : e = i
    · subst he
      rw [ite_eq_left (add_iff.2 (.inr rfl)), h, ite_eq_left rfl]; rfl
    · rw [ite_eq_right he, Nat.add_zero]
      congr 1; exact propext (add_iff.trans ⟨fun h => h.resolve_right fun e => he e.symm, .inl⟩)
  have h2 : sum (fun i => if e = i then 1 else 0) = 1 :=
    (sum_single e _ fun j hj => ite_eq_right fun e => hj e.symm).trans (ite_eq_left rfl)
  rw [h1, sum_add, h2]; rfl

theorem add_drop (h : s e = true) : add (drop s e) e = s := set_ext fun i => by
  rw [add_iff, drop_iff]
  constructor
  · rintro (h1 | rfl)
    · exact h1.1
    · exact h
  · intro h1
    by_cases he : i = e
    · exact .inr he
    · exact .inl ⟨h1, he⟩

theorem card_drop (h : s e = true) : card (drop s e) + 1 = card s := by
  have h1 : drop s e e = false := Bool.eq_false_iff.2 fun h => (drop_iff.1 h).2 rfl
  rw [← card_add h1, add_drop h]

/-- A set with fewer members misses a member of the larger set. -/
theorem exists_missing (h : card s < card t) : ∃ e, t e = true ∧ s e = false := by
  apply Classical.byContradiction
  intro hn
  have : Sub t s := fun i hi => Classical.byContradiction fun h1 => hn ⟨i, hi, Bool.eq_false_iff.2 h1⟩
  have := card_mono this
  omega

theorem card_pos : 0 < card s ↔ ∃ i, s i = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have : card s = 0 := sum_eq_zero.2 fun i => ite_eq_right fun hi => hn ⟨i, hi⟩
    omega
  · rintro ⟨i, hi⟩
    have := term_le_sum (fun i => if s i then 1 else 0) i
    rw [ite_eq_left hi] at this; exact this

/-- Two sets with inclusion and the same number of members are equal. -/
theorem eq_of_card (h : Sub s t) (hc : card t ≤ card s) : s = t := set_ext fun i => ⟨h i, fun hi =>
  Classical.byContradiction fun h1 => by
    have h2 : Sub s (drop t i) := fun j hj => drop_iff.2 ⟨h j hj, fun e => h1 (e ▸ hj)⟩
    have := card_mono h2
    have := card_drop hi
    omega⟩

/-- The members of a set can be listed. -/
theorem exists_list (s : Places n) : ∃ p : Fin (card s) → Fin n, (∀ i j, p i = p j → i = j) ∧ ∀ i, s i = true ↔ ∃ j, p j = i := by
  induction n with
  | zero => exact ⟨fun j => absurd j.isLt (by show ¬ _ < 0; omega), fun i => absurd i.isLt (by show ¬ _ < 0; omega), fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨p, hp, h⟩ := ih fun i => s i.succ
    have hc : card s = (if s 0 then 1 else 0) + card fun i => s i.succ := rfl
    by_cases h0 : s 0 = true
    · rw [ite_eq_left h0] at hc
      have hc : card s = (card fun i => s i.succ) + 1 := by omega
      rw [hc]
      refine ⟨Fin.cases 0 fun j => (p j).succ, fun i j => ?_, fun i => ?_⟩
      · refine Fin.cases (Fin.cases (fun _ => rfl) fun j e => ?_) (fun i => Fin.cases (fun e => ?_) fun j e => ?_) i j
        · exact absurd e.symm (Fin.succ_ne_zero _)
        · exact absurd e (Fin.succ_ne_zero _)
        · rw [hp i j (Fin.succ_inj.1 e)]
      · refine Fin.cases ⟨fun _ => ⟨0, rfl⟩, fun _ => h0⟩ (fun i => ?_) i
        rw [h i]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j.succ, congrArg Fin.succ hj⟩
        · rintro ⟨j, hj⟩
          revert hj
          refine Fin.cases (fun e => absurd e.symm (Fin.succ_ne_zero _)) (fun j e => ⟨j, Fin.succ_inj.1 e⟩) j
    · rw [ite_eq_right h0, Nat.zero_add] at hc
      rw [hc]
      refine ⟨fun j => (p j).succ, fun i j e => hp i j (Fin.succ_inj.1 e), fun i => ?_⟩
      refine Fin.cases ⟨fun h => absurd h h0, fun ⟨j, hj⟩ => absurd hj (Fin.succ_ne_zero _)⟩ (fun i => ?_) i
      rw [h i]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, congrArg Fin.succ hj⟩, fun ⟨j, hj⟩ => ⟨j, Fin.succ_inj.1 hj⟩⟩

/-- Decide a property of all subsets. -/
def allPlaces : (n : Nat) → (Places n → Bool) → Bool
  | 0, p => p fun i => i.elim0
  | n + 1, p => allPlaces n (fun s => p (cons false s)) && allPlaces n fun s => p (cons true s)

theorem allPlaces_iff (n : Nat) (p : Places n → Bool) : allPlaces n p = true ↔ ∀ s, p s = true := by
  induction n with
  | zero => exact ⟨fun h s => by rw [show s = fun i => i.elim0 from funext fun i => i.elim0]; exact h, fun h => h _⟩
  | succ n ih =>
    unfold allPlaces
    rw [Bool.and_eq_true, ih, ih]
    constructor
    · intro h s
      rw [← cons_eta s]
      cases s 0
      · exact h.1 _
      · exact h.2 _
    · intro h; exact ⟨fun s => h _, fun s => h _⟩

instance {n : Nat} (p : Places n → Prop) [DecidablePred p] : Decidable (∀ s, p s) :=
  decidable_of_iff (allPlaces n (fun s => decide (p s)) = true)
    ((allPlaces_iff n _).trans (forall_congr' fun _ => decide_eq_true_iff))
end Sets

/-! ### Matroids -/

/-- A matroid on `n` places, given by its independent sets. -/
structure Matroid (n : Nat) where
  Indep : Places n → Prop
  empty : Indep fun _ => false
  subset : ∀ {s t}, Sub s t → Indep t → Indep s
  exchange : ∀ {s t}, Indep s → Indep t → card s < card t → ∃ e, t e = true ∧ s e = false ∧ Indep (add s e)

namespace Matroid
variable {n : Nat} (M : Matroid n)

/-- A circuit is a dependent set that becomes independent when any member is dropped. -/
def Circuit (c : Places n) : Prop := ¬ M.Indep c ∧ ∀ e, c e = true → M.Indep (drop c e)

/-- First circuit rule: the empty set is not a circuit. -/
theorem circuit_nonempty {c : Places n} (h : M.Circuit c) : ∃ e, c e = true := by
  apply Classical.byContradiction
  intro hn
  refine h.1 ?_
  have : c = fun _ => false := funext fun i => Bool.eq_false_iff.2 fun hi => hn ⟨i, hi⟩
  rw [this]; exact M.empty

/-- Second circuit rule: no circuit contains another one. -/
theorem circuit_minimal {c d : Places n} (hc : M.Circuit c) (hd : M.Circuit d) (h : Sub c d) : c = d := by
  refine set_ext fun i => ⟨h i, fun hi => Classical.byContradiction fun hn => ?_⟩
  exact hc.1 (M.subset (fun j hj => drop_iff.2 ⟨h j hj, fun e => hn (by rw [← e]; exact hj)⟩) (hd.2 i hi))

/-- Every dependent set contains a circuit. -/
theorem exists_circuit {s : Places n} (h : ¬ M.Indep s) : ∃ c, Sub c s ∧ M.Circuit c := by
  have key : ∀ k (s : Places n), card s = k → ¬ M.Indep s → ∃ c, Sub c s ∧ M.Circuit c := by
    intro k
    induction k with
    | zero =>
      intro s hs h
      refine absurd ?_ h
      have : s = fun _ => false := funext fun i => Bool.eq_false_iff.2 fun hi => by
        have := card_pos.2 ⟨i, hi⟩; omega
      rw [this]; exact M.empty
    | succ k ih =>
      intro s hs h
      by_cases h1 : ∀ e, s e = true → M.Indep (drop s e)
      · exact ⟨s, fun _ h => h, h, h1⟩
      · obtain ⟨e, he⟩ := Classical.not_forall.1 h1
        obtain ⟨he, h2⟩ := Classical.not_imp.1 he
        obtain ⟨c, hc, h3⟩ := ih _ (by have := card_drop he; omega) h2
        exact ⟨c, fun i hi => (drop_iff.1 (hc i hi)).1, h3⟩
  exact key _ s rfl h

/-- An independent subset extends to one of the size of any other independent set, inside the union. -/
theorem extend {s t : Places n} (hs : M.Indep s) (ht : M.Indep t) :
    ∃ u, Sub s u ∧ (∀ i, u i = true → s i = true ∨ t i = true) ∧ M.Indep u ∧ card t ≤ card u := by
  have key : ∀ k (s : Places n), card t - card s = k → M.Indep s →
      ∃ u, Sub s u ∧ (∀ i, u i = true → s i = true ∨ t i = true) ∧ M.Indep u ∧ card t ≤ card u := by
    intro k
    induction k with
    | zero => intro s hk hs; exact ⟨s, fun _ h => h, fun _ h => .inl h, hs, by omega⟩
    | succ k ih =>
      intro s hk hs
      obtain ⟨e, he, h0, h1⟩ := M.exchange hs ht (by omega)
      obtain ⟨u, h2, h3, h4, h5⟩ := ih (add s e) (by rw [card_add h0]; omega) h1
      refine ⟨u, fun i hi => h2 i (add_iff.2 (.inl hi)), fun i hi => ?_, h4, h5⟩
      rcases h3 i hi with h | h
      · rcases add_iff.1 h with h | rfl
        · exact .inl h
        · exact .inr he
      · exact .inr h
  exact key _ s rfl hs

/-- **Third circuit rule, elimination**: two circuits with a common member `e` have a circuit in their union without
`e`. -/
theorem circuit_elimination {c d : Places n} (hc : M.Circuit c) (hd : M.Circuit d) (hne : c ≠ d) {e : Fin n}
    (he : c e = true) (_ : d e = true) : ∃ f, M.Circuit f ∧ ∀ i, f i = true → (c i = true ∨ d i = true) ∧ i ≠ e := by
  let u : Places n := fun i => c i || d i
  have hu : ∀ i, u i = true ↔ c i = true ∨ d i = true := fun i => by simp only [u, Bool.or_eq_true]
  have key : ¬ M.Indep (drop u e) := by
    intro hI
    -- d is not inside c, so some g in d is outside c
    obtain ⟨g, hg, hgc⟩ : ∃ g, d g = true ∧ ¬ c g = true := Classical.byContradiction fun hn =>
      hne (M.circuit_minimal hd hc fun i hi => Classical.byContradiction fun h => hn ⟨i, hi, h⟩).symm
    -- grow d without g to the size of the union without e
    obtain ⟨w, h1, h2, h3, h4⟩ := M.extend (hd.2 g hg) hI
    have hwu : Sub w u := fun i hi => (hu i).2 (by
      rcases h2 i hi with h | h
      · exact .inr (drop_iff.1 h).1
      · exact (hu i).1 (drop_iff.1 h).1)
    -- w misses g, because it does not contain d, and it misses a member of c
    have hwg : ¬ w g = true := fun h => hd.1 (M.subset (fun i hi => by
      by_cases hig : i = g
      · rw [hig]; exact h
      · exact h1 i (drop_iff.2 ⟨hi, hig⟩)) h3)
    obtain ⟨f, hf, hfw⟩ : ∃ f, c f = true ∧ ¬ w f = true := Classical.byContradiction fun hn =>
      hc.1 (M.subset (fun i hi => Classical.byContradiction fun h => hn ⟨i, hi, h⟩) h3)
    have hfg : f ≠ g := fun h => hgc (h ▸ hf)
    have hsub : Sub w (drop (drop u g) f) := fun i hi =>
      drop_iff.2 ⟨drop_iff.2 ⟨hwu i hi, fun e => hwg (e ▸ hi)⟩, fun e => hfw (e ▸ hi)⟩
    have c1 := card_mono hsub
    have c2 := card_drop (s := drop u g) (drop_iff.2 ⟨(hu f).2 (.inl hf), hfg⟩)
    have c3 := card_drop (s := u) ((hu g).2 (.inr hg))
    have c4 := card_drop (s := u) ((hu e).2 (.inl he))
    omega
  obtain ⟨f, h1, h2⟩ := M.exists_circuit key
  exact ⟨f, h2, fun i hi => ⟨(hu i).1 (drop_iff.1 (h1 i hi)).1, (drop_iff.1 (h1 i hi)).2⟩⟩

end Matroid

/-! ### The columns of a matrix -/

section Columns
variable {K : Type} [Field K] {m n k : Nat}

/-- The columns of `A` at the places in `s` are linearly independent: the only relation that uses no other column is 0. -/
def IndepCols (A : Mat K m n) (s : Places n) : Prop := ∀ x, (∀ i, s i = false → x i = 0) → mv A x = 0 → x = 0

/-- Entries put at chosen places. -/
def spread (p : Fin k → Fin n) (y : Vec K k) : Vec K n := fun i => sum fun j => if p j = i then y j else 0

theorem spread_at {p : Fin k → Fin n} (hp : ∀ i j, p i = p j → i = j) (y : Vec K k) (j : Fin k) : spread p y (p j) = y j := by
  unfold spread
  rw [sum_single j _ fun l hl => ite_eq_right fun e => hl (hp _ _ e), ite_eq_left rfl]

theorem spread_off {p : Fin k → Fin n} (y : Vec K k) {i : Fin n} (h : ∀ j, p j ≠ i) : spread p y i = 0 := by
  unfold spread
  rw [sum_congr (g := fun _ => 0) fun j => ite_eq_right (h j), sum_zero]

/-- The chosen columns of a matrix. -/
def pick (A : Mat K m n) (p : Fin k → Fin n) : Mat K m k := fun i j => A i (p j)

theorem pick_mv (A : Mat K m n) (p : Fin k → Fin n) (y : Vec K k) : mv (pick A p) y = mv A (spread p y) := by
  funext i
  show sum (fun j => A i (p j) * y j) = sum fun l => A i l * sum fun j => if p j = l then y j else 0
  have e : ∀ l, A i l * sum (fun j => if p j = l then y j else 0) = sum fun j => A i l * if p j = l then y j else 0 :=
    fun l => (sum_mul_left _ _).symm
  rw [sum_congr e, sum_comm]
  refine sum_congr fun j => ?_
  rw [sum_single (p j), ite_eq_left rfl]
  intro l hl; rw [ite_eq_right fun e => hl e.symm]; grind

/-- Independence in terms of a list of the places. -/
theorem indepCols_iff (A : Mat K m n) {s : Places n} {p : Fin k → Fin n} (hp : ∀ i j, p i = p j → i = j)
    (hs : ∀ i, s i = true ↔ ∃ j, p j = i) : IndepCols A s ↔ Injective (pick A p) := by
  constructor
  · intro h y hy
    rw [pick_mv] at hy
    have h0 := h _ (fun i hi => spread_off y fun j e => by rw [(hs i).2 ⟨j, e⟩] at hi; cases hi) hy
    funext j
    rw [← spread_at hp y j]; exact congrFun h0 (p j)
  · intro h x hx h0
    have e : spread p (fun j => x (p j)) = x := by
      funext i
      by_cases hi : s i = true
      · obtain ⟨j, rfl⟩ := (hs i).1 hi
        exact spread_at hp _ j
      · rw [hx i (Bool.eq_false_iff.2 hi)]
        exact spread_off _ fun j e => hi ((hs i).2 ⟨j, e⟩)
    have h1 := h (fun j => x (p j)) (by rw [pick_mv, e, h0])
    rw [← e, h1]
    funext i; exact sum_eq_zero' fun j => by split <;> rfl
where
  sum_eq_zero' {f : Fin k → K} (h : ∀ j, f j = 0) : sum f = 0 := by rw [sum_congr h, sum_zero]

/-- If a set is independent and becomes dependent with `e`, column `e` is a combination of its columns. -/
theorem column_in_span {A : Mat K m n} {s : Places n} {p : Fin k → Fin n} (hs : ∀ i, s i = true ↔ ∃ j, p j = i)
    (hI : IndepCols A s) {e : Fin n} (he : ¬ IndepCols A (add s e)) : Im (pick A p) fun i => A i e := by
  obtain ⟨x, hx⟩ := Classical.not_forall.1 he
  obtain ⟨h1, hx⟩ := Classical.not_imp.1 hx
  obtain ⟨h2, h0⟩ := Classical.not_imp.1 hx
  have hxe : x e ≠ 0 := fun h => h0 (hI x (fun i hi => by
    by_cases hie : i = e
    · rw [hie, h]
    · exact h1 i (Bool.eq_false_iff.2 fun ha => by
        rcases add_iff.1 ha with h | h
        · rw [h] at hi; cases hi
        · exact hie h)) h2)
  -- the span of the listed columns contains every relation outside e
  have h3 : ∀ y : Vec K n, (∀ i, s i = false → y i = 0) → Im (pick A p) (mv A y) := by
    intro y hy
    have hS := im_subspace (pick A p)
    have h4 : ∀ (q : Nat) (f : Fin q → Vec K m), (∀ l, Im (pick A p) (f l)) → Im (pick A p) fun i => sum fun l => f l i := by
      intro q f hf
      induction q with
      | zero => exact hS.zero
      | succ q ih => exact hS.add (hf 0) (ih (fun l => f l.succ) fun l => hf l.succ)
    have h5 : mv A y = fun i => sum fun l => (y l ∙ fun i => A i l) i := by
      funext i; exact sum_congr fun l => by show A i l * y l = y l * A i l; grind
    rw [h5]
    refine h4 _ (fun l => y l ∙ fun i => A i l) fun l => ?_
    by_cases hl : s l = true
    · obtain ⟨j, rfl⟩ := (hs l).1 hl
      exact hS.scale _ ⟨unit j, mv_unit _ _⟩
    · rw [hy l (Bool.eq_false_iff.2 hl), zero_scale]; exact hS.zero
  have h6 := h3 ((-1 / x e) ∙ (x - x e ∙ unit e)) fun i hi => by
    simp only [scale_at, sub_at]
    by_cases hie : i = e
    · rw [hie, unit_self]; grind
    · rw [unit_ne fun h => hie h.symm, h1 i (Bool.eq_false_iff.2 fun ha => by
        rcases add_iff.1 ha with h | h
        · rw [h] at hi; cases hi
        · exact hie h)]; grind
  have h7 : mv A ((-1 / x e) ∙ (x - x e ∙ unit e)) = fun i => A i e := by
    rw [mv_scale, mv_sub, h2, mv_scale, mv_unit]
    funext i; simp only [scale_at, sub_at, zero_at]; grind
  rwa [h7] at h6

theorem indepCols_mono {A : Mat K m n} {s t : Places n} (h : Sub s t) (ht : IndepCols A t) : IndepCols A s :=
  fun x hx h0 => ht x (fun i hi => hx i (Bool.eq_false_iff.2 fun hs => by rw [h i hs] at hi; cases hi)) h0

/-- **The independent sets of columns of a matrix form a matroid.** -/
def columnMatroid (A : Mat K m n) : Matroid n where
  Indep := IndepCols A
  empty := fun x hx _ => funext fun i => hx i rfl
  subset := indepCols_mono
  exchange := by
    intro s t hs ht hc
    apply Classical.byContradiction
    intro hn
    obtain ⟨p, hp, h1⟩ := exists_list s
    obtain ⟨q, hq, h2⟩ := exists_list t
    -- otherwise all columns in t are combinations of the columns in s
    have h3 : ∀ j, Im (pick A p) fun i => pick A q i j := by
      intro j
      by_cases h4 : s (q j) = true
      · obtain ⟨l, hl⟩ := (h1 _).1 h4
        exact ⟨unit l, by rw [mv_unit]; funext i; show A i (p l) = A i (q j); rw [hl]⟩
      · exact column_in_span h1 hs fun h => hn ⟨q j, (h2 _).2 ⟨j, rfl⟩, Bool.eq_false_iff.2 h4, h⟩
    obtain ⟨X, hX⟩ := lift _ _ h3
    have h5 := rank_le_of_factor ((indepCols_iff A hq h2).1 ht).rank hX.symm
    omega

/-- `A` represents `M`: the same sets are independent. -/
def Represents (A : Mat K m n) (M : Matroid n) : Prop := ∀ s, M.Indep s ↔ IndepCols A s

/-- `M` is the matroid of the columns of some matrix over `K`. -/
def Representable (K : Type) [Field K] (M : Matroid n) : Prop := ∃ m, ∃ A : Mat K m n, Represents A M

/-- Three places. -/
def three (a b c : Fin n) : Places n := fun i => decide (i = a ∨ i = b ∨ i = c)

/-- Three columns are independent iff only the zero combination vanishes. -/
theorem indep_three {A : Mat K m n} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IndepCols A (three a b c) ↔ ∀ x y z : K, (∀ i, A i a * x + A i b * y + A i c * z = 0) → x = 0 ∧ y = 0 ∧ z = 0 := by
  let p : Fin 3 → Fin n := fun j => if j.val = 0 then a else if j.val = 1 then b else c
  have hp : ∀ i j, p i = p j → i = j := by
    intro i j
    have := i.isLt; have := j.isLt
    simp only [p]
    intro e
    apply Fin.ext
    split at e <;> split at e <;> (try split at e) <;> (try split at e) <;>
      first | omega | exact absurd e hab | exact absurd e hac | exact absurd e hbc | exact absurd e.symm hab |
        exact absurd e.symm hac | exact absurd e.symm hbc
  have hs : ∀ i, three a b c i = true ↔ ∃ j, p j = i := by
    intro i
    unfold three
    rw [decide_eq_true_eq]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
    · rintro ⟨j, rfl⟩
      simp only [p]
      split
      · exact .inl rfl
      · split
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
  rw [indepCols_iff A hp hs]
  have e : ∀ (v : Vec K 3) i, mv (pick A p) v i = A i a * v 0 + A i b * v 1 + A i c * v 2 := fun v i => by
    show A i a * v 0 + (A i b * v 1 + (A i c * v 2 + 0)) = _; grind
  constructor
  · intro h x y z h0
    have := h (fun j => if j.val = 0 then x else if j.val = 1 then y else z) (funext fun i => by rw [e]; exact h0 i)
    exact ⟨congrFun this 0, congrFun this 1, congrFun this 2⟩
  · intro h v hv
    obtain ⟨h0, h1, h2⟩ := h (v 0) (v 1) (v 2) fun i => by rw [← e]; exact congrFun hv i
    funext j
    have := j.isLt
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
    · rw [show j = 0 from Fin.ext hj]; exact h0
    · rw [show j = 1 from Fin.ext hj]; exact h1
    · rw [show j = 2 from Fin.ext hj]; exact h2

end Columns

/-! ### Deciding independence -/

section Decide
variable {K : Type} [Field K] [DecidableEq K] {m : Nat}

/-- A place where the vector is not 0. -/
def pivot : {m : Nat} → Vec K m → Option (Fin m)
  | 0, _ => none
  | _ + 1, v => if v 0 ≠ 0 then some 0 else (pivot fun i => v i.succ).map Fin.succ

theorem pivot_some {m : Nat} {v : Vec K m} {p : Fin m} (h : pivot v = some p) : v p ≠ 0 := by
  induction m with
  | zero => exact p.elim0
  | succ m ih =>
    unfold pivot at h
    split at h
    · injection h with h; subst h; assumption
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact ih hq

theorem pivot_none {m : Nat} {v : Vec K m} (h : pivot v = none) : v = 0 := by
  induction m with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    unfold pivot at h
    split at h
    · cases h
    · rename_i h0
      rw [Option.map_eq_none_iff] at h
      have := ih h
      funext i
      exact Fin.cases (Classical.byContradiction h0) (fun i => congrFun this i) i

/-- Clear entry `p` of all later columns with the first column. -/
def clear {n : Nat} (c : Fin (n + 1) → Vec K m) (p : Fin m) : Fin n → Vec K m :=
  fun j i => c j.succ i - c j.succ p / c 0 p * c 0 i

/-- Elimination, column by column. -/
def indepB : {n : Nat} → (Fin n → Vec K m) → Places n → Bool
  | 0, _, _ => true
  | _ + 1, c, s =>
    if s 0 then match pivot (c 0) with
      | none => false
      | some p => indepB (clear c p) fun i => s i.succ
    else indepB (fun j => c j.succ) fun i => s i.succ

omit [DecidableEq K] in
theorem comb_succ {n : Nat} (c : Fin (n + 1) → Vec K m) (x : Vec K (n + 1)) (i : Fin m) :
    mv (tr c) x i = c 0 i * x 0 + mv (tr fun j => c j.succ) (fun j => x j.succ) i := rfl

omit [DecidableEq K] in
/-- One step of elimination does not change whether the columns are independent. -/
theorem clear_iff {n : Nat} {c : Fin (n + 1) → Vec K m} {p : Fin m} (hp : c 0 p ≠ 0) {s : Places (n + 1)} (hs : s 0 = true) :
    IndepCols (tr c) s ↔ IndepCols (tr (clear c p)) fun i => s i.succ := by
  have e : ∀ (y : Vec K n) i, mv (tr (clear c p)) y i
      = mv (tr fun j => c j.succ) y i - mv (tr fun j => c j.succ) y p / c 0 p * c 0 i := by
    intro y i
    show sum (fun j => (c j.succ i - c j.succ p / c 0 p * c 0 i) * y j) = _
    have h1 : ∀ j, (c j.succ i - c j.succ p / c 0 p * c 0 i) * y j = c j.succ i * y j - c j.succ p * y j * (c 0 i / c 0 p) :=
      fun j => by grind
    rw [sum_congr h1, sum_sub, sum_mul_right]
    show _ - mv (tr fun j => c j.succ) y p * _ = _
    show mv (tr fun j => c j.succ) y i - _ = _
    grind
  constructor
  · intro h y hy h0
    have h1 : cons (-(mv (tr fun j => c j.succ) y p / c 0 p)) y = 0 := by
      refine h _ (Fin.cases (fun h => by rw [hs] at h; cases h) hy) (funext fun i => ?_)
      have := congrFun h0 i
      rw [e] at this
      rw [comb_succ]
      show c 0 i * -(mv (tr fun j => c j.succ) y p / c 0 p) + mv (tr fun j => c j.succ) y i = 0
      simp only [zero_at] at this
      grind
    funext j; exact congrFun h1 j.succ
  · intro h x hx h0
    have h1 : ∀ i, c 0 i * x 0 + mv (tr fun j => c j.succ) (fun j => x j.succ) i = 0 := fun i => congrFun h0 i
    have h2 := h (fun j => x j.succ) (fun i hi => hx i.succ hi) (funext fun i => by
      rw [e]
      have a := h1 i
      have b := h1 p
      simp only [zero_at]
      grind)
    refine succ_zero ?_ h2
    have b := h1 p
    rw [h2, mv_zero, zero_at] at b
    grind

theorem indepB_iff {n : Nat} (c : Fin n → Vec K m) (s : Places n) : indepB c s = true ↔ IndepCols (tr c) s := by
  induction n with
  | zero => exact ⟨fun _ x _ _ => funext fun i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    unfold indepB
    by_cases hs : s 0 = true
    · rw [ite_eq_left hs]
      split
      · rename_i h
        have h := pivot_none h
        refine ⟨fun h => (by cases h), fun hI => absurd (hI (unit 0) (fun i hi => ?_) ?_) fun e => ?_⟩
        · exact unit_ne fun e => by rw [← e, hs] at hi; cases hi
        · rw [mv_unit]; exact h
        · exact one_ne_zero (K := K) (by rw [← unit_self (R := K) (0 : Fin (n + 1)), e]; rfl)
      · rename_i p h
        rw [ih, clear_iff (pivot_some h) hs]
    · rw [ite_eq_right hs, ih]
      have hs := Bool.eq_false_iff.2 hs
      constructor
      · intro h x hx h0
        have h1 := hx 0 hs
        refine succ_zero h1 (h _ (fun i hi => hx i.succ hi) (funext fun i => ?_))
        have := congrFun h0 i
        rw [comb_succ, h1] at this
        simp only [zero_at] at *; grind
      · intro h y hy h0
        have := h (cons 0 y) (Fin.cases (fun _ => rfl) hy) (funext fun i => by
          rw [comb_succ]
          show c 0 i * 0 + mv (tr fun j => c j.succ) y i = 0
          rw [h0, zero_at]; grind)
        funext j; exact congrFun this j.succ

instance {n : Nat} (A : Mat K m n) (s : Places n) : Decidable (IndepCols A s) :=
  decidable_of_iff _ (indepB_iff (tr A) s)
end Decide

end CodingHomology
