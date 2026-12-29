import Lean
/-!
# Permutations and cycle containment

The definitions follow Definition 2.1 of arXiv:2612.29990 and the statement file in pull request
12709 of `google-deepmind/formal-conjectures`, with core Lean in place of Mathlib.
-/

namespace CycleWilf

/-- A permutation of `Fin n`: a map with a two-sided inverse. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

instance {n : Nat} : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.toFun⟩

variable {n : Nat}

theorem inj (π : Perm n) {x y : Fin n} (h : π x = π y) : x = y := by
  rw [← π.left_inv x, ← π.left_inv y, h]

/-- Two permutations with the same values are equal. -/
theorem ext {π ρ : Perm n} (h : ∀ x, π x = ρ x) : π = ρ := by
  obtain ⟨f, g, h1, h2⟩ := π
  obtain ⟨f', g', h1', h2'⟩ := ρ
  have e : f = f' := funext h
  subst e
  have e : g = g' := funext fun x => by
    have : f (g x) = f (g' x) := by rw [h2, h2']
    rw [← h1 (g x), this, h1]
  subst e
  rfl

/-- Composition: `(π * ρ) x = π (ρ x)`. -/
instance : Mul (Perm n) := ⟨fun π ρ =>
  ⟨fun x => π (ρ x), fun x => ρ.invFun (π.invFun x),
    fun x => by rw [π.left_inv, ρ.left_inv], fun x => by rw [ρ.right_inv, π.right_inv]⟩⟩

instance : Inv (Perm n) := ⟨fun π => ⟨π.invFun, π.toFun, π.right_inv, π.left_inv⟩⟩

theorem mul_apply (π ρ : Perm n) (x : Fin n) : (π * ρ) x = π (ρ x) := rfl

theorem inv_apply (π : Perm n) (x : Fin n) : π⁻¹ x = π.invFun x := rfl

end Perm

/-! ## Order reversal -/

/-- The order reversal `i ↦ n - 1 - i` on `Fin n`. -/
def rev {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - (i.val + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) (Nat.succ_pos _)⟩

/-- The defining property of `rev`: the two positions add up to `n - 1`. -/
theorem rev_add {n : Nat} (i : Fin n) : (rev i).val + (i.val + 1) = n :=
  Nat.sub_add_cancel i.isLt

theorem rev_rev {n : Nat} (i : Fin n) : rev (rev i) = i := by
  apply Fin.ext
  have h1 := rev_add i
  have h2 := rev_add (rev i)
  refine Nat.add_right_cancel (m := (rev i).val + 1) (h2.trans (h1.symm.trans ?_))
  rw [Nat.add_left_comm, Nat.add_comm (rev i).val 1, Nat.add_comm 1 (rev i).val]

theorem rev_lt {n : Nat} {i j : Fin n} (h : i < j) : rev j < rev i :=
  Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt h j.isLt) (Nat.succ_lt_succ h)

/-- Order reversal as a permutation. -/
def revPerm {n : Nat} : Perm n := ⟨rev, rev, rev_rev, rev_rev⟩

/-! ## Containment -/

/-- `iter f t x` applies `f` to `x` exactly `t` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => iter f t (f x)

/-- `f` is strictly increasing. -/
def StrictMono {k n : Nat} (f : Fin k → Fin n) : Prop := ∀ i j, i < j → f i < f j

/-- `π` cycle-contains `σ`. The map `f` picks the kept entries in increasing order. In the cycle
notation of `π`, the first kept entry met after `f i` must be `f (σ i)`. -/
def CycleContains {n k : Nat} (π : Perm n) (σ : Perm k) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i, ∃ t : Nat, 0 < t ∧ iter π t (f i) = f (σ i) ∧
    ∀ j : Nat, 0 < j → j < t → ¬ ∃ l, f l = iter π j (f i)

/-- Every permutation contains itself. -/
theorem keep_all {n : Nat} (π : Perm n) : CycleContains π π :=
  ⟨id, fun _ _ h => h, fun _ => ⟨1, Nat.one_pos, rfl, fun _ hj hlt =>
    absurd hlt (Nat.not_lt.mpr hj)⟩⟩

end CycleWilf

/-!
# Cycles of a permutation

`Same π x y` says that `x` and `y` lie in one cycle of `π`.
-/

namespace CycleWilf

/-! ## Lists of all elements -/

/-- All elements of `Fin n` in increasing order. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)

theorem length_finList : ∀ n, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finList, List.length_cons, List.length_map, length_finList n]

/-- `finList n` is strictly increasing. -/
theorem sorted_finList : ∀ n, (finList n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    refine List.Pairwise.cons ?_ ?_
    · intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact Nat.succ_pos _
    · exact List.Pairwise.map _ (fun _ _ h => Nat.succ_lt_succ h) (sorted_finList n)

/-- A list without repetition is no longer than a list that contains all its members. -/
theorem length_le_of_subset {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x, x ∈ l → x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: t, m, hl, hs => by
    obtain ⟨s, u, rfl⟩ := List.append_of_mem (hs x (List.mem_cons_self))
    have ht := (List.nodup_cons.mp hl)
    have : t.length ≤ (s ++ u).length := length_le_of_subset ht.2 fun y hy => by
      have := hs y (List.mem_cons_of_mem _ hy)
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hy) ht.1
      · exact Or.inr h
    simp only [List.length_append, List.length_cons] at this ⊢
    exact Nat.succ_le_succ this

/-- A search through a list. The core instance for this uses the axiom of choice on `Fin n`. -/
def decExistsMem {α : Type} (P : α → Prop) [DecidablePred P] :
    (l : List α) → Decidable (∃ x, x ∈ l ∧ P x)
  | [] => isFalse fun ⟨_, h, _⟩ => List.not_mem_nil h
  | y :: l =>
    if h : P y then isTrue ⟨y, List.mem_cons_self, h⟩
    else match decExistsMem P l with
      | isTrue h' => isTrue (h'.elim fun x hx => ⟨x, List.mem_cons_of_mem _ hx.1, hx.2⟩)
      | isFalse h' => isFalse fun ⟨x, h1, h2⟩ => by
        rcases List.mem_cons.mp h1 with e | e
        · exact h (e ▸ h2)
        · exact h' ⟨x, e, h2⟩

instance decExistsFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  match decExistsMem P (finList n) with
  | isTrue h => isTrue (h.elim fun x hx => ⟨x, hx.2⟩)
  | isFalse h => isFalse fun ⟨x, hx⟩ => h ⟨x, mem_finList x, hx⟩

instance decForallFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  match decExistsFin fun x => ¬ P x with
  | isTrue h => isFalse fun h' => h.elim fun x hx => hx (h' x)
  | isFalse h => isTrue fun x => Decidable.of_not_not fun hx => h ⟨x, hx⟩

/-! ## The least number with a property -/

theorem least_below (P : Nat → Prop) [DecidablePred P] :
    ∀ N, (∀ j, j < N → ¬ P j) ∨ ∃ t, t < N ∧ P t ∧ ∀ j, j < t → ¬ P j
  | 0 => Or.inl fun _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => by
    rcases least_below P N with h | ⟨t, h1, h2⟩
    · by_cases hN : P N
      · exact Or.inr ⟨N, Nat.lt_succ_self N, hN, h⟩
      · refine Or.inl fun j hj => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | h'
        · exact h j h'
        · rw [h']; exact hN
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt h1, h2⟩

theorem least (P : Nat → Prop) [DecidablePred P] {N : Nat} (h : P N) :
    ∃ t, t ≤ N ∧ P t ∧ ∀ j, j < t → ¬ P j := by
  rcases least_below P (N + 1) with h' | ⟨t, h1, h2⟩
  · exact absurd h (h' N (Nat.lt_succ_self N))
  · exact ⟨t, Nat.le_of_lt_succ h1, h2⟩

/-! ## Iteration -/

theorem iter_add {α : Type} (f : α → α) (s : Nat) : ∀ (t : Nat) (x : α),
    iter f (t + s) x = iter f s (iter f t x)
  | 0, x => by rw [Nat.zero_add]; rfl
  | t + 1, x => by rw [Nat.succ_add]; exact iter_add f s t (f x)

theorem iter_succ {α : Type} (f : α → α) (t : Nat) (x : α) : iter f (t + 1) x = f (iter f t x) :=
  iter_add f 1 t x

variable {n : Nat}

theorem iter_inj (π : Perm n) : ∀ (t : Nat) {x y : Fin n}, iter π t x = iter π t y → x = y
  | 0, _, _, h => h
  | t + 1, _, _, h => π.inj (iter_inj π t h)

/-- The points `x, π x, ..., π^t x`, last one first. -/
def trail (π : Perm n) (x : Fin n) : Nat → List (Fin n)
  | 0 => [x]
  | t + 1 => iter π (t + 1) x :: trail π x t

theorem mem_trail (π : Perm n) (x : Fin n) {y : Fin n} : ∀ {t : Nat}, y ∈ trail π x t →
    ∃ s, s ≤ t ∧ iter π s x = y
  | 0, h => ⟨0, Nat.le_refl 0, (List.mem_singleton.mp h).symm⟩
  | t + 1, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨t + 1, Nat.le_refl _, h.symm⟩
    · obtain ⟨s, hs, e⟩ := mem_trail π x h
      exact ⟨s, Nat.le_succ_of_le hs, e⟩

theorem length_trail (π : Perm n) (x : Fin n) : ∀ t, (trail π x t).length = t + 1
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (length_trail π x t)

theorem nodup_trail (π : Perm n) (x : Fin n) : ∀ t, (∀ s, 0 < s → s ≤ t → iter π s x ≠ x) →
    (trail π x t).Nodup
  | 0, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩
  | t + 1, h => by
    refine List.nodup_cons.mpr
      ⟨fun hm => ?_, nodup_trail π x t fun s h1 h2 => h s h1 (Nat.le_succ_of_le h2)⟩
    obtain ⟨s, hs, e⟩ := mem_trail π x hm
    have hlt : s < t + 1 := Nat.lt_succ_of_le hs
    refine h (t + 1 - s) (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _) (iter_inj π s ?_)
    rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), e]

/-- Every point returns to itself. The least return time `p` is at most `n`. -/
theorem period (π : Perm n) (x : Fin n) :
    ∃ p, 0 < p ∧ p ≤ n ∧ iter π p x = x ∧ ∀ j, 0 < j → j < p → iter π j x ≠ x := by
  rcases least_below (fun t => 0 < t ∧ iter π t x = x) (n + 1) with h | ⟨p, h1, h2, h3⟩
  · have := length_le_of_subset
      (nodup_trail π x n fun s h1 h2 e => h s (Nat.lt_succ_of_le h2) ⟨h1, e⟩)
      (fun y _ => mem_finList y)
    rw [length_trail, length_finList] at this
    exact absurd this (Nat.not_succ_le_self n)
  · exact ⟨p, h2.1, Nat.le_of_lt_succ h1, h2.2, fun j hj hlt e => h3 j hlt ⟨hj, e⟩⟩

/-- If `x` returns after `p` steps, every point reached from `x` is reached in under `p` steps. -/
theorem reach_lt (π : Perm n) {x : Fin n} {p : Nat} (hp : 0 < p) (hx : iter π p x = x) :
    ∀ s, ∃ r, r < p ∧ iter π r x = iter π s x
  | 0 => ⟨0, hp, rfl⟩
  | s + 1 => by
    obtain ⟨r, hr, e⟩ := reach_lt π hp hx s
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr) with h | h
    · exact ⟨r + 1, h, by rw [iter_succ, iter_succ, e]⟩
    · refine ⟨0, hp, ?_⟩
      rw [iter_succ, ← e, ← iter_succ π.toFun, show r + 1 = p from h, hx]
      rfl

/-! ## The relation "in the same cycle" -/

/-- `y` is reached from `x` by applying `π`. -/
def Same (π : Perm n) (x y : Fin n) : Prop := ∃ t, iter π t x = y

theorem Same.refl (π : Perm n) (x : Fin n) : Same π x x := ⟨0, rfl⟩

theorem Same.trans {π : Perm n} {x y z : Fin n} : Same π x y → Same π y z → Same π x z
  | ⟨s, h1⟩, ⟨t, h2⟩ => ⟨s + t, by rw [iter_add, h1, h2]⟩

theorem Same.symm {π : Perm n} {x y : Fin n} (h : Same π x y) : Same π y x := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨p, hp, _, hx, _⟩ := period π x
  obtain ⟨r, hr, e⟩ := reach_lt π hp hx s
  refine ⟨p - r, ?_⟩
  rw [← hs, ← e, ← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt hr), hx]

theorem same_iff (π : Perm n) (x y : Fin n) : Same π x y ↔ ∃ t, t < n ∧ iter π t x = y := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨p, hp, hn, hx, _⟩ := period π x
    obtain ⟨r, hr, e⟩ := reach_lt π hp hx s
    exact ⟨r, Nat.lt_of_lt_of_le hr hn, e.trans hs⟩
  · rintro ⟨t, _, h⟩; exact ⟨t, h⟩

instance decBelow (P : Nat → Prop) [DecidablePred P] (N : Nat) : Decidable (∃ t, t < N ∧ P t) :=
  match N with
  | 0 => isFalse fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h
  | N + 1 =>
    if h : P N then isTrue ⟨N, Nat.lt_succ_self N, h⟩
    else match decBelow P N with
      | isTrue h' => isTrue (h'.elim fun t ht => ⟨t, Nat.lt_succ_of_lt ht.1, ht.2⟩)
      | isFalse h' => isFalse fun ⟨t, h1, h2⟩ => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with e | e
        · exact h' ⟨t, e, h2⟩
        · exact h (e ▸ h2)

instance (π : Perm n) (x y : Fin n) : Decidable (Same π x y) :=
  decidable_of_iff _ (same_iff π x y).symm

end CycleWilf

/-!
# Counting the avoiders

`cav n σ` is computed from an explicit list of all permutations of `Fin n`. `isCard_cav` shows that
it is the number of permutations that avoid `σ`.
-/

namespace CycleWilf

/-! ## The size of a set -/

/-- The set given by `P` has exactly `m` elements. -/
def IsCard {α : Type} (P : α → Prop) (m : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ P a) ∧ l.length = m

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun x y hne e => hne (hf x y e)) h

/-- An injective map from `P` to `Q` shows that `P` is no larger than `Q`. -/
theorem IsCard.le {α β : Type} {P : α → Prop} {Q : β → Prop} {a b : Nat} (hP : IsCard P a)
    (hQ : IsCard Q b) (f : α → β) (hf : ∀ x y, f x = f y → x = y) (hPQ : ∀ x, P x → Q (f x)) :
    a ≤ b := by
  obtain ⟨l, h1, h2, rfl⟩ := hP
  obtain ⟨m, _, h4, rfl⟩ := hQ
  have := length_le_of_subset (m := m) (nodup_map hf h1) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (h4 _).mpr (hPQ x ((h2 x).mp hx))
  rwa [List.length_map] at this

/-- A set has only one size. -/
theorem IsCard.unique {α : Type} {P : α → Prop} {a b : Nat} (h : IsCard P a) (h' : IsCard P b) :
    a = b :=
  Nat.le_antisymm (h.le h' id (fun _ _ e => e) fun _ p => p)
    (h'.le h id (fun _ _ e => e) fun _ p => p)

/-! ## All maps and all permutations -/

/-- Put `a` in front of the map `f`. -/
def cons {k n : Nat} (a : Fin n) (f : Fin k → Fin n) : Fin (k + 1) → Fin n :=
  fun i => Fin.cases a f i

/-- All maps from `Fin k` to `Fin n`. -/
def allMaps (n : Nat) : (k : Nat) → List (Fin k → Fin n)
  | 0 => [fun i => i.elim0]
  | k + 1 => (finList n).flatMap fun a => (allMaps n k).map (cons a)

theorem mem_allMaps {n : Nat} : ∀ {k : Nat} (f : Fin k → Fin n), f ∈ allMaps n k
  | 0, f => List.mem_singleton.mpr (funext fun i => i.elim0)
  | k + 1, f => by
    refine List.mem_flatMap.mpr ⟨f 0, mem_finList _, List.mem_map.mpr
      ⟨fun i => f i.succ, mem_allMaps _, funext fun i => ?_⟩⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

instance decExistsMap {n k : Nat} (P : (Fin k → Fin n) → Prop) [DecidablePred P] :
    Decidable (∃ f, P f) :=
  match decExistsMem P (allMaps n k) with
  | isTrue h => isTrue (h.elim fun x hx => ⟨x, hx.2⟩)
  | isFalse h => isFalse fun ⟨x, hx⟩ => h ⟨x, mem_allMaps x, hx⟩

/-- The permutation with map `f` and inverse `g`, if these are inverse to each other. -/
def mk? {n : Nat} (f g : Fin n → Fin n) : List (Perm n) :=
  if h : (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) then [⟨f, g, h.1, h.2⟩] else []

instance {n : Nat} : DecidableEq (Perm n) := fun π ρ =>
  decidable_of_iff (∀ x, π x = ρ x) ⟨Perm.ext, fun h _ => by rw [h]⟩

/-- Remove repeated entries. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: l => if x ∈ dedup l then dedup l else x :: dedup l

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: l => by
    unfold dedup
    split
    · rename_i h
      rw [mem_dedup, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ mem_dedup.mp h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_dedup]

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => List.Pairwise.nil
  | y :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, nodup_dedup l⟩

/-- All permutations of `Fin n`, each listed once. -/
def allPerms (n : Nat) : List (Perm n) :=
  dedup ((allMaps n n).flatMap fun f => (allMaps n n).flatMap fun g => mk? f g)

theorem mem_allPerms {n : Nat} (π : Perm n) : π ∈ allPerms n := by
  refine mem_dedup.mpr (List.mem_flatMap.mpr ⟨π.toFun, mem_allMaps _,
    List.mem_flatMap.mpr ⟨π.invFun, mem_allMaps _, ?_⟩⟩)
  unfold mk?
  split
  · exact List.mem_singleton.mpr rfl
  · rename_i h; exact absurd ⟨π.left_inv, π.right_inv⟩ h

/-! ## Containment is decidable -/

theorem contains_iff {n k : Nat} (π : Perm n) (σ : Perm k) : CycleContains π σ ↔
    ∃ f : Fin k → Fin n, (∀ i j, i < j → f i < f j) ∧ ∀ i, ∃ t : Nat, t < n + 1 ∧ (0 < t ∧
      iter π t (f i) = f (σ i) ∧ ¬ ∃ j : Nat, j < t ∧ 0 < j ∧ ∃ l, f l = iter π j (f i)) := by
  refine exists_congr fun f => and_congr Iff.rfl (forall_congr' fun i => ⟨?_, ?_⟩)
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨p, hp, hn, hx, _⟩ := period π (f i)
    refine ⟨t, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_not_lt fun h => ?_) hn), h1, h2, ?_⟩
    · exact h3 p hp h ⟨i, hx.symm⟩
    · rintro ⟨j, h4, h5, h6⟩; exact h3 j h5 h4 h6
  · rintro ⟨t, _, h1, h2, h3⟩
    exact ⟨t, h1, h2, fun j h4 h5 h6 => h3 ⟨j, h5, h4, h6⟩⟩

instance {n k : Nat} (π : Perm n) (σ : Perm k) : Decidable (CycleContains π σ) :=
  decidable_of_iff _ (contains_iff π σ).symm

/-- `cav n σ` is the number of permutations of `Fin n` that cycle-avoid `σ`. -/
def cav {k : Nat} (n : Nat) (σ : Perm k) : Nat :=
  ((allPerms n).filter fun π => decide (¬ CycleContains π σ)).length

theorem isCard_cav {k : Nat} (n : Nat) (σ : Perm k) :
    IsCard (fun π : Perm n => ¬ CycleContains π σ) (cav n σ) := by
  refine ⟨_, List.Pairwise.filter _ (nodup_dedup _), fun π => ?_, rfl⟩
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨mem_allPerms π, h⟩⟩

end CycleWilf

/-!
# Reversing a sorted list

`mirror l` exchanges the first and last entries of a strictly increasing list `l`, the second and
the second to last, and so on.
-/

namespace CycleWilf

variable {n : Nat}

/-- The entry of a list at a given position. -/
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, i + 1 => nth l i

theorem nth_mem {α : Type} {x : α} : ∀ {l : List α} {i : Nat}, nth l i = some x → x ∈ l
  | [], _, h => nomatch h
  | y :: l, 0, h => by cases h; exact List.mem_cons_self
  | y :: l, i + 1, h => List.mem_cons_of_mem _ (nth_mem (l := l) (i := i) h)

theorem nth_lt {α : Type} {x : α} : ∀ {l : List α} {i : Nat}, nth l i = some x → i < l.length
  | [], _, h => nomatch h
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: l, i + 1, h => Nat.succ_lt_succ (nth_lt (l := l) (i := i) h)

theorem nth_some {α : Type} : ∀ {l : List α} {i : Nat}, i < l.length → ∃ x, nth l i = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: l, _ + 1, h => nth_some (l := l) (Nat.lt_of_succ_lt_succ h)

theorem mem_nth {α : Type} {x : α} : ∀ {l : List α}, x ∈ l → ∃ i, nth l i = some x
  | y :: l, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨0, congrArg some h.symm⟩
    · obtain ⟨i, hi⟩ := mem_nth h; exact ⟨i + 1, hi⟩

theorem nth_mono {x y : Fin n} : ∀ {l : List (Fin n)}, l.Pairwise (· < ·) → ∀ {i j : Nat},
    nth l i = some x → nth l j = some y → i < j → x < y
  | [], _, _, _, h, _, _ => nomatch h
  | a :: l, hl, 0, j + 1, h, h', _ => by
    cases h
    exact (List.pairwise_cons.mp hl).1 y (nth_mem (l := l) (i := j) h')
  | a :: l, hl, i + 1, j + 1, h, h', hij =>
    nth_mono (l := l) (List.pairwise_cons.mp hl).2 h h' (Nat.lt_of_succ_lt_succ hij)

theorem nth_index {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {x : Fin n} {i j : Nat}
    (h : nth l i = some x) (h' : nth l j = some x) : i = j := by
  rcases Nat.lt_trichotomy i j with e | e | e
  · exact absurd (nth_mono hl h h' e) (Nat.lt_irrefl _)
  · exact e
  · exact absurd (nth_mono hl h' h e) (Nat.lt_irrefl _)

/-- `x` and `y` are at equal distances from the two ends of `l`. -/
def Opp (l : List (Fin n)) (x y : Fin n) : Prop :=
  ∃ i, i < l.length ∧ nth l i = some x ∧ nth l (l.length - (i + 1)) = some y

instance (l : List (Fin n)) (x y : Fin n) : Decidable (Opp l x y) :=
  inferInstanceAs (Decidable (∃ i, i < l.length ∧ _))

theorem Opp.mem {l : List (Fin n)} {x y : Fin n} (h : Opp l x y) : y ∈ l := by
  obtain ⟨_, _, _, h⟩ := h; exact nth_mem h

theorem sub_sub_succ {N i : Nat} (h : i < N) : N - (N - (i + 1) + 1) = i := by
  have h1 : N - (i + 1) + 1 = N - i := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
  rw [h1, Nat.sub_sub_self (Nat.le_of_lt h)]

theorem Opp.symm {l : List (Fin n)} {x y : Fin n} (h : Opp l x y) : Opp l y x := by
  obtain ⟨i, h1, h2, h3⟩ := h
  exact ⟨l.length - (i + 1), nth_lt h3, h3, by rw [sub_sub_succ h1]; exact h2⟩

theorem Opp.unique {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {x y z : Fin n} (h : Opp l x y)
    (h' : Opp l x z) : y = z := by
  obtain ⟨i, _, h2, h3⟩ := h
  obtain ⟨j, _, h5, h6⟩ := h'
  have e := nth_index hl h2 h5
  subst e
  exact Option.some.inj (h3.symm.trans h6)

theorem Opp.lt {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {x y x' y' : Fin n} (h : Opp l x x')
    (h' : Opp l y y') (hxy : x < y) : y' < x' := by
  obtain ⟨i, _, h2, h3⟩ := h
  obtain ⟨j, h4, h5, h6⟩ := h'
  have hij : i < j := by
    rcases Nat.lt_trichotomy i j with e | e | e
    · exact e
    · subst e; exact absurd (Option.some.inj (h2.symm.trans h5) ▸ hxy) (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_trans hxy (nth_mono hl h5 h2 e)) (Nat.lt_irrefl _)
  exact nth_mono hl h6 h3 (Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt hij h4) (Nat.succ_lt_succ hij))

theorem Opp.exists {l : List (Fin n)} {x : Fin n} (h : x ∈ l) : ∃ y, Opp l x y := by
  obtain ⟨i, hi⟩ := mem_nth h
  have hlt := nth_lt hi
  obtain ⟨y, hy⟩ := nth_some (l := l) (i := l.length - (i + 1))
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) (Nat.succ_pos _))
  exact ⟨y, i, hlt, hi, hy⟩

/-- The first entry of a list that satisfies `P`, or `d` if there is none. -/
def pick {α : Type} (P : α → Prop) [DecidablePred P] (d : α) : List α → α
  | [] => d
  | y :: l => if P y then y else pick P d l

theorem pick_spec {α : Type} (P : α → Prop) [DecidablePred P] (d : α) :
    ∀ {l : List α}, (∃ y, y ∈ l ∧ P y) → P (pick P d l)
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | y :: l, ⟨z, h, hz⟩ => by
    unfold pick
    split
    · assumption
    · rename_i hy
      rcases List.mem_cons.mp h with e | e
      · exact absurd (e ▸ hz) hy
      · exact pick_spec P d ⟨z, e, hz⟩

/-- The entry of `l` opposite to `x`. -/
def mirror (l : List (Fin n)) (x : Fin n) : Fin n := pick (Opp l x) x l

theorem opp_mirror {l : List (Fin n)} {x : Fin n} (h : x ∈ l) : Opp l x (mirror l x) := by
  obtain ⟨y, hy⟩ := Opp.exists h
  exact pick_spec _ _ ⟨y, hy.mem, hy⟩

end CycleWilf

/-!
# The bijection

Fix `π`. An entry `x` is *active* if some smaller entry lies in another cycle. The map `flip π`
reverses the order of the active entries inside each cycle and fixes all other entries. The
bijection `phi` sends `π` to its conjugate by `flip π`.
-/

namespace CycleWilf

variable {n : Nat}

/-- Some entry smaller than `x` lies in another cycle of `π`. -/
def Active (π : Perm n) (x : Fin n) : Prop := ∃ z, z < x ∧ ¬ Same π z x

instance (π : Perm n) (x : Fin n) : Decidable (Active π x) :=
  inferInstanceAs (Decidable (∃ z, _))

/-- The active entries in the cycle of `x`, in increasing order. -/
def block (π : Perm n) (x : Fin n) : List (Fin n) :=
  (finList n).filter fun y => decide (Active π y ∧ Same π x y)

theorem mem_block {π : Perm n} {x y : Fin n} : y ∈ block π x ↔ Active π y ∧ Same π x y := by
  unfold block
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨mem_finList y, h⟩⟩

theorem sorted_block (π : Perm n) (x : Fin n) : (block π x).Pairwise (· < ·) :=
  List.Pairwise.filter _ (sorted_finList n)

/-- Two permutations with the same cycle sets have the same blocks. -/
theorem block_congr {π ρ : Perm n} (h : ∀ x y, Same π x y ↔ Same ρ x y) {x x' : Fin n}
    (hx : Same π x x') : block π x = block ρ x' := by
  unfold block
  refine congrArg (fun p => List.filter p (finList n)) (funext fun y => ?_)
  refine decide_eq_decide.mpr (and_congr ?_ ⟨fun e => (h _ _).mp (hx.symm.trans e),
    fun e => hx.trans ((h _ _).mpr e)⟩)
  exact exists_congr fun z => and_congr Iff.rfl (not_congr (h z y))

/-- Reverse the order of the active entries inside each cycle. -/
def flip (π : Perm n) (x : Fin n) : Fin n := if Active π x then mirror (block π x) x else x

theorem flip_of_not {π : Perm n} {x : Fin n} (h : ¬ Active π x) : flip π x = x := ite_eq_right h

theorem flip_opp {π : Perm n} {x : Fin n} (h : Active π x) : Opp (block π x) x (flip π x) := by
  unfold flip
  rw [ite_eq_left h]
  exact opp_mirror (mem_block.mpr ⟨h, Same.refl π x⟩)

theorem flip_active {π : Perm n} {x : Fin n} (h : Active π x) : Active π (flip π x) :=
  (mem_block.mp (flip_opp h).mem).1

theorem flip_same (π : Perm n) (x : Fin n) : Same π x (flip π x) := by
  by_cases h : Active π x
  · exact (mem_block.mp (flip_opp h).mem).2
  · rw [flip_of_not h]; exact Same.refl π x

theorem flip_flip (π : Perm n) (x : Fin n) : flip π (flip π x) = x := by
  by_cases h : Active π x
  · have h1 := flip_opp (flip_active h)
    rw [← block_congr (fun _ _ => Iff.rfl) (flip_same π x)] at h1
    exact h1.unique (sorted_block π x) (flip_opp h).symm
  · rw [flip_of_not h, flip_of_not h]

/-- On active entries of one cycle, `flip` reverses the order. -/
theorem flip_lt {π : Perm n} {x y : Fin n} (hx : Active π x) (hy : Active π y) (h : Same π x y)
    (hlt : x < y) : flip π y < flip π x := by
  have h1 := flip_opp hy
  rw [← block_congr (fun _ _ => Iff.rfl) h] at h1
  exact (flip_opp hx).lt (sorted_block π x) h1 hlt

theorem flip_congr {π ρ : Perm n} (h : ∀ x y, Same π x y ↔ Same ρ x y) (x : Fin n) :
    flip π x = flip ρ x := by
  have ha : Active π x ↔ Active ρ x :=
    exists_congr fun z => and_congr Iff.rfl (not_congr (h z x))
  by_cases hx : Active π x
  · unfold flip
    rw [ite_eq_left hx, ite_eq_left (ha.mp hx), block_congr h (Same.refl π x)]
  · rw [flip_of_not hx, flip_of_not fun h' => hx (ha.mpr h')]

/-- The bijection: conjugate `π` by `flip π`. -/
def phi (π : Perm n) : Perm n where
  toFun x := flip π (π (flip π x))
  invFun x := flip π (π.invFun (flip π x))
  left_inv x := by rw [flip_flip, π.left_inv, flip_flip]
  right_inv x := by rw [flip_flip, π.right_inv, flip_flip]

theorem iter_phi (π : Perm n) : ∀ (t : Nat) (x : Fin n),
    iter (phi π) t (flip π x) = flip π (iter π t x)
  | 0, _ => rfl
  | t + 1, x => by
    show iter (phi π) t (flip π (π (flip π (flip π x)))) = _
    rw [flip_flip]
    exact iter_phi π t (π x)

/-- `phi π` has the same cycle sets as `π`. -/
theorem same_phi (π : Perm n) (x y : Fin n) : Same π x y ↔ Same (phi π) x y := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (flip_same π x).symm.trans (h.trans (flip_same π y))
    refine ⟨t, ?_⟩
    have := iter_phi π t (flip π x)
    rwa [flip_flip, ht, flip_flip] at this
  · rintro ⟨t, ht⟩
    have := iter_phi π t (flip π x)
    rw [flip_flip, ht] at this
    refine (flip_same π x).trans (Same.trans ⟨t, rfl⟩ ?_)
    rw [this]
    exact flip_same π _

/-- `phi` is its own inverse. -/
theorem phi_phi (π : Perm n) : phi (phi π) = π := by
  refine Perm.ext fun x => ?_
  show flip (phi π) (flip π (π (flip π (flip (phi π) x)))) = π x
  rw [← flip_congr (same_phi π), ← flip_congr (same_phi π), flip_flip, flip_flip]

theorem phi_inj {π ρ : Perm n} (h : phi π = phi ρ) : π = ρ := by
  rw [← phi_phi π, h, phi_phi]

/-! ## Patterns with a smallest fixed point -/

/-- The pattern with fixed point `0` followed by `c` on the larger entries. -/
def plus {k : Nat} (c : Perm k) : Perm (k + 1) where
  toFun i := Fin.cases 0 (fun j => (c j).succ) i
  invFun i := Fin.cases 0 (fun j => (c.invFun j).succ) i
  left_inv i := by
    refine Fin.cases rfl (fun j => ?_) i
    show (c.invFun (c j)).succ = _
    rw [c.left_inv]
  right_inv i := by
    refine Fin.cases rfl (fun j => ?_) i
    show (c (c.invFun j)).succ = _
    rw [c.right_inv]

theorem plus_zero {k : Nat} (c : Perm k) : plus c 0 = 0 := rfl

theorem plus_succ {k : Nat} (c : Perm k) (j : Fin k) : plus c j.succ = (c j).succ := rfl

/-- Reverse-complement: conjugation by the order reversal. -/
def rc {k : Nat} (c : Perm k) : Perm k := revPerm * c * revPerm

theorem rc_apply {k : Nat} (c : Perm k) (i : Fin k) : rc c i = rev (c (rev i)) := rfl

theorem rc_rc {k : Nat} (c : Perm k) : rc (rc c) = c := by
  refine Perm.ext fun i => ?_
  rw [rc_apply, rc_apply, rev_rev, rev_rev]

/-- `c` has only one cycle. -/
def OneCycle {k : Nat} (c : Perm k) : Prop := ∀ i j, Same c i j

theorem iter_rc {k : Nat} (c : Perm k) : ∀ (t : Nat) (i : Fin k),
    iter (rc c) t (rev i) = rev (iter c t i)
  | 0, _ => rfl
  | t + 1, i => by
    show iter (rc c) t (rev (c (rev (rev i)))) = _
    rw [rev_rev]
    exact iter_rc c t (c i)

theorem OneCycle.rc {k : Nat} {c : Perm k} (h : OneCycle c) : OneCycle (rc c) := fun i j => by
  obtain ⟨t, ht⟩ := h (rev i) (rev j)
  refine ⟨t, ?_⟩
  have := iter_rc c t (rev i)
  rwa [rev_rev, ht, rev_rev] at this

/-- `phi` turns a copy of `plus c` into a copy of `plus (rc c)`. -/
theorem contains_phi {k : Nat} {c : Perm k} (hc : OneCycle c) {π : Perm n}
    (h : CycleContains π (plus c)) : CycleContains (phi π) (plus (rc c)) := by
  obtain ⟨f, hf, hr⟩ := h
  have finj : ∀ {i j}, f i = f j → i = j := fun {i j} e => by
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact absurd (hf i j h) (by rw [e]; exact Nat.lt_irrefl _)
    · exact Fin.ext h
    · exact absurd (hf j i h) (by rw [e]; exact Nat.lt_irrefl _)
  -- The entry playing the fixed point is in a cycle of its own.
  have hsep : ∀ i : Fin k, ¬ Same π (f 0) (f i.succ) := by
    rintro i ⟨s, hs⟩
    obtain ⟨t, h1, h2, h3⟩ := hr 0
    rw [plus_zero] at h2
    obtain ⟨r, h4, h5⟩ := reach_lt π h1 h2 s
    rw [hs] at h5
    rcases Nat.eq_zero_or_pos r with e | e
    · subst e
      exact Fin.succ_ne_zero i (finj h5).symm
    · exact h3 r e h4 ⟨i.succ, h5.symm⟩
  -- The other kept entries share one cycle.
  have hstep : ∀ (t : Nat) (i : Fin k), Same π (f i.succ) (f (iter c t i).succ) := by
    intro t
    induction t with
    | zero => exact fun i => Same.refl π _
    | succ t ih =>
      intro i
      obtain ⟨s, _, h2, _⟩ := hr i.succ
      exact Same.trans ⟨s, h2⟩ (ih (c i))
  have hsame : ∀ i j : Fin k, Same π (f i.succ) (f j.succ) := fun i j => by
    obtain ⟨t, ht⟩ := hc i j
    rw [← ht]; exact hstep t i
  have hact : ∀ i : Fin k, Active π (f i.succ) := fun i =>
    ⟨f 0, hf 0 i.succ (Nat.succ_pos _), hsep i⟩
  -- An entry below all the reflected ones, in another cycle.
  have hz : ∃ z, ∀ i : Fin k, z < flip π (f i.succ) ∧ ¬ Same π z (f i.succ) := by
    cases k with
    | zero => exact ⟨f 0, fun i => i.elim0⟩
    | succ k =>
      obtain ⟨z, h1, h2⟩ := flip_active (hact (rev 0))
      refine ⟨z, fun i => ⟨?_, fun h => h2 (h.trans ((hsame i (rev 0)).trans (flip_same π _)))⟩⟩
      rcases Nat.eq_zero_or_pos (rev i).val with e | e
      · have : i = rev 0 := by
          rw [← rev_rev i]; exact congrArg rev (Fin.ext e)
        rw [this]; exact h1
      · have hlt : i < rev 0 := by
          have := rev_lt (i := 0) (j := rev i) e
          rwa [rev_rev] at this
        exact Nat.lt_trans h1
          (flip_lt (hact _) (hact _) (hsame _ _) (hf _ _ (Nat.succ_lt_succ hlt)))
  obtain ⟨z, hz⟩ := hz
  have hzs : ∀ i : Fin k, ¬ Same (phi π) z (flip π (f i.succ)) := fun i h =>
    (hz i).2 (((same_phi π _ _).mpr h).trans (flip_same π _).symm)
  refine ⟨cons z fun i => flip π (f (rev i).succ), ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => absurd h (Nat.lt_irrefl _)
    · exact fun _ => (hz _).1
    · exact fun h => absurd h (Nat.not_lt_zero _)
    · exact fun h => flip_lt (hact _) (hact _) (hsame _ _)
        (hf _ _ (Nat.succ_lt_succ (rev_lt (Nat.lt_of_succ_lt_succ h))))
  · refine fun i => Fin.cases ?_ (fun i => ?_) i
    · obtain ⟨p, h1, _, h2, h3⟩ := period (phi π) z
      refine ⟨p, h1, h2, fun j h4 h5 => ?_⟩
      rintro ⟨l, hl⟩
      revert hl
      refine Fin.cases ?_ (fun l => ?_) l
      · exact fun hl => h3 j h4 h5 hl.symm
      · exact fun hl => hzs _ ⟨j, hl.symm⟩
    · obtain ⟨t, h1, h2, h3⟩ := hr (rev i).succ
      refine ⟨t, h1, ?_, fun j h4 h5 => ?_⟩
      · show iter (phi π) t (flip π (f (rev i).succ)) = flip π (f (rev (rev (c (rev i)))).succ)
        rw [iter_phi, h2, rev_rev, plus_succ]
      · rintro ⟨l, hl⟩
        have hl : cons z (fun i => flip π (f (rev i).succ)) l =
            iter (phi π) j (flip π (f (rev i).succ)) := hl
        revert hl
        refine Fin.cases ?_ (fun l => ?_) l
        · intro hl
          exact hzs _ (Same.symm ⟨j, hl.symm⟩)
        · intro hl
          rw [iter_phi] at hl
          have hl : flip π (f (rev l).succ) = flip π (iter π j (f (rev i).succ)) := hl
          have := congrArg (flip π) hl
          rw [flip_flip, flip_flip] at this
          exact h3 j h4 h5 ⟨_, this⟩

/-- `phi` exchanges containment of `plus c` and of `plus (rc c)`. -/
theorem contains_phi_iff {k : Nat} {c : Perm k} (hc : OneCycle c) (π : Perm n) :
    CycleContains (phi π) (plus (rc c)) ↔ CycleContains π (plus c) := by
  refine ⟨fun h => ?_, contains_phi hc⟩
  have := contains_phi hc.rc h
  rwa [phi_phi, rc_rc] at this

/-- **Equivalence theorem.** For every single cycle `c`, the patterns `plus c` and `plus (rc c)` are
avoided equally often at every size. -/
theorem cav_plus_rc {k : Nat} {c : Perm k} (hc : OneCycle c) (n : Nat) :
    cav n (plus c) = cav n (plus (rc c)) :=
  Nat.le_antisymm
    ((isCard_cav n _).le (isCard_cav n _) phi (fun _ _ => phi_inj)
      fun π h h' => h ((contains_phi_iff hc π).mp h'))
    ((isCard_cav n _).le (isCard_cav n _) phi (fun _ _ => phi_inj)
      fun π h h' => h (by
        have := (contains_phi_iff hc.rc π).mp (by rw [rc_rc]; exact h')
        exact this))

end CycleWilf

/-!
# Question 7.1

The cycle `loop m` on `m + 5` entries gives a pair of patterns of size `m + 6` that are cycle-Wilf
equivalent and are not related by inverse or reverse-complement.
-/

namespace CycleWilf

/-- `σ` and `τ` are cycle-Wilf equivalent: they are avoided equally often at every size. -/
def CycleWilfEq {k l : Nat} (σ : Perm k) (τ : Perm l) : Prop := ∀ n, cav n σ = cav n τ

/-- `τ` is none of the four patterns obtained from `σ` by inverse and reverse-complement. -/
def Unrelated {k : Nat} (σ τ : Perm k) : Prop :=
  τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ revPerm * σ * revPerm ∧ τ ≠ revPerm * σ⁻¹ * revPerm

/-! ## When the pair is nontrivial -/

theorem plus_inj {k : Nat} {c d : Perm k} (h : plus c = plus d) : c = d := Perm.ext fun i => by
  have : (c i).succ = (d i).succ := congrArg (fun π : Perm (k + 1) => π i.succ) h
  exact Fin.succ_inj.mp this

theorem plus_inv {k : Nat} (c : Perm k) : (plus c)⁻¹ = plus c⁻¹ := Perm.ext fun i =>
  Fin.cases rfl (fun _ => rfl) i

/-- If a pattern `plus d` is a reverse-complement of `plus c`, then `c` fixes its last entry. -/
theorem last_fixed {k : Nat} {c d : Perm (k + 1)} (h : plus d = rc (plus c)) :
    c (rev 0) = rev 0 := by
  have h1 : (0 : Fin (k + 2)) = rev (plus c (rev 0)) :=
    congrArg (fun π : Perm (k + 2) => π 0) h
  have h2 : (rev 0 : Fin (k + 2)) = plus c (rev 0) := by
    rw [← rev_rev (plus c (rev 0)), ← h1]
  have h3 : (rev 0 : Fin (k + 2)) = (rev 0 : Fin (k + 1)).succ := Fin.ext rfl
  rw [h3, plus_succ] at h2
  exact (Fin.succ_inj.mp h2).symm

/-- `plus c` and `plus (rc c)` are unrelated when `rc c` is neither `c` nor its inverse and `c`
moves its last entry. -/
theorem unrelated_plus {k : Nat} {c : Perm (k + 1)} (h1 : rc c ≠ c) (h2 : rc c ≠ c⁻¹)
    (h3 : c (rev 0) ≠ rev 0) : Unrelated (plus c) (plus (rc c)) := by
  refine ⟨fun h => h1 (plus_inj h), fun h => h2 (plus_inj (h.trans (plus_inv c))),
    fun h => h3 (last_fixed h), fun h => ?_⟩
  have h : plus (rc c) = rc (plus c⁻¹) := by rw [← plus_inv]; exact h
  have h4 : c.invFun (rev 0) = rev 0 := last_fixed h
  refine h3 ?_
  have := c.right_inv (rev 0)
  rwa [h4] at this

/-! ## The cycle `0, 1, ..., m + 2, m + 4, m + 3` -/

/-- The map behind `loop`. -/
def next (m x : Nat) : Nat :=
  if x = m + 3 then 0 else if x = m + 4 then m + 3 else if x = m + 2 then m + 4 else x + 1

/-- The inverse of `next`. -/
def prev (m x : Nat) : Nat :=
  if x = 0 then m + 3 else if x = m + 3 then m + 4 else if x = m + 4 then m + 2 else x - 1

theorem ne_add {m a b : Nat} (h : a ≠ b) : m + a ≠ m + b := fun e => h (Nat.add_left_cancel e)

theorem next_small {m x : Nat} (h : x < m + 2) : next m x = x + 1 := by
  unfold next
  rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_succ_self _))),
    ite_eq_right (Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_add_of_pos_right (k := 2) (by decide)))),
    ite_eq_right (Nat.ne_of_lt h)]

theorem next_a (m : Nat) : next m (m + 2) = m + 4 := by
  unfold next
  rw [ite_eq_right (ne_add (by decide)), ite_eq_right (ne_add (by decide)), ite_eq_left rfl]

theorem next_b (m : Nat) : next m (m + 4) = m + 3 := by
  unfold next
  rw [ite_eq_right (ne_add (by decide)), ite_eq_left rfl]

theorem next_c (m : Nat) : next m (m + 3) = 0 := by unfold next; rw [ite_eq_left rfl]

theorem prev_small {m x : Nat} (h : x < m + 2) : prev m (x + 1) = x := by
  unfold prev
  rw [ite_eq_right (Nat.succ_ne_zero x),
    ite_eq_right (Nat.ne_of_lt (Nat.succ_lt_succ h)),
    ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.succ_lt_succ h)))]
  rfl

theorem prev_a (m : Nat) : prev m (m + 4) = m + 2 := by
  unfold prev
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (ne_add (by decide)), ite_eq_left rfl]

theorem prev_b (m : Nat) : prev m (m + 3) = m + 4 := by
  unfold prev
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left rfl]

theorem prev_c (m : Nat) : prev m 0 = m + 3 := by unfold prev; rw [ite_eq_left rfl]

/-- The four kinds of entry below `m + 5`. -/
theorem four_cases {m x : Nat} (h : x < m + 5) :
    x < m + 2 ∨ x = m + 2 ∨ x = m + 3 ∨ x = m + 4 := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem next_lt {m x : Nat} (h : x < m + 5) : next m x < m + 5 := by
  rcases four_cases h with h | h | h | h
  · rw [next_small h]; exact Nat.lt_trans (Nat.succ_lt_succ h) (Nat.add_lt_add_left (by decide) m)
  · rw [h, next_a]; exact Nat.lt_succ_self _
  · rw [h, next_c]; exact Nat.succ_pos _
  · rw [h, next_b]; exact Nat.add_lt_add_left (by decide) m

theorem prev_lt {m x : Nat} (h : x < m + 5) : prev m x < m + 5 := by
  cases x with
  | zero => rw [prev_c]; exact Nat.add_lt_add_left (by decide) m
  | succ x =>
    rcases four_cases h with h | h | h | h
    · rw [prev_small (Nat.lt_of_succ_lt h)]; exact Nat.lt_of_succ_lt ‹_›
    · rw [prev_small (by rw [← h]; exact Nat.lt_succ_self x)]; exact Nat.lt_of_succ_lt ‹_›
    · rw [h, prev_b]; exact Nat.lt_succ_self _
    · rw [h, prev_a]; exact Nat.add_lt_add_left (by decide) m

theorem prev_next {m x : Nat} (h : x < m + 5) : prev m (next m x) = x := by
  rcases four_cases h with h | h | h | h
  · rw [next_small h, prev_small h]
  · rw [h, next_a, prev_a]
  · rw [h, next_c, prev_c]
  · rw [h, next_b, prev_b]

theorem next_prev {m x : Nat} (h : x < m + 5) : next m (prev m x) = x := by
  cases x with
  | zero => rw [prev_c, next_c]
  | succ x =>
    rcases four_cases h with h | h | h | h
    · rw [prev_small (Nat.lt_of_succ_lt h), next_small (Nat.lt_of_succ_lt h)]
    · have h' : x < m + 2 := by rw [← h]; exact Nat.lt_succ_self x
      rw [prev_small h', next_small h']
    · rw [h, prev_b, next_b]
    · rw [h, prev_a, next_a]

/-- The cycle `0, 1, ..., m + 2, m + 4, m + 3` on `m + 5` entries. -/
def loop (m : Nat) : Perm (m + 5) where
  toFun x := ⟨next m x.val, next_lt x.isLt⟩
  invFun x := ⟨prev m x.val, prev_lt x.isLt⟩
  left_inv x := Fin.ext (prev_next x.isLt)
  right_inv x := Fin.ext (next_prev x.isLt)

theorem same_next {m : Nat} {x y : Fin (m + 5)} (h : next m x.val = y.val) :
    Same (loop m) x y := ⟨1, Fin.ext h⟩

theorem from_zero (m : Nat) : ∀ (x : Nat) (h : x < m + 3),
    Same (loop m) 0 ⟨x, Nat.lt_trans h (Nat.add_lt_add_left (by decide) m)⟩
  | 0, _ => Same.refl _ _
  | x + 1, h => (from_zero m x (Nat.lt_of_succ_lt h)).trans
      (same_next (next_small (Nat.lt_of_succ_lt_succ h)))

theorem oneCycle_loop (m : Nat) : OneCycle (loop m) := by
  have h2 := from_zero m (m + 2) (Nat.lt_succ_self _)
  have h4 : Same (loop m) 0 ⟨m + 4, Nat.lt_succ_self _⟩ := h2.trans (same_next (next_a m))
  have h3 : Same (loop m) 0 ⟨m + 3, Nat.add_lt_add_left (by decide) m⟩ :=
    h4.trans (same_next (next_b m))
  have h0 : ∀ i, Same (loop m) 0 i := by
    rintro ⟨x, hx⟩
    rcases four_cases hx with h | h | h | h
    · exact from_zero m x (Nat.lt_succ_of_lt h)
    · subst h; exact h2
    · subst h; exact h3
    · subst h; exact h4
  exact fun i j => (h0 i).symm.trans (h0 j)

/-- The value of `rc (loop m)` at `1`. -/
theorem rc_loop_one (m : Nat) : (rc (loop m) ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩).val = m + 4 := by
  show m + 5 - (next m (m + 3) + 1) = m + 4
  rw [next_c]
  rfl

theorem rc_loop_ne (m : Nat) : rc (loop m) ≠ loop m := fun h => by
  have h1 := rc_loop_one m
  rw [h] at h1
  have h1 : next m 1 = m + 4 := h1
  rw [next_small (Nat.succ_lt_succ (Nat.succ_pos _))] at h1
  exact absurd (Nat.succ.inj (Nat.succ.inj h1)) (Nat.succ_ne_zero _).symm

theorem rc_loop_ne_inv (m : Nat) : rc (loop m) ≠ (loop m)⁻¹ := fun h => by
  have h1 := rc_loop_one m
  rw [h] at h1
  have h1 : prev m (0 + 1) = m + 4 := h1
  rw [prev_small (Nat.succ_pos _)] at h1
  exact absurd h1 (Nat.succ_ne_zero _).symm

theorem loop_last (m : Nat) : loop m (rev 0) ≠ rev 0 := fun h => by
  have h1 : next m (m + 4) = m + 4 := congrArg Fin.val h
  rw [next_b] at h1
  exact absurd h1 (ne_add (by decide))

/-! ## Answers -/

/-- There is a nontrivial pair of every size from 6 upwards. -/
theorem nontrivial_pair (m : Nat) :
    CycleWilfEq (plus (loop m)) (plus (rc (loop m))) ∧
      Unrelated (plus (loop m)) (plus (rc (loop m))) :=
  ⟨cav_plus_rc (oneCycle_loop m),
    unrelated_plus (rc_loop_ne m) (rc_loop_ne_inv m) (loop_last m)⟩

/-- **Question 7.1 of arXiv:2612.29990 has the answer yes.** -/
theorem nontrivial_equivalence :
    ∃ k : Nat, 0 < k ∧ ∃ σ τ : Perm k,
      (∀ n : Nat, cav n σ = cav n τ) ∧
      τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ revPerm * σ * revPerm ∧ τ ≠ revPerm * σ⁻¹ * revPerm :=
  ⟨6, by decide, plus (loop 0), plus (rc (loop 0)), nontrivial_pair 0⟩

/-- The same answer stated with sizes of sets, without the function `cav`. -/
theorem nontrivial_equivalence_sets :
    ∃ k : Nat, 0 < k ∧ ∃ σ τ : Perm k,
      (∀ n : Nat, ∃ N : Nat, IsCard (fun π : Perm n => ¬ CycleContains π σ) N ∧
        IsCard (fun π : Perm n => ¬ CycleContains π τ) N) ∧
      τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ revPerm * σ * revPerm ∧ τ ≠ revPerm * σ⁻¹ * revPerm :=
  ⟨6, by decide, plus (loop 0), plus (rc (loop 0)),
    fun n => ⟨cav n (plus (loop 0)), isCard_cav n _, by
      rw [(nontrivial_pair 0).1 n]; exact isCard_cav n _⟩,
    (nontrivial_pair 0).2⟩

/-- Nontrivial pairs exist for every size `k ≥ 6`. -/
theorem nontrivial_every_size (k : Nat) (hk : 6 ≤ k) :
    ∃ σ τ : Perm k, CycleWilfEq σ τ ∧ Unrelated σ τ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  exact ⟨_, _, nontrivial_pair m⟩

/-- The pair of size 6 in one-line notation, with entries counted from 0. -/
theorem witness_values :
    (finList 6).map (fun i => (plus (loop 0) i).val) = [0, 2, 3, 5, 1, 4] ∧
      (finList 6).map (fun i => (plus (rc (loop 0)) i).val) = [0, 2, 5, 1, 3, 4] := by
  decide

/-- Containment is not a vacuous condition: at size 6 the pattern contains itself and the identity
avoids it. -/
theorem contains_check : CycleContains (plus (loop 0)) (plus (loop 0)) ∧
    ¬ CycleContains (⟨id, id, fun _ => rfl, fun _ => rfl⟩ : Perm 6) (plus (loop 0)) := by
  refine ⟨keep_all _, ?_⟩
  rintro ⟨f, hf, hr⟩
  obtain ⟨t, _, h, _⟩ := hr 1
  have h : f 1 = f 2 := by
    have e : ∀ (t : Nat) (x : Fin 6), iter (fun x : Fin 6 => x) t x = x := by
      intro t
      induction t with
      | zero => exact fun _ => rfl
      | succ t ih => exact fun x => ih x
    exact (e t _).symm.trans h
  exact absurd (h ▸ hf 1 2 (by decide)) (Nat.lt_irrefl _)

end CycleWilf
open Lean Elab Command in
elab "#tainted" : command => do
  let env ← getEnv
  for (c, i) in env.constants.map₂.toList do
    let ax ← liftCoreM (collectAxioms c)
    if ax.any fun a => a != ``propext && a != ``Quot.sound then
      let mut bad := #[]
      for u in i.getUsedConstantsAsSet.toList do
        if (← liftCoreM (collectAxioms u)).contains ``Classical.choice then bad := bad.push u
      IO.println s!"TAINT {c} {ax} via {bad}"
#tainted
#print axioms CycleWilf.nontrivial_equivalence
