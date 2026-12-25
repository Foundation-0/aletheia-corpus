import Conjectures.ErdosHajnalLifts.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Density of subsets of lexicographic powers without an induced smaller power
-/

namespace EHLifts

open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

instance pwFintype : ∀ m, Fintype (PwV α m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => by
    have := pwFintype m
    exact inferInstanceAs (Fintype (α × PwV α m))

instance pwDecEq : ∀ m, DecidableEq (PwV α m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 => by
    have := pwDecEq m
    exact inferInstanceAs (DecidableEq (α × PwV α m))

omit [DecidableEq α] in
theorem card_pw (m : ℕ) : Fintype.card (PwV α m) = Fintype.card α ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    show Fintype.card (α × PwV α m) = _
    rw [Fintype.card_prod, ih, pow_succ, mul_comm]

/-- The threshold of the binomial recursion (`f^m` times the binomial tail). -/
def Bnd (f : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | m + 1, s + 1 => (f - 1) * Bnd f m (s + 1) + Bnd f m s

/-- Embedding of a power into one fiber of the next power. -/
def fiberEmb (F : SimpleGraph α) {s m : ℕ} (a : α) (e : lexPow F s ↪g lexPow F m) :
    lexPow F s ↪g lexPow F (m + 1) where
  toFun y := (a, e y)
  inj' := by
    intro y y' h
    have h2 : e y = e y' := congrArg Prod.snd h
    exact e.injective h2
  map_rel_iff' := by
    intro y y'
    show F.Adj a a ∨ (a = a ∧ (lexPow F m).Adj (e y) (e y')) ↔ _
    simp [e.map_rel_iff]

/-- Gluing embeddings of powers into the fibers into an embedding of the next power. -/
def glueEmb (F : SimpleGraph α) {s m : ℕ} (e : α → (lexPow F s ↪g lexPow F m)) :
    lexPow F (s + 1) ↪g lexPow F (m + 1) where
  toFun p := (p.1, e p.1 p.2)
  inj' := by
    intro p q h
    have h1 : p.1 = q.1 := (Prod.ext_iff.mp h).1
    obtain ⟨a, u⟩ := p
    obtain ⟨b, w⟩ := q
    simp only at h1
    subst h1
    have h2 : e a u = e a w := (Prod.ext_iff.mp h).2
    rw [(e a).injective h2]
  map_rel_iff' := by
    intro p q
    obtain ⟨a, u⟩ := p
    obtain ⟨b, w⟩ := q
    show F.Adj a b ∨ (a = b ∧ (lexPow F m).Adj (e a u) (e b w)) ↔
      F.Adj a b ∨ (a = b ∧ (lexPow F s).Adj u w)
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · subst h1
        exact Or.inr ⟨rfl, (e a).map_rel_iff.mp h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · subst h1
        exact Or.inr ⟨rfl, (e a).map_rel_iff.mpr h2⟩

/-- A set without an induced `s`-fold power has at most `Bnd f m s` elements. -/
theorem dens (F : SimpleGraph α) :
    ∀ (m s : ℕ) (S : Finset (PwV α m)), Bnd (Fintype.card α) m s < S.card →
      ∃ e : lexPow F s ↪g lexPow F m, ∀ x, e x ∈ S := by
  intro m
  induction m with
  | zero =>
    intro s S hS
    cases s with
    | zero =>
      have hne : S.Nonempty := by
        rw [← Finset.card_pos]; simpa [Bnd] using hS
      obtain ⟨p, hp⟩ := hne
      refine ⟨RelEmbedding.refl _, fun x => ?_⟩
      have : x = p := Subsingleton.elim _ _
      simpa [this] using hp
    | succ s =>
      exfalso
      have h1 : S.card ≤ 1 := by
        calc S.card ≤ Fintype.card (PwV α 0) := Finset.card_le_univ S
          _ = 1 := by simp
      simp [Bnd] at hS
      omega
  | succ m ih =>
    intro s S hS
    cases s with
    | zero =>
      have hne : S.Nonempty := by
        rw [← Finset.card_pos]; simpa [Bnd] using hS
      obtain ⟨p, hp⟩ := hne
      refine ⟨⟨⟨fun _ => p, fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩, fun x => hp⟩
      intro x y
      show _ ↔ (lexPow F 0).Adj x y
      simp [lexPow]
    | succ s =>
      by_contra hno
      -- fibers
      let Sa : α → Finset (PwV α m) := fun a => Finset.univ.filter (fun y => (a, y) ∈ S)
      have hcard : S.card = ∑ a, (Sa a).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun x _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter] at hp
          simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (a, p.2) = p := by rw [← hp.2]
          rw [this]; exact hp.1
        · intro p hp q hq h
          simp only [Finset.mem_filter] at hp hq
          exact Prod.ext (hp.2.trans hq.2.symm) h
        · intro y hy
          simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨(a, y), by simp [hy], rfl⟩
      -- every fiber has few elements w.r.t. s+1
      have hle1 : ∀ a, (Sa a).card ≤ Bnd (Fintype.card α) m (s + 1) := by
        intro a
        by_contra hlt
        replace hlt := not_le.mp hlt
        obtain ⟨e, he⟩ := ih (s + 1) (Sa a) hlt
        refine hno ⟨fiberEmb F a e, fun x => ?_⟩
        have := he x
        simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      -- some fiber has few elements w.r.t. s
      have hex : ∃ a, (Sa a).card ≤ Bnd (Fintype.card α) m s := by
        by_contra hall
        replace hall : ∀ a, Bnd (Fintype.card α) m s < (Sa a).card := fun a => not_le.mp (fun h => hall ⟨a, h⟩)
        choose e he using fun a => ih s (Sa a) (hall a)
        refine hno ⟨glueEmb F e, fun x => ?_⟩
        have := he x.1 x.2
        simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      obtain ⟨a0, ha0⟩ := hex
      have hsum : ∑ a, (Sa a).card ≤
          Bnd (Fintype.card α) m s + (Fintype.card α - 1) * Bnd (Fintype.card α) m (s + 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
        have : ∑ a ∈ Finset.univ.erase a0, (Sa a).card ≤
            ∑ a ∈ Finset.univ.erase a0, Bnd (Fintype.card α) m (s + 1) :=
          Finset.sum_le_sum fun a _ => hle1 a
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          smul_eq_mul] at this
        omega
      have : Bnd (Fintype.card α) (m + 1) (s + 1) =
          (Fintype.card α - 1) * Bnd (Fintype.card α) m (s + 1) + Bnd (Fintype.card α) m s := rfl
      omega

end EHLifts
