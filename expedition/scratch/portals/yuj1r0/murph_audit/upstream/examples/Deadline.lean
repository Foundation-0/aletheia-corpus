import Std

/-!
# How many equations must reach Murph?

Run `lake env lean examples/Deadline.lean` with Lean 4.19.0.

A certificate cites a subset of the available equations. A single channel
carries one equation reference per tick. Acceptance means that the cited
equations alone imply even n for all integer assignments. Search, arithmetic
and checking time are outside this model. The lower bound allows any sound
reasoning from the cited equations. It is specific to this certificate format.
-/

namespace Deadline

/-- Each bit selects one equation. Any combination is permitted, subject
to the team's right to cite the shortcut. -/
structure Block where
  first : Bool
  middle : Bool
  last : Bool
  shortcut : Bool

namespace Block

/-- Every block has its own two auxiliary integers u and v. -/
def Feasible (c : Block) (a b s : Int) : Prop :=
  ∃ u v : Int,
    (c.first = true → a + u = s) ∧
    (c.middle = true → u + v = s) ∧
    (c.last = true → v + b = s) ∧
    (c.shortcut = true → a + b = s)

def Covered (c : Block) : Prop :=
  c.shortcut = true ∨ (c.first = true ∧ c.middle = true ∧ c.last = true)

/-- Eliminating u and v gives the exact constraint on the endpoints.
If the block is uncovered, *every* choice of a, b and s extends to a model. -/
theorem feasible_iff (c : Block) (a b s : Int) :
    c.Feasible a b s ↔ (c.Covered → a + b = s) := by
  constructor
  · rintro ⟨u, v, first, middle, last, shortcut⟩ (h | ⟨l, m, r⟩)
    · exact shortcut h
    · have := first l
      have := middle m
      have := last r
      omega
  · intro h
    have short : c.shortcut = true → a + b = s := fun k => h (.inl k)
    by_cases l : c.first = true
    · by_cases r : c.last = true
      · refine ⟨s - a, s - b, fun _ => by omega, ?_, fun _ => by omega, short⟩
        intro m
        have := h (.inr ⟨l, m, r⟩)
        omega
      · exact ⟨s - a, a, fun _ => by omega, fun _ => by omega,
          fun k => (r k).elim, short⟩
    · exact ⟨b, s - b, fun k => (l k).elim, fun _ => by omega,
        fun _ => by omega, short⟩

def Allowed (c : Block) (owner : Bool) : Prop :=
  c.shortcut = true → owner = true

def ticks (c : Block) : Nat :=
  c.first.toNat + c.middle.toNat + c.last.toNat + c.shortcut.toNat

def price (owner : Bool) : Nat := if owner then 1 else 3

def cheapest (owner : Bool) : Block := ⟨!owner, !owner, !owner, owner⟩

theorem attained (owner : Bool) :
    (cheapest owner).Allowed owner ∧ (cheapest owner).Covered ∧
    (cheapest owner).ticks = price owner := by
  cases owner <;> simp [cheapest, Allowed, Covered, ticks, price]

theorem lower (c : Block) (owner : Bool) (ok : c.Allowed owner)
    (cov : c.Covered) : price owner ≤ c.ticks := by
  unfold ticks
  rcases cov with h | ⟨l, m, r⟩
  · rw [ok h, h]
    simp [price]
  · rw [l, m, r]
    cases owner <;> simp [price] <;> omega

/-- Replace any cited shortcut by its three public equations. -/
def expand (c : Block) : Block :=
  if c.shortcut then ⟨true, true, true, false⟩ else c

theorem expand_spec (c : Block) (owner : Bool) :
    c.expand.Allowed owner ∧ (c.expand.Covered ↔ c.Covered) ∧
    c.expand.ticks ≤ 3 * c.ticks := by
  cases h : c.shortcut <;>
    simp [expand, Allowed, Covered, ticks, h] <;> omega

end Block

/-- In a team each bit records whether a contributor is present.
In a certificate each field identifies the citations for that block. -/
structure Triple (α : Type) where
  murph : α
  tars : α
  cooper : α
  deriving DecidableEq

abbrev Team := Triple Bool
abbrev Certificate := Triple Block

def Licensed (t : Team) (c : Certificate) : Prop :=
  c.murph.Allowed t.murph ∧ c.tars.Allowed t.tars ∧ c.cooper.Allowed t.cooper

def EntailsEven (c : Certificate) : Prop :=
  ∀ w x y n : Int, c.murph.Feasible w x n → c.tars.Feasible x y (n + 2) →
    c.cooper.Feasible y w (n + 4) → n % 2 = 0

/-- No certificate is inconsistent. All even values of n remain possible. -/
theorem every_even_works (c : Certificate) (k : Int) :
    c.murph.Feasible (k + 1) (k - 1) (2 * k) ∧
    c.tars.Feasible (k - 1) (k + 3) (2 * k + 2) ∧
    c.cooper.Feasible (k + 3) (k + 1) (2 * k + 4) := by
  simp only [Block.feasible_iff]
  exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

/-- Any uncovered block allows n = 7, even if every equation in the other
two blocks is cited. Conversely the three endpoint equations imply even n. -/
theorem entails_iff (c : Certificate) :
    EntailsEven c ↔ c.murph.Covered ∧ c.tars.Covered ∧ c.cooper.Covered := by
  unfold EntailsEven
  simp only [Block.feasible_iff]
  constructor
  · intro h
    have odd : (7 : Int) % 2 ≠ 0 := by decide
    refine ⟨?_, ?_, ?_⟩
    · unfold Block.Covered
      apply Decidable.byContradiction
      intro missing
      exact odd (h 6 4 5 7 (fun k => (missing k).elim) (fun _ => rfl) (fun _ => rfl))
    · unfold Block.Covered
      apply Decidable.byContradiction
      intro missing
      exact odd (h 4 3 7 7 (fun _ => rfl) (fun k => (missing k).elim) (fun _ => rfl))
    · unfold Block.Covered
      apply Decidable.byContradiction
      intro missing
      exact odd (h 4 3 6 7 (fun _ => rfl) (fun _ => rfl) (fun k => (missing k).elim))
  · rintro ⟨m, t, c'⟩ w x y n hm ht hc
    have := hm m
    have := ht t
    have := hc c'
    omega

def ticks (c : Certificate) : Nat := c.murph.ticks + c.tars.ticks + c.cooper.ticks

/-- Even without team privileges, any successful certificate can be
expanded with at most a factor of three in citation count. -/
theorem solo_expansion (c : Certificate) (h : EntailsEven c) :
    ∃ d, Licensed ⟨true, false, false⟩ d ∧ EntailsEven d ∧ ticks d ≤ 3 * ticks c := by
  obtain ⟨lm,hm,tm⟩ := c.murph.expand_spec true
  obtain ⟨lt,ht,tt⟩ := c.tars.expand_spec false
  obtain ⟨lc,hc,tc⟩ := c.cooper.expand_spec false
  obtain ⟨m,t,k⟩ := (entails_iff c).mp h
  refine ⟨⟨c.murph.expand, c.tars.expand, c.cooper.expand⟩, ⟨lm,lt,lc⟩,
    (entails_iff _).mpr ⟨hm.mpr m, ht.mpr t, hc.mpr k⟩, ?_⟩
  simp only [ticks]
  omega

def minimumTicks (t : Team) : Nat :=
  Block.price t.murph + Block.price t.tars + Block.price t.cooper

/-- The minimum is attained, and no mixed subset of equations does better. -/
theorem shortest (t : Team) :
    (∃ c, Licensed t c ∧ EntailsEven c ∧ ticks c = minimumTicks t) ∧
    (∀ c, Licensed t c → EntailsEven c → minimumTicks t ≤ ticks c) := by
  constructor
  · obtain ⟨lm, cm, tm⟩ := Block.attained t.murph
    obtain ⟨lt, ct, tt⟩ := Block.attained t.tars
    obtain ⟨lc, cc, tc⟩ := Block.attained t.cooper
    refine ⟨⟨Block.cheapest t.murph, Block.cheapest t.tars, Block.cheapest t.cooper⟩,
      ⟨lm, lt, lc⟩, (entails_iff _).mpr ⟨cm, ct, cc⟩, ?_⟩
    simp only [ticks, tm, tt, tc, minimumTicks]
  · rintro c ⟨lm, lt, lc⟩ he
    obtain ⟨cm, ct, cc⟩ := (entails_iff c).mp he
    exact Nat.add_le_add (Nat.add_le_add (Block.lower _ _ lm cm) (Block.lower _ _ lt ct))
      (Block.lower _ _ lc cc)

def Meets (t : Team) (deadline : Nat) : Prop :=
  ∃ c, Licensed t c ∧ EntailsEven c ∧ ticks c ≤ deadline

theorem meets_iff (t : Team) (deadline : Nat) :
    Meets t deadline ↔ minimumTicks t ≤ deadline := by
  obtain ⟨⟨c, lc, ec, tc⟩, lower⟩ := shortest t
  constructor
  · rintro ⟨other, lo, eo, tother⟩
    exact Nat.le_trans (lower other lo eo) tother
  · intro fits
    exact ⟨c, lc, ec, tc ▸ fits⟩

theorem all_minima :
    minimumTicks ⟨false, false, false⟩ = 9 ∧
    minimumTicks ⟨true, false, false⟩ = 7 ∧
    minimumTicks ⟨false, true, false⟩ = 7 ∧
    minimumTicks ⟨false, false, true⟩ = 7 ∧
    minimumTicks ⟨true, true, false⟩ = 5 ∧
    minimumTicks ⟨true, false, true⟩ = 5 ∧
    minimumTicks ⟨false, true, true⟩ = 5 ∧
    minimumTicks ⟨true, true, true⟩ = 3 := by decide

theorem only_all_three (t : Team) (d : Nat) (lo : 3 ≤ d) (hi : d < 5) :
    Meets t d ↔ t = ⟨true, true, true⟩ := by
  rw [meets_iff]
  rcases t with ⟨m, t, c⟩
  cases m <;> cases t <;> cases c <;> simp [minimumTicks, Block.price] <;> omega

end Deadline
