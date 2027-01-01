import Erdos1183.CleanBoard

/-!
Address conditions for a literal board. They concern the assignment
of table entries to independent coins and equality of deterministic
keys, before considering any current failure or its probability.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s u v l m : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {p : Bank ι}

structure Wired (a : Board s ι κ) (p : Bank ι) (startOf : ℕ → ℕ) : Prop where
  born : startOf a.i = a.J
  reads : Reads (κ := fun _ => Bool) a.earlier a.base
  target : Reads (κ := fun _ => Bool) a.earlier a.target
  unsigned : ∀ j, a.sign j ∉ a.earlier
  fair : ∀ j, (p (a.sign j)).1 = 1/2
  injective : ∀ u l, a.listed u l → Function.Injective (a.pin u l)
  separate : ∀ u l, a.listed u l → ∀ v m, a.listed v m → ∀ k k',
    a.pin u l k = a.pin v m k' → u = v ∧ l = m
  earlier : ∀ u l, a.listed u l → ∀ k, a.pin u l k ∉ a.earlier
  distinct : ∀ u l, a.listed u l → ∀ k j, a.pin u l k ≠ a.sign j
  noSign : ∀ u, a.J ≤ u → u ≤ a.t → ∀ k j, a.sign j ∉ a.openBits u k
  noPin : ∀ u, a.J ≤ u → u ≤ a.t → ∀ k v m, a.listed v m →
    ∀ k', a.pin v m k' ∉ a.openBits u k
  double : ∀ u l, a.listed u l → Double (a.key u l)
  refine : ∀ u v l, a.i ≤ u → u ≤ v → a.listed u l → a.listed v l →
    ∀ j k, a.key v l j = a.key v l k → a.key u l j = a.key u l k
  main : ∀ u l, a.i ≤ u → a.listed u l →
    ∀ j k, a.key u l j = a.key u l k → a.sign j = a.sign k
  parts : ∀ u v, a.i ≤ u → u ≤ a.t → a.i ≤ v → v ≤ a.t →
    ∀ j k, a.sign j ≠ a.sign k → Disjoint (a.zbits u j) (a.zbits v k)
  rate : ∀ u l, a.i ≤ u → a.listed u l →
    ∀ k, (p (a.pin u l k)).1 = gate (startOf u) u (a.A u) l

theorem current (a : Board s ι κ) (x : ι → Bool) :
    (a.sample x).table a.t a.h = x ∘ a.pin a.t a.h := by
  have hp : a.h = 0 → a.i = a.t := by
    intro hh
    exact a.lower.eq_or_lt.resolve_right (fun hi =>
      (group_pos a.i).not_ge ((a.reached hi).1.trans_eq hh))
  change a.column x a.t a.h = _
  have hl := a.present
  generalize a.h = h at *
  cases h with
  | zero => simp only [column,ite_eq_left hl,ite_eq_left (hp rfl)]; rfl
  | succ h => simp only [column,ite_eq_left hl]; rfl

theorem original (a : Board s ι κ) (he : a.i = a.t)
    (x : ι → Bool) (hl : a.listed u l) :
    (a.sample x).table u l = x ∘ a.pin u l := by
  change a.column x u l = _
  cases l <;> simp only [column,ite_eq_left hl,ite_eq_left he] <;> rfl

theorem positive (a : Board s ι κ) (x : ι → Bool)
    (hl : a.listed u l) (hp : 0 < l) :
    (a.sample x).table u l = x ∘ a.pin u l := by
  change a.column x u l = _
  cases l with
  | zero => omega
  | succ l => simp only [column,ite_eq_left hl]; rfl

theorem denied (a : Board s ι κ) (x : ι → Bool) (hl : ¬a.listed u l) :
    (a.sample x).table u l = fun _ => false := by
  change a.column x u l = _
  cases l <;> simp only [column,ite_eq_right hl]

theorem through (a : Board s ι κ) (hi : a.i < a.t)
    (x : ι → Bool) (hu : a.listed u l) (j : Fin s) :
    j ∈ ((a.sample x).masks u).through l ↔
      a.allowed u j ∧ x ∈ passes (a.zbits u j) ∧ ∀ m ≤ l, x (a.tag u m j) = true := by
  have hl : ∀ m ≤ l, a.listed u m :=
    fun m h => ⟨hu.1,hu.2.1,h.trans hu.2.2.1,h.trans hu.2.2.2.1,
      fun he => h.trans (hu.2.2.2.2 he)⟩
  rw [Epoch.through_iff]
  have hz : (a.sample x).Z = univ := by simp [sample,cover,hi.ne]
  simp only [hz,mem_univ,true_and]
  have h₀ : (a.sample x).table u 0 ((a.sample x).key u 0 j) = true ↔
      (a.allowed u j ∧ x ∈ passes (a.zbits u j)) ∧ x (a.tag u 0 j) = true := by
    simp [sample,column,hl 0 (Nat.zero_le _),hi.ne,opening,allowed,zbits,tag]
  constructor
  · intro hb
    obtain ⟨⟨he,hz⟩,hw⟩ := h₀.mp (hb 0 (Nat.zero_le _))
    refine ⟨he,hz,?_⟩
    intro m hm
    cases m with
    | zero => exact hw
    | succ m =>
                have hh := hb _ hm
                rw [a.positive x (hl _ hm) (Nat.succ_pos _)] at hh
                exact hh
  rintro ⟨he,hz,hw⟩ m hm
  cases m with
  | zero => exact h₀.mpr ⟨⟨he,hz⟩,hw _ hm⟩
  | succ m => rw [a.positive x (hl _ hm) (Nat.succ_pos _)]; exact hw _ hm

end
end Erdos1183.Near.Schedule.Board
