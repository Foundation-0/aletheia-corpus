import Erdos1183.CleanCatalog

/-!
One row may originate in this epoch or carry a verified history.
Old rows retain their starting word and earlier columns. Their new
W trial incorporates the current supermask. Positive trials are
always raw, unmodified table entries.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Track (α : Type*) (κ : ℕ → ℕ → Type*) extends Row α κ where
  birth : ℕ
  history : α → Deck κ
  openW : α → ∀ t, κ t 0 → Bool

namespace Track

variable {α : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot} {J n : ℕ}
  (r : Track α κ) {A : ℕ → ℝ} {x : Store α κ U} {g : Slot}

def admission (J : ℕ) (a : α) : Sites r.length :=
  if r.height < J then univ else r.Z a

def earlier (J : ℕ) (a : α) : Epoch r.length κ :=
  ⟨r.word a,r.admission J a,r.key a,r.history a⟩

def renew (J : ℕ) (a : α) (t : ℕ) : ∀ l, (κ t l → Bool) → κ t l → Bool
  | 0 => fun v => if r.height < J then fun k => r.openW a t k && v k else v
  | _+1 => fun v => v

def column (J : ℕ) (x : Store α κ U) (t l : ℕ) :=
  if (t,l) ∈ U then r.renew J x.1 t l (unwrap x.2 t l) else r.history x.1 t l

def seen (J : ℕ) (x : Store α κ U) : Epoch r.length κ :=
  ⟨r.word x.1,r.admission J x.1,r.key x.1,r.column J x⟩

def trial (J : ℕ) (A : ℕ → ℝ) (g : Slot) (x : Store α κ U) :=
  (r.seen J x).compiled r.birth r.height (A r.height) (r.target x.1) g.1 g.2

theorem stable {a b : Slot} (ha : a = b ∨ Before a b)
    (x : Store α κ U) (v : Column κ b) :
    r.trial J A a (record b x v) = r.trial J A a x := by
  have he : ∀ t l, Before (t,l) a →
      r.column J (record b x v) t l = r.column J x t l := by
    intro t l ht
    have hn : b ≠ (t,l) := by
      rcases ha with h|h
      · exact fun hh => ht.ne (h.trans hh).symm
      exact (ht.trans h).ne.symm
    rw [column,column,preserved hn]
    rfl
  have hp : (r.seen J (record b x v)).Agrees (r.seen J x) a.1 a.2 :=
    ⟨rfl,rfl,rfl,fun t ht => funext (fun l => he _ _ (Or.inl ht)),
      fun l hl => he _ _ (Or.inr ⟨rfl,hl⟩)⟩
  exact hp.compiled_eq

theorem length_eq (g : Slot) (x : Store α κ U) :
    (r.trial J A g x).length = r.length := Epoch.length

theorem table_eq (hg : g ∈ U) (h : J ≤ r.height ∨ 0 < g.2) :
    (r.seen J x).table g.1 g.2 = unwrap x.2 g.1 g.2 := by
  obtain ⟨u,l⟩ := g
  change r.column J x u l = _
  rw [column,ite_eq_left hg]
  cases l with
  | zero =>
    have hi : J ≤ r.height := h.resolve_right (Nat.lt_irrefl _)
    exact ite_eq_right (not_lt.mpr hi)
  | succ l => rfl

theorem old_zero {t : ℕ} (hi : r.height < J) (ht : J ≤ t) (x : Store α κ U)
    (v : κ t 0 → Bool) : v ∉ (r.trial J A (t,0) x).bad := by
  have h := hi.trans_le ht
  change v ∉ ((r.seen J x).compiled r.birth r.height (A r.height) (r.target x.1) t 0).bad
  rw [Epoch.compiled,ite_eq_right h.ne,ite_eq_left h]
  simp only [Epoch.continuation,ite_eq_right (group_pos t).ne,lt_self_iff_false,
    and_false,ite_false]
  exact fun h => h

theorem passed (hg : g ∈ U) (ht : J ≤ g.1)
    (hs : unwrap x.2 g.1 g.2 ∉ (r.trial J A g x).bad) :
    ¬(r.seen J x).Failed r.birth r.height (A r.height) (r.target x.1) g.1 g.2 := by
  by_cases he : J ≤ r.height ∨ 0 < g.2
  · rw [Epoch.Failed,r.table_eq hg he]
    exact hs
  obtain ⟨t,l⟩ := g
  have hi : r.height < J := lt_of_not_ge (fun h => he (Or.inl h))
  have hl : l = 0 := Nat.eq_zero_of_not_pos (fun h => he (Or.inr h))
  subst l
  exact r.old_zero hi ht x _

end Track
end
end Erdos1183.Near.Schedule
