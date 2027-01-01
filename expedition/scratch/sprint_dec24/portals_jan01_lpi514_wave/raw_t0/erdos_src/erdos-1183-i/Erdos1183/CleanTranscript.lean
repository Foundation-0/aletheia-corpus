import Erdos1183.CleanRender

/-!
A row in the ledger uses its own replica in the expanded conditional
moment. The board occurrences are indexed in reverse chronological
order, so the replica is addressed by the length of the earlier list.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {ι τ M F γ Y : Type*} {κ : ℕ → ℕ → Type*} {h l : List τ} {j : τ}

def Occurs.place (ho : Occurs h l j) : Fin h.length :=
  ⟨h.length-(l.length+1),by have := ho.shorter; omega⟩

theorem Occurs.get (ho : Occurs h l j) : h.get ho.place = j := by
  obtain ⟨r,rfl⟩ := ho
  simp only [List.get_eq_getElem,Occurs.place,List.length_append,List.length_cons,
    Nat.add_sub_cancel]
  rw [List.getElem_append_right le_rfl]
  simp

theorem Occurs.different {m : List τ} {k : τ} (ho : Occurs h l j) (hp : Occurs l m k) :
    ho.place ≠ (ho.before hp).place := by
  intro he
  have hh := ho.shorter
  have ht := hp.shorter
  have hn := congrArg Fin.val he
  simp only [Occurs.place] at hn
  omega

variable [DecidableEq M] [DecidableEq F] [DecidableEq γ] [Fintype Y]
  [Fintype ι] [DecidableEq ι] [∀ u l, Fintype (κ u l)]
  {D : Design τ κ M F γ} {V : Render D h Y ι}
  {p : Y → Bank ι} {c : Register γ Y} {old : Law Y}

def Render.Sound.sheet (w : V.Sound p c)
    (sel : Selected old (priorScope D.sites h) c.fees.times c.hit c.mass) :
    Sheet κ ι γ Y D.price h where
  old := old
  bank := p
  fees := c.fees
  sites := D.sites
  events := V.events
  scope := V.scope
  distinct := D.distinct _
  selected := sel
  justified := w.charged

end
end Erdos1183.Near.Schedule
