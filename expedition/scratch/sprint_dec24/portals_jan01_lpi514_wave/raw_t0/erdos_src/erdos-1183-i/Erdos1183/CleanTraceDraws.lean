import Erdos1183.CleanPinsFull
import Erdos1183.CleanBareMatch

/-!
Static ordinary names suffice for the current-round part of the
comparison. At the tested slot each occurrence addresses its own
replica, even when a row is repeated in the same moment.
-/
namespace Erdos1183.Near.Schedule.Round.Atlas
open Finset Law
open scoped Classical
noncomputable section

variable {α β τ M F γ ι : Type*} {κ : ℕ → ℕ → Type*}
  [Fintype α]
  {r : Round α τ κ} {P S : List Slot} {g : Slot} {ν : Law α}
  {a : Atlas r ν M F γ} {h l : List τ} {j : τ} {k : κ g.1 g.2}
  {hf : r.fit} {hg : g ∈ r.slots} {π : α → β}
  {w : r.Space} {z : α} {x : Full ι κ r.table g h.length → Bool}

theorem draws (ho : Occurs h l j) (hj : (a.design hf hg k).active j)
    (he : r.slots = P ++ g::S) (hw : 0 < ν.mass w.1)
    (hp : project π ((a.design hf hg k).queries h) P w =
      project π ((a.design hf hg k).queries h) P (z,Full.stored x))
    {b : Board (r.row j).length (Full ι κ r.table g h.length) κ}
    (hs : b.toForm = (a.design hf hg k).form j hj)
    {f : ∀ u l, κ u l → ι}
    (hb : ∀ u l, b.pin u l = Full.entry f r.table g ho.place (u,l)) :
    (r.row j).Draws r.start (record g w (Full.copies x ho.place)) b x := by
  have ht := position he
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hs]
    exact a.fixed _ _ hw
  · rw [hs]; rfl
  · rw [hs]; exact ht.2.1
  · intro hi
    rw [hs]
    exact ((hf j).opened hi).symm
  · intro u v hu hv
    have hm : (u,v) ∈ r.slots := List.mem_toFinset.mp hv
    exact hu.not_ge (mem_program.mp hm).1
  intro u v hu hl
  have hu' : u ≤ g.1 := by
    have h' := hl.2.1
    rw [hs] at h'
    exact h'
  have hm : (u,v) ∈ r.slots := mem_program.mpr ⟨hu,hu'.trans_lt ht.2.2.1,hl.2.2.1⟩
  have hu'' : (u,v) ∈ r.table := List.mem_toFinset.mpr hm
  refine ⟨hu'',?_⟩
  intro d
  rw [Board.tag,hb,Full.sampled hu'' x z]
  by_cases h₁ : (u,v) = g
  · subst g
    rw [recorded hu'',recorded hu'']
  have h₂ : Before (u,v) g := by
    rcases hu'.eq_or_lt with h'|h'
    · refine Or.inr ⟨h',?_⟩
      have hl' := hl.2.2.2.2
      rw [hs] at hl'
      have hh : v ≤ g.2 := hl' h'
      exact hh.lt_of_ne (fun hv => h₁ (Prod.ext h' hv))
    exact Or.inl h'
  rw [preserved (Ne.symm h₁),preserved (Ne.symm h₁)]
  apply project_value hp (in_prefix he hm h₂)
  rw [hs]
  exact (a.design hf hg k).queried ho hj (u,v) d _

end
end Erdos1183.Near.Schedule.Round.Atlas
