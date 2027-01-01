import Erdos1183.TerminalGiantSites
import Erdos1183.TerminalLocal
import Erdos1183.TerminalGiantMask

/-! A legal step and an attached site with sufficiently many
selected movers supply a simultaneous sample throughout its
possible-start interval. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {u v t e a H j h p b T Q : ℕ} {F Y D Z : Finset α}
variable {wt : α → ℕ} {S : Finset ℕ}

structure Legal (wt : α → ℕ) (T h p e : ℕ) : Prop where
  small : e ≤ T
  opposition : ∀ A, Flat wt e A → Opposite A (Tree.heavy wt T) h p

omit [DecidableEq α] in
theorem Legal.of_bound (hq : 0 < Q) (he : e ≤ T) (hb : b*e ≤ T)
    (ha : AntichainBound wt e Q b h p) : Legal wt T h p e := by
  refine ⟨he,?_⟩
  intro A hA C hC hc W hW hw hh
  refine ha C (hA.sub hC) hc W ?_ hw hh
  intro x hx
  have hx' := (mem_filter.mp (hW hx)).2
  have h1 := Nat.le_mul_of_pos_left (wt x) hq
  have h2 := Nat.le_mul_of_pos_left (Q*wt x) hq
  exact mem_incompatible.mpr fun hn => hx'.not_ge (h1.trans (h2.trans (hn.2.trans hb)))

def Constant (V : Window α) (G : Finset α) (u v : ℕ) : Prop :=
  ∀ x ∈ G, V.lo x ≤ v → u ≤ V.hi x → V.lo x ≤ u ∧ v ≤ V.hi x

omit [DecidableEq α] in
theorem sample (hc : Constant V (Tree.heavy wt T) u v)
    (hl : Legal wt T h p e) (hi : V.Between u v Z)
    (hp : Peaks wt e Z F) (hf : F ⊆ V.active v) (hm : 2*h ≤ F.card) :
    V.Sample (Tree.heavy wt T) h p v Z F := by
  refine ⟨hp.ideal,fun x _ => hi.may x,?_,hp.sub,hf,hp.maximal,?_,hm,
    hl.opposition F hp.flat⟩
  · intro x hx hxi
    rcases le_total (V.lo x) v with h | h
    · exact (hc x hx h (hi.must _ hxi)).2
    · exact h.trans (V.valid x)
  · refine disjoint_left.mpr ?_
    intro x hx hx'
    exact (mem_filter.mp hx').2.not_ge ((hp.equal _ hx).le.trans hl.small)

structure Observed (V : Window α) (wt : α → ℕ) (T h p u v : ℕ) (I : Finset α) : Prop where
  inside : V.Between u v I
  marked : ∃ H, V.Sample (Tree.heavy wt T) h p v I H

def ObservedAt (V : Window α) (wt : α → ℕ) (T h p u v a z ε : ℕ) : Prop :=
  ∃ I, Observed V wt T h p u v I ∧
    a+weight wt I ≤ z+ε ∧ z ≤ a+weight wt I+ε

theorem site_observed (hh : Patch V u v F Y D)
    (hc : Constant V (Tree.heavy wt T) u v) (hf : F ⊆ V.active v)
    (r : Side (inducedWeight wt F)) (hl : Legal wt T h p r.step)
    {U : Finset ↥F} (hu : U ⊆ r.movers) (hm : 2*h ≤ U.card)
    (hz : Z ∈ Tree.traces Y) :
    Observed V wt T h p u v (lift D (r.base ∪ U) Z) :=
  ⟨hh.inside _ hz,Tree.extend U,sample hc hl (hh.inside _ hz)
    (hh.peaks (r.chosen hu) hz) ((Tree.extend_sub U).trans hf)
    (by rwa [extend_card])⟩

theorem interval_observed (hh : Patch V u v F Y D)
    (hc : Constant V (Tree.heavy wt T) u v) (hf : F ⊆ V.active v)
    (r : Side (inducedWeight wt F)) (hl : Legal wt T h p r.step)
    (hm : 2*h ≤ t) (ht : t ≤ r.movers.card)
    (hw : ∀ x ∈ Y, 0 < wt x) (htiny : ∀ x ∈ Y, wt x ≤ H) (hj : j ≤ weight wt Y) :
    ObservedAt V wt T h p u v a (Angle.point (r.display (a+weight wt D)) j t) H := by
  obtain ⟨U,hu,rfl⟩ := exists_subset_card_eq ht
  obtain ⟨Z,hz,h1,h2⟩ := approximate hw htiny hj
  refine ⟨_,site_observed hh hc hf r hl hu hm hz,?_⟩
  rw [← hh.point r hu a hz]
  unfold Angle.point
  omega

open Run
variable {β : Type*} [PartialOrder β] [Fintype β] [DecidableEq β]
variable {J : Tree.Extension α} {cw : β → ℕ} {M : ℕ}

omit [DecidableEq β] in
theorem constant_clock (hs : Run.Stable J wt H M u v) (ht : H ≤ T) :
    Constant (clock α β) (Tree.heavy (combined wt cw) T) u v := by
  rintro (x|x) hx h₁ h₂
  · exact mem_body.mp (hs.heavy (mem_zone.mpr ⟨h₁,h₂⟩)
      (ht.trans_lt (mem_filter.mp hx).2))
  · exact ⟨Nat.zero_le _,hs.bound⟩

omit [DecidableEq β] [Fintype β] [PartialOrder β] in
theorem light_tiny (hs : Run.Stable J wt H M u v) :
    ∀ x ∈ light J u v, wt x ≤ H := by
  intro x hx
  exact le_of_not_gt fun h => disjoint_left.mp (light_apart J u v).disj
    (hs.heavy (light_sub hs.bound hx) h) hx

end Erdos1183.Terminal.Giant
