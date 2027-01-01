import Erdos1183.StockTransfer
import Erdos1183.StockPick

/-! Every recorded row is accounted for by a successful representative. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type*} {R : α → Record} {G : Finset Ray} {A H e c w h q Q : ℕ}
    {M : Finset ℕ} {r : Ray}
variable {o : ℕ} {b : P.phase.Alphabet S J 0} {z : Cut}
variable {s : Record} {x : ℕ}

def items (P : World) (S : Finset ℕ) (J i m : ℕ) (b : P.phase.Alphabet S J 0)
    (s : Record) (t : Tag) :=
  (batch P S J i m t.1 t.2.1 b).filter
    fun r => reads P i (nextEpoch J) (kept m t) t.2.2.1 r s

theorem represents (hc : s.Legal P S) (hf : epoch P.B J = J)
    (hr : r ∈ Lid.through P J m x (Lid.stock P S A J s i m h)) (hx : x ∈ S) :
    ∃ t ∈ tags i m h, ∃ u ∈ items P S J i m (P.phase.key S J 0 ⟨x,hx⟩) s t,
      Lid.word P J m r = Lid.word P J m u := by
  obtain ⟨hs,k,hk,ha⟩ := mem_filter.mp hr
  obtain ⟨hi,hm,hg,_,_,_,z,hz,hd⟩ := Lid.mem_stock.mp hs
  let b := P.phase.key S J 0 ⟨x,hx⟩
  let t : Tag := (P.octave r,k,z,places P s (nextEpoch J) r z)
  have ht : t ∈ tags i m h := by
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
      mem_product.mpr ⟨mem_range.mpr hk,mem_product.mpr ⟨hz,?_⟩⟩⟩
    · rw [← hi]
      exact octave_bound hg.toFits
    · rw [← hm]
      exact place_cost hd
  have hv : r ∈ pool P S J i m t.1 t.2.1 b :=
    mem_pool.mpr ⟨hi,hm,hg,rfl,P.phase.zero.mpr ha⟩
  have hr' := (pick_exists P J i m (pool P S J i m t.1 t.2.1 b)).choose_spec
  have hw := mem_image_of_mem (stamp P J i m) hv
  rw [← hr'.2.2] at hw
  obtain ⟨u,hu,he⟩ := mem_image.mp hw
  have hz' := (mem_pool.mp (hr'.1 hu))
  have hh (j) (hj : j < m) := same he.symm hf hj
  refine ⟨t,ht,u,mem_filter.mpr ⟨hu,?_⟩,?_⟩
  · intro j hj
    have hj' := mem_range.mp ((kept_spec ht).2.1 hj)
    have hp : j < r.n := hj'.trans_eq hm.symm
    have hq : j < u.n := hj'.trans_eq hz'.2.1.symm
    have hs' := hz'.2.2.1
    by_cases hn : ∃ v ∈ Scan.late i (nextEpoch J), s.mask P v (u.point j) (group i) = true
    · exact Or.inr hn
    apply Or.inl
    rw [copy hc hf (hg.active.trans_eq hi) (hg.legal _ (hp.le.trans hg.bound))
      (hs'.legal _ (hq.le.trans hs'.bound)) (hh j hj') hn,← hi]
    exact place_ok hp (mem_sdiff.mp hj).2
  · funext j
    exact (P.phase.zero.mp ((hh _ j.isLt).ordinary (by rw [hf]) (Nat.zero_le _)))
end Stock
end World
end
end Erdos1183
