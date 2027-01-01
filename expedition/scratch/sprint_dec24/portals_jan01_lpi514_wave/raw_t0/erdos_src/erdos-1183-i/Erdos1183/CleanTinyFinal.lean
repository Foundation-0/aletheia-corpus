import Erdos1183.CleanLidLine
import Erdos1183.CleanTinyPhysical

/-!
An actual finite state supplies the disjoint AP test simultaneously
at all large lengths. Only the protected cutoff and the inclusion
of the tested sites in the finite domain are required.
-/
namespace Erdos1183.World.Lid.Tiny
open Finset Growth Growth.Time Terminal Law Tree.Dyadic Filter
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {C t N A L j v d : ℕ}
    (w : P.State S C (t+1)) (hv : Available P.B C) (hc : 65 ≤ C)
include hv hc

theorem forced (z : w.sample) (hz : 0 < w.law.mass z)
    (ha : P.B < j) (hu : j < P.day (t+1)) (ht : border j ≤ P.top)
    (hd : P.book.Band j d) (hs : row v d (2*pad j) ⊆ S) (b : Bool)
    (he : ∀ x ∈ row v d (2*pad j), (w.read z).output P (P.day t) x = b) :
    ∃ x ∈ row v d (2*pad j), struck P (P.day (t+1)) j (w.read z) x := by
  by_contra hh
  have hn : z ∉ affected P 32 (P.day (t+1)) j (row v d (2*pad j)) w.read := by
    rintro ⟨x,hx,u,hf,h₁,h₂,h₃⟩
    exact hh ⟨x,hx,u,mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,h₂⟩,hf⟩,h₃⟩
  have h := Endpoint.window (d := 31) w hv hc hz hn
  have hr (k) (hk : k < 2*pad j+1) : v+k*d ∈ row v d (2*pad j) :=
    mem_row.mpr ⟨k,Nat.le_of_lt_succ hk,rfl⟩
  have hl := h.across (a := 2*pad j+1) (b := b) ha le_rfl hu ht hd hs hr
    (fun k hk => (he _ (hr k hk)).trans (by rw [decide_eq_false hk.not_ge,Bool.xor_false]))
  exact (Nat.not_succ_le_self _ hl.1)

theorem disjoint (ha : 0 < A) (hl : ∀ n ≥ L, Room A P.B n)
    (hs : range (N+1) ⊆ S) (ht : border (lg (lg (N+1))) ≤ P.top)
    (hu : lg (lg (N+1)) < P.day (t+1)) :
    DisjointTail w.law (fun z => (w.read z).output P (P.day t)) A N L := by
  obtain ⟨m⟩ := w.ledger 0 (Nat.succ_pos _)
  apply physical m (current_fee ..) ha hl hs
  intro z hz j hj hh e he v hv' b hb
  exact forced w hv hc z hz hj (hh.trans_lt hu) ((border_mono hh).trans ht) he hv' b hb

end
end Erdos1183.World.Lid.Tiny
