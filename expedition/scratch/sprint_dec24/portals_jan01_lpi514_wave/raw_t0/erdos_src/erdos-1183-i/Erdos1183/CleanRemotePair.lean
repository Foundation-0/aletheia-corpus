import Erdos1183.CleanRemoteThin
import Erdos1183.CleanRemoteTariff

/-! The paired remote check at the actual scale of the clock. -/
namespace Erdos1183.Terminal.Run.Tariff
open Finset Growth Growth.Design Erdos1183.Tree Erdos1183.Tree.Remote
open Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {Ω β γ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {G : ℤ → β} {W : ℤ → γ} {A : Finset ℕ}
    {H H₀ B c e n J L q T b U d r C : ℕ} {v u : RunRow}

theorem remote_pair (h : Tariff μ E X A G W v (n-1) J L q (2^wAt n) T b U d)
    (hb : b ≤ n) (hd : 10*d ≤ 3*(v.gaps+1)) (hr : 2^r ≤ (2^wAt n)^20)
    (ho : Bits (jointOffsets v v u).card U) (hc : 2 ≤ C)
    (hg : Good H₀ B c n (uAt n) (wAt n) e (padAt n))
    (hv : v.gaps ≤ lg n) (hu : u.gaps ≤ lg n) (p : Kit H) (m : ℕ) :
    Costs μ E q (2*(n+1)) (fun ω =>
      Paired (X ω) (n-1) (fun x : ℕ => G x) (fun x : ℕ => W x) v u C r
        ((Erdos1183.Tree.Remote.zone p m e B (n-1)).slots n)) := by
  have hn := h.floor.trans_le hb
  rw [show n+1 = n-1+2 by omega]
  refine h.paired_list (V := thinList p m e B n v u) (by omega) hd hr ho hc ?_ ?_
  · exact (thinList_card hg hv hu p m).trans (by omega)
  intro j hj x hx y hy _ ht
  exact thinList_mem (by omega) hx hy ht

end
end Erdos1183.Terminal.Run.Tariff
