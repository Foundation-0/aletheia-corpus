import Erdos1183.WorldTrial
import Erdos1183.TerminalScale
import Erdos1183.TerminalFairRow
import Erdos1183.CleanRemoteCoarse

/-! Uniform fair rank on every successful remote row. The step
may exceed the local length by an arbitrary factor. -/

namespace Erdos1183.World.Trial
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run
open scoped Classical
noncomputable section

variable {B C N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
    {X : Ω → Finset ℕ} {v : RunRow}

theorem remote_length (A : Setup F) (hv : lg n/F.stop ≤ 2*v.gaps) :
    lead A n ≤ 2*v.gaps :=
  (lead.small (A := A) (by have := F.chain;omega)
    (by unfold divisor;omega) n).trans hv

theorem remote_fair (h : Trial A P S U N C n μ E X)
    (hf : FairRange P.kit U P.top (idx n-C) (Run.volume n))
    (he : P.B < idx n-C) (hn : P.book.D (idx n-C) ≤ n)
    (hl : 2^70 ≤ lead A n) (hs : n < v.step)
    (hv : lg n/F.stop ≤ 2*v.gaps) (hu : v.gaps ≤ lg n) :
    ∀ ω ∈ E, ∀ j ∈ success (X ω) (n-1) [v],
      lead A n/4 ≤ keyCount (Anchor.fair P (idx n-C)) (v.sites j) := by
  have ht := remote_length A hv
  have hp : 0 < v.gaps := by omega
  intro ω hω j hj
  have hh : v.sites j ⊆ U := ((mem_success.mp hj).2 v (by simp)).trans (h.subset ω hω)
  have hy : v.gaps+1 ≤ 2*keyCount (Anchor.fair P (idx n-C)) (v.sites j) :=
    hf.half (P.ready _ he).back hp (Run.volume.holds (show v.gaps ≤ lg n+1 by omega)) (hn.trans hs.le) hh
  omega

theorem remote_refines (P : World) {l r : ℕ} (h : l ≤ r) (x y : ℕ)
    (he : Anchor.fair P l x = Anchor.fair P l y) : Anchor.fair P r x = Anchor.fair P r y :=
  Layout.key_eq.mpr ((Layout.key_eq.mp he).mono (back_mono h) h le_rfl)

end
end Erdos1183.World.Trial
