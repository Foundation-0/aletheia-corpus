import Erdos1183.TerminalMomentBill
import Erdos1183.TerminalPruneRows
import Erdos1183.TerminalBoundSquare

/-! Transfer from balance estimates to division-free tail bounds
with direct or sampled pruning. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical
noncomputable section

variable {Ω β γ ι : Type*} [Fintype Ω] {μ : Law Ω} {B E : Set Ω}
variable {X Z : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ} {Y : ℕ → ι → Finset ℕ}
variable {v : RunRow} {A V : Finset ℕ} {D : Finset ℤ} {R : Finset ι}
variable {M q g w s r b p t c h k J L : ℕ}

theorem gainFits.mono (h : gainFits J s t) (hs : s ≤ w) : gainFits J w t :=
  le_trans h (Nat.mul_le_mul_left _ hs)

theorem gainFits.zero : gainFits J w 0 := by simp [gainFits]

theorem Samples.sub (h : Samples μ B X A G W J L) (he : E ⊆ B) :
    Samples μ E X A G W J L := by
  refine ⟨h.finer,?_⟩
  intro Y hy hl hw Z hz hg
  exact (μ.P_mono (A := {ω | ω ∈ E ∧ Y ⊆ X ω}) (B := {ω | ω ∈ B ∧ Y ⊆ X ω}) (fun _ ha => ⟨he ha.1,ha.2⟩)).trans (h.quote Y hy hl hw Z hz hg)

theorem Samples.count (h : Samples μ B X A G W J L)
    (hw : g ≤ w) (hL : q*w ≤ L) (ht : gainFits J (w-g) t) (hq : 0 < q)
    (hd : Pruned μ B X G D v M q c r)
    (he : ∀ ω ∈ B, ∀ j ∈ Z ω, ∃ u ∈ R, Realizes G W A s g w D Y X ω j u)
    (hz : ∀ ω ∈ B, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hp : 0 < p) (hb : 0 < b) (hc : 2*(q*r)*p ≤ b)
    (hv : 8*V.card*R.card*p ≤ b*2^(g+t)) :
    Costs μ B q (c+1) (fun ω => (Z ω).card*p ≤ b) :=
  count_cost (h.mixed hw hL ht hq) h.finer hd he hz hp hb hc hv

theorem Samples.single (h : Samples μ B X A G W J L)
    (hL : q*g ≤ L) (hq : 0 < q) (hd : Pruned μ B X G (offsets v) v M q c r)
    (ha : ∀ ω ∈ B, X ω ⊆ A)
    (hg : ∀ ω ∈ B, ∀ j ∈ Z ω, g ≤ keyCount G (v.sites j))
    (hz : ∀ ω ∈ B, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hp : 0 < p) (hb : 0 < b) (hc : 2*(q*r)*p ≤ b)
    (hv : 8*V.card*p ≤ b*2^g) :
    Costs μ B q (c+1) (fun ω => (Z ω).card*p ≤ b) := by
  refine h.count (R := {()}) (Y := singleRequest v) (s := v.gaps+1)
    (le_refl g) hL gainFits.zero hq hd ?_ hz hp hb hc (by simpa using hv)
  intro ω hω j hj
  exact realizes_single h.finer (ha ω hω) (by simpa using (mem_success.mp ((hz ω hω).1 hj)).2)
    (hg ω hω j hj)

end
end Erdos1183.Terminal.Run
