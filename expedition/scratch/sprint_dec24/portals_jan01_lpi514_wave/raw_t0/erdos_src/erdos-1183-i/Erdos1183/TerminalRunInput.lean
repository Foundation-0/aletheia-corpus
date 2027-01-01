import Erdos1183.TerminalPrimary

/-! Numerical clearance and incompatibility inputs assembled into
a single projected count and ordinary-row threshold. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {F B Y : Finset α} {E : Finset (Finset α)}
variable {D : Finset ℕ} {Q g b h p d A t T s : ℕ}

def boundaryCost (g p : ℕ) : ℕ := (g+1)*(16*g*(p+1))
def runCost (Q g T p : ℕ) : ℕ := totalCost Q g T p + g
def runSlack (Q g T p : ℕ) : ℕ := 10*(totalCost Q g T p + (boundaryCost g p + g))

structure RunScale (Q g b h p A T s : ℕ) : Prop where
  pos : 0 < Q
  bits : 0 < g
  compat : Q*Q ≤ h
  room : 4*h ≤ A
  depth : Q ≤ T
  need : initialNeed Q T h ≤ 2*b
  levels : A+1 ≤ 2^g
  slope : 2*((g+1)*(32*g)*(20*Q*g)) ≤ T
  slack : runSlack Q g T p ≤ A
  cutoff : s ≤ A+1-runSlack Q g T p

omit [Fintype α] [DecidableEq α] in
theorem RunScale.rules (hs : RunScale Q g b h p A T s)
    (hw : ∀ x, 0 < wt x) (hF : F.card*2 < 2^g)
    (hD : ∀ d ∈ D, 0 < d) (hp : Primary (idealWeights (inducedWeight wt F)) (stepSet D Q) t d A)
    {e : ℕ} (he : e ∈ D) :
    Rules (inducedWeight wt F) (idealWeights (inducedWeight wt F)) e Q h g A T := by
  refine ⟨fun x => hw x.1,hD e he,hs.pos,hs.bits,(Nat.mul_pos hs.pos hs.pos).trans_le hs.compat,
    hs.room,hs.depth,?_,hs.levels,hs.slope,?_⟩
  · simpa using hF
  · exact fun _ hstep => hp.cap _ ⟨_,he,hstep⟩

theorem RunScale.data (hs : RunScale Q g b h p A T s)
    (hw : ∀ x, 0 < wt x) (hF : F.card*2 < 2^g)
    (hB : B.card ≤ 2^g) (hd : Disjoint F B)
    (hD : ∀ d ∈ D, 0 < d) (hc : D.card ≤ 2^g)
    (hp : Primary (idealWeights (inducedWeight wt F)) (stepSet D Q) t d A)
    (hv : Varies E ((F ∪ B) ∪ Y)) (he : HasPeaks wt E F D (2*b))
    (ha : ∀ e ∈ D, AntichainBound wt e Q h b p)
    (htiny : ∀ e ∈ D, ∀ x ∈ B, Q*wt x < e) :
    RunData wt E F B Y (stepSet D Q) s A g (boundaryCost g p) (runCost Q g T p) := by
  have hi : ∀ e ∈ D, B ⊆ incompatible wt e Q h :=
    fun e he => tiny_incompatible hw hs.pos (htiny e he)
  let W := fun e => (project E F).filter (Rich (inducedWeight wt F) e (2*b))
  have hcov : ∀ I ∈ project E F, ∃ e ∈ D, I ∈ W e := by
    intro I hi
    obtain ⟨e,hD,hr⟩ := he.rich _ hi
    exact ⟨e,hD,mem_filter.mpr ⟨hi,hr⟩⟩
  have hest : ∀ e ∈ D, Estimate (inducedWeight wt F) e Q A (totalCost Q g T p) (W e) := by
    intro e hD'
    refine local_estimate (hs.rules hw hF hD hp hD') hs.compat hs.need ?_
      ((ha _ hD').project F) (fun _ h => (mem_filter.mp h).2)
    exact fun I hi => mem_idealWeights.mpr ⟨I,hi,rfl⟩
  exact RunData.of_estimates D id W hv he.ideal hB (he.boundary hs.bits hF hB hd ha hi)
    hcov hc hest (fun e he _ h => ⟨e,he,h⟩) hs.slack hs.cutoff

end Erdos1183.Terminal
