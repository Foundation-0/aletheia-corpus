import Erdos1183.TerminalTariff

/-! Uniform row costs for three-run centres and for a union of two
named rows supplying the extra readings. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Word Angle Conic
open scoped Classical
noncomputable section

variable {Ω β γ ι : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
variable {X Z : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ}
variable {v p u : RunRow} {A V : Finset ℕ} {D : Neighbourhood}
variable {M q g w s r b a t c h k J L F T B U d N : ℕ} {l : ℤ}

namespace Tariff
variable (H : Tariff μ E X A G W v M J L q F T B U d)
include H

theorem many (hl : g ≤ v.gaps+1) (hb : B ≤ b)
    (hd : Bits (jointOffsets v p u).card U) (hw : g+d ≤ w)
    (hg : ∀ ω ∈ E, ∀ j ∈ Z ω, g ≤ keyCount G (v.sites j))
    (hm : ∀ ω ∈ E, ∀ j ∈ Z ω, p.sites j ⊆ X ω ∧ u.sites j ⊆ X ω ∧ Many W p u w j)
    (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hv : V.card ≤ 2*b) :
    Costs μ E q (M+2) (fun ω => (Z ω).card*(2^g*F^20) ≤ b) := by
  refine H.gain (R := {()}) (Y := jointRequest v p u) (s := jointSize v p u)
    hl hb hd (by simpa using Bits.one T) ?_ hz hv
  intro ω hω j hj
  obtain ⟨hp,hu,hm⟩ := hm ω hω j hj
  have hh : v.sites j ⊆ X ω := (mem_success.mp ((hz ω hω).1 hj)).2 _ (by simp)
  exact realizes_joint (H.inside ω hω) hh hp hu (hg ω hω j hj) (le_trans hw hm)

theorem triple [Fintype ι] (hc : Broad v.gaps N l) (frame : Frame ι l W)
    (hs : 2^64 ≤ v.gaps) (hm : M < v.step) (hl : g ≤ v.gaps+1) (hb : B ≤ b)
    (ho : Bits (tripOffsets v (choices D M a t)).card U) (hr : Bits (choices D M a t).card T)
    (hd : 5*d ≤ 2*(v.gaps+1))
    (hg : ∀ ω ∈ E, ∀ j ∈ Z ω, g ≤ keyCount G (v.sites j))
    (hz : ∀ ω ∈ E, Z ω ⊆ centerStarts D (X ω) M v a t ∧ Z ω ⊆ V)
    (hv : V.card ≤ 2*b) :
    Costs μ E q (M+2) (fun ω => (Z ω).card*(2^g*F^20) ≤ b) := by
  refine H.gain (Y := trip v) (s := 3*(v.gaps+1)) hl hb ho hr ?_ ?_ hv
  · intro ω hω j hj
    exact realizes_trip hc frame H.samples.finer (H.inside ω hω) hs hm
      ((hz ω hω).1 hj) (hg ω hω j hj) (by omega)
  exact fun ω hω => ⟨(hz ω hω).1.trans (filter_subset ..),(hz ω hω).2⟩

end Tariff
end
end Erdos1183.Terminal.Run
