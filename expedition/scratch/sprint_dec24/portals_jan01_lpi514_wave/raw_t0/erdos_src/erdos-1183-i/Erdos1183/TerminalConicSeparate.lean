import Erdos1183.TerminalConicHit

/-! Uniform conic separation for the vertical coordinate and for
every nontrivial matched edge. -/

namespace Erdos1183.Terminal.Conic.Hit
open Angle Row Slot

variable {γ ι : Type*} [Fintype ι] {s N : ℕ} {M : ℤ} {key : ℤ → γ}
variable {G : Sheet} {p q r : Point} {e : Line}
variable (h : Hit G key s p q r) (H : Broad s N M) (U : Frame ι M key)
include h H U

theorem axis : ∃ Q, ConstantOn (G.Match s key) Q ∧ Q.C ≠ 0 := by
  have hb : Bounded N vertical := by
    have := H.pos
    simp [Bounded,vertical]
    omega
  rcases conic_or (ok := G.Match s key) ⟨_,h.pq⟩ (fun _ he => ⟨he.1,he.2.1⟩)
      H.span hb with ⟨Q,hq,hh⟩|hT
  · exact ⟨Q,hq,by simpa [vertical,Form.pure] using hh⟩
  obtain ⟨T⟩ := hT
  obtain ⟨i,hi⟩ := h.slope_nonzero H U
  have hs := Sheet.square_phase H U i h.pq h.pr T
  simp only [vertical,dot,Sheet.slope,mul_zero,mul_one,zero_add] at hs
  exact False.elim (hi (force (U := U.data i) (h.slope_near H U i) T.nonzero
    (H.force_bound ((H.scaled T.size).trans (H.pow (by decide)))) hs))

theorem edge (he : G.Match s key e) (hne : G.site e.1 ≠ G.site e.2) :
    ∃ Q, ConstantOn (G.Match s key) Q ∧ Q.pure (direction e).1 (direction e).2 ≠ 0 := by
  rcases conic_or (ok := G.Match s key) ⟨_,h.pq⟩ (fun _ hr => ⟨hr.1,hr.2.1⟩)
      H.span (H.side he.1 he.2.1) with ⟨Q,hq,hh⟩|hT
  · exact ⟨Q,hq,hh⟩
  obtain ⟨T⟩ := hT
  obtain ⟨i,hi⟩ := witness U he hne
  let C := U.data i
  let δ := area (p,q) (p,r)
  have hd : |δ| ≤ (N:ℤ)^3 := Sheet.area_bound H h.pq h.pr
  have ht : |T.d*(δ*δ)| ≤ (N:ℤ)^17 := Broad.lift (H.scaled T.size) (Broad.lift hd hd)
  have hn : δ ≠ 0 := h.independent H U
  have hc : (1:ℤ) ≤ (N:ℤ)^2 := by have := H.size; nlinarith
  have hl : C.L ≤ (N:ℤ)^2*C.L := le_mul_of_one_le_left C.control.lpos.le hc
  have hg := enlarge (near C (U.agree (G.pair e) he.2.2 i)) hl
  have hs := Sheet.square_phase H U i h.pq h.pr T
  dsimp only at hs
  rw [← Sheet.matching H U i h.pq h.pr he] at hs
  apply False.elim ∘ hi
  refine force (U := C) hg (mul_ne_zero T.nonzero (mul_ne_zero hn hn)) (H.force_bound ht) ?_
  rw [show T.d*(δ*δ)*(phaseNum C.b*(G.diff (U.data i).D e)^2) =
    T.d*(phaseNum C.b*(δ*G.diff (U.data i).D e)^2) by ring]
  exact hs

end Erdos1183.Terminal.Conic.Hit
