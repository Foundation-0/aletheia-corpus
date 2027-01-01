import Erdos1183.TerminalConicHit

/-! Two independent alias edges suffice for simultaneous conic separation,
even if the reference edges have different letters. -/

namespace Erdos1183.Terminal.Conic
open Angle Row Slot

variable {γ ι : Type*} [Fintype ι] {s N : ℕ} {M : ℤ} {key : ℤ → γ}
variable {G : Sheet} {a b e : Line}

theorem separate_edge (H : Broad s N M) (U : Frame ι M key)
    (ha : G.Match s key a) (hb : G.Match s key b) (hab : area a b ≠ 0)
    (he : G.Match s key e) (hne : G.site e.1 ≠ G.site e.2) :
    ∃ Q, ConstantOn (G.Match s key) Q ∧ Q.pure (direction e).1 (direction e).2 ≠ 0 := by
  rcases conic_or (ok := G.Match s key) ⟨_,ha⟩ (fun _ hr => ⟨hr.1,hr.2.1⟩)
      H.span (H.side he.1 he.2.1) with ⟨Q,hq,hh⟩|hT
  · exact ⟨Q,hq,hh⟩
  obtain ⟨T⟩ := hT
  obtain ⟨i,hi⟩ := witness U he hne
  let C := U.data i
  let δ := area a b
  have hd : |δ| ≤ (N:ℤ)^3 := Sheet.area_bound H ha hb
  have ht : |T.d*(δ*δ)| ≤ (N:ℤ)^17 := Broad.lift (H.scaled T.size) (Broad.lift hd hd)
  have hn : δ ≠ 0 := hab
  have hc : (1:ℤ) ≤ (N:ℤ)^2 := by have := H.size; nlinarith
  have hl : C.L ≤ (N:ℤ)^2*C.L := le_mul_of_one_le_left C.control.lpos.le hc
  have hg := enlarge (near C (U.agree (G.pair e) he.2.2 i)) hl
  have hs := Sheet.square_phase H U i ha hb T
  dsimp only at hs
  rw [← Sheet.matching H U i ha hb he] at hs
  apply False.elim ∘ hi
  refine force (U := C) hg (mul_ne_zero T.nonzero (mul_ne_zero hn hn)) (H.force_bound ht) ?_
  rw [show T.d*(δ*δ)*(phaseNum C.b*(G.diff (U.data i).D e)^2) =
    T.d*(phaseNum C.b*(δ*G.diff (U.data i).D e)^2) by ring]
  exact hs

end Erdos1183.Terminal.Conic
