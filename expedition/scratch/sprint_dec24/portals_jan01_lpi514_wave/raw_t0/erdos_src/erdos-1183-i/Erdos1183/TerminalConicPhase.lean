import Erdos1183.TerminalConicModel

/-! Pass the two observed scalar phases through the affine grid
model. The identical floor error at both edge endpoints contributes
only a controlled multiple of the linear phase difference. -/

namespace Erdos1183.Terminal.Conic
open Angle Row Slot
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N P : ℕ} {M : ℤ} {key : ℤ → γ}
variable {G : Sheet} {p : Point} {a b e : Line}

theorem phase_change (H : Broad s N M) {F B δ u v E : ℤ}
    (hb : 0 < B) (hd : |δ| ≤ (N:ℤ)^3) (he : |E| ≤ (N:ℤ)^4)
    (h₁ : ShortMod P B (F*(v-u))) (h₂ : ShortMod P B (F*v^2-F*u^2)) :
    ShortMod P ((N:ℤ)^9*B) (F*(δ*v-E)^2 - F*(δ*u-E)^2) := by
  have hd' : |δ*δ| ≤ (N:ℤ)^6 := Broad.lift hd hd
  have ht := ((h₂.mul hd').sub (h₁.mul (H.error he hd))).mono (H.row_cost hb.le)
  rwa [show F*(δ*v-E)^2 - F*(δ*u-E)^2 =
    δ*δ*(F*v^2-F*u^2)-2*E*δ*(F*(v-u)) by ring]

namespace Sheet

def quadratic (W : Sheet) (F : ℤ) : Form :=
  ⟨F*W.tilt^2,2*F*W.tilt*W.rise,F*W.rise^2,2*F*W.base*W.tilt,2*F*W.base*W.rise⟩

theorem quad_val (W : Sheet) (F : ℤ) (p : Point) :
    (W.quadratic F).val p.1 p.2 = F*(W.site p)^2-F*W.base^2 := by
  simp only [quadratic,Form.val,Form.pure,site,dot,slope]
  ring

theorem quad_pure (W : Sheet) (F : ℤ) (p : Point) :
    (W.quadratic F).pure p.1 p.2 = F*(dot W.slope p)^2 := by
  simp only [quadratic,Form.pure,dot,slope]
  ring

variable (H : Broad s N M) (U : Frame ι M key) (i : ι)
include H

theorem lift_edge (ha : G.Match s key a) (hb : G.Match s key b) (he : G.Match s key e) :
    let T := U.data i
    let q := coeff ((G.model T.D a b).quadratic (phaseNum T.b))
    ShortMod (radix T.p) ((N:ℤ)^9*T.B) (q ⬝ᵥ row e) := by
  let T := U.data i
  have hl : T.Agrees (G.pair e) := U.agree (G.pair e) he.2.2 i
  have hh := fine T hl
  have hs := phase_change H T.control.bpos (area_bound H ha hb)
    (error_bound H ha hb he.1 T.pos) hh.1 hh.2
  have ht : ∀ x, (G.model T.D a b).site x =
      area a b*G.digit T.D x-G.error T.D a b x := by intro x; unfold error; ring
  dsimp only
  rw [change,form_coeff,quad_val,quad_val,sub_sub_sub_cancel_right,ht,ht,
    error_same H U i ha hb he]
  exact hs

end Sheet
end Erdos1183.Terminal.Conic
