import Erdos1183.TerminalGridVolume
import Erdos1183.TerminalOnly

/-! Simultaneous grid tests at all vertical steps. Only the
three named corners of a witness are paid. -/

namespace Erdos1183.Terminal.Run
open Finset Law Angle Conic
open scoped Classical
noncomputable section

variable {β γ ι Ω : Type*} [Fintype Ω] [Fintype ι] {μ : Law Ω} {B : Set Ω}
variable {W : ℤ → γ} {A : Finset ℕ} {X : Ω → Finset ℕ}
variable {s K N : ℕ} {M : ℤ} {b : ℝ}

def gridQuota (s K : ℕ) := (K+1)*s/1024+1

theorem Only.grids (h : Only μ B X W A (gridQuota s K) b) (hb : 0 ≤ b)
    (H : Broad s N M) (U : Frame ι M W) (hk : 0 < K)
    (hs : 2^32*(K+1)^9 ≤ s) (ha : ∀ ω ∈ B, X ω ⊆ A) (key : ℤ → β) :
    μ.P {ω | ω ∈ B ∧ ∃ d > 0, ¬ GridThin key (X ω) d s K} ≤ (A.card:ℝ)^3*b := by
  let F (z : ℕ × ℕ × ℕ) := rectangle z.1 (z.2.1-z.1) (z.2.2-z.1) K (s/2)
  let V := A ×ˢ A ×ˢ A
  have he : ((V.card):ℝ) = (A.card:ℝ)^3 := by
    rw [show V = A ×ˢ A ×ˢ A from rfl,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    ring
  rw [← he]
  apply h.cover hb V F
  rintro ω ⟨hω,d,hd,hn⟩
  unfold GridThin at hn
  push Not at hn
  obtain ⟨a,x,hx,hl⟩ := hn
  have hh : 2 ≤ s := le_trans (by decide : 2 ≤ 2^32)
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))).trans hs)
  obtain ⟨h₀,h₁,h₂⟩ := names hk (by omega) (hx.trans (ha _ hω))
  refine ⟨hω,(a,a+x,a+d),mem_product.mpr ⟨h₀,mem_product.mpr ⟨h₁,h₂⟩⟩,?_⟩
  have hF : F (a,a+x,a+d) = rectangle a x d K (s/2) := by simp [F]
  rw [hF]
  refine ⟨hx.trans (ha _ hω),?_,hx⟩
  have hu := hl.trans_le card_image_le
  have hv := grid_sites (a := a) (x := x) H U hd hs
  unfold gridQuota keyCount
  omega

end
end Erdos1183.Terminal.Run
