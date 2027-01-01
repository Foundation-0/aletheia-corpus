import Erdos1183.TreeRectangleRisk

/-! Explicit rectangle price. A distinct request may lose a factor
2^(s²/16) in the exponent and still pay for the entire padded test. -/

namespace Erdos1183.Tree.Rect
open Finset Word Terminal Growth Growth.Design Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω}
    {N B n H d x : ℕ} {v : Kit H} {w : Ω → ℕ → Bool}

def side (d : ℕ) := 2^(d^2/4)
def width (d : ℕ) := 2^(d^2/16)
def cost (d : ℕ) := side d*side d/width d

theorem side_fit (d : ℕ) : (side d)^3 ≤ Compare.Clock.pad d+1 := by
  rw [side,Compare.Clock.pad,← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by omega : d^2/4*3 ≤ d^2)).trans (Nat.le_succ _)

theorem enough (h : Remote.limit B n ≤ d) :
    (lg n+1)*(exponent B+4) + (2^d+4)*(1+(side d+side d)) ≤ cost d := by
  unfold Remote.limit at h
  have hs : 64*d ≤ d^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : Bits (lg n+1) d := (show Bits (lg n+1) (lg (lg n)+1) from lg_hi _).mono (by omega)
  have h₂ : Bits (exponent B+4) d := (Bits.nat _).mono (by omega)
  have h₃ : Bits (2^d+4) (d+1) := (Bits.refl _).add ((Bits.nat _).mono (by omega))
  have h₄ : Bits (side d+side d) (d^2/4+1) := (Bits.refl _).add (Bits.refl _)
  have h₅ := h₃.mul ((Bits.one _).add h₄)
  have h₆ := ((h₁.mul h₂).mono (by omega : d+d ≤ d+1+(d^2/4+1+1))).add h₅
  refine (Nat.le_div_iff_mul_le (show 0 < width d from Nat.pow_pos (by decide))).mpr ?_
  rw [show side d*side d=2^(d^2/4+d^2/4) by rw [pow_add];rfl]
  exact ((h₆.mul (Bits.refl (d^2/16))).mono (by omega))

def shade (W : Finset ℕ) (word : ℕ → Bool) (b : Bool) :=
  W.filter fun y => word y = b

def Supports (μ : Law Ω) (W : Finset ℕ) (w : Ω → ℕ → Bool) (b : Bool) (d : ℕ) : Prop :=
  ∀ Y ⊆ W, Y.card = side d*side d →
    μ.P {ω | Y ⊆ shade W (w ω) b} * 2^cost d ≤ 1

theorem price (h : Remote.limit B n ≤ d) (hn : n ≤ v.book.D d) {b : Bool}
    (hμ : Supports μ (patch N x n (v.book.D d)) w b d) :
    μ.P {ω | ¬RectangleFree (shade (patch N x n (v.book.D d)) (w ω) b)
      (Compare.Clock.pad d)} * n^(exponent B+4) ≤ 1 := by
  have hd : 0 < d := by unfold Remote.limit at h;omega
  have hv : (n:ℝ)^(exponent B+4) ≤ 2^((lg n+1)*(exponent B+4)) := by
    exact_mod_cast ((show Bits n (lg n+1) from (lg_hi _).le).pow (exponent B+4)).le
  refine (mul_le_mul_of_nonneg_left hv (μ.P_nn _)).trans ?_
  refine risk (show 0 < side d from Nat.pow_pos (by decide)) (side_fit d) (fun _ => filter_subset _ _)
    (patch_bound _ _ hd hn) ?_
  intro Y hy hY
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (enough h)) (μ.P_nn _)).trans (hμ Y hy hY)

end
end Erdos1183.Tree.Rect

