import Erdos1183.Character

/-! A single coarse-bin Fourier coefficient, averaged over the nonzero
choices of multiplier. No primality is required for this step. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)


open scoped ComplexConjugate

def binSum (L : ℕ) (z : ZMod R) : ℂ := ∑ a ∈ range L, χ (a*z)

theorem binSum_norm (L : ℕ) (z : ZMod R) : ‖binSum L z‖ ≤ L := by
  unfold binSum
  exact (norm_sum_le _ _).trans (by simp)

theorem char_conj (z : ZMod R) : conj (χ z) = (χ z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem binSum_sq (L : ℕ) (z : ZMod R) :
    ((‖binSum L z‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ range L, ∑ b ∈ range L, χ (((a : ZMod R) - b)*z) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [binSum, map_sum, sum_mul_sum,char_conj,sub_mul,AddChar.map_sub_eq_div,div_eq_mul_inv]

/-- Sufficient separation of the small multiples of a frequency. -/
def Spread (L n : ℕ) (z : ZMod R) : Prop :=
  ∀ h : ℕ, 0 < h → h < L → 2*(L : ℝ) ≤ n * ‖χ (h*z) - 1‖

theorem Spread.diff {n L : ℕ} {z : ZMod R} (h : Spread L n z)
    {a b : ℕ} (ha : a < L) (hb : b < L) (hne : a ≠ b) :
    2*(L : ℝ) ≤ n * ‖χ (((a : ZMod R) - b)*z) - 1‖ := by
  rcases lt_or_gt_of_ne hne with hab | hab
  · have hh := h (b-a) (by omega) (by omega)
    rw [Nat.cast_sub hab.le] at hh
    have he : ‖χ (((a : ZMod R) - b)*z) - 1‖ =
        ‖χ (((b : ZMod R) - a)*z) - 1‖ := by
      rw [← Complex.norm_conj (χ (((a : ZMod R) - b)*z) - 1),
        map_sub,map_one,char_conj,← AddChar.map_neg_eq_inv,← neg_mul,neg_sub]
    rw [he]
    exact hh
  · simpa only [Nat.cast_sub hab.le] using h (a-b) (by omega) (by omega)

theorem Spread.row {n L : ℕ} {z : ZMod R} (h : Spread L n z)
    {a b : ℕ} (ha : a < L) (hb : b < L) :
    ‖∑ i ∈ range n, χ (((a : ZMod R) - b)*(((i : ZMod R)+1)*z))‖ ≤
       (if b = a then (n : ℝ) else 0) + n/(L : ℝ) := by
  by_cases he : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact (norm_sum_le _ _).trans (by simp; positivity)
  rw [ite_eq_right (Ne.symm he),zero_add]
  let w := ((a : ZMod R) - b)*z
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hh := h.diff ha hb he
  have hc : 0 < ‖χ w - 1‖ := by
    apply pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hh) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hc
  simp_rw [mul_left_comm ((a : ZMod R) - b) (_ + 1) z]
  refine (char_shift_geom w n).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hL]
  exact hh

theorem Spread.estimate {n L : ℕ} {z : ZMod R} (h : Spread L n z) (hl : 0 < L) :
    ∑ i ∈ range n, ‖binSum L (((i : ZMod R)+1)*z)‖^2 ≤ 2 * (n : ℝ)*L := by
  let f (a b i : ℕ) := χ (((a : ZMod R) - b)*(((i : ZMod R)+1)*z))
  have he : (↑(∑ i ∈ range n, ‖binSum L (((i : ZMod R)+1)*z)‖^2 : ℝ) : ℂ) =
      ∑ a ∈ range L, ∑ b ∈ range L, ∑ i ∈ range n, f a b i := by
    simp only [Complex.ofReal_sum,binSum_sq,f]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  have hn : 0 ≤ (∑ i ∈ range n, ‖binSum L (((i : ZMod R)+1)*z)‖^2) := by positivity
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,he]
  calc
    _ ≤ ∑ a ∈ range L, ∑ b ∈ range L, ((if b = a then (n : ℝ) else 0) + n/(L : ℝ)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      exact h.row (mem_range.mp ha) (mem_range.mp hb)
    _ = ∑ _a ∈ range L, ((n : ℝ) + n) := by
      apply sum_congr rfl
      intro a ha
      rw [sum_add_distrib,sum_ite_eq' _ a (fun _ => (n:ℝ)),ite_eq_left ha,
        sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (L : ℝ) ≠ 0)]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem binSum_trivial (z : ZMod R) (L n : ℕ) :
    ∑ i ∈ range n, ‖binSum L (((i : ZMod R)+1)*z)‖^2 ≤ n * (L : ℝ)^2 := by
  calc
    _ ≤ ∑ _i ∈ range n, (L : ℝ)^2 := sum_le_sum fun _ _ =>
      pow_le_pow_left₀ (norm_nonneg _) (binSum_norm _ _) _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end
end Erdos1183.Slot
