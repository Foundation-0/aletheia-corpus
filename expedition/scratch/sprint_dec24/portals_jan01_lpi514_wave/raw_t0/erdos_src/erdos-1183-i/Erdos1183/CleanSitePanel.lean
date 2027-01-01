import Erdos1183.CleanSiteSeed
import Erdos1183.TreeSoftPanel

/-! Integer price of a grid panel. This estimate uses only the
common seed quote and a uniform numerical threshold. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Growth Growth.Design Filter Erdos1183.Terminal.Run Recipe.Tuning
open Erdos1183.Tree.Dyadic Setup
open scoped Classical

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {w : Ω → ℕ → Bool}
    {H m τ N L k B n x : ℕ} {v : Kit H} {Y : Finset ℕ}

structure PanelRoom (B n : ℕ) : Prop where
  positive : 0 < lg n
  spread : uAt n ^ 12 ≤ lg n
  fee : 2048*(panelCost B n + 7) ≤ uAt n

theorem panel_room (B : ℕ) : ∀ᶠ n in atTop, PanelRoom B n := by
  have ht : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [lg_large.eventually (eventually_ge_atTop 1),
    ht.eventually (parameter_low 1 12),
    ht.eventually (parameter_large (2^24*(B+1)) 5)] with n hn hu hv
  rw [one_mul] at hu
  refine ⟨hn,hu.trans (lg_lo hn),?_⟩
  unfold panelCost Pieces.rate exponent Pieces.power uAt
  have hh : 1 ≤ (idx n+1)^5 := Nat.pow_pos (by omega)
  have hz := Nat.le_mul_of_pos_left ((idx n+1)^5) (show 0 < B+1 by omega)
  linarith only [hh,hz,hv]

theorem PanelRoom.enough (h : PanelRoom B n) :
    uAt n*((lg n+1)*(panelCost B n+7)) ≤ 2*panelSize n := by
  let u := uAt n
  let s := side u (lg n)
  have hp : 0 < u := Nat.pow_pos (by decide)
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le (Nat.pow_pos hp)).mpr
    (by rw [one_mul]; exact h.spread)
  have hw : lg n < (s+1)*u^12 :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos hp)).mp (Nat.lt_succ_self _)
  have hx : lg n + 1 ≤ 2*s*u^12 := hw.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hc : 2048*(panelCost B n+7) ≤ u := h.fee
  have ht : u^14 ≤ u^16 := Nat.pow_le_pow_right hp (by decide)
  have hy : u^16*s ≤ 1024*panelSize n := by
    unfold panelSize gridQuota columns
    rw [Nat.sub_add_cancel (Nat.pow_pos hp)]
    change u^16*s ≤ 1024*(u^16*s/1024+1)
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2048)
  calc
    _ = u*((lg n+1)*(2048*(panelCost B n+7))) := by change 2048*(u*_)=_; ring
    _ ≤ u*((2*s*u^12)*u) := Nat.mul_le_mul_left u (Nat.mul_le_mul hx hc)
    _ = 2*(u^14*s) := by ring
    _ ≤ 2*(1024*panelSize n) :=
      Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right _ ht).trans hy)
    _ ≤ _ := by omega

theorem window_sub (hx : x+n ≤ N+1) : interval x n ⊆ range (N+1) := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp ha) x).trans_le hx)

theorem Seeded.panels (h : Seeded v m τ N L μ w) (hr : ∀ n ≥ L, PanelRoom B n) :
    Panels v m τ B N L μ w := by
  intro n hn x hx b Y hy hc hi
  have hs := h n hn (by omega) b Y (hy.trans (window_sub hx)) hi ((lg n+1)*(panelCost B n+7))
    (by rw [hc]; exact (hr n hn).enough)
  have hu : (n:ℝ) ≤ 2^(lg n+1) := by exact_mod_cast (lg_hi n).le
  refine le_trans ?_ hs
  rw [pow_mul]
  refine mul_le_mul (μ.P_mono ?_) (pow_le_pow_left₀ (by positivity) hu _)
    (by positivity) (μ.P_nn _)
  exact fun ω hω y hy => (mem_filter.mp (hω hy)).2

end Erdos1183.Tree.Compare.Clock
