import Erdos1183.TreeSoftBrief

/-! A single grid charge in each colour suffices, regardless of
how many grids are present or how their supports are correlated. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word Defect
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    {μ : Law Ω} {ν : Law Θ} {law : Θ → Law Ω} {word : Θ → Ω → ℕ → Bool}
    {w : Ω → ℕ → Bool} {B H n m τ x N L : ℕ} {F : Profile B} {A : Setup F}
    {v : Kit H} {b : Bool}

def panelSize (n : ℕ) := gridQuota (side (uAt n) (lg n)) (columns (uAt n))
def panelCost (B n : ℕ) := Pieces.rate (Pieces.power B n)

def Panels (v : Kit H) (m τ B N L : ℕ) (μ : Law Ω) (w : Ω → ℕ → Bool) :=
  ∀ n ≥ L, ∀ x, x+n ≤ N+1 → ∀ b : Bool, ∀ Y ⊆ interval x n,
    Y.card = panelSize n →
    Set.InjOn (fun y : ℕ => v.book.W m (seedExact τ (idx n)) y) ↑Y →
      μ.P {ω | Y ⊆ colour (w ω) b x n} * n^(panelCost B n+7) ≤ 1

def event (N L : ℕ) (w : Ω → ℕ → Bool) (b : Bool) (x n : ℕ) :=
  {ω | L ≤ n ∧ x+n ≤ N+1 ∧ ¬panel n (colour (w ω) b x n)}

theorem panel_bill (h : ∀ n ≥ L, A.Open H τ n) (hp : Panels v m τ B N L μ w)
    (b : Bool) (x n : ℕ) : μ.P (event N L w b x n) * n^(panelCost B n+4) ≤ 1 := by
  by_cases hg : L ≤ n ∧ x+n ≤ N+1
  · have hn := h n hg.1
    let p := 1/(n:ℝ)^(panelCost B n+7)
    have h₀ : 0 < n := by have := hn.long;omega
    have ho : Only μ Set.univ (fun ω => colour (w ω) b x n)
        (v.book.W m (seedExact τ (idx n))) (interval x n) (panelSize n) p := by
      intro Y hy hc hi
      apply (le_div_iff₀ (by positivity : (0:ℝ) < n^(panelCost B n+7))).mpr
      refine le_trans ?_ (hp n hg.1 x hg.2 b Y hy hc hi)
      exact mul_le_mul_of_nonneg_right (μ.P_mono fun _ hh => hh.2) (by positivity)
    have hk : 0 < columns (uAt n) := by
      have := Nat.le_self_pow (by decide : (16:ℕ) ≠ 0) (uAt n)
      have := hn.light.big
      unfold columns
      omega
    have hh := grid_only (Nat.div_le_self (lg n) _) hk (side_room hn.light)
      hn.early (show 0 ≤ p by unfold p;positivity) ho
    have hu := μ.P_mono (A := event N L w b x n)
      (B := {ω | ¬panel n (colour (w ω) b x n)}) (fun _ hh => hh.2.2)
    refine (mul_le_mul_of_nonneg_right (hu.trans hh) (by positivity)).trans ?_
    unfold p
    rw [show panelCost B n+7=panelCost B n+4+3 by omega,pow_add]
    field_simp
    exact le_rfl
  have he : event N L w b x n = ∅ := Set.eq_empty_of_forall_notMem
    (fun _ hh => hg ⟨hh.1,hh.2.1⟩)
  simp [he,Law.P,Law.E,Law.ind,Law.cut]


def panels (N L B : ℕ) (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :=
  penalty n (panelCost B n) (event N L w false x n) ω +
    penalty n (panelCost B n) (event N L w true x n) ω

omit [Fintype Ω] in
theorem panels_nn (N L B : ℕ) (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :
    0 ≤ panels N L B w ω x n :=
  add_nonneg (penalty_nn ..) (penalty_nn ..)

theorem panel_budget (h : ∀ n ≥ L, A.Open H τ n)
    (hp : ∀ θ, Panels v m τ B N L (law θ) (word θ)) :
    Budget ν law (fun θ => panels N L B (word θ)) N 4 := by
  have hh (b : Bool) : Budget ν law (fun θ ω x n =>
      penalty n (panelCost B n) (event N L (word θ) b x n) ω) N (2*1) :=
    Budget.of_fixed (fun θ x _ n hn _ => penalty_cost hn (panel_bill h (hp θ) b x n))
  rw [show (4:ℝ) = 2*1+2*1 by norm_num]
  exact (hh false).plus (hh true)

omit [Fintype Ω] in
theorem panels_cover {ω : Ω} (hL : L ≤ n) (hx : x+n ≤ N+1)
    (h : ¬panel n (colour (w ω) b x n)) (B : ℕ) :
    (Pieces.amount n (Pieces.power B n) 1:ℝ) ≤ panels N L B w ω x n := by
  have hm : ω ∈ event N L w b x n := ⟨hL,hx,h⟩
  have hh : (Pieces.amount n (Pieces.power B n) 1:ℝ) =
      penalty n (panelCost B n) (event N L w b x n) ω := by
    rw [Pieces.amount,mul_one,Nat.cast_pow,penalty,Law.ind_of_mem hm,mul_one]
    rfl
  rw [hh]
  cases b
  · exact le_add_of_nonneg_right (penalty_nn ..)
  exact le_add_of_nonneg_left (penalty_nn ..)

end
end Erdos1183.Tree.Compare.Clock.Setup

