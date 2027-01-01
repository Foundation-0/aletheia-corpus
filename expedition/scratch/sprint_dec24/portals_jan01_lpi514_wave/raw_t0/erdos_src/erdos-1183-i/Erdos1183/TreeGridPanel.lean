import Erdos1183.TreeClockSeed
import Erdos1183.TerminalGridBill

/-! A single unconditioned grid event per visible copy.
The geometric word key is read at the earlier exact height.
The local structural exclusion itself is on distinct ranks. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Growth Growth.Design Terminal Terminal.Conic Terminal.Run
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {w : Ω → ℕ → Bool}
    {S : Finset ℕ} {n i x e m θ k M T L H : ℕ} {v : Kit H}

def physical (S : Finset ℕ) (M k : ℕ) :=
  ∀ d, 0 < d → GridThin id S d M k

theorem physical.grid (hp : physical S M k) (ht : M ≤ T) (hk : k ≤ M)
    (ha : ∀ d, 0 < d → RowBound S d L) : GridTests S M T L := by
  refine ⟨ha,?_⟩
  intro a d x hd _ hr
  have hx : rectangle a x d k (M/2) ⊆ S := by
    intro y hy
    obtain ⟨i,hi,j,hj,he⟩ := mem_rectangle.mp hy
    exact hr i (hi.trans (hk.trans ht)) (mem_row.mpr ⟨j,hj.trans (by omega),he⟩)
  have hh := hp d hd a x hx
  by_contra hf
  let V := range (k+1) ×ˢ range (M/2+1)
  have hc : (rectangle a x d k (M/2)).card ≤ (k+1)*M/32 := by
    let _ : DecidableEq ℤ := fun _ _ => Classical.propDecidable _
    rw [card_image_of_injective _ (show Function.Injective (fun y : ℕ => id (y:ℤ)) from Int.ofNat_injective)] at hh
    exact hh
  have hl : V.card ≤ (rectangle a x d k (M/2)).card := by
    refine card_le_card_of_injOn
      (fun p : ℕ × ℕ => a+p.1*x+p.2*d) ?_ ?_
    · intro p hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      exact mem_rectangle.mpr ⟨p.1,Nat.le_of_lt_succ (mem_range.mp hu),
        p.2,Nat.le_of_lt_succ (mem_range.mp hv),rfl⟩
    intro p hp q hq he
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    simp only [mem_range] at hp₁ hp₂ hq₁ hq₂
    change a+p.1*x+p.2*d = a+q.1*x+q.2*d at he
    by_contra hn
    exact hf ⟨p.2,by omega,p.1,by omega,q.2,by omega,q.1,by omega,
      or_iff_not_imp_left.mpr (fun hn' he' => hn (Prod.ext he' (not_ne_iff.mp hn'))),by omega⟩
  have hv := hl.trans hc
  rw [card_product,card_range,card_range] at hv
  have hr := Nat.mul_le_mul_left (k+1) (show M < 2*(M/2+1) by omega).le
  rw [Nat.mul_left_comm] at hr
  have : 0 < (k+1)*(M/2+1) := by positivity
  omega

def spanFrame (i : ℕ) := 2^(i+9)

theorem broad (h : M ≤ lg n) :
    Broad M (spanFrame (idx n)) ((gridReach (idx n):ℕ):ℤ) := by
  have hs : M+1 ≤ 2^(idx n+1) := Nat.lt_of_le_of_lt h (lg_hi _)
  refine ⟨Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 8 ≤ idx n+9),?_,?_⟩
  · refine (Nat.mul_le_mul_left 2 hs).trans ?_
    rw [← pow_succ',spanFrame]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hh : (spanFrame (idx n))^32 ≤ gridReach (idx n) := by
      rw [spanFrame,← pow_mul,gridReach]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hh


theorem grid_only (hm : M ≤ lg n) (hk : 0 < k) (hs : 2^32*(k+1)^9 ≤ M)
    (hv : Reach e (gridReach (idx n))) {b : Bool} {p : ℝ} (hp : 0 ≤ p)
    (h : Only μ Set.univ (fun ω => colour (w ω) b x n) (v.book.W m e)
      (interval x n) (gridQuota M k) p) :
    μ.P {ω | ¬physical (colour (w ω) b x n) M k} ≤ (n:ℝ)^3*p := by
  have hg : 2 ≤ gridReach (idx n) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ 256*(idx n+10))
  have ht := v.ready m (show 0 < gridReach (idx n) by omega) hg hv hv
  have hh := h.grids hp (broad hm) ht.frame hk hs
    (fun ω _ => colour_sub _ _ _ _) id
  rw [interval_card] at hh
  refine (μ.P_mono ?_).trans hh
  intro ω hw
  change ¬physical _ _ _ at hw
  unfold physical at hw
  push Not at hw
  exact ⟨Set.mem_univ _,hw⟩

end
end Erdos1183.Tree.Compare.Clock




