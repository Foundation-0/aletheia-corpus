import Erdos1183.TreeLive
import Erdos1183.WordWindow

/-! The two deterministic many-start cutoffs on an actual physical
window. A layout is supplied only at the needed step bands. -/

namespace Erdos1183.Tree.Dyadic.Profile
open Finset Terminal Many Word
open scoped Classical BigOperators

variable {Ω : Type*} [Fintype Ω]
    {μ : Law Ω} {w : Ω → ℕ → Bool}
    {n k B e₀ H r j p h d : ℕ} {U : Layout}
    {F : Profile B} {X : Finset ℕ}

structure LayoutFits (F : Profile B) (U : Layout) (H r e₀ n : ℕ) : Prop where
  height : r ≤ H
  bit : n ≤ U.D r
  loads : 2 * (∏ i ∈ range r, U.P i) ≤ 2^units (Nat.log 2 n) F.R
  moving : ∀ d, 0 < d → e₀ ≤ d → d < n →
    ∃ j, U.Band j d ∧ U.Moving H j (2*Nat.log 2 n)

theorem fits_interval {x : ℕ} (h : n ≤ U.D r) :
    ∀ i ∈ interval x n, ∀ j ∈ interval x n, i < j + U.D r := by
  intro i hi j hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  have := mem_range.mp hu
  omega

theorem fits_step {x y : ℕ} (hr : Terminal.row y d h ⊆ interval x n) (hh : 0 < h) : d < n := by
  have h₀ := hr row_first
  have h₁ := hr (mem_row.mpr ⟨1,hh,show y+1*d = y+d by simp⟩)
  have hmin : x ≤ y := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₀
    omega
  obtain ⟨u,hu,he⟩ := mem_image.mp h₁
  have := mem_range.mp hu
  change x+u = y+d at he
  omega

theorem LayoutFits.geometry (f : LayoutFits F U H r e₀ n) (e : ℕ) (τ : ℤ) (x : ℕ) :
    Geometry F (U.shifted H e τ) (interval x n) n e₀ (2 * ∏ i ∈ range r, U.P i) := by
  refine ⟨diameter _ _,(interval_card _ _).le,Layout.window_load f.height (fits_interval f.bit) e τ,
    f.loads,?_⟩
  intro h hh d hd h₀ y hy u
  by_cases ht : 0 < h
  · obtain ⟨j,hj,hm⟩ := f.moving d hd h₀ (fits_step hy ht)
    exact (card_le_card (filter_subset_filter _ (row_sub hh))).trans (hm.row_load hj e τ y u)
  · exact (card_filter_le _ _).trans ((row_card hd).le.trans (by omega))

theorem LayoutFits.risk (f : LayoutFits F U H r e₀ n)
    (hn : F.Large n) (hB : 0 < B) (hk : (k+4)*F.c*F.c ≤ Nat.log 2 n)
    (e : ℕ) (τ : ℤ) (x : ℕ) (b : Bool)
    (hμ : Exposure μ (U.shifted H e τ) (interval x n) (fun ω => colour (w ω) b x n)) :
    μ.P {ω | F.NoTiny n e₀ (colour (w ω) b x n) ∧ ¬ F.Tests n (colour (w ω) b x n)} *
      n^k ≤ 2 :=
  risk_both hn hB (f.geometry e τ x) (fun _ => colour_sub _ _ _ _) hμ hk

end Erdos1183.Tree.Dyadic.Profile


