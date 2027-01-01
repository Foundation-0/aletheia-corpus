import Erdos1183.CleanAdvance
import Erdos1183.CleanInvoice

/-!
The history-dependent slab correction with letter-anchor fees. The
pointwise power-tail input can be obtained from charge_tail after
replacing first-conditioned copies. Positive support preserves all
of the supermask tests and every first-conditioning restriction.
-/
namespace Erdos1183.Near.Stage
open Finset Law
open scoped Classical
noncomputable section

variable {ι τ Ω W : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [Fintype τ] [DecidableEq τ] [Fintype Ω]
    [Fintype W] [DecidableEq W]
    {μ : Law Ω} {S : Ω → Stage τ ι κ} {hits : Ω → τ → Finset W}
    {block : Ω → ι → Finset W} {fee : W → ℝ} {δ t : ℝ}

def anchored (S : Ω → Stage τ ι κ) (hits : Ω → τ → Finset W)
    (w : W) (j : τ) (x : Ω) : ℝ :=
  if w ∈ hits x j then (S x).price j else 0

omit [Fintype τ] [DecidableEq τ] [Fintype Ω] [Fintype W] in
theorem anchored_nn (w : W) (j : τ) (x : Ω) : 0 ≤ anchored S hits w j x := by
  unfold anchored
  split
  · exact (product (S x).law).P_nn _
  · exact le_rfl

def overflow (S : Ω → Stage τ ι κ) (hits : Ω → τ → Finset W) (t : ℝ) (w : W) :=
  {x | t < ∑ j, anchored S hits w j x}

def cleared (S : Ω → Stage τ ι κ) (hits : Ω → τ → Finset W) (t : ℝ) :=
  (someHit univ (overflow S hits t))ᶜ

omit [DecidableEq τ] in
theorem cleared_mass (h : ∀ w, μ.P (overflow S hits t w) ≤ fee w) :
    1 - ∑ w, fee w ≤ μ.P (cleared S hits t) := by
  have he := hit_price μ (ts := univ) (H := overflow S hits t) (fun w _ => h w)
  have hk := μ.P_split Set.univ (someHit univ (overflow S hits t))
  have hs : ∀ B : Set Ω, Set.univ \ B = Bᶜ := by intro B; ext; simp
  rw [hs,Set.univ_inter,Law.P_univ] at hk
  unfold cleared
  linarith only [hk,he]

omit [DecidableEq τ] [Fintype Ω] in
theorem cleared_load {x : Ω} (hx : x ∈ cleared S hits t) :
    Load univ (hits x) (S x).price t := by
  intro w
  have h : (∑ j, anchored S hits w j x) ≤ t :=
    le_of_not_gt (fun he => hx ⟨w,mem_univ _,he⟩)
  simpa only [sum_filter,anchored] using h

theorem correct_by_anchor (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (size : ∀ x ∈ cleared S hits t, ∀ j, ((S x).scope j).Nonempty ∧
      δ*((S x).scope j).card ≤ 1/2)
    (inc : ∀ x ∈ cleared S hits t, ∀ j, ∀ i ∈ (S x).scope j,
      ∃ w ∈ hits x j, w ∈ block x i)
    (width : ∀ x ∈ cleared S hits t, ∀ i, t*(block x i).card ≤ δ/4)
    (tail : ∀ w, μ.P (overflow S hits t w) ≤ fee w)
    (total : ∑ w, fee w < 1) :
    ∃ ρ, Result μ S (cleared S hits t) δ (1 - ∑ w, fee w) ρ := by
  refine extend (sub_pos.mpr total) (cleared_mass tail) hd hs ?_
  intro x hx
  exact ⟨size x hx,lift_load (cleared_load hx) (inc x hx) (width x hx)⟩

end
end Erdos1183.Near.Stage
