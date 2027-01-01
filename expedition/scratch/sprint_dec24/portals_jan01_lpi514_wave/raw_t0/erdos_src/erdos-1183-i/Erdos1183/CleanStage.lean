import Erdos1183.CleanMarginal
import Erdos1183.CleanCorrect

/-!
One conditional product stage. A coordinate may be an entire slab with
a first-conditioned internal law. The history-specific product support,
and not just the new bad-event exclusions, survives the second draw.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {ι τ Ω : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] {δ : ℝ}

theorem conditional_old [Fintype Ω] {μ : Law Ω} {A : Set Ω} (ha : 0 < μ.P A)
    {x : Ω} (hx : 0 < (μ.cond ha).mass x) : 0 < μ.mass x := by
  have he := μ.cond_support ha hx
  change 0 < μ.mass x * ind A x / μ.P A at hx
  rw [ind_of_mem he,mul_one] at hx
  simpa using (lt_div_iff₀ ha).mp hx

theorem quarter_risk {x y : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/8) (hy : y ≤ 1/2) :
    Real.exp y * x ≤ 1 - Real.exp (-(4*x)) := by
  have ht : Real.exp y ≤ 2 := by
    refine (Real.exp_le_exp.mpr hy).trans ?_
    exact (exp_small_linear (by norm_num) le_rfl).trans (by norm_num)
  have he := exp_neg_quad (show 0 ≤ (4:ℝ)*x by positivity)
  nlinarith only [he,mul_le_mul_of_nonneg_right ht hx,mul_le_mul_of_nonneg_right hs hx]

structure Stage (τ ι : Type*) (κ : ι → Type*) [∀ i, Fintype (κ i)] where
  law : ∀ i, Law (κ i)
  scope : τ → Finset ι
  bad : τ → Set (∀ i, κ i)
  reads : ∀ j, Reads (scope j) (fun x => x ∈ bad j)

namespace Stage

variable (r : Stage τ ι κ) [Fintype τ]

def price (j : τ) := (product r.law).P (r.bad j)

def within (δ : ℝ) :=
  (∀ j, (r.scope j).Nonempty ∧ δ*(r.scope j).card ≤ (1:ℝ)/2) ∧
  Load univ r.scope r.price (δ/4)

def Supports (δ : ℝ) (ν : Law (∀ i, κ i)) :=
  (∀ x, 0 < ν.mass x → 0 < (product r.law).mass x ∧ ∀ j, x ∉ r.bad j) ∧
  (∀ (q : Finset ι) (f : (∀ i, κ i) → ℝ), Reads q f → (∀ x, 0 ≤ f x) →
    ν.E f ≤ Real.exp (δ*q.card) * (product r.law).E f)

variable [DecidableEq τ]

theorem solve (hs : δ ≤ 1/2) (h : r.within δ) :
    ∃ ν, r.Supports δ ν := by
  let d := fun j => 4*r.price j
  have hn : ∀ j ∈ univ, 0 ≤ d j :=
    fun _ _ => mul_nonneg (by norm_num) ((product r.law).P_nn _)
  have hl : Load univ r.scope d δ := by
    intro k
    unfold d
    rw [← mul_sum]
    linarith only [h.2 k]
  have hp : ∀ j ∈ univ, Risk (product r.law) δ (r.bad j) (d j) := by
    intro j _
    obtain ⟨k,hk⟩ := (h.1 j).1
    have hu : r.price j ≤ δ/4 := by
      refine le_trans ?_ (h.2 k)
      exact single_le_sum (f := r.price) (fun _ _ => (product r.law).P_nn _)
        (mem_filter.mpr ⟨mem_univ _,hk⟩)
    apply basicRisk (readInd (r.reads j))
    apply quarter_risk ((product r.law).P_nn _) _ (h.1 j).2
    change r.price j ≤ 1/8
    linarith only [hu,hs]
  have hratio := ratio_of_risk (p := r.law) (fun j _ => r.reads j) hn hl hp
  exact ⟨(product r.law).cond hratio.positive,
    fun x hx => ⟨conditional_old hratio.positive hx,
      fun j => (product r.law).cond_support hratio.positive hx j (mem_univ _)⟩,
    fun _ _ => (hratio.control (fun j _ => r.reads j) hn hl).query hratio.positive⟩

end Stage
end
end Erdos1183.Near
