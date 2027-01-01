import Erdos1183.CleanRemoteTest
import Erdos1183.TreeWords

/-!
Partition an incident list by fixed descriptions. Only the literal
row count through one named key enters the first-conditioning cost.
The same estimates apply to the independent final thinning coins.
-/
namespace Erdos1183.Near.Remote
open Finset Law
open scoped Classical
noncomputable section

variable {K τ α : Type*} [DecidableEq K] [Fintype τ] [DecidableEq τ]
  {d B : ℝ} {r : τ → Restriction K}

def incident (r : τ → Restriction K) (S : Finset τ) (k : K) :=
  S.filter fun j => k ∈ (r j).test.scope

structure Invoice (r : τ → Restriction K) (d B : ℝ) (α : Type*) where
  classes : Finset α
  rows : α → Finset τ
  cost : α → ℝ
  tags : ℝ
  cover : ∀ j, ∃ a ∈ classes, j ∈ rows a
  heads : (classes.card:ℝ) ≤ Real.exp tags
  count : ∀ a ∈ classes, ∀ k, ((incident r (rows a) k).card:ℝ) ≤ Real.exp (cost a)
  pay : ∀ a ∈ classes, ∀ j ∈ rows a, cost a + tags + B + 5 ≤ d*(r j).cap

namespace Invoice
variable (v : Invoice r d B α)

include v
theorem load {w : τ → ℝ} (hn : ∀ j, 0 ≤ w j) (hp : ∀ j, w j ≤ Real.exp (1-d*(r j).cap)) :
    Load univ (fun j => (r j).test.scope) w (Real.exp (-B)/8) := by
  intro k
  have hr : incident r univ k ⊆ v.classes.biUnion (fun a => incident r (v.rows a) k) := by
    intro j hj
    obtain ⟨a,ha,hm⟩ := v.cover j
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hm,(mem_filter.mp hj).2⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => hn _)).trans ?_
  refine (Tree.Words.sum_biUnion_bound hn _ _).trans ?_
  refine (sum_le_sum (g := fun _ => Real.exp (-v.tags-B-4)) ?_).trans ?_
  · intro a ha
    refine (sum_le_sum (g := fun _ => Real.exp (-v.cost a-v.tags-B-4)) ?_).trans ?_
    · intro j hj
      exact (hp j).trans (Real.exp_le_exp.mpr
        (by linarith only [v.pay a ha j (mem_filter.mp hj).1]))
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (v.count a ha k) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right v.heads (Real.exp_pos _).le).trans ?_
  have he : (8:ℝ) ≤ Real.exp 4 := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4
    rw [← Real.exp_nat_mul] at h'
    norm_num at h'
    exact le_trans (by norm_num) h'
  rw [← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

variable [Fintype K]

theorem solve (hd : 0 ≤ d) (hb : Real.exp (-B) ≤ 1/2)
    (hf : ∀ j, (r j).Fit d (Real.exp (-B))) :
    ∃ μ : Law (K → Bool), (∀ x, 0 < μ.mass x → ∀ j, (r j).keeps x) ∧
      Controls μ hd (Real.exp (-B)) := by
  have h := v.load (w := fun j => (r j).test.demand (valid hd))
    (fun _ => (toss K (valid hd)).P_nn _) (fun j => (r j).price hd (hf j))
  obtain ⟨μ,hs,hu⟩ := Test.solve (valid hd) univ (fun j => (r j).test)
    (Real.exp_pos _).le hb (fun j _ => ⟨(hf j).positive,(hf j).small⟩)
    (fun k => (h k).trans (by linarith only [Real.exp_pos (-B)]))
  exact ⟨μ,fun x hx j => ((r j).keep_iff _).mpr (hs x hx j (mem_univ _)),hu⟩

end Invoice
end
end Erdos1183.Near.Remote
