import Erdos1183.CleanStage
import Erdos1183.CleanZRow

/-!
Passing from a per-letter load to an entire slab and normalizing the
passing histories of a variable product stage.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {ι τ Ω W : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [Fintype τ] [DecidableEq τ]
    {δ a t : ℝ}

def ZRow.stage (p : ∀ i, Law (κ i)) (r : τ → ZRow ι κ) : Stage τ ι κ :=
  ⟨p,fun j => (r j).scope,fun j => (r j).bad,fun j => (r j).reads_bad⟩

namespace Stage

variable {r : Stage τ ι κ} [DecidableEq W]

theorem lift_load {hits : τ → Finset W} {block : ι → Finset W}
    (hl : Load univ hits r.price t)
    (hc : ∀ j, ∀ k ∈ r.scope j, ∃ w ∈ hits j, w ∈ block k)
    (hs : ∀ k, t*(block k).card ≤ δ/4) :
    Load univ r.scope r.price (δ/4) := by
  intro k
  have hn : ∀ j ∈ univ, 0 ≤ r.price j := fun _ _ => (product r.law).P_nn _
  refine le_trans ?_ ((hl.touch hn (block k)).trans (hs k))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hn j (mem_univ _))
  intro j hj
  obtain ⟨w,hw,hb⟩ := hc j k (mem_filter.mp hj).2
  exact mem_sdiff.mpr ⟨mem_univ _,fun he =>
    disjoint_left.mp (mem_filter.mp he).2 hw hb⟩

variable [Fintype Ω] {μ : Law Ω} {S : Ω → Stage τ ι κ} {G : Set Ω}

def Result (μ : Law Ω) (S : Ω → Stage τ ι κ) (G : Set Ω) (δ a : ℝ)
    (ρ : Law (Ω × (∀ i, κ i))) :=
  (∀ x y, 0 < ρ.mass (x,y) → 0 < μ.mass x ∧ x ∈ G ∧
    0 < (product (S x).law).mass y ∧ ∀ j, y ∉ (S x).bad j) ∧
  (∀ (v : ℕ) (f : Ω × (∀ i, κ i) → ℝ), (∀ z, 0 ≤ f z) →
    (∀ x ∈ G, ∃ q : Finset ι, q.card ≤ v ∧ Reads q (fun y => f (x,y))) →
    a * ρ.E f ≤ Real.exp (δ*v) * μ.E (fun x => (product (S x).law).E (fun y => f (x,y))))

theorem extend (ha : 0 < a) (hm : a ≤ μ.P G) (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (h : ∀ x ∈ G, (S x).within δ) :
    ∃ ρ, Result μ S G δ a ρ := by
  have hk : ∃ T : Ω → Law (∀ i, κ i), ∀ x ∈ G, (S x).Supports δ (T x) := by
    refine Classical.axiomOfChoice (r := fun x (ν : Law (∀ i, κ i)) =>
      x ∈ G → (S x).Supports δ ν) ?_
    intro x
    by_cases hx : x ∈ G
    · obtain ⟨ν,hν⟩ := (S x).solve hs (h x hx)
      exact ⟨ν,fun _ => hν⟩
    · exact ⟨product (S x).law,fun he => (hx he).elim⟩
  obtain ⟨T,ht⟩ := hk
  have hp := ha.trans_le hm
  let ρ := (μ.cond hp).step T
  refine ⟨ρ,?_,?_⟩
  · intro x y he
    have hh := step_support he
    have hx := μ.cond_support hp hh.1
    exact ⟨conditional_old hp hh.1,hx,(ht x hx).1 y hh.2⟩
  · intro v f hn hr
    refine (mul_le_mul_of_nonneg_right hm (ρ.E_nn hn)).trans ?_
    unfold ρ
    rw [Law.E_step,Law.E_cond,mul_div_cancel₀ _ hp.ne',← Law.E_mul]
    apply μ.E_mono
    intro x
    by_cases hx : x ∈ G
    · rw [cut,ite_eq_left hx]
      obtain ⟨q,hq,hr⟩ := hr x hx
      refine ((ht x hx).2 q _ hr (fun y => hn (x,y))).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) hd))
        ((product (S x).law).E_nn (fun _ => hn _))
    · rw [cut,ite_eq_right hx]
      exact mul_nonneg (Real.exp_pos _).le ((product (S x).law).E_nn (fun _ => hn _))

end Stage
end
end Erdos1183.Near
