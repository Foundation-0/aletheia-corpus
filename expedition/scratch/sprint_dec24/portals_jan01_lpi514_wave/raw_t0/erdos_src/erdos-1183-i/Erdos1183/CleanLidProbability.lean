import Erdos1183.CleanLidOutput
import Erdos1183.CleanLidSingle
import Erdos1183.CleanLidTotal

/-!
The old account at day zero bounds every later supermask, with
a uniform multiplicative constant. A finite union over all later
days gives a double-exponential probability bound per site.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {n D U V x u i k : ℕ}
    {Ω : Type} [Fintype Ω] {R : Ω → Record} {μ : Law Ω}

def lateCost (k i : ℕ) : ℝ := 8*Real.exp 3 / 2^(2^(k*i)/2)

theorem current_fee (B D U V : ℕ) : World.Fees.balance B D U V ≤ 3 := by
  have hf : World.Fees.fund B ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_pow₀ (by norm_num))
  exact (World.Fees.total_le ..).trans (by linarith only [hf])

theorem one_mask (h : P.Ledger S (n+1) D U V R μ)
    (hx : x ∈ S) (he : epoch P.B u = u) (hu : P.B < u) (hv : u < V) :
    μ.P (maskEvent R x u) ≤ (Real.exp 3*2)*Zrate u := by
  obtain ⟨m⟩ := h 0 (Nat.zero_lt_succ n)
  have hh := one_model m hx (show P.day 0 ≤ u from hu) hv
  rw [he] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (current_fee ..))
    (mul_nonneg (by norm_num) (Zrate_pos _).le))

theorem one_late (h : P.Ledger S (n+1) D U V R μ)
    (hx : x ∈ S) (i k : ℕ) :
    μ.P {a | LateSite P k V i x (R a)} ≤ lateCost k i := by
  let F := (Ico (2^(k*i)) V).filter fun u => epoch P.B u = u
  refine (μ.union_bound F (maskEvent R x) ?_).trans ?_
  · rintro a ⟨u,he,hl,ht,hh⟩
    exact ⟨u,mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,ht⟩,he⟩,hh⟩
  have hh (u) (hu : u ∈ F) : μ.P (maskEvent R x u) ≤ (Real.exp 3*2)*Zrate u := by
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact one_mask h hx he (he ▸ epoch_gt P.B u) (mem_Ico.mp hu).2
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have hb : ∑ j ∈ F, Zrate j ≤ 4/2^(2^(k*i)/2) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => (Zrate_pos j).le)).trans
      (Zrate_total _ V)
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Real.exp 3*2)).trans_eq
    (by unfold lateCost; ring)

def affected (P : World) (k t i : ℕ) (T : Finset ℕ) (R : Ω → Record) :=
  {a | ∃ x ∈ T, LateSite P k t i x (R a)}

theorem late_set (h : P.Ledger S (n+1) D U V R μ)
    (ht : T ⊆ S) (i k : ℕ) :
    μ.P (affected P k V i T R) ≤ T.card * lateCost k i := by
  refine (μ.union_bound T (fun x => {a | LateSite P k V i x (R a)})
    (fun _ ha => ha)).trans ?_
  exact (sum_le_sum (fun x hx => one_late h (ht hx) i k)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

omit [Fintype Ω] in
theorem Touched.affected {r : Ray} {a : Ω} (h : Touched P k V r (R a))
    (hi : i ≤ r.i) (ht : ∀ j < r.n, r.point j ∈ T) : a ∈ affected P k V i T R := by
  obtain ⟨j,hj,u,he,hl,hu,hs⟩ := h
  exact ⟨r.point j,ht j hj,u,he,
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi)).trans hl,hu,hs⟩

end
end Erdos1183.World.Lid
