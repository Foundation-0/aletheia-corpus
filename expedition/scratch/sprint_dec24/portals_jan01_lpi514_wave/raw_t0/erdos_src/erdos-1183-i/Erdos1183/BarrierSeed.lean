import Erdos1183.BarrierMerge
import Erdos1183.CleanJointState
/-! Price all seed requests by their combined cardinality. -/
namespace Erdos1183.World.Barrier
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Tree.Compare.Clock Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {P : World} {S T H Y Z : Finset ℕ} {i J n l t m C g U Q : ℕ} {w : Bool}

theorem seeds (L : List (FixedSeed P S i))
    (h : L.Pairwise (fun a b => Apart (P.refined i) a.Y b.Y)) :
    (L.map FixedSeed.price).prod =
      Real.exp (-(finalRate (budget i) i/8)*(allSites FixedSeed.Y L).card) := by
  induction L with
  | nil => simp [allSites]
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    have hy := apart_disjoint (apart_next (f := FixedSeed.Y) ha (fun _ => Subset.rfl))
    rw [allSites,card_union_of_disjoint hy,Nat.cast_add,mul_add,Real.exp_add,
      List.map_cons,List.prod_cons,ih hl]
    rfl

theorem final_margin (hh : P.B < J) :
    1/(4*2^J) + -mixedRate J ≤ -(finalRate (budget J) J/8) := by
  have hv := (P.ready _ hh).scale J le_rfl (2^J)
    (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide))
  have h₀ : (1:ℝ) ≤ budget J * (J:ℝ)^8 :=
    (le_trans (by linarith only [hv.one]) hv.mass).trans
      (le_mul_of_one_le_right hv.pos.le (one_le_pow₀ hv.one))
  unfold mixedRate finalRate
  field_simp
  linarith only [h₀]

variable (z : P.State S C (t+1)) {X : z.sample → Finset ℕ} {E : Set z.sample}
    (hf : Solvent P.B) (hi : P.B < i) (ht : i < P.day (t+1))
    (he : ∀ a ∈ E, ∀ x ∈ X a, (z.read a).output P (P.day t) x = w)
include hf hi ht he

theorem pay_seed (hj : epoch P.B i = i) : PaySeed z.law E X P S i := by
  intro L h
  rw [seeds L h]
  let Y := allSites FixedSeed.Y L
  have hw : Set.InjOn (P.phase.slow i) ↑Y :=
    all_unique h (fun _ => Subset.rfl) (fun _ _ e => Layout.w_plus e _ _) FixedSeed.full
  have hs : Y ⊆ S := all_subset fun a _ => a.inside
  have hh := Scan.joint_state z hf hi ht (w := fun _ => w) hs (empty_subset _)
    (by simp) hw hj.symm ((horizon_ge i).trans (Nat.le_succ _))
  simp only [card_empty,pow_zero,mul_one,tsub_zero,← Real.exp_add,← add_mul] at hh
  refine le_trans ?_ (hh.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (final_margin hi) (Nat.cast_nonneg _))))
  exact z.law.P_mono fun a ha x hx => he a ha.1 x (all_subset ha.2 hx)

end
end Erdos1183.World.Barrier
