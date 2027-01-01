import Erdos1183.BarrierMerge
import Erdos1183.CleanJointState
/-! Price any number of disjoint tests with a common scale, by
one application of the final comparison on the joint support. -/
namespace Erdos1183.World.Barrier
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Tree.Compare.Clock Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {P : World} {S T H Y Z : Finset ℕ} {i J n l t m C g U Q : ℕ} {w : Bool}

def tagCost (i J a b : ℕ) : ℝ := Real.exp (1/(4*2^(32*i))*a) * (1/2:ℝ)^b *
    Real.exp (-mixedRate J*(a-b:ℕ))

theorem tag_add {a b c d : ℕ} (hb : b ≤ a) (hd : d ≤ c) :
    tagCost i J (a+c) (b+d) = tagCost i J a b * tagCost i J c d := by
  have h : a+c-(b+d) = (a-b)+(c-d) := by omega
  unfold tagCost
  rw [h,pow_add,Nat.cast_add,Nat.cast_add,mul_add,mul_add,Real.exp_add,Real.exp_add]
  ring

theorem tag_single (a : FixedMixed P S i) :
    tagCost i (epoch P.B i) a.Y.card a.Z.card ≤ a.price := by
  have h : (a.Y.card:ℝ) ≤ 2^(32*i) := by exact_mod_cast a.bound
  have hd : 1/(4*(2:ℝ)^(32*i))*a.Y.card ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h,Nat.cast_nonneg (α := ℝ) a.Y.card]
  have he : Real.exp (1/(4*2^(32*i))*a.Y.card) ≤ 2 := by
    rw [← inv_inv (Real.exp _),← Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [Real.add_one_le_exp (-(1/(4*2^(32*i))*a.Y.card)),hd]
  unfold tagCost FixedMixed.price
  gcongr

theorem tags (L : List (FixedMixed P S i))
    (h : L.Pairwise (fun a b => Apart (P.refined i) a.Y b.Y)) :
    tagCost i (epoch P.B i) (allSites FixedMixed.Y L).card (allSites FixedMixed.Z L).card ≤
      (L.map FixedMixed.price).prod := by
  induction L with
  | nil => simp [allSites,tagCost]
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    have hy := apart_disjoint (apart_next (f := FixedMixed.Y) ha (fun _ => Subset.rfl))
    have hz := apart_disjoint (apart_next (f := FixedMixed.Z) ha FixedMixed.nested)
    have hu : allSites FixedMixed.Z L ⊆ allSites FixedMixed.Y L := all_mono FixedMixed.nested
    rw [allSites,allSites,card_union_of_disjoint hy,card_union_of_disjoint hz,
      tag_add (card_le_card a.nested) (card_le_card hu),List.map_cons,List.prod_cons]
    exact mul_le_mul (tag_single _) (ih hl) (by unfold tagCost;positivity)
      (by unfold FixedMixed.price;positivity)

variable (z : P.State S C (t+1)) {X : z.sample → Finset ℕ} {E : Set z.sample}
    (hf : Solvent P.B) (hi : P.B < i) (ht : i < P.day (t+1))
    (he : ∀ a ∈ E, ∀ x ∈ X a, (z.read a).output P (P.day t) x = w)
include hf hi ht he

theorem pay_mixed (hm : 32*i ≤ horizon i + 1) : PayMixed z.law E X P S i := by
  intro L h
  let Y := allSites FixedMixed.Y L
  let Z := allSites FixedMixed.Z L
  have hw : Set.InjOn (P.phase.slow (epoch P.B i)) ↑Y :=
    all_unique h (fun _ => Subset.rfl) (fun _ _ e => Layout.w_plus e _ _) FixedMixed.full
  have hu : Set.InjOn (P.refined i) ↑Z :=
    all_unique h FixedMixed.nested (fun _ _ e => e) FixedMixed.fair
  have hs : Y ⊆ S := all_subset fun a _ => a.inside
  have hk : Z ⊆ Y := all_mono FixedMixed.nested
  refine le_trans ?_ ((Scan.joint_state z hf hi ht (w := fun _ => w) hs hk hu hw rfl hm).trans (tags L h))
  exact z.law.P_mono fun a ha x hx => he a ha.1 x (all_subset ha.2 hx)

end
end Erdos1183.World.Barrier
