import Foundations.PartialsSamples

/-! The trace of a suitable sample on the tower height is a
proper limit initial segment. -/
namespace UniversalDet.Foundations.Partials
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion

theorem ordinal_in (m : ModelsZF M) (sk : SupercompactIn M κ) :
    κ.toZFSet ⊆ rankIn M κ := by
  intro x h
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  exact Magidor.ranked (m.trans _ sk.2.1.1 h) l

theorem cut (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (hu : U ∈ extension M g) (s : rankIn M κ ⊆ U) :
    HoldsClub (extension M g) U (fun a => Bounded M κ a ∧
      ∃ β < κ, Ordinal.omega0 < β ∧ IsSuccLimit β ∧ a ∩ κ.toZFSet = β.toZFSet) := by
  have m := w.model
  have sk := w.card
  have v := w.forcing.zfc w.gen m.2
  have e := ordinal_in m.1 sk
  have hk := w.forcing.ground w.gen sk.2.1.1
  have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr sk.1
  have c := points v hu hk (fun _ t => s (e t)) (sk.2.1.limit m.1 sk.1.le)
  apply ((down w hu s).and v hu ((contains_on v hu (s (e z))).and v hu c)).mono
  rintro a ha ⟨d,h,r⟩
  let B := a ∩ κ.toZFSet
  have o := isOrdinal_toZFSet κ
  have hB : B.IsOrdinal := by
    refine ⟨?_,fun {_ _ _} u v t => o.mem_trans' u v (mem_inter.mp t).2⟩
    intro x hx y hy
    obtain ⟨xa,xk⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨d _ xa (e xk) hy,o.mem_trans hy xk⟩
  have k := hB.toZFSet_rank_eq.symm
  have l : Ordinal.omega0 < B.rank :=
    Ordinal.toZFSet_mem_toZFSet_iff.mp (k ▸ (show omegaZ ∈ B from mem_inter.mpr ⟨h,z⟩))
  have u : B ∈ CountableIn (extension M g) B :=
    count_subset v.1 ha (v.1.intersection (countable_parts ha).1 hk)
      (fun _ t => (mem_inter.mp t).1) (fun _ t => t)
  have b := (Subtower.first_uncountable m cnt unb sk w.gen B.rank).mp
    (by rw [← k]; exact u)
  refine ⟨d,_,b,l,?_,k⟩
  rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨(bot_le.trans_lt l).ne',?_⟩
  intro α hα
  have x : α.toZFSet ∈ B := by rw [k]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
  obtain ⟨i,j⟩ := mem_inter.mp x
  obtain ⟨y,hy,yk,t⟩ := r _ i j
  have yb : y ∈ B.rank.toZFSet := by rw [← k]; exact mem_inter.mpr ⟨hy,yk⟩
  obtain ⟨γ,hγ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp yb
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mp t,hγ⟩

end
end UniversalDet.Foundations.Partials
