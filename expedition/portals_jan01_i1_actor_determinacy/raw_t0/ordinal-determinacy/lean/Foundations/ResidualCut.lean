import Foundations.ResidualRanks

/-! On a club, the intersection with the ground cut is itself
a full ground rank slice of limit height. -/
namespace UniversalDet.Foundations.Residual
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
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

theorem bounds_club (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : rankIn M κ ⊆ U) :
    HoldsClub V U (fun a => ∀ x ∈ a, x ∈ rankIn M κ →
      ∃ α < κ, α.toZFSet ∈ a ∧ x ∈ rankIn M α) := by
  let T : Rule3 (Fin 3) := fun _ r x _ z =>
    x ∈ r 0 → z ∈ r 1 ∧ ∃ X ∈ r 0, pair z X ∈ r 2 ∧ x ∈ X
  have c : Described3 T := by intro β r x y z; unfold T; firstOrder
  have h : InModel V ![rankIn M κ,κ.toZFSet,slices M κ] := by
    intro j; fin_cases j; exact i d.cap; exact i d.card.2.1.1; exact i (slices_mem d)
  have k := answer_club v hu c h (by
    intro x hx _ _
    by_cases e : x ∈ rankIn M κ
    · have l := (d.card.2.1.limit d.model.1 d.card.1.le).succ_lt (rankIn_iff.mp e).2
      have o := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
      have a := d.model.1.rank_mem (d.model.1.trans _ d.card.2.1.1 o)
      exact ⟨_,s (Partials.ordinal_in d.model.1 d.card o),fun _ =>
        ⟨o,_,rankIn_iff.mpr ⟨a,(rankIn_le _ _).trans_lt l⟩,(slice d l).mpr rfl,
          rankIn_iff.mpr ⟨Preserve.low e,lt_succ _⟩⟩⟩
    exact ⟨_,hx,fun a => (e a).elim⟩)
  apply k.mono
  intro a _ w x j e
  obtain ⟨z,l,t⟩ := w _ j _ j
  obtain ⟨r,_,_,u,y⟩ := t e
  obtain ⟨α,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp r
  exact ⟨_,b,l,(slice d b).mp u ▸ y⟩

theorem ordinal_cut (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (sm : SmallSets M κ V) (hu : U ∈ V) (s : rankIn M κ ⊆ U) :
    HoldsClub V U (fun a => Partials.Bounded M κ a ∧
      ∃ β < κ, Ordinal.omega0 < β ∧ IsSuccLimit β ∧ a ∩ κ.toZFSet = β.toZFSet) := by
  have e := Partials.ordinal_in d.model.1 d.card
  have hk := i d.card.2.1.1
  have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr d.card.1
  have c := Partials.points v hu hk (fun _ t => s (e t)) (d.card.2.1.limit d.model.1 d.card.1.le)
  have f : HoldsClub V U (Partials.Bounded M κ) := by
    apply (Partials.closed_down v hu).mono
    intro a _ w x hx t
    exact w _ hx (count_mono (sm.1 _ t) (fun _ y => s ((Magidor.cut d.model.1 d.card).trans _ t y)))
  apply (f.and v hu ((contains_on v hu (s (e z))).and v hu c)).mono
  rintro a ha ⟨k,h,r⟩
  let B := a ∩ κ.toZFSet
  have o := isOrdinal_toZFSet κ
  have hB : B.IsOrdinal := by
    refine ⟨?_,fun {_ _ _} u v t => o.mem_trans' u v (mem_inter.mp t).2⟩
    intro x hx y hy
    obtain ⟨xa,xk⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨k _ xa (e xk) hy,o.mem_trans hy xk⟩
  have j := hB.toZFSet_rank_eq.symm
  have l : Ordinal.omega0 < B.rank :=
    Ordinal.toZFSet_mem_toZFSet_iff.mp (j ▸ (show omegaZ ∈ B from mem_inter.mpr ⟨h,z⟩))
  have b : B.rank < κ := by
    by_contra! t
    have u : κ.toZFSet ⊆ B := by rw [j]; exact Limit.Packing.sub t
    exact sm.2 (count_subset v.1 ha hk (fun _ a => (mem_inter.mp (u a)).1) (fun _ a => a))
  refine ⟨k,_,b,l,?_,j⟩
  rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  refine ⟨(bot_le.trans_lt l).ne',?_⟩
  intro α hα
  have x : α.toZFSet ∈ B := by rw [j]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
  obtain ⟨y,hy,yk,t⟩ := r _ (mem_inter.mp x).1 (mem_inter.mp x).2
  have yb : y ∈ B.rank.toZFSet := by rw [← j]; exact mem_inter.mpr ⟨hy,yk⟩
  obtain ⟨γ,hγ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp yb
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mp t,hγ⟩

theorem rank_cut (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (sm : SmallSets M κ V) (hu : U ∈ V) (s : rankIn M κ ⊆ U) :
    HoldsClub V U (fun a => ∃ β < κ, Ordinal.omega0 < β ∧ IsSuccLimit β ∧
      a ∩ rankIn M κ = rankIn M β) := by
  apply ((ordinal_cut d v i sm hu s).and v hu
    ((bounds_club d v i hu s).and v hu (slices_club d v i hu s))).mono
  rintro a _ ⟨⟨k,β,l,r,t,e⟩,u,w⟩
  refine ⟨_,l,r,t,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨y,z⟩ := mem_inter.mp h
    obtain ⟨α,b,m,n⟩ := u _ y z
    have j : α.toZFSet ∈ β.toZFSet := by
      rw [← e]
      exact mem_inter.mpr ⟨m,Ordinal.toZFSet_mem_toZFSet_iff.mpr b⟩
    exact rankIn_iff.mpr ⟨Preserve.low z,(rankIn_iff.mp n).2.trans (Ordinal.toZFSet_mem_toZFSet_iff.mp j)⟩
  intro h
  obtain ⟨y,z⟩ := rankIn_iff.mp h
  have b := t.succ_lt z
  have j : (Order.succ x.rank).toZFSet ∈ a ∩ κ.toZFSet := by
    rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr b
  have o := d.model.1.rank_mem (d.model.1.trans _ d.card.2.1.1 (mem_inter.mp j).2)
  have f := rankIn_iff.mpr ⟨o,(rankIn_le _ _).trans_lt (b.trans l)⟩
  exact mem_inter.mpr ⟨k _ (w _ (b.trans l) (mem_inter.mp j).1) f
    (rankIn_iff.mpr ⟨y,lt_succ _⟩),rankIn_iff.mpr ⟨y,z.trans l⟩⟩

end
end UniversalDet.Foundations.Residual
