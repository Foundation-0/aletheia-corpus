import Foundations.ResidualClub

/-! The collapse side of Berkeley Theorem 2.32. -/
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

theorem proper (d : Ground M κ) (h : LevyGeneric M κ H) (sm : SmallSets M κ (extension M H)) :
    Sealing.Proper (extension M H) (Double.quotient M κ H) (relation M κ H) := by
  intro t ht
  let P := Double.quotient M κ H
  let X := P ∪ residualOpens M κ H
  let A := rankIn M κ ∪ Subtower.opens M κ
  let B := ideals M κ ∪ tables M κ
  let U := X ∪ (A ∪ B)
  have v := d.collapse.zfc h d.model.2
  have i := d.collapse.ground h
  have b := d.residual_base h
  have p := b.order.conditions
  have x : X ∈ extension M H := v.1.un p (openSets_in v.1 p b.order.order)
  have a : A ∈ M := d.model.1.un d.cap (Subtower.opens_mem d.model.1 d.card.2.1.1)
  have l : B ∈ M := d.model.1.un (ideals_mem d) (tables_mem d)
  have u : U ∈ extension M H := v.1.un x (i (d.model.1.un a l))
  have xu : X ⊆ U := fun _ k => mem_union.mpr (.inl k)
  have au : A ⊆ U := fun _ k => mem_union.mpr (.inr (mem_union.mpr (.inl k)))
  have bu : B ⊆ U := fun _ k => mem_union.mpr (.inr (mem_union.mpr (.inr k)))
  obtain ⟨C,c,w⟩ := ready_club d h sm ht u (fun _ k => au (mem_union.mpr (.inl k)))
    (fun _ k => au (mem_union.mpr (.inr k))) (fun _ k => bu (mem_union.mpr (.inl k)))
    (fun _ k => bu (mem_union.mpr (.inr k)))
  obtain ⟨Y,y,j⟩ := club_project v x u xu c
  refine ⟨_,y,?_⟩
  intro z hz
  obtain ⟨o,k,rfl⟩ := j _ hz
  obtain ⟨q,m,n,f⟩ := w _ k
  refine mem_sep.mpr ⟨y.domain hz,_,m,n,?_⟩
  intro D e r
  obtain ⟨_,s,z,p',v'⟩ := f _ (mem_inter.mp e).1 r
  exact ⟨_,mem_inter.mpr ⟨s,mem_union.mpr (.inl z)⟩,z,p',v'⟩

theorem collapse_side (d : Ground M κ) (gen : Gen M κ g) (f : Second M κ g F) :
    Sealing.ProperExtension (extension M (⋃₀ F)) (extension (extension M g) F) := by
  obtain ⟨h,b,t,j,e,_⟩ := d.residual gen f
  exact ⟨_,_,_,_,b,t,proper d h (small_sets d gen f),j,e.symm⟩

theorem theorem232 (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (gen : Generic M (space M κ) (Tower.order M κ) g) :
    ∃ H, LevyGeneric M κ H ∧ ∃ W, Sealing.ProperExtension (extension M g) W ∧
      Sealing.ProperExtension (extension M H) W ∧ OldPlays (extension M g) W ∧
      OldPlays (extension M H) W ∧
      ∀ V, ModelsZF V → extension M g ⊆ V → H ∈ V → W ⊆ V := by
  let d : Ground M κ := ⟨m,cnt,unb,sk⟩
  have w := d.run gen
  obtain ⟨F,f,h,p⟩ := Partials.tower_side m cnt unb sk gen
  exact ⟨_,h,_,p,collapse_side d gen f,(Partials.total w cnt unb).old (Partials.base w) f,
    Partials.old_collapse w cnt unb f,fun _ => Partials.both w cnt f⟩

end
end UniversalDet.Foundations.Residual
