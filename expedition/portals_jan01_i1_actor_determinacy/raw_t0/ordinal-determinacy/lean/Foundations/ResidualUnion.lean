import Foundations.ResidualWalk

/-! Take the union at the common height while retaining every hit. -/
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

namespace Session
variable (w : Session M κ β F g)
include w

theorem collect (h : H ∈ block M κ (rankIn M β) g) :
    ∃ J ∈ extension M g, LevyGeneric M β J ∧ H ⊆ J ∧
    ∀ D ∈ family M κ F (rankIn M β), D ∈ Double.requests M κ →
      ∃ p ∈ g, ∃ τ, pair p τ ∈ D ∩ rankIn M β ∧ val g τ ⊆ J := by
  let d := w.ground
  let V := extension M g
  let S := rankIn M β
  let A := block M κ S g
  let B := Partials.cone A A H
  let E := traces M κ F S
  let D := Partials.needs M β
  have r := d.run w.gen
  have m := d.model.1
  have v := d.tower.zfc w.gen d.model.2
  have i := d.tower.ground w.gen
  have k := w.cut.1
  have a := block_mem d w.gen (Preserve.low k)
  have b : B ∈ V := Partials.cone_mem v.1 a a h
  have z : H ∈ B := mem_sep.mpr ⟨mem_inter.mpr ⟨h,h⟩,fun _ y => y⟩
  have y := small_levy m d.card w.low
  have u : D ∈ rankIn M κ := rankIn_iff.mpr
    ⟨openSets_in m (Preserve.low y) (reverse_order m (Preserve.low y)).order,
      Persist.rank_dense _ _ (d.card.2.1.limit m d.card.1.le) (rankIn_iff.mp y).2⟩
  have l (X) (j : X ∈ rankIn M κ) : X ∈ CountableIn V X :=
    count_of_lists v.1 (i (Preserve.low j)) (fun _ y => y) (Subtower.count_below r j)
  have e : E ∈ CountableIn V E := l _ (traces_small d w.selector k)
  obtain ⟨f,hf,o,q⟩ := walk v (d.tower.generic_mem w.gen) (i d.cap) b ⟨_,z⟩ e (l _ u)
    ⟨_,Persist.dense_self (revBase m (Preserve.low y))⟩ (by
      intro G j Y _
      obtain ⟨p,t⟩ := mem_sep.mp j
      obtain ⟨J,x,s,c⟩ := w.advance (mem_inter.mp p).1 Y
      exact ⟨_,mem_sep.mpr ⟨mem_inter.mpr ⟨x,x⟩,fun _ h' => s (t h')⟩,s,c⟩)
  let L := values omegaZ B (playZ f)
  have j (n) : (f n).val ∈ L :=
    mem_sep.mpr ⟨(f n).property,_,natZ_in_omega n,(at_nat f n).mpr rfl⟩
  have at_index {G} (hG : G ∈ L) : ∃ n, G = (f n).val := by
    obtain ⟨i,hi,t⟩ := (mem_sep.mp hG).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨n,((at_nat f n).mp t).symm⟩
  have f' : LevyGeneric M β (⋃₀ L) := by
    apply Partials.collected m (Limit.Packing.low m d.card.2.1.1 w.low)
    · intro G hG
      have x := (mem_inter.mp (mem_sep.mp (mem_sep.mp hG).1).1).1
      obtain ⟨α,l,t⟩ := short d w.limit x
      exact ⟨_,l.le,t⟩
    · intro G hG K hK
      obtain ⟨i,rfl⟩ := at_index hG
      obtain ⟨n,rfl⟩ := at_index hK
      exact ⟨_,j (max i n),chain_mono o (le_max_left _ _),chain_mono o (le_max_right _ _)⟩
    intro Y hY
    obtain ⟨n,t⟩ := q _ (mem_union.mpr (.inr hY))
    exact ⟨_,j n,t.2 hY⟩
  refine ⟨_,v.1.union _ (values_mem v.1 v.1.omega_mem b hf),f',
    fun _ y => mem_sUnion.mpr ⟨_,j 0,(mem_sep.mp (f 0).property).2 y⟩,?_⟩
  intro Y hy t
  have p := (traces_iff d (Preserve.low k)).mpr ⟨_,hy,t,rfl⟩
  obtain ⟨n,c⟩ := q _ (mem_union.mpr (.inl p))
  obtain ⟨_,x,_,_,u,eq⟩ := c.1 p
  exact ⟨_,x,_,u,fun _ l => mem_sUnion.mpr ⟨_,j n,eq.symm ▸ l⟩⟩

end Session
end
end UniversalDet.Foundations.Residual
