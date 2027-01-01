import Foundations.PovedaSeedSmall

/-! Record the values of ground rules at the direct image of U.
These records are partial single-valued graphs in the source rank. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def recorded (M A B F S i y : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, pair i a ∈ A ∧ pair y b ∈ B ∧ Tower.Link F a S b

theorem recorded_code (a b f s i y : ι) :
    Expressible (fun W v => recorded W (v a) (v b) (v f) (v s) (v i) (v y)) := by
  unfold recorded
  iterate 2 apply Expressible.bound
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Tower.link_code

namespace Focus
variable (w : Focus M κ η ζ)
include w

theorem forecast (hi : I ∈ rankIn M η) (hu : U ∈ rankIn M η)
    (hf : F ∈ rankIn M η) (hs : S ∈ rankIn M ζ)
    (u : UniqueValues (w.j F)) :
    ∃ L ∈ rankIn M η, UniqueValues L ∧
      ∀ i ∈ I, ∀ y ∈ U, Tower.Link (w.j F) (w.j i) S (w.j y) → pair i y ∈ L := by
  let A := graphOn I w.j
  let B := graphOn U w.j
  let L := filterPairs (prod I U) (recorded M A B (w.j F) S)
  have t : L ∈ M := by
    let k := fun i : Fin 4 => some (some (some i))
    apply Tower.table_mem w.m (w.m.product (low hi) (low hu)) ![A,B,w.j F,S] (by
      intro j; fin_cases j
      exact w.graph_in hi
      exact w.graph_in hu
      exact low (w.e.maps hf)
      exact low hs) _ _ (recorded_code (k 0) (k 1) (k 2) (k 3) (some none) none)
    exact fun _ _ _ _ _ _ => Iff.rfl
  have e (i y : Z) (a : pair i y ∈ L) : i ∈ I ∧ y ∈ U ∧ Tower.Link (w.j F) (w.j i) S (w.j y) := by
    obtain ⟨k,_,_,_,_,l,r,j⟩ := pair_filterPairs.mp a
    obtain ⟨x,z⟩ := pair_mem_prod.mp k
    rw [(pair_graphOn.mp l).2,(pair_graphOn.mp r).2] at j
    exact ⟨x,z,j⟩
  have sub : L ⊆ prod I U := by unfold L filterPairs; exact sep_subset
  refine ⟨_,Cross.subset_in (w.d.product hi hu) t sub,?_,?_⟩
  · intro i x y a b
    obtain ⟨_,k,l⟩ := e _ _ a
    obtain ⟨_,r,v⟩ := e _ _ b
    exact w.image.inj (w.d.trans _ hu k) (w.d.trans _ hu r) (u l v)
  intro i a y b l
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,_,low (w.e.maps (w.d.trans _ hi a)),
    _,low (w.e.maps (w.d.trans _ hu b)),pair_graphOn.mpr ⟨a,rfl⟩,pair_graphOn.mpr ⟨b,rfl⟩,l⟩

end Focus
end
end UniversalDet.Foundations.Poveda
