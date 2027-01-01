import Foundations.DoubleInduced

/-! Iterating generics produces a generic for the small-name presentation. -/
namespace UniversalDet.Foundations.Double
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

abbrev Second (M : Z) (κ : Ord) (g F : Z) := RevGen (extension M g) (Body M κ g) F
abbrev Both (M : Z) (κ : Ord) := Generic M (nodes M κ) (steps M κ)

def joined (M : Z) (κ : Ord) (g F : Z) :=
  filterPairs (nodes M κ) fun p τ => p ∈ g ∧ val g τ ∈ F

theorem join_iff :
    pair p τ ∈ joined M κ g F ↔ pair p τ ∈ nodes M κ ∧ p ∈ g ∧ val g τ ∈ F :=
  pair_filterPairs

theorem join_sub : joined M κ g F ⊆ nodes M κ := by
  unfold joined filterPairs; exact sep_subset

theorem join_mem (m : ModelsZF V) (hn : nodes M κ ∈ V) (hk : rankIn M κ ∈ V)
    (hg : g ∈ V) (hf : F ∈ V) : joined M κ g F ∈ V := by
  let K := rankIn M κ
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ p ∈ v (some 0), ∃ τ ∈ v (some 1), ∃ x ∈ v (some 2),
        v none = pair p τ ∧ pair τ x ∈ v (some 3)) := by firstOrder
  have e : joined M κ g F = (nodes M κ).sep fun z =>
      ∃ p ∈ g, ∃ τ ∈ K, ∃ x ∈ F, z = pair p τ ∧ pair τ x ∈ graphOn K (val g) := by
    ext z
    constructor
    · intro l
      obtain ⟨_,_,rfl⟩ := parts (join_sub l)
      obtain ⟨i,j,k⟩ := join_iff.mp l
      have t := (node.mp i).2.1
      exact mem_sep.mpr ⟨i,_,j,_,t,_,k,rfl,pair_graphOn.mpr ⟨t,rfl⟩⟩
    intro l
    obtain ⟨i,_,a,_,_,_,b,rfl,u⟩ := mem_sep.mp l
    exact join_iff.mpr ⟨i,a,(pair_graphOn.mp u).2 ▸ b⟩
  rw [e]
  exact c.sep m hn ![g,K,F,graphOn K (val g)] (by
    intro i; fin_cases i; exact hg; exact hk; exact hf; exact Seed.val_graph m hk hg)

namespace Ground
variable (d : Ground M κ)
include d

theorem joined_dir (gen : Gen M κ g) (f : Second M κ g F)
    (i : pair p τ ∈ joined M κ g F) (j : pair q σ ∈ joined M κ g F) :
    ∃ t ∈ joined M κ g F, relates (steps M κ) t (pair p τ) ∧
      relates (steps M κ) t (pair q σ) := by
  obtain ⟨a,b,c⟩ := join_iff.mp i
  obtain ⟨x,y,z⟩ := join_iff.mp j
  obtain ⟨H,h,u,v⟩ := together f c z
  obtain ⟨r,k,ν,l,rfl⟩ := d.represent gen (f.cond _ h)
  obtain ⟨s,hs,n,_⟩ := d.extend gen b a k l u
  obtain ⟨t,ht,o,_⟩ := d.extend gen y x k l v
  obtain ⟨w,hw,e,r⟩ := gen.directed _ hs _ ht
  obtain ⟨m,j⟩ := lower (d.base.left n) (gen.cond _ hw) e
  have i := (lower (d.base.left o) (gen.cond _ hw) r).2
  exact ⟨_,join_iff.mpr ⟨m,hw,h⟩,d.base.chain j n,d.base.chain i o⟩

theorem generic (gen : Gen M κ g) (f : Second M κ g F) : Both M κ (joined M κ g F) := by
  have w := d.run gen
  have b := Partials.base w
  refine ⟨?_,fun _ l => join_sub l,?_,?_,?_⟩
  · obtain ⟨H,h⟩ := f.nonempty
    obtain ⟨_,i,_,j,rfl⟩ := d.represent gen (f.cond _ h)
    exact ⟨_,join_iff.mpr ⟨j,i,h⟩⟩
  · intro x i y j l
    obtain ⟨_,_,rfl⟩ := parts (join_sub i)
    obtain ⟨_,_,rfl⟩ := parts j
    obtain ⟨a,c,h⟩ := join_iff.mp i
    obtain ⟨t,u⟩ := (step a j).mp l
    have k := gen.upward _ c _ (node.mp j).1 t
    exact join_iff.mpr ⟨j,k,up f h ((node.mp j).2.2 _ gen k) (u _ gen c)⟩
  · intro x i y j
    obtain ⟨_,_,rfl⟩ := parts (join_sub i)
    obtain ⟨_,_,rfl⟩ := parts (join_sub j)
    exact d.joined_dir gen f i j
  intro D hd l
  have j := openSets_iff.mpr ⟨hd,l⟩
  obtain ⟨H,h,k⟩ := revMeet b.model b.order.conditions f
    (induced_mem w (d.tower.ground gen hd)) sep_subset (fun _ t => d.induce gen j (f.cond _ t))
  obtain ⟨_,i,_,_,e,rfl⟩ := (mem_sep.mp k).2
  exact ⟨_,join_iff.mpr ⟨l.1 _ e,i,h⟩,e⟩

end Ground
end
end UniversalDet.Foundations.Double
