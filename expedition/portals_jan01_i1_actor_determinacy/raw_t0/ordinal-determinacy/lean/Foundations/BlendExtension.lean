import Foundations.BlendSize

/-! The first extension property of Berkeley 2.20, uniformly for all
conditions inside one prescribed small set. -/
namespace UniversalDet.Foundations.Blend
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}

def Suitable (M K U J L : Z) :=
  UniqueValues L ∧ ∀ Γ ∈ CountableIn M (ops M U), ∀ Y ∈ M, Y ⊆ U → SmallSet M K Y →
    ∃ σ ∈ M, σ ⊆ U ∧ SmallSet M K σ ∧ Poveda.Segment K σ ∧ Y ⊆ σ ∧ Accurate Γ J L Y σ

theorem suitable (m' : ModelsZFC M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (c : Cuts M U J) (s : rankIn M κ ⊆ U) : ∃ L ∈ M, Suitable M (rankIn M κ) U J L := by
  have m := m'.1
  obtain ⟨F,hf,u,e⟩ := entries m c
  have hu := c.levels.member
  have hj := (countable_parts c.count).1
  have ho := book_mem m (m.product hu hu) hu
  obtain ⟨L,hL,p,q⟩ := prediction m sk unb hu s (m.product (m.product ho hj) hu) hf u
  refine ⟨_,hL,p,?_⟩
  intro Γ r Y hy sy ty
  have k := Magidor.cut m sk
  have v := product_count m' r (count_subset m c.count hj (fun _ i => i) (fun _ i => i : J ⊆ J))
  have w := small_prod m k (countable_parts v).1 hy (small_count m k v) ty
  obtain ⟨σ,h,a,b,d,i,j⟩ := q _ (m.product (countable_parts v).1 hy) (by
    intro z hz
    obtain ⟨_,l,_,t,rfl⟩ := mem_prod.mp hz
    exact pair_mem_prod.mpr ⟨(countable_parts v).2 l,sy t⟩) w _ hy (fun _ l => sy l) ty
  have sub : σ ⊆ U := fun _ l => a _ l
  refine ⟨_,h,sub,b,d,fun _ l => i _ l,?_⟩
  intro f g t l x b' z n o
  exact j _ (pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨g,l⟩,b'⟩) _ n
    (e _ ((countable_parts r).2 g) _ l _ (sy b') _ h sub _ (sub n) o)

structure Prepared (M U Γ J L : Z) : Prop where
  basis : Basis M U Γ
  cuts : Cuts M U J
  restricts : Restricts U J Γ
  reads : Reads U Γ J L

theorem Room.prepare (ρ : Room M U W) (c : Cuts M U J) (hl : L ∈ M) (u : UniqueValues L) :
    HoldsClub M W (fun a => J ⊆ a → Prepared M U (a ∩ ops M U) J L) := by
  have m := ρ.model
  have w := ρ.member
  apply (ρ.algebra.and m w ((ρ.initial c.levels).and m w
    ((ρ.restricts c).and m w (ρ.reads c hl u)))).mono
  rintro a h ⟨g,i,l,r⟩ s
  exact ⟨⟨m,c.levels,trace_count m.1 h ρ.ops_mem,g,i⟩,c,l s,r s⟩

def expand (U Γ J X σ : Z) := mix U Γ X (pieces U J σ)

theorem Prepared.expanded (ρ : Prepared M U Γ J L) (h : X ∈ conditions M U Γ) (i : σ ∈ M) :
    expand U Γ J X σ ∈ conditions M U Γ ∧ X ⊆ expand U Γ J X σ ∧
    pieces U J σ ⊆ expand U Γ J X σ :=
  ρ.basis.add h (ρ.cuts.pieces_count ρ.basis.model.1 i) (ρ.cuts.pieces_nonempty i)
    (ρ.cuts.pack ρ.restricts i)

theorem Prepared.extend (ρ : Prepared M U Γ J L) (h : X ∈ conditions M U Γ)
    (i : σ ∈ M) (k : Poveda.Segment K σ) (s : X ⊆ σ) (a : Accurate Γ J L X σ) :
    EndExtends K X (expand U Γ J X σ) :=
  ⟨fun _ b => (ρ.expanded h i).2.1 b,fun _ x d _ y e =>
    recover h ρ.reads a _ y (k _ (s x) d _ e)⟩

end
end UniversalDet.Foundations.Blend
