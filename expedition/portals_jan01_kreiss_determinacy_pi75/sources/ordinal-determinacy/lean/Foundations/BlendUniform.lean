import Foundations.BlendAmalgamate

/-! Uniform form of the two consequences of Berkeley Lemma 2.20.
One choice works for all pairs contained in a given small set. -/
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

def Bridges (K P Y A : Z) :=
  ∀ Z' ∈ P, EndExtends K A Z' → ∃ B ∈ P, EndExtends K Y B ∧ ∀ z ∈ Z', z ∈ B

def Amalgamates (K P : Z) :=
  ∀ X ∈ P, ∀ Y ∈ P, (∀ x ∈ X, x ∈ Y) → ∃ A ∈ P, EndExtends K X A ∧ Bridges K P Y A

theorem amalgamates_code (k p : ι) :
    Expressible (fun _ v => Amalgamates (v k) (v p)) := by
  unfold Amalgamates Bridges EndExtends
  firstOrder

namespace Rich
variable (ρ : Rich M κ U Γ J L)
include ρ

theorem uniform (i : T ∈ M) (s : T ⊆ U) (k : SmallSet M (rankIn M κ) T) :
    ∃ σ ∈ M, σ ⊆ U ∧ SmallSet M (rankIn M κ) σ ∧ T ⊆ σ ∧
      ∀ X ∈ conditions M U Γ, ∀ Y ∈ conditions M U Γ, X ⊆ Y → Y ⊆ T →
        expand U Γ J X σ ∈ conditions M U Γ ∧
        EndExtends (rankIn M κ) X (expand U Γ J X σ) ∧
        Bridges (rankIn M κ) (conditions M U Γ) Y (expand U Γ J X σ) := by
  obtain ⟨σ,q⟩ := ρ.choose i s k
  refine ⟨_,q.1,q.2.1,q.2.2.1,q.2.2.2.2.1,?_⟩
  intro X x Y y l t
  have u := narrow q t
  have v := narrow u l
  have p := ρ.prepared
  refine ⟨(p.expanded x q.1).1,p.extend x q.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2,?_⟩
  intro Z' z r
  obtain ⟨a,b,c⟩ := p.basis.join y z
  refine ⟨_,a,⟨fun _ h => b h,?_⟩,fun _ h => c h⟩
  intro A j d w h e
  exact ρ.trace u x y l z r _ h (u.2.2.2.1 _ (u.2.2.2.2.1 j) d _ e)

theorem amalgamates : Amalgamates (rankIn M κ) (conditions M U Γ) := by
  intro X x Y y s
  have c := (parts y).1
  obtain ⟨_,_,_,_,_,q⟩ := ρ.uniform (countable_parts c).1 (inside y)
    (small_count ρ.prepared.basis.model.1 ρ.low_model c)
  exact ⟨_,q _ x _ y (fun _ i => s _ i) (fun _ i => i)⟩

end Rich

theorem above (m : ModelsZFC M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hx : X ∈ M) : ∃ U, U.IsTransitive ∧ X ∈ U ∧ ∃ Γ J L, Rich M κ U Γ J L := by
  obtain ⟨δ,l,sc⟩ := unb _ (m.1.rankOrdinal (m.1.pair _ sk.2.1.1 _ hx))
  have h := (rank_lt_of_mem (mem_pair.mpr (.inl rfl))).trans l
  rw [Ordinal.rank_toZFSet] at h
  have x := rankIn_iff.mpr ⟨hx,(rank_lt_of_mem (mem_pair.mpr (.inr rfl))).trans l⟩
  have k := rankIn_iff.mpr ⟨m.1.rank_mem sk.2.1.1,(rankIn_le _ _).trans_lt h⟩
  obtain ⟨_,hb,t,i,j⟩ := (Magidor.cut m.1 sc).bound x k
  obtain ⟨U,_,v,s,J,c⟩ := cuts_above m sc hb t (t _ j (Magidor.cut m.1 sk).empty)
  obtain ⟨Γ,L,q⟩ := rich m sk unb c (fun _ w => s (t _ j w))
  exact ⟨_,v,s i,Γ,J,L,q⟩

theorem lemma220 (m : ModelsZFC M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hx : X ∈ M) :
    ∃ U, U.IsTransitive ∧ X ∈ U ∧ ∃ P, Site M κ U P ∧ Amalgamates (rankIn M κ) P := by
  obtain ⟨_,t,i,_,_,_,r⟩ := above m sk unb hx
  exact ⟨_,t,i,_,r.site,r.amalgamates⟩

end
end UniversalDet.Foundations.Blend
