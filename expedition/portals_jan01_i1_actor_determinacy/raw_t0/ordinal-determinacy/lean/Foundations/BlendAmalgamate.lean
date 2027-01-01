import Foundations.BlendEncoder

/-! The code generated on the stronger condition belongs already
to the expanded smaller condition. It can therefore be read in the
expanded larger condition, where prediction recovers the output. -/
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

structure Rich (M : Z) (κ : Ord) (U Γ J L : Z) : Prop where
  prepared : Prepared M U Γ J L
  low_model : ModelsZF (rankIn M κ)
  sub : rankIn M κ ⊆ U
  suitable : Suitable M (rankIn M κ) U J L
  coding : ∃ D, Catalog M (rankIn M κ) U D ∧ Containers M (rankIn M κ) U Γ D ∧
    Encoders M (rankIn M κ) U Γ D ∧ Decodes M (rankIn M κ) U Γ D

theorem rich (m : ModelsZFC M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (c : Cuts M U J) (s : rankIn M κ ⊆ U) : ∃ Γ L, Rich M κ U Γ J L := by
  obtain ⟨W,ρ⟩ := room m c.levels.member
  obtain ⟨D,d⟩ := catalog m sk ρ.ground
  obtain ⟨L,h,l⟩ := suitable m sk unb c s
  have w := ρ.member
  have k := Magidor.cut m.1 sk
  have i := m.1.rank_mem sk.2.1.1
  obtain ⟨C,v,t⟩ := (ρ.prepare c h l.1).and m w ((ρ.containers i s d).and m w
    ((ρ.encoders i k.trans s d).and m w (ρ.decodes i d)))
  obtain ⟨a,p,r⟩ := v.cofinal _ (count_mono c.count ρ.sub)
  obtain ⟨q,b,e,j⟩ := t _ p
  exact ⟨_,_,q r,k,s,l,D,d,b,e,j⟩

def Chosen (M K U Γ J L Y σ : Z) :=
  σ ∈ M ∧ σ ⊆ U ∧ SmallSet M K σ ∧ Poveda.Segment K σ ∧ Y ⊆ σ ∧ Accurate Γ J L Y σ

theorem narrow (h : Chosen M K U Γ J L Y σ) (s : X ⊆ Y) : Chosen M K U Γ J L X σ :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun _ i => h.2.2.2.2.1 (s i),
    fun _ i _ j _ x => h.2.2.2.2.2 _ i _ j _ (s x)⟩

namespace Rich
variable (ρ : Rich M κ U Γ J L)
include ρ

theorem site : Site M κ U (conditions M U Γ) := ρ.prepared.basis.site ρ.sub

theorem choose (h : Y ∈ M) (s : Y ⊆ U) (k : SmallSet M (rankIn M κ) Y) :
    ∃ σ, Chosen M (rankIn M κ) U Γ J L Y σ :=
  ρ.suitable.2 _ ρ.prepared.basis.count _ h s k

theorem trace (h : Chosen M (rankIn M κ) U Γ J L Y σ)
    (i : X ∈ conditions M U Γ) (j : Y ∈ conditions M U Γ) (s : X ⊆ Y)
    (l : Z' ∈ conditions M U Γ) (r : EndExtends (rankIn M κ) (expand U Γ J X σ) Z') :
    ∀ x ∈ mix U Γ Y Z', x ∈ σ → x ∈ Y := by
  obtain ⟨D,d,b,e,o⟩ := ρ.coding
  obtain ⟨hs,sub,sm,_,ys,a⟩ := h
  have p := ρ.prepared
  have c := p.cuts
  have k := ρ.low_model
  have m := p.basis.model.1
  obtain ⟨i',_,ix⟩ := p.expanded i hs
  obtain ⟨j',iy,_⟩ := p.expanded j hs
  have sy : expand U Γ J X σ ⊆ expand U Γ J Y σ := mix_mono s (fun _ i => i)
  intro x hx q
  obtain ⟨xu,f,hf,y,hy,z,hz,w⟩ := mem_sep.mp hx
  obtain ⟨t,ht,xt,yt⟩ := c.cover _ xu _ (inside j hy)
  have u := ix (c.piece hs ht)
  have um := m.trans _ c.levels.member (inside i' u)
  have us := small_sub m k um (fun _ i => (mem_inter.mp i).1) sm
  obtain ⟨B,hb,E,he,v⟩ := d.exists_entry _ (inside i' u) us
  have bi := b _ i' _ u _ hb _ he v
  obtain ⟨C,cz,code⟩ := e _ l _ hf _ (r.1 _ u) _ hz
  obtain ⟨cb,g⟩ := code _ hb _ he v
  have ci := r.2 _ bi hb _ cz cb
  have out := decoded p.basis d k.trans v hb he (k.trans _ hb cb) o j' (sy u) (sy ci)
    (iy hy) g (fun _ i => sub (mem_inter.mp i).1) (mem_inter.mpr ⟨ys hy,yt⟩)
    (mem_inter.mpr ⟨q,xt⟩) hf w
  exact recover j p.reads a _ out q

end Rich
end
end UniversalDet.Foundations.Blend
