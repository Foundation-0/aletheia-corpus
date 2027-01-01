import Continuum.JoinOrder
namespace CanonicalContinuum.Composition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {v w : Z}
local notation "Z₁" => extension M G
local notation "F₀" => prod G H
local notation "C₀" => prod P K
local notation "K₂" => prod K K
local notation "R₀" => combined P R K T
local notation "V₀" => extension M (prod G H)
local notation "W₀" => extension (extension M G) H

structure Data (M P R G K S T : Z) : Prop where
  base : Base M P R
  generic : Generic M P R G
  carrier : K ∈ M
  table : T ∈ M
  lower : Down (prod K K) R T
  actual : S = readBits (prod K K) G T
  second : Base (extension M G) K S

namespace Data
variable (d : Data M P R G K S T)
include d

theorem order : Base M C₀ R₀ := join_base d.base d.carrier d.table

theorem column (a : i ∈ K) : col P K T i ∈ M :=
  col_mem d.base.model d.base.order.conditions d.carrier d.table a

theorem read (a : i ∈ K) : j ∈ readBits K G (col P K T i) ↔ relates S j i := by
  rw [d.actual]
  exact col_read d.generic a

theorem stronger (a : p ∈ G) (h : relates R₀ (pair p i) (pair q j)) : relates S i j := by
  obtain ⟨_,u,v,l⟩ := (combined_iff d.base).mp h
  exact (d.read v).mp (l.subset d.base d.generic a d.carrier (d.column v)
    (col_down d.base d.lower u) ((d.read u).mpr (d.second.reflexive u)))

theorem reflects (h : relates S i j) :
    ∃ p ∈ G, Covers P R K (col P K T i) (col P K T j) p := by
  have b := d.second
  have u := b.left h
  have v := b.right h
  apply refine_of_subset d.base d.generic d.carrier (d.column u) (d.column v)
    (col_down d.base d.lower v)
  exact fun _ t => (d.read v).mpr (b.chain ((d.read u).mp t) h)

theorem upward (g : Generic Z₁ K S H) (h : x ∈ F₀) (l : relates R₀ x y) : y ∈ F₀ := by
  obtain ⟨p,a,i,v,rfl⟩ := mem_prod.mp h
  obtain ⟨q,b,j,u,rfl⟩ := mem_prod.mp (d.order.right l)
  exact pair_mem_prod.mpr ⟨d.generic.upward _ a _ b ((combined_iff d.base).mp l).1,
    g.upward _ v _ u (d.stronger a l)⟩

theorem directed (g : Generic Z₁ K S H) (h : x ∈ F₀) (l : y ∈ F₀) :
    ∃ z ∈ F₀, relates R₀ z x ∧ relates R₀ z y := by
  obtain ⟨p,a,i,v,rfl⟩ := mem_prod.mp h
  obtain ⟨q,b,j,u,rfl⟩ := mem_prod.mp l
  obtain ⟨k,t,e,f⟩ := g.directed _ v _ u
  obtain ⟨r,c,m⟩ := d.reflects e
  obtain ⟨s,z,n⟩ := d.reflects f
  have o := d.generic
  obtain ⟨_,j₁,d₁,d₂⟩ := o.directed _ a _ b
  obtain ⟨_,j₂,d₃,d₄⟩ := o.directed _ c _ z
  obtain ⟨_,j₃,d₅,d₆⟩ := o.directed _ j₁ _ j₂
  have w := d.base
  exact ⟨_,pair_mem_prod.mpr ⟨j₃,t⟩,(combined_iff w).mpr
      ⟨w.chain d₅ d₁,g.cond _ t,g.cond _ v,m.mono w (w.chain d₆ d₃)⟩,
    (combined_iff w).mpr ⟨w.chain d₅ d₂,g.cond _ t,g.cond _ u,n.mono w (w.chain d₆ d₄)⟩⟩

end Data

end
end CanonicalContinuum.Composition
