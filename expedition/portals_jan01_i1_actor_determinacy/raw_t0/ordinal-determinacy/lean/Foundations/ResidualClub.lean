import Foundations.ResidualTables

/-! Combine the closure requirements before projecting to the
quotient conditions and their dense open sets. -/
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

theorem grant_club (d : Ground M κ) (f : Selector M κ F)
    (h : LevyGeneric M κ H) (sm : SmallSets M κ (extension M H)) (ht : t ∈ Double.quotient M κ H)
    (hu : U ∈ extension M H) (s : rankIn M κ ⊆ U) (e : Subtower.opens M κ ⊆ U)
    (l : ideals M κ ⊆ U) :
    HoldsClub (extension M H) U (fun a =>
      ∃ q ∈ Double.quotient M κ H, relates (relation M κ H) q t ∧
        ∀ D ∈ a, D ∈ Double.requests M κ →
          ∃ r ∈ a, r ∈ D ∧ relates (relation M κ H) q r) := by
  have v := d.collapse.zfc h d.model.2
  have i := d.collapse.ground h
  have c := (rank_cut d v i sm hu s).and v hu ((family_club d f v i hu s e).and v hu
    ((marked_club d v i hu l).and v hu (refines_club d h ht hu s)))
  apply c.mono
  rintro a _ ⟨⟨β,k,b,z,r⟩,u,m,y⟩
  rw [r] at u y
  have j := u (pairs d.model.1 z)
  have incl : rankIn M β ⊆ a := fun _ x => (mem_inter.mp (r ▸ x : _ ∈ a ∩ rankIn M κ)).1
  have w : Prepared M κ β F := by
    refine ⟨d,f,k,b,z,?_⟩
    intro x hx
    have p := levy_mono k.le hx
    exact j _ (m _ (incl (beta_column d k b z hx)) p) (marked_ideal d p)
  obtain ⟨q,a',o,g⟩ := w.transfer h (quotient_sub ht)
    (fun _ x p => y _ (incl (beta_column d k b z p)) x)
  refine ⟨_,a',o,?_⟩
  intro D x p
  obtain ⟨_,i,l⟩ := g _ (mem_inter.mpr ⟨j _ x (request_ideal p),p⟩)
  exact ⟨_,incl i,l⟩

theorem ready_club (d : Ground M κ) (h : LevyGeneric M κ H) (sm : SmallSets M κ (extension M H))
    (ht : t ∈ Double.quotient M κ H) (hu : U ∈ extension M H)
    (s : rankIn M κ ⊆ U) (e : Subtower.opens M κ ⊆ U) (l : ideals M κ ⊆ U)
    (b : tables M κ ⊆ U) :
    HoldsClub (extension M H) U (Sealing.Ready (Double.quotient M κ H) (relation M κ H)
      (residualOpens M κ H) t) := by
  have v := d.collapse.zfc h d.model.2
  have i := d.collapse.ground h
  obtain ⟨F,f⟩ := selector d
  have c := (grant_club d f h sm ht hu s e l).and v hu ((names_club d h hu b).and v hu
    ((lifts_club d v i hu l).and v hu (witness_club d v i hu s)))
  apply c.mono
  rintro a _ ⟨⟨q,k,u,w⟩,n,j,y⟩
  refine ⟨_,k,u,?_⟩
  intro D x hd
  obtain ⟨T,z,p,m⟩ := n _ x hd
  obtain ⟨r,a',o,v'⟩ := w _ (j _ z p) (d.lift_open (mem_inter.mp p).2)
  obtain ⟨_,t',i',q'⟩ := lookup d h hd m v' o (S := a)
    (fun _ h r => let ⟨_,j,k⟩ := y _ z _ h r; ⟨_,(mem_inter.mp j).1,k⟩) a'
  exact ⟨_,t',(openSets_iff.mp hd).2.1 _ i',i',q'⟩

end
end UniversalDet.Foundations.Residual
