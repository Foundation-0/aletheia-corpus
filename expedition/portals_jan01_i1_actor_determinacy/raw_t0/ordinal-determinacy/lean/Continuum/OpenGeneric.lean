import Continuum.OpenDensity
namespace CanonicalContinuum.Parameters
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

def traceFilter (M P R I G : Z) := I.sep fun i =>
  ∃ X ∈ opens M P R, Numbered M X i ∧ ∃ p ∈ G, p ∈ X

namespace Basis
local notation "O" => opens M P R
local notation "R₀" => order M O I
local notation "F₀" => traceFilter M P R I G
variable (d₀ : Basis M N P R I)
include d₀

theorem hit (x : X ∈ O) (n : Numbered M X i) : i ∈ F₀ ↔ ∃ p ∈ G, p ∈ X := by
  rw [traceFilter,mem_sep]
  constructor
  · rintro ⟨_,_,_,f,p⟩
    obtain rfl := identifies d₀.ambient n f
    exact p
  exact fun h => ⟨(d₀.index.entries _).mpr ⟨_,x,n⟩,_,x,n,h⟩

theorem generic (g : Generic N P R G) : Generic (HOD M) I R₀ F₀ := by
  have m := d₀.ambient
  have t := d₀.index
  refine ⟨?_,fun _ h => (mem_sep.mp h).1,?_,?_,?_⟩
  · obtain ⟨p,h⟩ := g.nonempty
    have a := all_open (R := R) m d₀.points ⟨p,g.cond _ h⟩
    obtain ⟨i,_,n⟩ := d₀.indexed a
    exact ⟨i,(d₀.hit a n).mpr ⟨_,h,g.cond _ h⟩⟩
  · intro i h j _ e
    obtain ⟨X,x,Y,y,u,v,s⟩ := (order_iff t).mp e
    obtain ⟨_,p,k⟩ := (d₀.hit x u).mp h
    exact (d₀.hit y v).mpr ⟨_,p,s k⟩
  · intro i h j k
    obtain ⟨_,X,x,u,p,f,a⟩ := mem_sep.mp h
    obtain ⟨_,Y,y,v,q,z,c⟩ := mem_sep.mp k
    obtain ⟨r,l,e,o⟩ := g.directed _ f _ z
    have w := g.cond _ l
    have i₁ := ((open_iff m).mp x).2.1.2 _ a _ w e
    have i₂ := ((open_iff m).mp y).2.1.2 _ c _ w o
    have d := meet_open m x y i₁ i₂
    obtain ⟨s,_,n⟩ := d₀.indexed d
    exact ⟨s,(d₀.hit d n).mpr ⟨_,l,mem_inter.mpr ⟨i₁,i₂⟩⟩,
      (order_iff t).mpr ⟨_,d,_,x,n,u,fun _ v => (mem_inter.mp v).1⟩,
      (order_iff t).mpr ⟨_,d,_,y,n,v,fun _ v => (mem_inter.mp v).2⟩⟩
  intro D k d
  obtain ⟨a,h⟩ := d₀.dense k d
  obtain ⟨p,v,f⟩ := g.meet _ a h
  obtain ⟨_,i,y,X,x,u,q⟩ := gather_iff.mp f
  exact ⟨i,(d₀.hit x u).mpr ⟨_,v,q⟩,y⟩

end Basis

end
end CanonicalContinuum.Parameters
