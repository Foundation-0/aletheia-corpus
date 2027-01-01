import Continuum.LowCollision
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
variable {o : Omega.Big M ε} {r₀ : PowerBound M ε}
local notation "C₀" => ε.toZFSet

include w

theorem too_many (s : Sequence M P₀ E₀ F Γ H) (f : H ∈ M) (a : p ∈ P₀)
    (v : ∀ i ∈ Γ, ∃ t ∈ p, Interval M Γ E₀ H t i) : False := by
  have m := w.model
  obtain ⟨g,_,_,c⟩ := member.mp a
  let T := filterPairs (prod p Γ) (Interval M Γ E₀ H)
  have t : T ∈ M := Long.filter_in m (m.product g w.row)
    (interval_code (some (some (some 0))) (some (some (some 1)))
      (some (some (some 2))) (some none) none)
    (i := ![Γ,E₀,H]) (by intro i; fin_cases i; exact w.row; exact w.height; exact f)
    (fun _ _ _ => Iff.rfl)
  have z : UniqueValues T := by
    intro x i j l r
    obtain ⟨e,h⟩ := pair_filterPairs.mp l
    obtain ⟨u,k⟩ := pair_filterPairs.mp r
    have d := (pair_mem_prod.mp e).2
    have b := (pair_mem_prod.mp u).2
    have o := isOrdinal_toZFSet γ
    exact ((o.mem d).mem_trichotomous (o.mem b)).elim (fun n => (disjoint s b h k n).elim)
      (fun e => e.resolve_right (disjoint s d k h))
  obtain ⟨α,l,u⟩ := partial_image_small m w.row g w.row t z c (D := (Γ : Set Z)) (by
    intro i e
    obtain ⟨x,h,y⟩ := v i e
    exact ⟨e,x,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,e⟩,y⟩⟩)
  exact Lists.contra u m w.cardinal l

theorem chain (m : ModelsZFC M) (o : Omega.Big M ε) (r : PowerBound M ε) :
    Binary.Chain M P₀ R₀ ε := by
  intro F f g
  obtain ⟨H,h,s⟩ := series w m o r f g
  obtain ⟨β,k,u⟩ := o.reg _ w.below H h s.1
  have v := Ordinal.toZFSet_mem_toZFSet_iff.mpr k
  obtain ⟨p,a,_⟩ := g.2 _ v
  have t := (pair_mem_prod.mp (g.1 a)).2
  by_contra n
  apply too_many w s h t
  intro i l
  obtain ⟨α,ll,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
  have c := Ordinal.toZFSet_mem_toZFSet_iff.mpr ll
  have d := Ordinal.toZFSet_mem_toZFSet_iff.mpr (w.limit.succ_lt ll)
  have e : Star.Iterate.After α.toZFSet (Order.succ α).toZFSet := by
    rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one]
    exact ⟨mem_insert_iff.mpr (.inl rfl),fun _ x => (mem_insert_iff.mp x).symm⟩
  obtain ⟨x,b,_⟩ := s.1.2 _ c
  obtain ⟨y,z,_⟩ := s.1.2 _ d
  have i := (pair_mem_prod.mp (s.1.1 b)).2
  have j := (pair_mem_prod.mp (s.1.1 z)).2
  obtain ⟨a',l',q,w',f',y',x'⟩ := (s.2 _ d _ e.1 _ i _ j b z).2 _ v p t a
  have k' := u _ d _ z l'
  obtain ⟨t,h',p'⟩ := conflict w t w' y' x' (fun r' =>
    n ⟨_,v,a',Limit.Packing.sub k.le k',fun e => mem_irrefl _ (e ▸ k' : a' ∈ a'),p,a,q,f',r'⟩)
  exact ⟨t,h',_,d,e,_,i,_,j,b,z,p'⟩

end
end CanonicalContinuum.Low
