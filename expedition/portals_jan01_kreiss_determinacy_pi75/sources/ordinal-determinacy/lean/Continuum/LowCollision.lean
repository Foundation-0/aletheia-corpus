import Continuum.LowSequence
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

def Interval (M D E H t i : Z) :=
  ∃ j ∈ D, Star.Iterate.After i j ∧ ∃ x ∈ E, ∃ y ∈ E,
    pair i x ∈ H ∧ pair j y ∈ H ∧ ∃ b ∈ y, b ∉ x ∧ RowOf M t b

theorem interval_code (d e h t i : ι) :
    Expressible (fun M v => Interval M (v d) (v e) (v h) (v t) (v i)) := by firstOrder

theorem disjoint (u : Sequence M P E₀ F Γ H) (l : k ∈ Γ)
    (a : Interval M Γ E₀ H t i) (s : Interval M Γ E₀ H t k) : i ∉ k := by
  intro v
  obtain ⟨j,r,d,x,_,y,h,_,p,b,n,_,e⟩ := a
  obtain ⟨_,_,_,z,g,_,_,q,_,c,_,f,w⟩ := s
  obtain rfl := row_unique e w
  apply f
  have o := isOrdinal_toZFSet γ
  rcases (o.mem r).mem_trichotomous (o.mem l) with d'|rfl|d'
  · exact ((isOrdinal_toZFSet ε).mem g).mem_trans n (u.2 k l j d' _ h _ g p q).1
  · exact (isFunc_unique u.1 p q) ▸ n
  rcases d.2 _ d' with e|e
  · exact (mem_irrefl _ ((o.mem l).mem_trans e v)).elim
  exact (mem_irrefl _ (e ▸ v : i ∈ i)).elim

include w

theorem conflict (a : p ∈ P₀) (s : q ∈ P₀) (e : Bounded M Y q) (f : Matches M X p q)
    (h : ¬ ∃ z ∈ P₀, relates R₀ z p ∧ relates R₀ z q) :
    ∃ t ∈ p, ∃ b ∈ Y, b ∉ X ∧ RowOf M t b := by
  by_contra n
  apply h
  have k := combine w a s (by
    intro u x y g l
    obtain ⟨b,v,i,d,c,z,j,r,rfl,t⟩ := e _ l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t
    have r : b ∈ X := by
      by_contra k
      exact n ⟨_,g,b,v,k,row_of w.model (member.mp a).1 g⟩
    exact (member.mp a).2.2.1 g (f _ l ⟨_,r,row_of w.model (member.mp s).1 l⟩))
  exact ⟨_,k,reverse_mem.mpr ⟨k,a,fun _ z => mem_union.mpr (.inl z)⟩,
    reverse_mem.mpr ⟨k,s,fun _ z => mem_union.mpr (.inr z)⟩⟩

end
end CanonicalContinuum.Low
