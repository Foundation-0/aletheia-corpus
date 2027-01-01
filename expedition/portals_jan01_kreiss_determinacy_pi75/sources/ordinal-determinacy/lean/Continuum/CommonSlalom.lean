import Continuum.RecoverRelation
namespace CanonicalContinuum.Stationary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}


/-- The width belongs to M and is independent of the competing ground.
The relation itself must belong to both models. -/
def Slaloms (M N I : Z) := ∀ α : UniversalDet.Ord, α.toZFSet ∈ M →
  ∀ F ∈ M, F ⊆ prod α.toZFSet α.toZFSet → UniqueValues F →
    ∃ H ∈ M, H ∈ N ∧ H ⊆ prod α.toZFSet α.toZFSet ∧ F ⊆ H ∧
      ∀ x ∈ α.toZFSet, Lists M I (slot α.toZFSet H x)

theorem slaloms (r : Geology.Ground M V) (w : Geology.Ground N V)
    (e : Keeps M V) (z : Keeps N V) (large : UnboundedExtendibles M)
    (a : Wide M γ η) : Slaloms M N Δ := by
  obtain ⟨m,P,R,G,b,g,rfl⟩ := r
  obtain ⟨ν,_,v,_,size,w'⟩ := common_width m b g w
  have r' : Minor M (extension M G) ν := ⟨m,P,R,G,b,g,rfl,size⟩
  have k := r'.ground.ordinal v.card.1
  obtain ⟨β,t⟩ := next_exists m.1 a.2.1.card.1
  intro α l F f' u q
  have h := max_mem (max_mem t.mem l) k
  obtain ⟨κ,s⟩ := next_exists m.1 h
  have j := s.above m.1 h
  obtain ⟨o,i⟩ := max_lt_iff.mp j
  obtain ⟨p,y⟩ := max_lt_iff.mp o
  have c := v.uncountable
  have big : Omega.Big M κ :=
    ⟨s.initial m.1 h,c.trans i,s.regular m.1 h (c.le.trans (le_max_right _ _)) (history m h)⟩
  obtain ⟨θ,ζ,f,ht,d⟩ := image_cover m b g w large a s.mem
  have gg := large_graph d r' e w' z c i big ht j s t p
  have lt := d.above.trans ((t.above m.1 d.width.card.1).trans p)
  have y' := sub y.le
  have ne : (κ.toZFSet).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr y⟩
  have thin := partial_thin m.1 d.width.card.1 ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr d.above⟩
    s.mem s.mem ne f' (fun _ h => prod_sub y' y' (u h)) q
  obtain ⟨H,t',sub',wH⟩ := d.covers _ lt ht F thin
  obtain ⟨⟨subH,hM⟩,n⟩ := (thin_iff m.1 d.width.card.1 s.mem s.mem ne).mp t'
  have p' := ranked s.mem ht
  have ord := maps_ordinal d.elem d.source.1.trans d.target.trans p' (isOrdinal_toZFSet _)
  have o' (δ : UniversalDet.Ord) (i : δ.toZFSet ∈ M) := w.ordinal (r'.ground.sub i)
  have kn : f κ.toZFSet ∈ N := by
    rw [← ord.toZFSet_rank_eq]
    exact o' _ (by rw [ord.toZFSet_rank_eq]; exact Preserve.low (d.elem.maps p'))
  have hN := pull d w.1 p' (o' _ s.mem) kn gg subH hM wH
  have l' := o' _ l
  refine ⟨H ∩ prod α.toZFSet α.toZFSet,m.1.intersection hM (m.1.product l l),
    w.1.1.intersection hN (w.1.1.product l' l'),fun _ j => (mem_inter.mp j).2,
    fun _ j => mem_inter.mpr ⟨sub' j,u j⟩,?_⟩
  intro x x'
  apply (n _ (y' x')).adjust (fun _ i => i)
  intro b h'
  obtain ⟨j',r⟩ := mem_sep.mp h'
  exact mem_sep.mpr ⟨y' j',(mem_inter.mp r).1⟩

end
end CanonicalContinuum.Stationary
