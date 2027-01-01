import Continuum.DirectedCuts
namespace CanonicalContinuum.Positions
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
local notation "F₀" => Long.lists M I Y
local notation "C₀" => trace M I
variable {s₀ : Presentation} {G H Z₁ Z₂ : Z}
local notation "V₁" => extension D G
local notation "J₀" => Expanded.carrier (Berkeley.N V)
variable {ψ χ : Form (Fin 1)} {high : Bool} {γ : UniversalDet.Ord}

theorem conditions (p : Long.Pair91 high V U α β γ ψ χ D G P R H Q T)
    (c : CutOrder (Long.pres χ) D Q T η A S t) :
    Base V A S ∧ IsTop A S t ∧ Directed.Bounded V A S α ∧ LiteralClosed V A S ∧
    Forcing.Generic V A S (H ∩ A) ∧ PrefixWorld D H A ⊆ PrefixWorld V H A ∧
    ListsFrom V (PrefixWorld V H A) (Long.targetWidth high α β) ∧
    UnboundedExtendibles (PrefixWorld V H A) ∧ Berkeley.N V = Berkeley.N (PrefixWorld V H A) := by
  have w := p.link.right
  have r : α ≤ Long.targetWidth high α β := by
    cases high
    · exact le_rfl
    exact (p.second.above p.outer.1 p.first.mem).le
  have k : Long.targetWidth high α β < Long.targetWidth high β γ := by
    cases high
    · exact p.second.above p.outer.1 p.first.mem
    exact p.third.above p.outer.1 p.second.mem
  have a := (p.first.above p.outer.1 p.outer.1.omega_mem).le
  have d := Long.shorter p.before a ((p.before.successor p.before.ground.omega_mem p.before.infinite).mpr p.first).mem r
  have y := k.trans_eq p.longBound.symm
  have h := Long.cut_directed w d (r.trans_lt y) c
  obtain ⟨b,l,g,u⟩ := lift_prefix w p.before p.ambient c
  exact ⟨b,c.top,h.2,l,g,u,Long.exterior_cut w p.before p.ambient y c,
    High.unbounded b g p.large,(Canonical.closed p.outer p.count p.large b c.top l g).expanded⟩

end
end CanonicalContinuum.Positions
