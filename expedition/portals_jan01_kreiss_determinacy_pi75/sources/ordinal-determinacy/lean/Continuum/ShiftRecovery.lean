import Continuum.ShiftExterior
import Continuum.MMRecovery
namespace CanonicalContinuum.Flat.Shift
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

open CanonicalContinuum.Positions CanonicalContinuum.Seeds
open UniversalDet.Foundations.Tower
/- Adapt Positions.conditions and the stable reflection test to the tagged restoration. -/
theorem conditions (p : Pair91 high V U α β γ ψ χ D G P R H Q T)
    (c : CutOrder (pres χ) D Q T η A S t) :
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
  have h := cut_directed w d (r.trans_lt y) c
  obtain ⟨b,l,g,u⟩ := lift_prefix w p.before p.ambient c
  exact ⟨b,c.top,h.2,l,g,u,exterior_cut w p.before p.ambient y c,
    High.unbounded b g p.large,(Canonical.closed p.outer p.count p.large b c.top l g).expanded⟩


theorem note92 : ∃ φ : Form (Fin 2), ∀ high V U α β γ ψ χ D G P R H Q T,
    Pair91 high V U α β γ ψ χ D G P R H Q T → Reflection.MMPlusPlus V α →
    Recognizes V D φ ∧ Recognizes V (extension D H) φ := by
  obtain ⟨φ,y⟩ := Positions.recognition
  refine ⟨φ,?_⟩
  intro high V U α β γ ψ χ D G P R H Q T p mm
  have a : Reflection.World V α := ⟨p.outer,p.count,p.large,p.first⟩
  have h := Reflection.stable a (Reflection.mm_names a mm)
  have u := unbounded_supercompacts p.outer.1 p.large
  have r : α ≤ Long.targetWidth high α β := by
    cases high
    · exact le_rfl
    exact (p.second.above p.outer.1 p.first.mem).le
  apply y _ U _ _ _ _ _ (Long.targetWidth high α β) α
  refine ⟨p.link.right,p.count,p.large,p.ambient,r,p.first,p.before,p.longLists,?_,
    fun _ e => criterion p.outer p.count u p.first (reduce p.outer p.count u p.first h.1) e,?_⟩
  · have j := Long.auxiliary p.outer.1 (p.before.sub p.before.width)
    rw [p.exactGround]
    exact j.inside
  intro δ A S t c
  obtain ⟨b,z,w,l,g,_,q,v,_⟩ := conditions p c
  refine ⟨Long.shorter q (p.first.above p.outer.1 p.outer.1.omega_mem).le p.first.mem r,?_⟩
  intro η k
  have ref := h.2 _ _ _ _ b z w l g
  have first := (q.successor p.outer.1.omega_mem q.infinite).mp p.first
  have all := unbounded_supercompacts q.outer.1 v
  have n := extension_countable p.count (H ∩ A)
  exact criterion q.outer n all first (reduce q.outer n all first ref) (q.sub k)
end
end CanonicalContinuum.Flat.Shift
