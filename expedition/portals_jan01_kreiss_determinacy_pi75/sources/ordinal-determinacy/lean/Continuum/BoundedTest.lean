import Continuum.ExteriorCuts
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

def Tests (s : Presentation) (D V G P R : Z) (α : UniversalDet.Ord) :=
  ∀ β A S t, CutOrder s D P R β A S t →
    ∀ η : UniversalDet.Ord, η.toZFSet ∈ V → Criterion (PrefixWorld V G A) α.toZFSet η.toZFSet

namespace Pair
variable (p : Long.Pair91 high V U α β γ ψ χ D G P R H Q T)
include p

theorem cuts (l : Tests (Long.pres χ) D V H Q T α) :
    Local (Long.pres χ) D V H Q T α := by
  intro δ A S t cut
  have r : α ≤ Long.targetWidth high α β := by
    cases high
    · exact le_rfl
    exact (p.second.above p.outer.1 p.first.mem).le
  have k : Long.targetWidth high α β < Long.targetWidth high β γ := by
    cases high
    · exact p.second.above p.outer.1 p.first.mem
    exact p.third.above p.outer.1 p.second.mem
  have a := Long.exterior_cut p.link.right p.before p.ambient
    (k.trans_eq p.longBound.symm) cut
  exact ⟨Long.shorter a (p.first.above p.outer.1 p.outer.1.omega_mem).le p.first.mem r,
    l _ _ _ _ cut⟩
end Pair

theorem bounded_test : ∃ φ : Form (Fin 2), ∀ high V U α β γ ψ χ D G P R H Q T,
    Long.Pair91 high V U α β γ ψ χ D G P R H Q T →
    (∀ η : UniversalDet.Ord, η.toZFSet ∈ V → Criterion V α.toZFSet η.toZFSet) →
    Tests (Long.pres χ) D V H Q T α →
    Recognizes V D φ ∧ Recognizes V (extension D H) φ ∧
    (Weak.Universal (Berkeley.N V).carrier →
      Recovered V D (extension D H) ∧
      (UniversalOD (extension D G) ∧ UniversalOD (extension D H) ↔ Psi D)) := by
  obtain ⟨φ,w⟩ := recognition
  refine ⟨φ,?_⟩
  intro high V U α β γ ψ χ D G P R H Q T p a l
  have k := Pair.cuts p l
  obtain ⟨d,b⟩ := w _ _ _ _ _ _ _ _ _ (Pair.system p a k)
  refine ⟨d,b,fun t => ?_⟩
  obtain ⟨x,y,_⟩ := Pair.recovered p a k t
  exact ⟨x,y⟩

end
end CanonicalContinuum.Positions
