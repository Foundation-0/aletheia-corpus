import Continuum.OrdinalReflection
namespace CanonicalContinuum.Seeds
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
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
variable {s₀ : Presentation} {G H Z₁ Z₂ : Z}
local notation "V₁" => extension D G
local notation "J₀" => Expanded.carrier (Berkeley.N V)
variable {ψ χ : Form (Fin 1)} {high : Bool} {γ : UniversalDet.Ord}

def Stable (M : Z) (α : UniversalDet.Ord) :=
  OrdinalReflection M α ∧
  ∀ P R t G, Base M P R → IsTop P R t → Directed.Bounded M P R α →
    LiteralClosed M P R → Forcing.Generic M P R G → OrdinalReflection (extension M G) α

theorem stable_test : ∃ φ : Form (Fin 2), ∀ high V U α β γ ψ χ D G P R H Q T,
    Long.Pair91 high V U α β γ ψ χ D G P R H Q T → Stable V α →
    Recognizes V D φ ∧ Recognizes V (extension D H) φ ∧
    (Weak.Universal (Berkeley.N V).carrier →
      Recovered V D (extension D H) ∧
      (UniversalOD (extension D G) ∧ UniversalOD (extension D H) ↔ Psi D)) := by
  obtain ⟨φ,e⟩ := bounded_test
  refine ⟨φ,?_⟩
  intro high V U α β γ ψ χ D G P R H Q T p h
  have u := unbounded_supercompacts p.outer.1 p.large
  refine e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p (fun _ y =>
    criterion p.outer p.count u p.first (reduce p.outer p.count u p.first h.1) y) ?_
  intro δ A S t c η y
  obtain ⟨b,z,w,l,g,_,r,v,_⟩ := conditions p c
  have ref := h.2 _ _ _ _ b z w l g
  have first := (r.successor p.outer.1.omega_mem r.infinite).mp p.first
  have all := unbounded_supercompacts r.outer.1 v
  have n := extension_countable p.count (H ∩ A)
  exact criterion r.outer n all first (reduce r.outer n all first ref) (r.sub y)

end
end CanonicalContinuum.Seeds
