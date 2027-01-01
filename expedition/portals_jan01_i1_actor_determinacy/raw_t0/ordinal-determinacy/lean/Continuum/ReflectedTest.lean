import Continuum.SmallReflection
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

def Persistent (V : Z) (α : UniversalDet.Ord) :=
  Reflects V α.toZFSet ∧
  ∀ A S t G, Base V A S → IsTop A S t → Directed.Bounded V A S α →
    LiteralClosed V A S → Forcing.Generic V A S G → Reflects (extension V G) α.toZFSet

theorem cut_tests (p : Long.Pair91 high V U α β γ ψ χ D G P R H Q T)
    (h : Persistent V α) : Tests (Long.pres χ) D V H Q T α := by
  intro δ A S t c η y
  obtain ⟨b,z,w,l,g,_,r,u,_⟩ := conditions p c
  have ref := h.2 _ _ _ _ b z w l g
  have first := (r.successor p.outer.1.omega_mem r.infinite).mp p.first
  exact criterion r.outer (extension_countable p.count (H ∩ A))
    (unbounded_supercompacts r.outer.1 u) first ref (r.sub y)

theorem reflected_test : ∃ φ : Form (Fin 2), ∀ high V U α β γ ψ χ D G P R H Q T,
    Long.Pair91 high V U α β γ ψ χ D G P R H Q T → Persistent V α →
    Recognizes V D φ ∧ Recognizes V (extension D H) φ ∧
    (Weak.Universal (Berkeley.N V).carrier →
      Recovered V D (extension D H) ∧
      (UniversalOD (extension D G) ∧ UniversalOD (extension D H) ↔ Psi D)) := by
  obtain ⟨φ,e⟩ := bounded_test
  refine ⟨φ,?_⟩
  intro high V U α β γ ψ χ D G P R H Q T p h
  exact e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p
    (fun _ y => criterion p.outer p.count (unbounded_supercompacts p.outer.1 p.large)
      p.first h.1 y) (cut_tests p h)

end
end CanonicalContinuum.Seeds
