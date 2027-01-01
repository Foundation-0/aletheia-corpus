import Continuum.BoundedTransfer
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

theorem recognition : ∃ φ : Form (Fin 2), ∀ s U D V G P R ρ α, System s U D V G P R ρ α →
    Recognizes V D φ ∧ Recognizes V (extension D G) φ := by
  obtain ⟨φ,k⟩ := uniform
  refine ⟨φ,?_⟩
  intro s U D V G P R ρ α w
  constructor
  · intro η y A a
    rw [k _ w.left.ground _ w.first_D _ y _ a,w.old y]
  intro η y A a
  rw [k _ w.right.outer.1 _ w.first_B _ y _ a,w.restored y]

namespace Pair
variable {ψ χ : Form (Fin 1)} {high : Bool} {γ : UniversalDet.Ord}
    (p : Long.Pair91 high V U α β γ ψ χ D G P R H Q T)
    (v : ∀ η : UniversalDet.Ord, η.toZFSet ∈ V → Criterion V α.toZFSet η.toZFSet)
    (l : Local (Long.pres χ) D V H Q T α)
include p v l

theorem system : System (Long.pres χ) U D V H Q T (Long.targetWidth high α β) α := by
  have r := p.before
  refine ⟨p.link.right,p.count,p.large,p.ambient,?_,p.first,r,p.longLists,?_,v,l⟩
  · cases high
    · exact le_rfl
    exact (p.second.above p.outer.1 p.first.mem).le
  have j := Long.auxiliary p.outer.1 (r.sub r.width)
  rw [p.exactGround]
  exact j.inside

theorem recovered (t : Weak.Universal J₀) :
    Recovered V D (extension D H) ∧
    (UniversalOD V₁ ∧ UniversalOD (extension D H) ↔ Psi D) ∧
    ((∀ η : UniversalDet.Ord, η.toZFSet ∈ D → 0 < η →
      ∀ A, IsPayoff D η.toZFSet A → OD D A → A ∈ J₀) →
      UniversalOD V₁ ∧ UniversalOD (extension D H)) := by
  obtain ⟨_,w⟩ := recognition
  have k := (w _ _ _ _ _ _ _ _ _ (system p v l)).2
  obtain ⟨a,b,_,e⟩ := Algebras.comparison93 p t k
  exact ⟨a,b,e⟩

end Pair
end
end CanonicalContinuum.Positions
