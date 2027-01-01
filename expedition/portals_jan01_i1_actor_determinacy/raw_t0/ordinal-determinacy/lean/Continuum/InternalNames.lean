import Continuum.ForAllGenerics
namespace CanonicalContinuum.Reflection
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
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Foundations.OrderTest
variable {φ : Form (Fin 4)} {σ : Z → Z}

def Stat (M I S : Z) := ∀ C ∈ M, Omega.Closed I C → ∃ x ∈ C, x ∈ S

def EvaluatesAll (M I P T H : Z) :=
  ∀ i ∈ I, ∀ C ∈ M, Omega.Closed I C →
    ∃ x ∈ C, x ∈ I ∧ ∃ p ∈ H, p ∈ P ∧ ∃ z ∈ M, z = pair x p ∧ pair i z ∈ T

theorem stat_code (i s : ι) : Expressible (fun M v => Stat M (v i) (v s)) := by
  unfold Stat
  apply Expressible.univ
  apply Expressible.impl (Omega.closed_code _ _)
  firstOrder

theorem evaluates_code (i p t h : ι) :
    Expressible (fun M v => EvaluatesAll M (v i) (v p) (v t) (v h)) := by
  unfold EvaluatesAll
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (Omega.closed_code _ _)
  firstOrder

theorem stat_iff : Stat M Λ S ↔ Stationary M α S :=
  ⟨fun b _ c => b _ c.mem ((Omega.closed_iff c.mem).mpr c),
    fun b C c d => b C ((Omega.closed_iff c).mp d)⟩

theorem evaluates_iff (m : ModelsZF M) (n : Λ ∈ M) (p₀ : P ∈ M) : EvaluatesAll M Λ P T H ↔
    ∀ i ∈ Λ, Stationary M α (readBits Λ H (row Λ P T i)) := by
  constructor
  · intro h i a C c
    obtain ⟨x,k,b,p,v,f,_,_,rfl,l⟩ := h i a C c.mem ((Omega.closed_iff c.mem).mpr c)
    exact ⟨x,k,mem_sep.mpr ⟨b,p,v,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,f⟩,l⟩⟩⟩
  intro h i a C k l
  obtain ⟨x,g,u⟩ := h i a C ((Omega.closed_iff k).mp l)
  obtain ⟨b,p,t,v⟩ := mem_sep.mp u
  obtain ⟨r,z⟩ := mem_sep.mp v
  exact ⟨_,g,b,_,t,(pair_mem_prod.mp r).2,_,m.trans _ (m.product n p₀) r,rfl,z⟩

def nextφ : Form (Fin 4) := Classical.choose (Rows.next_code (1 : Fin 4) 2)
def statφ : Form (Fin 4) := Classical.choose (stat_code (2 : Fin 4) 3)
def namesφ : Form (Fin 4) := Classical.choose (evaluates_code (1 : Fin 4) 2 3 0)

def Safe (M ω I P R : Z) :=
  Every M P R nextφ ω I I ∧ ∀ S ∈ M, (∀ x ∈ S, x ∈ I) → Stat M I S → Every M P R statφ ω I S

theorem safe_code (w i p r : ι) :
    Expressible (fun M v => Safe M (v w) (v i) (v p) (v r)) := by
  unfold Safe
  apply Expressible.conj (every_code _ _ _ _ _ _)
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.impl (stat_code _ _)
  exact every_code _ _ _ _ _ _

end
end CanonicalContinuum.Reflection
