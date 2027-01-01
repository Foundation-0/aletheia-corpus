import Continuum.RestrictedMM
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

open UniversalDet.Limit UniversalDet.Companion Bounds
variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
local notation "Ω₀" => Ordinal.omega0
local notation "B₁" => extension D H
variable {γ : UniversalDet.Ord} {ζ ξ : Form (Fin 1)}

theorem bounded_long (p : Long.Pair91 true V U α β γ ζ ξ D G P R H Q T)
    (mm : MMPlusPlus V α) :
    Next B₁ Ω₀ α ∧ Next B₁ α β ∧ Restricted B₁ α β ∧ BoundedFormula B₁ Λ Θ := by
  have y : ListsFrom D V β := p.before
  have z : ListsFrom D B₁ β := p.longLists
  have o := (p.second.above p.outer.1 p.first.mem).le
  have l := transfer y z o mm
  have i := (Bounds.below y o).1
  exact ⟨l.1,(z.successor i o).mp ((y.successor i o).mpr p.second),l,
    (bounded_iff z.outer.1 p.comparison.right.count l.1.mem).mpr l⟩

def AtContinuum (B : Z) (α β : UniversalDet.Ord) :=
  Next B Ω₀ α ∧ Next B α β ∧
  (∃ F ∈ B, Approx.Surjects β.toZFSet (Collapse.reals B) F ∧ Collapse.One β.toZFSet F) ∧
  Restricted B α β ∧ BoundedFormula B α.toZFSet β.toZFSet

theorem restricted_split (v : Vopenka Ω) (mm : RankMM V₀)
    (size : CanonicalContinuum.Canonical.ContinuumTwo V₀) :
    ∃ (χ : Form (Fin 2)) (V D A B : Z) (α β : UniversalDet.Ord),
      ModelsZFC V ∧ UnboundedExtendibles V ∧ MMPlusPlus V α ∧ Next V α β ∧
      D = Long.listModel V β ∧ ListsFrom D V β ∧ ListsFrom D B β ∧
      Long.Comparison91 V D A B ∧ Collapse.CH A ∧ ¬ Collapse.CH B ∧ AtContinuum B α β ∧
      Recognizes V D χ ∧ Recognizes V B χ ∧
      (Weak.Universal (Berkeley.N V).carrier → Recovered V D B ∧
        (UniversalOD A ∧ UniversalOD B ↔ Psi D)) := by
  obtain ⟨χ,f⟩ := rank_pair v mm
  obtain ⟨V,U,σ,α,β,γ,φ,ψ,D,G,P,R,H,Q,T,_,_,p,k,t,j,x,y,h⟩ := f true ∅ Set.countable_empty
  obtain ⟨a,b,l,r⟩ := bounded_long p k
  obtain ⟨⟨ι,δ,n,o,c⟩,d⟩ := j rfl size
  rw [Rows.next_unique n a] at o
  rw [Rows.next_unique o b] at c
  exact ⟨χ,V,D,_,_,α,β,p.outer,p.large,k,p.second,p.exactGround,p.before,p.longLists,t,p.ch,d,
    ⟨a,b,c,l,r⟩,x,y,h⟩

end
end CanonicalContinuum.Reflection
