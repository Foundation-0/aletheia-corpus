import Continuum.HereditaryCode
namespace CanonicalContinuum.Diagram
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

open UniversalDet.Foundations
local notation "J₀" => Expanded.carrier (Berkeley.N B)

def Payoffs (D J : Z) := ∀ α : UniversalDet.Ord, α.toZFSet ∈ D → 0 < α →
  ∀ A, IsPayoff D α.toZFSet A → OD D A → OD J A

def EqualPays (D B : Z) := ∀ α : UniversalDet.Ord, α.toZFSet ∈ D → 0 < α →
  ∀ A, (IsPayoff D α.toZFSet A ∧ OD D A) ↔ (IsPayoff B α.toZFSet A ∧ OD B A)

theorem hod_leg (l : Long.Leg D B) (o : Subsets D J₀) : HOD B = HOD D := by
  have a := l.prefixData
  exact le_antisymm l.hod.2 (hereditary a.ground a.model.1 a.sub
    (fun S h d => (l.sets S h).1 (o S h d)))

theorem rise (l : Long.Leg D B) (a : OD J₀ A) : OD B A := by
  have z : Definition.Class B ZFSet.IsOrdinal J₀ := by
    apply ((Pred.pure Berkeley.language.inside).relabel (fun _ => ())).change
    intro v h
    exact (Berkeley.describes l.zfc.1).inside _ (h ())
  exact od_iff.mpr (ascend (Berkeley.sub B) z (od_iff.mp a))

theorem pays_leg (l : Long.Leg D B) (o : Payoffs D J₀) : EqualPays D B := by
  intro α h a A
  exact ⟨fun q => ⟨⟨l.prefixData.sub q.1.1,q.1.2⟩,rise l (o α h a A q.1 q.2)⟩,
    fun q => l.capture _ h _ q.1 q.2⟩

theorem referee (l : Long.Leg D B) (o : Payoffs D J₀) : Psi D := by
  intro α h u A a d
  have z := l.prefixData
  have k := o α h u A a ((rank_iff z.ground).mp d)
  have i := (Berkeley.search l.zfc l.count l.large Concrete.tower_theorem).canonical.ordinals
    _ (z.sub h) (isOrdinal_toZFSet _)
  exact (z.winner h a.1).mp (l.games _ i ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr u⟩ A ⟨k.1,a.2⟩)

theorem sufficient91 (t : Long.Comparison91 V D B C) (s : Subsets D J₀) (o : Payoffs D J₀) :
    HOD B = HOD D ∧ HOD C = HOD D ∧ EqualPays D B ∧ EqualPays D C ∧
    Psi D ∧ UniversalOD B ∧ UniversalOD C := by
  have k := referee t.left o
  have r := t.expanded
  have i : Subsets D (Berkeley.N C).carrier := r ▸ s
  have j : Payoffs D (Berkeley.N C).carrier := r ▸ o
  exact ⟨hod_leg t.left s,hod_leg t.right i,pays_leg t.left o,pays_leg t.right j,k,t.sufficient k⟩

end
end CanonicalContinuum.Diagram
