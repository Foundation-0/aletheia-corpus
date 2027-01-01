import Continuum.ClubRecovery
namespace CanonicalContinuum.Algebras
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Search.Code.Listing UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Successor UniversalDet.Companion UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Foundations.Construct
open CanonicalContinuum.Definition CanonicalContinuum.Referee
variable {V M B D K X C F S A x z J W I Y : Z} {η α β ρ : UniversalDet.Ord}
variable {ι : Type} {φ : Form (Fin 2)} {w : Form (Fin 1)}
local notation "L" => Expanded.carrier (N V)
local notation "E" => η.toZFSet
local notation "H" => sets V η.toZFSet
local notation "R" => ρ.toZFSet
variable {ℓ : Language} {Ω : Cardinal.{0}}

structure Recovered (V D B : Z) : Prop where
  auxiliary : Definition.Class B IsOrdinal (N V).carrier
  ground : Definition.Class B IsOrdinal D
  hod : HOD (N V).carrier ⊆ HOD B ∧ HOD B = HOD D
  ordinals : ∀ A, (∀ x ∈ A, x.IsOrdinal) → (OD (N V).carrier A → OD B A) ∧ (OD B A ↔ OD D A)
  games : ∀ X ∈ (N V).carrier, X.Nonempty → ∀ A, IsPayoff (N V).carrier X A →
    WinnerIn V X A ∧ WinnerIn B X A ∧ ∀ i, Wins V X A i ↔ Wins B X A i
  pays : ∀ X ∈ (N V).carrier, ∀ A, IsPayoff (N V).carrier X A ∧ OD (N V).carrier A →
    IsPayoff B X A ∧ OD B A
  old : ∀ X ∈ D, ∀ A, (IsPayoff B X A ∧ OD B A) ↔ (IsPayoff D X A ∧ OD D A)
  parameters : ∀ X ∈ D, ∀ z ∈ D, ∀ A,
    (IsPayoff B X A ∧ Def B (With z) A) ↔ (IsPayoff D X A ∧ Def D (With z) A)
  test : UniversalOD B ↔ Psi D
  sentence : UniversalOD B ↔ Holds D psiFormula Empty.elim
  uniform : UniversalOD B ↔ ODSystems D

theorem recover93 (t : Terminal V D B ρ) (q : ListsFrom D B ρ)
    (r : Recognizes V B φ) : Recovered V D B := by
  obtain ⟨s,j,k⟩ := from_letters t.same t.lists q t.actual r
  have p := t.leg.prefixData
  obtain ⟨h,o,u⟩ := inclusion93 p k s j
  have a := p.exact_test k
  exact ⟨j,k,h,o,fun _ x n _ d => t.games x n d,fun X x A => (u X x A).1,
    fun _ x _ => p.equal_od k x,fun _ x _ z _ => p.equal_with k x z,
    a,p.sentence_test k,a.trans (systems_iff p.ground)⟩

variable {U P Q T G Z₁ Z₂ : Z} {γ : UniversalDet.Ord} {high : Bool}
    {ψ χ : Form (Fin 1)}
local notation "A₁" => extension D G
local notation "A₂" => extension D Z₁

theorem comparison93 (p : Long.Pair91 high V U α β γ ψ χ D G P T Z₁ Q Z₂)
    (u : Weak.Universal L) (r : Recognizes V A₂ φ) :
    Recovered V D A₂ ∧
    (UniversalOD A₁ ∧ UniversalOD A₂ ↔ Psi D) ∧
    (∀ X ∈ L, X.Nonempty → ∀ A, IsPayoff L X A →
      ∀ i, (Wins V X A i ↔ Wins A₁ X A i) ∧ (Wins V X A i ↔ Wins A₂ X A i)) ∧
    ((∀ η : UniversalDet.Ord, η.toZFSet ∈ D → 0 < η →
      ∀ A, IsPayoff D η.toZFSet A → OD D A → A ∈ L) → UniversalOD A₁ ∧ UniversalOD A₂) := by
  have t : Terminal V D A₂ (Long.targetWidth high α β) :=
    ⟨p.count,p.large,p.exactGround,p.before,p.comparison.right,u⟩
  have z := recover93 t p.longLists r
  refine ⟨z,(p.link.exact z.ground).1,?_,fun k => p.link.psi (z.test.mp (t.membership k))⟩
  intro X x n A a i
  have w := (z.games X x n A a).2.2 i
  have b := (p.link.verdicts (t.sub x) (t.sub a.1)).1 i
  exact ⟨w.trans b.symm,w⟩

theorem fixed_test : ∃ f g : Form Empty, ∀ high V U α β γ ψ χ D G P T Z₁ Q Z₂,
    Long.Pair91 high V U α β γ ψ χ D G P T Z₁ Q Z₂ →
    Weak.Universal (N V).carrier → ∀ φ, Recognizes V (extension D Z₁) φ →
      (UniversalOD (extension D Z₁) ↔ Holds V (if high then g else f) Empty.elim) := by
  obtain ⟨f,g,w⟩ := Long.two_sentences
  refine ⟨f,g,?_⟩
  intro high V U α β γ ψ χ D G P T Z₁ Q Z₂ p u φ k
  have e := (comparison93 p u k).1.test
  refine e.trans ?_
  rw [p.exactGround]
  obtain ⟨l,h⟩ := w V p.outer.1 α β p.first p.second
  cases high
  · exact l.1.symm
  exact h.1.symm

end
end CanonicalContinuum.Algebras
