import Continuum.LowReader
namespace CanonicalContinuum.Low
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}

/-- Only natural arities are consulted when reading a proof of definability. -/
def FiniteRows (M w X F L : Z) :=
  ∀ i ∈ M, ∀ k ∈ w, ∀ A ∈ M, pair i (pair k A) ∈ L → Construct.Row M X F L i k A

def ProofTable (M w X F k A : Z) :=
  ∃ L ∈ M, FiniteRows M w X F L ∧ ∃ i ∈ M, pair i (pair k A) ∈ L

theorem proof_code (w x f n a : ι) :
    Expressible (fun M v => ProofTable M (v w) (v x) (v f) (v n) (v a)) := by
  unfold ProofTable FiniteRows
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.boundedAll
    apply Expressible.univ
    apply Expressible.impl
    · apply triple_code
    apply Construct.row_code
  apply Expressible.bound
  apply triple_code

structure Assignments (M N X : Z) : Prop where
  trans : M.IsTransitive
  sub : M ⊆ N
  old : ∀ {f k : Z}, k ∈ omegaZ → f ∈ N → IsFunc k X f → f ∈ M

namespace Assignments
variable (a₀ : Assignments M N X)
include a₀

theorem value {r : Z → Prop} (h : k ∈ omegaZ) (s : A ∈ M)
    (t : Table M k X A r) : Table N k X A r := by
  intro p v
  exact ⟨fun i => (t _ (a₀.trans _ s i)).mp i,fun u => (t _ (a₀.old h v u.1)).mpr u⟩

theorem transfer (h : k ∈ omegaZ) (s : A ∈ M)
    (t : Construct.Row M X F L i k A) : Construct.Row N X F L i k A := by
  rcases t with z|⟨_,hb,b,t⟩|⟨_,hb,_,hc,b,c,t⟩|⟨_,hk,d,_,hb,b,t⟩
  · apply Or.inl
    rcases z with ⟨_,j,_,l,r|r⟩|⟨_,j,r⟩
    · exact .inl ⟨_,j,_,l,.inl (a₀.value h s r)⟩
    · exact .inl ⟨_,j,_,l,.inr (a₀.value h s r)⟩
    exact .inr ⟨_,j,a₀.value h s r⟩
  · exact .inr (.inl ⟨_,a₀.sub hb,b,a₀.value h s t⟩)
  · exact .inr (.inr (.inl ⟨_,a₀.sub hb,_,a₀.sub hc,b,c,a₀.value h s t⟩))
  exact .inr (.inr (.inr ⟨_,a₀.sub hk,d,_,a₀.sub hb,b,a₀.value h s t⟩))

theorem up (t : ProofTable M omegaZ X F k A) : ProofTable N omegaZ X F k A := by
  obtain ⟨L,l,p,i,j,h⟩ := t
  refine ⟨_,a₀.sub l,?_,_,a₀.sub j,h⟩
  intro j _ n k B _ e
  have y := a₀.trans _ l e
  have b := snd_in a₀.trans (snd_in a₀.trans y)
  exact a₀.transfer k b (p j (fst_in a₀.trans y) n k B b e)

end Assignments

end
end CanonicalContinuum.Low
