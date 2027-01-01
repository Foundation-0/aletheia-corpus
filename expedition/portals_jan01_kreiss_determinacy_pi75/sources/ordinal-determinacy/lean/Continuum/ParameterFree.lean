import Continuum.FirstBad
namespace CanonicalContinuum.Referee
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

def Scheme (M : Z) :=
  ∀ (φ : Form (Fin 2)) (α : UniversalDet.Ord), 0 < α → ∀ A, Defines M φ α.toZFSet A →
    IsPayoff M α.toZFSet A → Weak.Determined M α.toZFSet A

theorem Defines.payoff {φ : Form (Fin 2)} (p : Defines M φ A₀ A) : OD M A := by
  let r : Fin 2 → Option Unit := ![none,some ()]
  have a := (Pred.pure (M := M) (T := ZFSet.IsOrdinal) φ).relabel r
  refine od_iff.mpr ⟨p.2.1,(a.fix (parameter p.1 (isOrdinal_toZFSet _))).change ?_⟩
  intro v u
  have e : bindVar A₀ v ∘ r = ![A₀,v ()] := by funext j; fin_cases j <;> rfl
  rw [e,p.2.2 _ p.1 _ (u ()),and_iff_right rfl]

theorem scheme_iff (m : ModelsZF M) : Scheme M ↔ Psi M := by
  constructor
  · intro h
    by_contra q
    obtain ⟨φ,p⟩ := failure_formula
    obtain ⟨α,l,A,z,a,_,r,_⟩ := p M m q
    exact r (h φ α l A z a)
  intro u φ α p A d a
  exact u _ d.1 p _ a (rank_definition m d.payoff)

/-- The first failing ordinal is minimal across every failure.
A cutoff need not itself be definable if the test is an external scheme. -/
theorem scheme_below (m : ModelsZF M) (δ : UniversalDet.Ord) :
    (∀ (φ : Form (Fin 2)) (α : UniversalDet.Ord), α < δ → 0 < α →
      ∀ A, Defines M φ α.toZFSet A → IsPayoff M α.toZFSet A → Weak.Determined M α.toZFSet A) ↔
    (∀ α < δ, α.toZFSet ∈ M → 0 < α →
      ∀ A, IsPayoff M α.toZFSet A → OD M A → Weak.Determined M α.toZFSet A) := by
  constructor
  · intro h α t k l A a d
    by_contra z
    have q : ¬ Psi M := fun u => z (u _ k l A a (rank_definition m d))
    obtain ⟨φ,p⟩ := failure_formula
    obtain ⟨β,b,B,y,g,_,r,v⟩ := p M m q
    have s : β ≤ α := le_of_not_gt (fun e => z (v α e A a d l))
    exact r (h φ β (s.trans_lt t) b B y g)
  intro h φ α t l A d a
  exact h _ t d.1 l A a d.payoff

theorem one_test :
    ∃ φ : Form (Fin 2), ∀ M, ModelsZF M →
      (Holds M psiFormula Empty.elim ↔ ∀ α : UniversalDet.Ord, 0 < α →
        ∀ A, Defines M φ α.toZFSet A → IsPayoff M α.toZFSet A → Weak.Determined M α.toZFSet A) := by
  obtain ⟨φ,p⟩ := failure_formula
  refine ⟨φ,fun M m => (psi_iff m).trans ⟨fun u => (scheme_iff m).mpr u φ,?_⟩⟩
  intro h
  by_contra q
  obtain ⟨α,l,A,d,a,_,r,_⟩ := p M m q
  exact r (h α l A d a)

end
end CanonicalContinuum.Referee
