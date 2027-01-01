import Miller.Forward
import Miller.Reverse.Result
import Foundations.CopyReflect

/-! Transfer the first-order scheme from a countable elementary collapse.
No generic or choice function in the collapse is moved into the given
ground as a purported witness for arbitrary parameters. -/
namespace UniversalDet.Miller
noncomputable section
open ZFSet Forcing Iteration Search.Code
variable {M P R p q : Z} {α : Type} {n : ℕ}

def Law (P R : Z) := Limit.Thin R P ∧ Bound.Lottery.valid P R

def Principle (φ : Form (Option (Fin n))) (M : Z) (v : Fin n → Z) :=
  ∀ P ∈ M, ∀ R ∈ M, Law P R → ∀ p ∈ P,
    forces M P R p (.ex φ) v → ∃ t ∈ M, forces M P R p φ (bindVar t v)

theorem principle_code (φ : Form (Option (Fin n))) : Expressible (Principle φ) := by
  unfold Principle
  apply Expressible.univ
  apply Expressible.univ
  apply Expressible.impl
  · unfold Law Limit.Thin Bound.Lottery.valid
    firstOrder
  apply Expressible.boundedAll
  apply Expressible.impl
  · exact forces_code (.ex φ) (some (some none)) (some none) none (some ∘ some ∘ some)
  apply Expressible.bound
  have h := forces_code φ (β := Option (Three (Fin n))) (some (some (some none)))
    (some (some none)) (some none) (put none (some ∘ some ∘ some ∘ some))
  simp only [compose_put] at h
  exact h

theorem schemes (m : ModelsZF M) : Maximum M ↔
    ∀ n, ∀ φ : Form (Option (Fin n)), ∀ v, InModel M v → Principle φ M v := by
  constructor
  · intro h n φ v hv P hP R hR a p hp
    have d := Limit.thin_iff.mp a.1
    exact h P R ⟨m,hP,hR,d,a.2.1,fun _ _ _ k l => a.2.2 _
      (pair_mem_prod.mp (d k)).1 _ (pair_mem_prod.mp (d k)).2 _
        (pair_mem_prod.mp (d l)).2 k l⟩ p hp n φ v hv
  intro h P R b p hp n φ v hv
  exact h n φ v hv P b.order.conditions R b.order.order
    ⟨Limit.thin_iff.mpr b.order.domain,b.order.refl,fun _ _ _ _ _ _ => b.chain⟩ p hp

theorem maximum (m : ModelsZFC M) : Maximum M := by
  obtain ⟨Q,j,t,c,e,_⟩ := Comparison.Hull.countable_transitive M m.1.trans
    (Set.empty_subset _) Set.countable_empty
  have q := Foundations.Copy.down e t m
  apply (schemes m.1).mpr
  intro n φ
  exact (e.scheme t m.1.trans (principle_code φ)).mp
    ((schemes q.1).mp (countable_forward q c) n φ)

theorem equivalence (m : ModelsZF M) : Maximum M ↔ ChoiceIn M :=
  ⟨Reverse.choice_direct m,fun h => maximum ⟨m,h⟩⟩

end
end UniversalDet.Miller
