import ExteriorHigh.Sentence
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Forcing Iteration

/-- Simultaneous internal test, universally quantified over orders and conditions. -/
def Forced (M μ X U V T H : Z) :=
  ∀ P R, GroundOrder M P R → (∃ f ∈ M, Onto μ P f) →
    ∀ p ∈ P, forces M P R p sentence (check p ∘ ![omegaZ,X,U,V,T,H])

def Small (M μ P R : Z) :=
  (∀ z ∈ R, ∃ i ∈ P, ∃ j ∈ P, z = pair i j) ∧
  Bound.Lottery.valid P R ∧ ∃ f ∈ M, Onto μ P f

theorem small_iff {μ : Z} (hp : P ∈ M) (hr : R ∈ M) :
    Small M μ P R ↔ GroundOrder M P R ∧ ∃ f ∈ M, Onto μ P f := by
  constructor
  · rintro ⟨d,⟨r,t⟩,s⟩
    have h : R ⊆ prod P P := fun z hz => mem_prod.mpr (d z hz)
    exact ⟨⟨hp,hr,h,r,fun _ _ _ a b => t _ (pair_mem_prod.mp (h a)).1 _
      (pair_mem_prod.mp (h a)).2 _ (pair_mem_prod.mp (h b)).2 a b⟩,s⟩
  rintro ⟨o,s⟩
  exact ⟨fun _ z => mem_prod.mp (o.domain z),⟨o.refl,fun _ _ _ _ _ _ => o.trans _ _ _⟩,s⟩

def Test (M O μ X U V T H : Z) :=
  ∀ P ∈ M, ∀ R ∈ M, Small M μ P R → ∀ p ∈ P, Exhibit M P R p O X U V T H

theorem test_code : Expressible (fun M (v : Fin 7 → Z) =>
    Test M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold Test
  apply Expressible.univ
  apply Expressible.univ
  apply Expressible.impl
  · unfold Small Bound.Lottery.valid Onto
    firstOrder
  apply Expressible.boundedAll
  apply exhibit_code

theorem test_iff (m : ModelsZF M) {μ : Z}
    (hx : X ∈ M) (hu : U ∈ M) (hv : V ∈ M) (ht : T ∈ M) (hh : H ∈ M) :
    Test M omegaZ μ X U V T H ↔ Forced M μ X U V T H := by
  constructor
  · intro h P R o a p k
    exact (exhibit_iff m (m.trans _ o.conditions k) m.omega_mem hx hu hv ht hh).mp
      (h _ o.conditions _ o.order ((small_iff o.conditions o.order).mpr ⟨o,a⟩) p k)
  intro h P hp R hr s p k
  obtain ⟨o,a⟩ := (small_iff hp hr).mp s
  exact (exhibit_iff m (m.trans _ hp k) m.omega_mem hx hu hv ht hh).mpr (h P R o a p k)

theorem transport_forced (w : ModelsZF W) (m : ModelsZF M) (e : Map W M π)
    {μ : Z} (hμ : μ ∈ W) (hx : X ∈ W) (hu : U ∈ W) (hv : V ∈ W) (ht : T ∈ W) (hh : H ∈ W) :
    Forced W μ X U V T H ↔ Forced M (π μ) (π X) (π U) (π V) (π T) (π H) := by
  rw [← test_iff w hx hu hv ht hh,← test_iff m (e.elem.maps hx) (e.elem.maps hu)
    (e.elem.maps hv) (e.elem.maps ht) (e.elem.maps hh)]
  have t := test_code.transfer e.elem e.left e.right ![omegaZ,μ,X,U,V,T,H] (by
    intro i; fin_cases i
    · exact e.omega
    · exact hμ
    · exact hx
    · exact hu
    · exact hv
    · exact ht
    · exact hh)
  change Test W omegaZ μ X U V T H ↔
    Test M (π omegaZ) (π μ) (π X) (π U) (π V) (π T) (π H) at t
  rwa [e.fix] at t

end
end UniversalDet.ExteriorHigh
