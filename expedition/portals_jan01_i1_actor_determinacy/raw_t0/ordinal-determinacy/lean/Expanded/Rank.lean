import Expanded.Fibers

/-! A fixed formula for the full exterior normal rank function. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small TA MitchellChoice MitchellChoice.Descent

/-- The two fixed parameters are ω and the empty set. -/
theorem rank_formula :
    ∃ φ : Form (Fin 5), ∀ W : Z, ModelsZF W → ∀ I ∈ W, ∀ U ∈ W, ∀ b ∈ W,
      Holds W φ ![I,omegaZ,∅,U,b] ↔ OrdNormal W I U ∧ AtRank W I U b := by
  obtain ⟨φ,c⟩ := query_code (α := Fin 5) 0 1 2 2 4 3
  refine ⟨φ,?_⟩
  intro W m I hi U hu b hb
  have h : InModel W ![I,omegaZ,∅,U,b] := by
    intro i
    fin_cases i
    exact hi
    exact m.omega_mem
    exact m.empty
    exact hu
    exact hb
  refine (c W m.trans (fun _ => False) _ h).trans ?_
  change Query W I omegaZ ∅ ∅ b U ↔ _
  rw [query_iff m hi hb]
  have e : U ∩ (∅ : Z) = ∅ := by ext; simp
  exact and_congr Iff.rfl (and_iff_right e)

end
end UniversalDet.Expanded
