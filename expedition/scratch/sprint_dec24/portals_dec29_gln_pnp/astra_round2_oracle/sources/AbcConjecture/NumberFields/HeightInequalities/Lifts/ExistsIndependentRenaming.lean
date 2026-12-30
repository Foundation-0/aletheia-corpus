import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory

theorem existsFresh : ExistsFresh := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.pair h.2.1).pair hE
  have dT : DependsOn T (I : Set Name) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have dZ : DependsOn Z (I : Set Name) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have dET : DependsOn (pair E T) (I : Set Name) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', fresh, hσ⟩ := exists_exchange_disjoint I ∅
  have dZ' : DependsOn (variableMap₂ σ Z) (I' : Set Name) := by
    simpa using hσ.dependsOn (Finset.disjoint_empty_left _) (Z := Z) (by simpa using dZ)
  have disj : Disjoint I I' := (fresh.mono_right Finset.subset_union_left).symm
  have law : SameLaw (pair T (variableMap₂ σ Z)) (pair T Z) :=
    FiniteVariables.sameLaw_pair (indep_of_disjoint dT dZ' disj) h (fun _ => rfl)
      (FiniteVariables.sameLaw_varMove h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.pair (h.2.1.variableMap₅ σ)) (h.1.pair h.2.1) law
  have hT : variableMap₂ g T = T := congrArg (fun W ω => (W ω).1) hg
  have hZ : variableMap₂ g (variableMap₂ σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint dET dZ' disj).variableMap₄ g
  rwa [show variableMap₂ g (pair E T) = pair (variableMap₂ g E) (variableMap₂ g T) from rfl, hT, hZ] at key

end AbcNumberFields.E.LiftsP
