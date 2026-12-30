import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)

theorem eval_up_le_eval_up_sups (T : AbcNumberFields.Template) (s : Scale) {𝔏 : Type} [Lattice 𝔏] (val : At T → 𝔏)
    (b : Bool) (x₀ : LatticeWord (AbcNumberFields.Letter T.ι T.V)) (l : List (LatticeWord (AbcNumberFields.Letter T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (LatticeWord.sups x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (LatticeWord.sups x₀ l)).eval val := by
  simp only [up, LatticeWord.eval_bind]
  exact (LatticeWord.eval_sups_le _).1 (le_refl _)

theorem eval_up_le_eval_up_K : KGe := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := eval_up_le_eval_up_sups T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
