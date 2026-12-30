import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree HCone

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def lineWeight (n : ℕ) (β : WittPolynomials.Var dep) : G.BlockVariableName dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem wt_chi_empty (n : ℕ) :
    G.wt dep (n := n) (chi (∅ : Finset (WittPolynomials.Var dep))) 0 = 0 := by
  funext q
  simp [G.wt, chi]

private theorem wt_chi_insert (n : ℕ) {β : WittPolynomials.Var dep} {T : Finset (WittPolynomials.Var dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (chi (insert β T)) 0 = lineWeight n β + G.wt dep (chi T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, chi, lineWeight, hβ, G.Blk.j]
  · cases b <;> simp [G.wt, chi, lineWeight, hγ, G.Blk.j]

private theorem frame_row {p : ℕ} [Fact p.Prime] (y : ι → Witt p) (β : WittPolynomials.Var dep) :
    (Matrix.of (G.fr dep y fun α : G.BlockVariableName dep => Pi.single α (1 : Witt p))).submatrix
      (fun _ : Unit => (β, false)) id = lineRow β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.fr, lineRow, G.Blk.l]
  · cases b <;> simp [G.fr, lineRow, G.Blk.l, hγ]

private theorem lineWeight_row (n : ℕ) (β : WittPolynomials.Var dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => lineWeight n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [lineWeight, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem contConeSplit : ContConeSplit := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj jets hE hw
  have cone : ∀ T, contCone ξ E y T =
      ξ E (Matrix.of (G.fr dep y fun α : G.BlockVariableName dep => Pi.single α (1 : Witt p))) (G.wt dep (chi T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, wt_chi_empty]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.BlockVariableName dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [jets.smul E _ 0 0 hE hw, HCone.zero_smul]
  · rw [cone, cone, wt_chi_insert n hβ, jets.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.BlockVariableName dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [jets.sub E _ i _ hE hw]
    · rw [← frame_row y β, ← lineWeight_row n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [lineWeight]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
