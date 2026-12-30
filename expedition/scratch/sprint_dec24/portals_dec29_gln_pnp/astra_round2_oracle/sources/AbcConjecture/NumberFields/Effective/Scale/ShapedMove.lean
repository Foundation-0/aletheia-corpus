import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic
import AbcConjecture.NumberFields.Effective.Scale.Frame

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem rename_conj {Γ : Type} (g h : GG) (X : NameSampleSpace → Γ) : variableMap₂ (g * h * g⁻¹) (variableMap₂ g X) = variableMap₂ g (variableMap₂ h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem shapedMoveOf : ShapedMoveOf := by
  intro kits A d n ι _ _ S dep F z g y e p p' m hloc hoff hsh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHatOff, hHatMv, hHatHom, -⟩ := kits.var
  obtain ⟨B, hB, hP⟩ := hsh
  refine ⟨B, hB, fun P hPW hPB E hE => ?_⟩
  have hgE := hHatOff _ (mvF g F) (G.fr dep z F) _ p p' (hHatMv _ F E p hE hloc g) hoff
  let Φ := frameChangeHom (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := frameChangeHom_surjective _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.fr dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.Blk.l β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.Blk.l β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hPW hPB _ (hHatHom _ (G.fr dep z F) (fun α => variableMap₂ g (E α)) (p + p') F Φ hgE hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => variableMap₂ g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => variableMap₂ g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((rename_conj g h (E α)).trans (congrArg (variableMap₂ g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y from Arith.reduceFil_move P g⁻¹ y, _root_.dist_smul]
    exact hd

end AbcNumberFields.E.Scale
