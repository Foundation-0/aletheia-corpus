import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement
import AbcConjecture.NumberFields.LiouvilleRule.WordsAndMirrors

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb ResData)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResData p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem frame_at_zero {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.BlockVariableName dep → M) :
    G.fr dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.fr]

omit [Fintype ι] [NeZero p] in
private theorem of_unitFrame : Matrix.of (unitFrame dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, unitFrame, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ} {E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)}
  (hξ : IsFrameRule ζ ξ κ) (hE : Unif fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem atomValue_zero (s t : G.Blk dep → ℝ≥0) (c : ℝ) :
    atomValue ξ E (unitFrame dep p) σ ⟨0, s, t, c⟩ = G.atP ζ E σ ⟨0, s, t, c⟩ := by
  simp only [atomValue, G.atP, frame_at_zero, of_unitFrame, hξ.base E _ hE]

private theorem eval_M_zero (hB : Nonempty (G.Blk dep)) (s : Scale) :
    (G.Scale.M dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) =
      (G.Scale.M dep s (V := ι → ZMod (p ^ n))).eval (G.atP ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.ScaleWordMirrors.le_eval_M s _ hB S, G.ScaleWordMirrors.le_eval_M s _ hB S]
  simp only [G.Scale.mβ, G.Scale.vol, LatticeWord.eval_inf, LatticeWord.eval_atom, atomValue_zero hξ hE]

private theorem eval_O_zero (hB : Nonempty (G.Blk dep)) (s : Scale) :
    (G.Scale.O dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) =
      (G.Scale.O dep s (V := ι → ZMod (p ^ n))).eval (G.atP ζ E σ) := by
  rw [G.Scale.O, G.Scale.O, LatticeWord.eval_inf, LatticeWord.eval_inf, eval_M_zero hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [LatticeWord.eval_sups_le, List.forall_mem_map, LatticeWord.eval_atom, G.Scale.cut, G.Scale.vol, atomValue_zero hξ hE]
end Zero

theorem movedValue : MovedValue := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.Blk dep => if G.Blk.l β ∈ T then (1 : ℝ≥0) else 0) = chi (above dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [chi, above, G.Blk.l, h]
  have scale : ((G.nb dep T : ℝ) * s.A - θ * s.N) * σ = ((above dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.ScaleWordMirrors.nb_eq_card_above₂, hA, hN]
    ring
  simp only [G.Scale.S, LatticeWord.eval_sup, LatticeWord.eval_inf, LatticeWord.eval_atom, eval_M_zero hC.jets d.unif σ hB s,
    eval_O_zero hC.jets d.unif σ hB s, G.bridgeG.val_M d hB hA, G.bridgeG.val_O d hB hA hN hΔ]
  simp only [pointSteps, atomValue, G.Scale.near, weight, scale]

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
