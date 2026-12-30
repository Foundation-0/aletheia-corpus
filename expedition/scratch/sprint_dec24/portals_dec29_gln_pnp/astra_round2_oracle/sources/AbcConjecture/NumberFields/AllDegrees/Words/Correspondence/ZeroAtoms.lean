import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (ResData)

namespace ZeroAtoms

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev atZero (V : Type) [Zero V] : G.Atom dep Unit → G.Atom dep V := G.Atom.map fun _ => (0 : V)

theorem map_infs {α β : Type} (f : α → β) (x : LatticeWord α) (l : List (LatticeWord α)) :
    (LatticeWord.infs x l).map f = LatticeWord.infs (x.map f) (l.map (LatticeWord.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeWord.inf (y.map f)) ih

theorem map_sups {α β : Type} (f : α → β) (x : LatticeWord α) (l : List (LatticeWord α)) :
    (LatticeWord.sups x l).map f = LatticeWord.sups (x.map f) (l.map (LatticeWord.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (LatticeWord.sup (y.map f)) ih

variable (dep) (s : Scale) (V : Type) [Zero V]

theorem map_M : (G.Scale.M dep s (V := Unit)).map (atZero V) = G.Scale.M dep s (V := V) := by
  unfold G.Scale.M
  split
  · rfl
  · rw [map_infs, List.map_map]
    rfl

theorem map_O : (G.Scale.O dep s (V := Unit)).map (atZero V) = G.Scale.O dep s (V := V) := by
  show LatticeWord.inf (LatticeWord.map _ _) (LatticeWord.map _ _) = _
  rw [map_M, map_sups, List.map_map]
  rfl

theorem map_S_cut (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.Scale.S dep s (V := Unit) (.c ω γ)).map (atZero V) = G.Scale.S dep s (V := V) (.c ω γ) := by
  show LatticeWord.sup (LatticeWord.inf (LatticeWord.map _ _) _) (LatticeWord.map _ _) = _
  rw [map_M, map_O]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem fr_zero {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.BlockVariableName dep → M) :
    G.fr dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.fr]

omit [Fintype ι] [NeZero p] in
theorem of_unitFrame : Matrix.of (unitFrame dep p) = 1 := by
  ext α γ
  simp [unitFrame, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem atomValue_atZero (hc : Continued ζ ξ κ l) (hE : Unif fun ω α => E α ω) (σ : ℝ) :
    atomValue ξ E (unitFrame dep p) σ ∘ atZero (ι → Witt p) = G.atP ζ E σ ∘ atZero (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, atomValue, G.atP, G.Atom.map]
  rw [fr_zero, fr_zero, of_unitFrame, hc.jets.base E _ hE]

end ZeroAtoms
open ZeroAtoms in
theorem zeroAtoms : ZeroAtoms := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := atomValue_atZero hc hE σ
  have hM : (G.Scale.M dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) =
      (G.Scale.M dep s (V := ι → ZMod (p ^ n))).eval (G.atP ζ E σ) := by
    rw [← map_M dep s (ι → Witt p), ← map_M dep s (ι → ZMod (p ^ n)), LatticeWord.eval_map, LatticeWord.eval_map, key]
  have hO : (G.Scale.O dep s (V := ι → Witt p)).eval (atomValue ξ E (unitFrame dep p) σ) =
      (G.Scale.O dep s (V := ι → ZMod (p ^ n))).eval (G.atP ζ E σ) := by
    rw [← map_O dep s (ι → Witt p), ← map_O dep s (ι → ZMod (p ^ n)), LatticeWord.eval_map, LatticeWord.eval_map, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [baseLength, G.relLengthModPrime, hM, hO]
  · rw [← map_S_cut dep s (ι → Witt p), ← map_S_cut dep s (ι → ZMod (p ^ n)), LatticeWord.eval_map, LatticeWord.eval_map, key]

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
