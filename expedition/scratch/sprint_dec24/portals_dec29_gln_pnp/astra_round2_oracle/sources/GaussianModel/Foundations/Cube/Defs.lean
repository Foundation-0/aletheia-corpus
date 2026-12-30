import GaussianModel.Foundations.Cube.RingAction
import GaussianModel.Foundations.Cube.Height.Defs
import GaussianModel.Foundations.Cube.Volumes.Defs
import GaussianModel.Foundations.Flag.Defs

noncomputable section
namespace GaussianFoundations.Cube
open GaussianFoundations.Cost MeasureTheory
open scoped symmDiff

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P]

abbrev Op (A s : Type) [Ring A] := MonoidAlgebra A (Equiv.Perm (s → Bool))

variable (s) in
def order (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) : Subring (RealShiftAlgebra (Op A s)) :=
  Subring.closure {x | ∃ a g e, Φ.Small v a e ∧ x = AddMonoidAlgebra.single e (MonoidAlgebra.single g a)}

variable (s) in
structure Fibre (Φ : Coeffs K A) (v : P → AbsoluteValue K ℝ) (C D : ℝ) where
  L : Lin
  [ranked : Ranked L]
  [complete : Complete L]
  [module : Module (Op A s) L.M]
  [acts : Acts (Op A s) L]
  y : Finset s → Flag (L.Sub Unit)
  mean (Z) : (y Z).mean = 0
  opposite (Z) : ∀ᵐ p ∂(y Z).joint (y Zᶜ), p.1 + p.2 = 0
  norm (Z) : ‖y Z‖ ^ 2 = D * Fintype.card s
  pair (Z Z') : D * (Fintype.card s - 2 * (Z ∆ Z').card) ≤ (y Z).pair (y Z')
  tail (Z Z') (a : ℝ) : (Z ∆ Z').card = 1 → 0 ≤ a →
    ∫ p, max (p.1 - p.2 - a) 0 ∂(y Z).joint (y Z') ≤ C * Real.exp (-a)
  equivariant (a : A) (g : Equiv.Perm (s → Bool)) (Z Z') : loc g g * swap Z = swap Z' * loc g g →
    ∀ t, ∀ x ∈ y Z t, (MonoidAlgebra.single g a : Op A s) • x ∈ y Z' t
  J : Type
  c : J → L.Sub Unit
  top_mem : ⊤ ∈ Set.range c
  step_mem (Z t) : y Z t ∈ Set.range c
  lengths : Lengths (fun p : Option P => order s Φ (p.elim (zero K) v))
    fun _ _ _ _ f C => rk (image f (const fun k => c (C k)))

attribute [instance] Fibre.ranked Fibre.complete Fibre.module Fibre.acts

end GaussianFoundations.Cube
