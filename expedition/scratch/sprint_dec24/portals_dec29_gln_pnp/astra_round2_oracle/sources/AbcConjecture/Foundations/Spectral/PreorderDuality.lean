module

public import AbcConjecture.Foundations.Spectral.Preorder
public import AbcConjecture.Foundations.Spectral.PlacedFunctional
import AbcConjecture.Foundations.Spectral.PreorderDuality.Duality

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
variable {O : ThresholdClass} [Nonempty V]

theorem TensorLeModOne.sum_le_tensorDirectSum {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, TensorLeModOne O (S i) (T i)) : TensorLeModOne O (∑ i, S i) (tensorDirectSum T) :=
  OrderDual.tLe_sum_directSum hT h

theorem PFun.Mod.le' {P : Type} {F : PFun P} (hF : F.Mod O) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : TensorLeModOne O S T) (y : V → P) : F.val (at' S y) ≤ F.val (at' T y) := by
  rcases eq_or_ne S 0 with rfl | hS0
  · rw [F.zero]
    exact F.nonneg _
  obtain ⟨q, hq, hS⟩ := exists_integral_smul S
  have hq' : (q : ℚ) ≠ 0 := by positivity
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.smul_left q) hS (smul_ne_zero hq' hS0) y

theorem TensorLeModOne.of_points {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : PFun V, F.Mod O → F.val (at' S id) ≤ F.val (at' T id)) : TensorLeModOne O S T := by
  inhabit V
  exact OrderDual.tLe_of_points hT h0 h

end AbcFoundations
