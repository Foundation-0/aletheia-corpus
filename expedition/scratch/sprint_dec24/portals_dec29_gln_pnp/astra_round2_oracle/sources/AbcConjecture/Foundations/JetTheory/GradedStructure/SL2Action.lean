module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.GradedSubbundleFiber
import AbcConjecture.Foundations.HarderNarasimhan.LoweringGroup.DividedPowers

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}

omit [Infinite K] in
theorem exists_preSL2Structure (G : IntGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i, IsCompl (P i) (G.lt i))
    (c₂ : ∀ i, IsCompl (P i) (G.ge (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).mapEnd (G.fn (binomFn K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).mapEnd (G.fn (binomFn K 1 1 n)) ≤ P (j - n)) :
    ∃ S : PreSL2Structure M, S.toIntGrading = G ∧ (∀ i, (G.ge i).mapEnd (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, Splits (P i) (G.lt i) T) → (∀ i, Splits (P i) (G.ge (-i)) T) →
        S.Stable T := by
  obtain ⟨U, u, hu⟩ := LoweringGroup.exists_half G anti c₁ k₁
  obtain ⟨V, v, hv⟩ := LoweringGroup.exists_half G.rev anti (fun i => LoweringGroup.rev_lt G i ▸ c₂ i) fun n j => by
    have : (fun i => binomFn K (-1) 0 n (-i - 1)) = binomFn K 1 1 n := funext fun i => by
      simp only [binomFn]
      congr 2
      ring
    rw [LoweringGroup.rev_fn, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.rev.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, hv.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, hv.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.stab T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, LoweringGroup.rev_π] using hv.deg (-(i + l) - 1) l
  · simpa only [top, LoweringGroup.rev_π] using hv.low β (-(i + l) - 1) l
  · simpa only [LoweringGroup.rev_π] using hv.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.rev_ge, hv.flag]
  · exact hv.stab T (fun i => hT _) (fun i => LoweringGroup.rev_lt G i ▸ h₂ i) l
end AbcFoundations.JetTheory
