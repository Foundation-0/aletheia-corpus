module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.FiberFormula
import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.Ultraproduct

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem Tripod.exists_atomless (hM : M.mass = 1) {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M' : FiniteLengthSystem.{0} K) (φ : M.toPP.Hom M'.toPP)
      (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A) (L' : OnePoint K → FiberFiltration M'),
      Tripod p L' ∧ Atomless p L' ∧ (∀ s, dist (L' (rat p s)) (FiniteLengthSystem.mapFiltration₂ φ hφ (L (rat p s))) ≤ ε) ∧
      ∀ y, KeptByThreeGradings L y → KeptByThreeGradings L' (FiniteLengthSystem.mapFiltration₂ φ hφ y) := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small : ∀ n, TensorTripod.inversePrimePowWeight p i₀ 0 - TensorTripod.inversePrimePowWeight p i₀ n ≤ (⟨ε, hε.le⟩ : ℝ≥0) := fun n => by
    have : TensorTripod.inversePrimePowWeight p i₀ 0 < ε := by simpa [TensorTripod.inversePrimePowWeight] using hi
    exact (sub_le_self _ (TensorTripod.inversePrimePowWeight_pos i₀ n).le).trans this.le
  obtain ⟨M', φ, hφ, L', tripod, atomless, near, kept⟩ := TensorTripod.exists_limit (𝒰 := hyperfilter ℕ)
    (fun n => (TensorTripod.nonempty_stage hM hL i₀ n).some) small (fun n => ⟨_, mul_pos two_pos (TensorTripod.inversePrimePowWeight_pos i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        TensorTripod.spread_coins (fun j => (TensorTripod.inversePrimePowWeight_pos i₀ j).le) (TensorTripod.two_mul_weights_succ_le i₀)⟩) hM
  exact ⟨M', φ, hφ, L', tripod, atomless, fun s => near _, kept⟩
end AbcFoundations.JetTheory
