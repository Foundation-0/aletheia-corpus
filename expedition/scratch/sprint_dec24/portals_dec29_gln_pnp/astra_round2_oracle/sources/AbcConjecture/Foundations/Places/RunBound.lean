module

public import AbcConjecture.Foundations.Places.LocalData.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.Defs
import AbcConjecture.Foundations.Places.RunBound.MainInequality

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem Full.exists_coupling_of_chain (Z : Full) (D : ∀ ℓ : Nat.Primes, Z.Local ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.partitionPartyModelAtZero.steps) (h0 : S 0 = HarderNarasimhan.directSumSub U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ PP.Sub.col (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, IsCouplingForMatrix (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FiniteLengthSystem.lg (U j)) fun i : Fin n => FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).bars.bar (S (i + 1)))
        ((D ℓ).bars.bar (S i) ⊔ PP.Sub.col (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (couplingLogRatioSumCost (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : RunBound.IsRun (fun j => Z.F (x j)) b v S := ⟨h0.trans (RunBound.directSum_eq_span_one _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := RunBound.exists_isCoupling_le_couplingEntropy (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.sum_shares Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * RunBound.windowIndex (D ℓ) v S a.2)
    fun a ε hε => RunBound.exists_coupling_le_couplingEntropy_add hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (RunBound.tendsto_windowIndex (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ hϑ using le (P, ⟨ϑ, hϑ⟩)

end AbcFoundations
