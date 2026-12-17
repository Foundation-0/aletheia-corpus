/- Reading edition
Extracts iterate budget inequalities from the growth hypothesis and combines them with
core estimates to prove the lifted pair height bounds.
-/

module
public import P.Arithmetic.D.DualDerivationBasisForBoundedPairs
import P.Arithmetic.L.LangVojtaBoundsFromPairHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
  ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (withDerivationBasis alg_of_size_mono2 val_eq_phi_of_mem23 val_mul_of_mem aeval_mem_and_val_eq5 log_height_le_of_cross_mul_eq
  log_abs_discr_nonneg36)

namespace LiftedPairHeightBounds

theorem iterate_and_comp_le_of_iterate_le {g s : ℕ} {G : ℕ → ℕ} (hG : ShiftChainCondition (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    G^[(g + 1) * G g] g ≤ s ∧ G (G g) ≤ s := by
  have h1 := hG.val_add_le g
  have h2 := hG.val_add_le (G g)
  refine ⟨(hG.iterate_mono_in_count (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans hs, ?_⟩
  have h3 : G^[2] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.iterate_mono_in_count ((show 2 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  exact h3.trans hs

end LiftedPairHeightBounds

theorem lifted_pair_height_bounds2 : EffectiveTranscendence.LiftedPairHeightBounds := by
  intro hS s N e err hC hSumLe hG2 g P T m k r f p q hB hF _ hq F _ _ y hy
  obtain ⟨G, hG, hHeight, hHG, -, hs⟩ := hC g
  obtain ⟨hsj, hss⟩ := LiftedPairHeightBounds.iterate_and_comp_le_of_iterate_le hG hs
  have hmLe : m ≤ g := by have := hB.2.1; omega
  have hDiscNonneg := log_abs_discr_nonneg36 F
  have hSum := hSumLe g (finrank ℚ F) _ hDiscNonneg
  have hLogNonneg : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hLogMono : (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by have : (m : ℝ) ≤ g := (by exact_mod_cast hmLe); linarith) hLogNonneg
  have hErrNonneg : (0 : ℝ) ≤ m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hSum) (Nat.cast_nonneg _)
  by_cases hf : f = 0
  · right
    have hEvalZero : (fun i => aeval y (p i)) = 0 := funext fun i => hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [hEvalZero, logHeight_zero, zero_div]
    have h1 := LangVojtaReduction.truncCount_nonneg P y
    have h2 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ m * P.truncCount2 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h4 : (0 : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) hLogNonneg
    beta_reduce
    linarith
  rcases Dual.exists_dual_basis_point_height_transfer hS hG2 hB hF F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.truncCount2 (z.val ∘ P.x) +
      (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
    hHG g g (s g) (N g) _ (withDerivationBasis P b) T m k r _ hT hB' hD hF' hf' hsj F z hz
  have hA := (hHeight g (withDerivationBasis P b) T m k r _ hT hB' hD).1
  have hgs : g ≤ s g := le_trans (hG.le_growth_iterate 2 g) hss
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz.generic2 _ (alg_of_size_mono2 hgs (hB.1.2.2.1 c))
  have hmem : ∀ i, f i / δ ^ m ∈ z.A :=
    fun i => hz.generic2 _ (alg_of_size_mono2 ((hG.le_growth_iterate 1 _).trans hss) (hA i))
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := hG.val_inv_of_alg_of_size_ne_zero hB.1.2.1 hss hz.generic2 (hA i₀) hf₀
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have hp : logHeight (fun i => aeval (z.val ∘ P.x) (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_le_of_cross_mul_eq hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := aeval_mem_and_val_eq5 z P.x hxA (p i)
    have hj := aeval_mem_and_val_eq5 z P.x hxA (p j)
    simp only [Function.comp_apply]
    rw [show (fun c => z.val (P.x c)) = z.val ∘ P.x from rfl] at hi hj
    rw [← hi.2, ← hj.2, ← val_mul_of_mem z hi.1 (hmem j), ← val_mul_of_mem z hj.1 (hmem i), hK]
  have hp' := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (finrank ℚ F))
  beta_reduce
  linarith

end ArithmeticCore.EffectiveTranscendence
