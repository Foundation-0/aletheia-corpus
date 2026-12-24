/- Reading edition
Shows that a Galois-twisted rational approximant family can be rebuilt with a larger
tolerance τ′ and the same outputs, increasing the error by an entropy-style term under
prime-size hypotheses.
-/

module
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Setup2.RationalApproximantFamily.of_radius_le (w : Setup2 L) {ω : PrimeWeights2} (hω : w.Support2 ω) {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε τ' h : ℝ} (J : w.RationalApproximantFamily ω β q n a R B e τ ε) (ha : IsDecreasingProfile n a)
    (hLeOne10 : ∀ m μ, a m μ ≤ 1) (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.RationalApproximantFamily ω β q n a R B (e + 4 * hKBound6 (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ hKBound6 t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.outputNode, J.fix,
    fun X hX => Setup2.PathApproximation.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (J.names X hX) le_rfl ?_
  intro P hP hPAux E hE
  have hTauNonneg : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, hE0⟩ := exists_nondegenerate_mod_approx2 w (hω hP) (n := n) (β := β) hX
  have hE0Tau : w.nearResidues P n τ E₀ (fun o => lift2 (w.galoisConjugateBasis β) (X o)) := hE0.mono (by push_cast; exact hq P hP)
  have hDisagreementLe : prob (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.disagreement_le_add2 hE0Tau]
  have hU : ∀ F : SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 F → Uniform2 fun o (_ : Unit) => F o := fun F hF => by
    have h' := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.toBase5.dist_conePoint_le_of_prob_ne P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast hLeOne10 m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.exists_uniform_multiplier_of_lifts) (hU E₀ hE0.exists_uniform_multiplier_of_lifts) (by linarith) hτ' (fun _ => hDisagreementLe)
  have hForallF : ∀ F : Unit → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.toBase5.coneSum2 P n (fun _ => a) F = w.toBase5.cone2 P n a (F ()) := by
    intro F
    simp only [ZeroEstimates.Setup2.coneSum2, Finset.univ_unique]
    exact finsetBoxSum_singleton _ _
  rw [hForallF, hForallF] at hd
  have hk : hKBound6 (2 * τ') (n * Real.log P) ≤ hKBound6 (2 * τ') h := by
    unfold hKBound6
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P n a E)
      ≤ dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P n a E₀) + dist (w.toBase5.cone2 P n a E₀) (w.toBase5.cone2 P n a E) :=
        dist_triangle _ _ _
    _ ≤ e + 4 * hKBound6 (2 * τ') h := by
      rw [dist_comm (w.toBase5.cone2 P n a E₀)]
      have := hPAux E₀ hE0Tau
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end ZeroEstimates.Field.Quantitative2
