/- Reading edition
Shows good combined points survive reindexing slots along an equivalence, bounds the
probability a transvection disagrees with its linear formula, and defines transvected slot
families.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.T.TowerProfilesAndReindexing
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.AuxiliaryBounds.B.BoxEstimatesForConjugateBases

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.TowerProfiles
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem isGoodCombinedPoint_reindex (w : Setup2 L) (sc : InfiniteDepthScaling) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, IsDecreasingProfile sc.n (a k)) {V : σ → SampleDomain → 𝓞 L} {x : w.W.M.F} (h : w.IsGoodCombinedPoint sc a V x) :
    w.IsGoodCombinedPoint sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, PrimeWeights2.ForMostGoodPrimes.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨hENondeg, hESpec⟩ := hE
  let e' : τ × (L ≃ₐ[ℚ] L) ≃ σ × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e (Equiv.refl _)
  have hNondegPerm : Uniform2 fun o k => E (e'.symm k) o := Uniform2.reindex3 (by convert hENondeg) e'.symm.injective
  have hp' : ∀ α τ', prob (fun o => E (e'.symm (α, τ')) o ≠ w.primePowerReduction P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := hESpec (e.symm α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert hNondegPerm, hp'⟩
  have hb := ZeroEstimates.TowerProfiles.boxSum_reindex w.toBase5 P sc.n e' ha hNondegPerm
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (coneSum Finset.univ fun t : τ × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P sc.n (a (e t.1, t.2)) (E t)) =
      coneSum Finset.univ fun k => w.toBase5.cone2 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.reduce2 P x)) hb').le.trans hd

theorem lift_sub_mul_error_le (w : Setup2 L) (component2 : L ≃ₐ[ℚ] L) {hU2 secondModulus : ℕ} [NeZero hU2] [NeZero secondModulus]
    {X : SampleDomain → ResidueVector w.D hU2} {Y : SampleDomain → ResidueVector w.D secondModulus} (h : Uniform2 (pair2 X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.supportedSet ^ 3 * NumberField.house (π : L) * secondModulus ≤ τ * hU2) :
    prob (fun ω => w.galoisIntegerLift 1 (w.shiftByIntegralVector component2 X fun o => -(π * w.galoisIntegerLift component2 Y o)) ω ≠
      w.galoisIntegerLift 1 X ω + (component2⁻¹ • (-π)) * w.galoisIntegerLift 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.1 h
  have hb := w.reduction8.conjugate_basis_bound component2
  set t : SampleDomain → 𝓞 L := fun o => -(π * w.galoisIntegerLift component2 Y o) with htDef
  have hi : Indep X t :=
    hXY.mono (Locality.factors_through_self X)
      (Locality.determined_comp Y (fun y => -(π * lift2 (w.galoisConjugateBasis component2) y)))
  have hc0 : 0 ≤ w.supportedSet ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hB : ∀ o, maxCoordAbs (w.galoisConjugateBasis component2) (t o) ≤ ⌊w.supportedSet ^ 3 * NumberField.house (π : L) * secondModulus⌋₊ := by
    intro o
    apply Nat.le_floor
    have hneg : maxCoordAbs (w.galoisConjugateBasis component2) (t o) = maxCoordAbs (w.galoisConjugateBasis component2) (π * w.galoisIntegerLift component2 Y o) := by
      simp [htDef, maxCoordAbs, map_neg, Int.natAbs_neg]
    rw [hneg]
    refine (hb.maxCoordAbs_mul_le π _).trans ?_
    have hY : (maxCoordAbs (w.galoisConjugateBasis component2) (lift2 (w.galoisConjugateBasis component2) (Y o)) : ℝ) ≤ secondModulus := by
      exact_mod_cast (maxCoordAbs_integerLift_lt (w.galoisConjugateBasis component2) (Y o)).le
    exact mul_le_mul_of_nonneg_left hY hc0
  have hw := prob_integerLift_shift_ne_le (w.galoisConjugateBasis component2) hX hi hB
  have hsub : ∀ ω, (w.galoisIntegerLift 1 (w.shiftByIntegralVector component2 X t) ω ≠ w.galoisIntegerLift 1 X ω + (component2⁻¹ • (-π)) * w.galoisIntegerLift 1 Y ω) →
      lift2 (w.galoisConjugateBasis component2) (shiftByElement (w.galoisConjugateBasis component2) (X ω) (t ω)) ≠ lift2 (w.galoisConjugateBasis component2) (X ω) + t ω := by
    intro ω hNe heq
    apply hNe
    have h1 : w.galoisIntegerLift component2 (w.shiftByIntegralVector component2 X t) ω = w.galoisIntegerLift component2 X ω + t ω := heq
    rw [w.galoisIntegerLift_eq_smul component2, w.galoisIntegerLift_eq_smul component2 X] at h1
    have h2 := congrArg (fun z => component2⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, htDef]
    simp only [w.galoisIntegerLift_eq_smul component2 Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  refine (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono hsub).trans (hw.trans ?_)
  have hq : (0 : ℝ) < hU2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hU2)
  have hfl : (⌊w.supportedSet ^ 3 * NumberField.house (π : L) * secondModulus⌋₊ : ℝ) ≤ w.supportedSet ^ 3 * NumberField.house (π : L) * secondModulus :=
    Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg _))
  rw [div_le_iff₀ hq]
  have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfl hD]

def combinedFamily2 (w : Setup2 L) (component2 : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {hU2 secondModulus : σ → ℕ}
    (A : Finset σ) (U : ∀ α, SampleDomain → ResidueVector w.D (hU2 α)) (values4 : ∀ α, SampleDomain → ResidueVector w.D (secondModulus α)) :
    ∀ k : σ ⊕ σ, SampleDomain → ResidueVector w.D (ZeroEstimates.TowerProfiles.sumModuli hU2 secondModulus k)
  | .inl β => if β ∈ A then w.shiftByIntegralVector component2 (U β) (fun o => -(π * w.galoisIntegerLift component2 (values4 β) o)) else U β
  | .inr β => values4 β

end ZeroEstimates.Field.Quantitative2.TowerProfiles
