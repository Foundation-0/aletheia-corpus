/- Reading edition
Shows that the Gram pairing of a cone with a negated block is at least minus its mass. For
most good primes, the restriction of an approximant is close to that of a block in terms
of norms and total weight.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.C.ConeMassLowerBoundAndReducedDistance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling}

theorem Setup2.neg_mass_le_gram_cone (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (B : SignedDigitExpansion) :
    -ZeroEstimates.Cone.mass2 P n a ≤ pairing2 (w.toBase5.cone2 P n a E) (B.neg2 (w.A.res P)) :=
  w.toBase5.neg_mass_le_gram_cone P hP ha hE B

theorem Setup2.VanishingWeights.dist_restrict_le_forMostGoodPrimes {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (B : SignedDigitExpansion) :
    sc.ω.ForMostGoodPrimes sc.e fun P => dist (w.reduce2 P (J.Y X)) (w.reduce2 P (B.neg2 w.W)) ≤
      sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.W) ^ 2 + 2 * totalWeight5 sc.n a) := by
  have hN : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp : P ∈ w.SubFamily := J.supported4 (Finset.mem_coe.2 hP)
  obtain ⟨E, hESpec⟩ := w.exists_nondegenerate_mod_approx2 hSp (n := sc.n) (β := β) hX
  have hE : w.nearResidues P sc.n sc.τ E (fun o => lift2 (w.galoisConjugateBasis β) (X o)) := by
    refine nearResidues.mono hESpec ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have hPPowLeYPow : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPLeY _
    have hHat := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
    have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPPowLeYPow
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.toBase5.cone2 P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.reduce2 P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have hReductionNegEq : w.reduce2 P (B.neg2 w.W) = B.neg2 (w.A.res P) := by
    unfold SignedDigitExpansion.neg2
    rw [w.reduceAt_smul_renaming hSp, w.reduceAt_indexElement hSp]
  have hnB : norm2 (B.neg2 (w.A.res P)) = norm2 (B.neg2 w.W) := by
    rw [← hReductionNegEq]; exact (w.reduceAt_firstMoment_and_norm hSp _).2
  rw [hReductionNegEq]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  have hConeMassEq : ZeroEstimates.Cone.mass2 P sc.n a = totalWeight5 sc.n a :=
    cone_mass_eq_totalWeight w.uniform_zilber_pink_of_reduction P J.toBoundedStep.1 J.supp (sc.bounded2 P hP).1
  have hpos : -totalWeight5 sc.n a ≤ pairing2 c (B.neg2 (w.A.res P)) := by
    subst hc
    have h := w.neg_mass_le_gram_cone P h7 J.toBoundedStep (nearResidues.exists_uniform_multiplier_of_lifts hE) B
    rw [hConeMassEq] at h
    exact h
  have hnc : norm2 c ≤ norm2 (J.Y X) + sc.e := by
    have hDistTriangle := dist_triangle c (w.reduce2 P (J.Y X)) 0
    have hDistCLeE : dist c (w.reduce2 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm2 c = dist c 0 := rfl
    have hr0 : norm2 (w.reduce2 P (J.Y X)) = dist (w.reduce2 P (J.Y X)) 0 := rfl
    have hr : norm2 (w.reduce2 P (J.Y X)) = norm2 (J.Y X) := (w.reduceAt_firstMoment_and_norm hSp _).2
    linarith
  have hdc : dist c (B.neg2 (w.A.res P)) ≤
      √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.W) ^ 2 + 2 * totalWeight5 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_inner, hnB]
    have h0 := normOf_nonneg c
    nlinarith
  calc dist (w.reduce2 P (J.Y X)) (B.neg2 (w.A.res P))
      ≤ dist (w.reduce2 P (J.Y X)) c + dist c (B.neg2 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.W) ^ 2 + 2 * totalWeight5 sc.n a) :=
        add_le_add h1 hdc

end ZeroEstimates.Field.Quantitative2
