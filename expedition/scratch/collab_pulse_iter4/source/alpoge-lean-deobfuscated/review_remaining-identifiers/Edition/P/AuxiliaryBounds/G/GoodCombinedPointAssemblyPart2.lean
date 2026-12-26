/- Reading edition
Assembles good combined points from normalization data, monotonicity of residue nearness
and prime power scale bounds. Distance estimates for low residues and tower sums show
glued points stay within fixed multiples of the error.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.ZeroEstimates.M.MixedRadixResidueSplitting
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.G.GoodPointShiftStability
public import P.AuxiliaryBounds.G.GoodCombinedPointsOverNumberRings
public import P.AuxiliaryBounds.C.CombinedPointWeightedSums
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.B.BoxSumReindexingLemmas
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.G.GoodPrimeConjugateResidueApproximation
public import P.ZeroEstimates.I.IntegerLiftModulusDecomposition
public import P.AuxiliaryBounds.G.GoodCombinedPointAssembly

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.GoodPointAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem admissible_weights_zero2 (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem residueNear_mono {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε ε' : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : ν → SampleDomain → 𝓞 L} (h : w.conjugatesNearResidues P n ε E V)
    (hε : ε ≤ ε') : w.conjugatesNearResidues P n ε' E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans hε⟩

theorem primePower_scale_bounds {sc : InfiniteDepthScaling} {P : Nat.Primes} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hPPowLeYPow : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPLeY _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.eps_pos
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.tLe
    have he := sc.power_bound
    have hT := sc.hundred_le_T
    have he0 := sc.tPowInvPos
    have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg he0.le (by linarith)) hEDivTLeOne
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hPPowNonneg : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

theorem goodCombinedPoint_single {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    w.IsGoodCombinedPoint sc (singleConjugateProfile β fun _ : Unit => a) (fun _ => w.galoisIntegerLift 1 X) (J.Y X) := by
  classical
  have he : sc.e ≤ 1 / 10 := by
    have h1 := sc.power_bound
    have hT := sc.hundred_le_T
    have : 1 / sc.T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨Setup2.RationalApproximantFamily.mean2 w J.toRationalApproximantFamily hX, J.approx X hX, ?_⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (J.names X hX) he fun P _ hP E hE => ?_
  have hu : Uniform2 (E ((), β)) :=
    @nondegenerate_apply_of_nondegenerate2 _ _ (@instDecidableEqProd _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))) _ _ _ hE.1 ((), β)
  have hIntegerLiftCondition : w.nearResidues P sc.n sc.τ (E ((), β)) (fun o => lift2 (w.galoisConjugateBasis β) (X o)) := by
    refine ⟨hu, ?_⟩
    have h2 := hE.2 () β
    have e : ∀ o, β • w.galoisIntegerLift 1 X o = lift2 (w.galoisConjugateBasis β) (X o) := fun o => (w.galoisIntegerLift_eq_smul β X o).symm
    simpa only [e] using h2
  have hEstimateAtBeta := w.cone_singleConjugate_eq_boxSum β P sc.n (b := fun _ : Unit => a) (fun _ => J.toBoundedStep) E hE.1
  change dist _ (w.toBase5.coneSum2 P sc.n _ E) ≤ _
  rw [hEstimateAtBeta]
  rw [Finset.univ_unique]
  simp only [coneSum, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, box_zero]
  exact hP _ hIntegerLiftCondition


theorem goodCombinedPoint_of_normalization (sc sc' : InfiniteDepthScaling) (hEq15 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (hTLe22 : sc.T ≤ sc'.T) (hc : w.supportedSet ≤ sc.T) (hOneLeE4 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (hErrorSumLe3 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (hLogBound28 : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeightsFamily sc M a) {Y : SampleDomain → ResidueVector w.D M} (hY : Uniform2 Y) :
    w.IsGoodCombinedPoint sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) (fun _ => w.galoisIntegerLift 1 Y) (w.sumVanishingWeights J Y) := by
  classical
  have hOneLeCardD : 1 ≤ Fintype.card w.D := by rw [w.card_index_eq_finrank2]; exact Module.finrank_pos
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.card_index_eq_finrank2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hScaleBound := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have he0 := sc.tPowInvPos
  have hExistsZeta : ∀ τ₀ : L ≃ₐ[ℚ] L, ∃ ζ : w.RationalApproximantFamily sc'.ω τ₀ M sc'.n (a τ₀) sc.G sc.G sc.e sc'.τ sc.e,
      ζ.Y = (J τ₀).Y := fun τ₀ => by
    rw [hEq15, hn']
    exact Setup2.RationalApproximantFamily.mono w (J τ₀).toRationalApproximantFamily le_rfl le_rfl le_rfl hτ' le_rfl
  choose ζ hζ using hExistsZeta
  have hYEqBoxSum : w.sumVanishingWeights J Y = coneSum Finset.univ fun τ₀ => (ζ τ₀).Y Y := by
    simp only [Setup2.sumVanishingWeights, hζ]
  rw [hYEqBoxSum]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.supportedSet * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hFiftyMulNonneg : 0 ≤ 50 * w.supportedSet := by linarith
    have hTMulGNonneg : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.supportedSet * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.supportedSet * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 hFiftyMulNonneg) hTMulGNonneg
      _ = 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have hOmegaSupported2 : w.Support2 sc'.ω := by rw [hEq15]; exact (J 1).supported4
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), IsDecreasingProfile sc'.n (a α.2) := fun α => by
    rw [hn']; exact (J α.2).toBoundedStep
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h => absurd rfl (h α.2 (Finset.mem_univ _))
  exact Setup2.good_combined_point_of_boxSum w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard hOneLeCardD (fun τ₀ => ((), τ₀)) (fun i _ j _ h => congrArg Prod.snd h)
    (fun i => a i.2) ha0 hst (q := fun _ => M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ hOmegaSupported2 he0.le
    (fun _ => Y) (fun _ _ => hY) (fun _ => w.galoisIntegerLift 1 Y) (fun _ _ => rfl) he0 hErrorSumLe3 hOneLeE4 (by linarith) hLogBound28 hN' hG

end ZeroEstimates.Field.Quantitative2.GoodPointAssembly

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem Setup2.dist_lowResidue_glue_le (sc : InfiniteDepthScaling) (hc : w.supportedSet ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {targetModulus v' q : ℕ} [NeZero targetModulus] [NeZero v'] [NeZero q] (hq : q = targetModulus * v')
    (JB : w.VanishingWeights sc β q b) (hVanishingWeights : w.VanishingWeights sc β targetModulus b) (X : SampleDomain → ResidueVector w.D q) (hX : Uniform2 X) :
    dist (JB.Y X ⊞₂ partitionValue w.W (fun o => highResidues targetModulus v' (X o)))
      (hVanishingWeights.Y (fun o => reduceCoords targetModulus (X o)) ⊞₂ partitionValue w.W (fun o => highResidues targetModulus v' (X o))) ≤ 50 * sc.e := by
  classical
  have hConstantEqOneMulOne : targetModulus = 1 * targetModulus * 1 := by ring
  obtain ⟨affine_height_le_projection_add_const, htop, hind⟩ :=
    nondegenerate_pair_iff.1 (nondegenerate_low_high_pair (m0 := 1) (M := targetModulus) (v₁ := 1) hConstantEqOneMulOne hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.card_index_eq_finrank2]; exact Module.finrank_pos
  have hx := GoodPointAssembly.goodCombinedPoint_single w hVanishingWeights affine_height_le_projection_add_const
  have hx' := GoodPointAssembly.goodCombinedPoint_single w JB hX
  refine w.dist_shift_good_points_le JB.supported4 hc (ν := Unit) (a := singleConjugateProfile β fun _ => b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c => (targetModulus : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold singleConjugateProfile
    split_ifs
    · exact JB.toBoundedStep
    · exact GoodPointAssembly.admissible_weights_zero2 _
  · intro i k μ
    unfold singleConjugateProfile
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hOneLeSubspaceConstant : (1 : ℝ) ≤ targetModulus := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne targetModulus)
    have hVPos : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have hVLeQ : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log hVPos hVLeQ
    have hlq := JB.q_le
    have hTLeG := sc.threshold_le_half
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    have h0 : ∀ t, ¬ (w.galoisIntegerLift 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 (fun o => reduceCoords targetModulus (X o)) t +
        (targetModulus : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (highResidues targetModulus v' (X t))) := fun t => by
      simp only [ne_eq, not_not, Nat.cast_one, one_mul]
      exact GoodPointAssembly.integerLift_eq_low_add_mul_high hq (w.galoisConjugateBasis 1) (X t)
    have hτ := sc.eps_pos
    have hp : prob (fun t => w.galoisIntegerLift 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 (fun o => reduceCoords targetModulus (X o)) t +
        (targetModulus : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (highResidues targetModulus v' (X t))) = 0 := by
      simp only [prob, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    obtain ⟨hr, hPowLe23⟩ := GoodPointAssembly.primePower_scale_bounds hP (q := targetModulus) hd hVanishingWeights.hat
    obtain ⟨E, hE, hI⟩ := GoodPointAssembly.exists_conjugates_near_residues2 w (JB.supported4 hP) sc.n hPowLe23 affine_height_le_projection_add_const htop.1 hind
    exact ⟨E, GoodPointAssembly.residueNear_mono w hE hr, hI⟩

theorem Setup2.goodCombinedPoint_tower_sum (sc sc₁ sc' : InfiniteDepthScaling) (g : ExtendedGridPoint) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.supportedSet ≤ sc.T) (hTLe22 : sc.T ≤ sc'.T) (hEq15 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hLoEq4 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (hOneLeE4 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (hErrorSumLe3 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (hLogBound28 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (hConstants2 : TowerConstants2 g Lp) (iA tA : ℕ) (hiALeTA : iA ≤ tA) (htA : tA ≤ g.K) {targetModulus : ℕ} [NeZero targetModulus]
    (hMeasurable2 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * targetModulus)
    (weightsA : w.VanishingWeights sc₁ 1 targetModulus (g.bandIndicatorProfile iA tA)) (hVanishingWeights : w.VanishingWeights sc σ targetModulus (hConstants2.truncatedDifferenceProfile iA))
    (Y : SampleDomain → ResidueVector w.D targetModulus) (hYNondeg : Uniform2 Y) :
    w.IsGoodCombinedPoint sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) i.2).toBoundedStep)
      (fun _ => w.galoisIntegerLift 1 Y) (weightsA.Y Y ⊞₂ hVanishingWeights.Y Y) := by
  exact GoodPointAssembly.isGoodCombinedPoint_of_rescaled_scale w sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc hTLe22 hEq15 hn' hLoEq4 hY' hτ' hOneLeE4 hErrorSumLe3
    hG' hLogBound28 σ hConstants2 iA tA hiALeTA htA hMeasurable2 weightsA hVanishingWeights Y hYNondeg

theorem Setup2.dist_tower_residue_le (sc sc₁ sc' : InfiniteDepthScaling) (g : ExtendedGridPoint) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) (hc : w.supportedSet ≤ sc.T) (hTLe22 : sc.T ≤ sc'.T) (hEq15 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (hLoEq4 : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (hOneLeE4 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (hErrorSumLe3 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (hLogBound28 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (hConstants2 : TowerConstants2 g Lp) (iA tA : ℕ) (hiALeTA : iA ≤ tA) (htA : tA ≤ g.K)
    {m0 M v₁ v' targetModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero targetModulus] [NeZero q]
    (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (hm0 : (m0 : ℝ) ≤ w.supportedSet) (hclo : w.supportedSet < sc.lo)
    (hMeasurable2 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (weightsA : w.VanishingWeights sc₁ 1 targetModulus (g.bandIndicatorProfile iA tA)) (hVanishingWeights : w.VanishingWeights sc σ targetModulus (hConstants2.truncatedDifferenceProfile iA))
    (J : w.VanishingWeightsFamily sc M (fun τ' => (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) τ').toBoundedStep))
    (X : SampleDomain → ResidueVector w.D q) (hX : Uniform2 X) :
    dist ((weightsA.Y (fun o => reduceCoords targetModulus (X o)) ⊞₂ hVanishingWeights.Y (fun o => reduceCoords targetModulus (X o))) ⊞₂
        partitionValue w.W (fun o => lowOuterResidues m0 M v₁ targetModulus (X o)))
      (w.sumVanishingWeights J (fun o => midResidues m0 M (X o)) ⊞₂ partitionValue w.W (fun o => lowOuterResidues m0 M v₁ targetModulus (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, hTop, hind⟩ := nondegenerate_pair_iff.1 (nondegenerate_mid_lowOuter_pair hA hq hX)
  obtain ⟨affine_height_le_projection_add_const, -, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_low_high_pair hA hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.card_index_eq_finrank2]; exact Module.finrank_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hOneLeMZero : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have hOneLeVOne : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have hScaleCondition := sc'.eps_pos
  have hMq : (M : ℝ) ≤ targetModulus := by
    have h1 : (1 : ℝ) ≤ m0 * v₁ := one_le_mul_of_one_le_of_one_le hOneLeMZero hOneLeVOne
    rw [hA]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)]
  have hCardYPowLeTauConstant : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * targetModulus :=
    hMeasurable2.trans (mul_le_mul_of_nonneg_left hMq hScaleCondition.le)
  have hx := GoodPointAssembly.goodCombinedPoint_of_normalization w sc sc' hEq15 hn' hτ' hTLe22 hc hOneLeE4 hErrorSumLe3 hG' hLogBound28 J hmid
  have hx' := w.goodCombinedPoint_tower_sum sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc hTLe22 hEq15 hn' hLoEq4 hY' hτ' hOneLeE4 hErrorSumLe3 hG' hLogBound28
    σ hConstants2 iA tA hiALeTA htA hCardYPowLeTauConstant weightsA hVanishingWeights (fun o => reduceCoords targetModulus (X o)) affine_height_le_projection_add_const
  have hOmegaSupported : w.Support2 sc'.ω := by rw [hEq15, ← hω]; exact weightsA.supported4
  have hBaseLeT : w.supportedSet ≤ sc'.T := hc.trans hTLe22
  refine w.dist_shift_good_points_le hOmegaSupported hBaseLeT (ν := Unit)
    (a := fun i => (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) i.2).toBoundedStep) ?_
    (fun i k μ => (J i.2).le_one k μ) hx hx' hTop.1 hTop ?_ (fun _ c => liftResiduePair (w.galoisConjugateBasis 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [hLoEq4]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).toBoundedStep
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ targetModulus := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log targetModulus := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := weightsA.q_le
    rw [hT] at hlq
    have hTLeG := sc'.threshold_le_half
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    have h0 : ∀ t, ¬ (w.galoisIntegerLift 1 (fun o => reduceCoords targetModulus (X o)) t ≠ (m0 : 𝓞 L) * w.galoisIntegerLift 1 (fun o => midResidues m0 M (X o)) t +
        liftResiduePair (w.galoisConjugateBasis 1) m0 M (lowOuterResidues m0 M v₁ targetModulus (X t))) := fun t => by
      simp only [ne_eq, not_not]
      exact integerLift_low_eq_mid_add_lowOuter hA hq (w.galoisConjugateBasis 1) (X t)
    have hp : prob (fun t => w.galoisIntegerLift 1 (fun o => reduceCoords targetModulus (X o)) t ≠ (m0 : 𝓞 L) *
        w.galoisIntegerLift 1 (fun o => midResidues m0 M (X o)) t + liftResiduePair (w.galoisConjugateBasis 1) m0 M (lowOuterResidues m0 M v₁ targetModulus (X t))) = 0 := by
      simp only [prob, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    have hCardYPowLeTauM : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact hMeasurable2
    obtain ⟨hr, hPowLe23⟩ := GoodPointAssembly.primePower_scale_bounds hP (q := M) hd hCardYPowLeTauM
    obtain ⟨E, hE, hI⟩ := GoodPointAssembly.exists_conjugates_near_residues2 w (hOmegaSupported hP) sc'.n hPowLe23 hmid hTop.1 hind
    exact ⟨E, GoodPointAssembly.residueNear_mono w hE hr, hI⟩

end ZeroEstimates.Field.Quantitative2
