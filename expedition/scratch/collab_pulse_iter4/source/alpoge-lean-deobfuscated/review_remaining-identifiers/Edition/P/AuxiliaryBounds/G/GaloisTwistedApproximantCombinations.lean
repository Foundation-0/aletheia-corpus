/- Reading edition
Combines estimates for weighted box sums of rational approximations and a parameter
inequality to produce Galois-twisted approximant families and selector realizations for
convex combinations of profiles.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.C.ConjugateFoldedApproximation
public import P.AuxiliaryBounds.F.FieldGridHeightAndReductionDefects
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.AuxiliaryBounds.D.DecreasingProfileListSums
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.AuxiliaryBounds.U.UnitIntervalModelEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling}

private theorem fixed_polar_weighted_box_sum {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, InFixedPolar (y i)) : InFixedPolar (coneSum s fun i => c i • y i) := by
  show InFixedPolar ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, InFixedPolar (y i)) → InFixedPolar ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.isDense
      exact AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.zero_inFixedPolar
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.polar_weighted_box w.toLocalExpansionData.toExt).2.1 _ _ ((Ext.polar_weighted_box w.toLocalExpansionData.toExt).2.2 _ _ (hl i List.mem_cons_self))
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem weighted_box_sum_path_approx {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (c : ι → ℝ≥0) (ω : PrimeWeights2) (hω : w.Support2 ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ s, (x i).mean2 = 0) (hx : ∀ i ∈ s, w.PathApproximation (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (hBaseErrorLeOne : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.PathApproximation (coneSum s fun i => c i • x i) (2 * S) (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))
        (20 * N * e₀) ∧
      ω.ForMostGoodPrimes e₁ fun P => dist (w.reduce2 P (coneSum s fun i => c i • x i)) (coneSum s fun i => c i • w.reduce2 P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, hKDef⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀) with hHDef
  set m := w.supportedSet * S * Real.log (2 * S / e₀) with hmEq2
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hOneLeCoeff2 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD2.trans w.card_index_le_scale
  have hNPos7 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hScaleBound34 : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have hE0LeS : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have hNRLeS : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) hNPos.le
  have hDenomPos : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos hNPos 2)
  have hK : 0 < K := by rw [hKDef]; exact div_pos (pow_pos he₁ 2) hDenomPos
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have hHNonneg : 0 ≤ H := by
    have : (N : ℝ) * m = w.supportedSet * N * S * Real.log (2 * S / e₀) := by rw [hmEq2]; ring
    rw [hHDef]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ s → (w.isFiniteBasic y ∧ GridBounded y e₀ (R₀ + 2 * e₀) ∧ w.negativeDegreeIntegral y ≤ B₀ ∧
      |y.mean2| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.exists_grid_approx_of_path (w.pathApproximation_smul (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨hFixQ, hDigitSumMem, hDigitSumSpec, hListSpec, hDependsY, hTailSpec⟩ := w.foldr_combine_approx ω hω z (fun i => c i • x i) (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ hE0LeS hR₁ hNRLeS hK rfl (le_of_eq (by rw [hHDef, hmEq2]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).center2, ?_, ?_⟩, ?_⟩
  · have hr : IsBoundedBy ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold GridBounded at hDigitSumMem
      unfold IsBoundedBy
      exact ⟨hDigitSumMem.2.1, hDigitSumMem.2.2⟩
    refine (Ext.IsRat.center2 hFixQ hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) hNRLeS
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := hDigitSumSpec
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [hHDef, hmEq2]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).center2 ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (coneSum s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ hDependsY
          have hSubUnitMassOne : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
          rw [Branch2.dist_centered_eq_abs_first_moment hSubUnitMassOne]
          exact hListSpec
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have hSqrtEq : √(8 * S * K) = e₁ / N := by
      rw [hKDef, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', hNPos.ne']]
      exact Real.sqrt_sq (div_pos he₁ hNPos).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have hLengthMulBound : (s.toList.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have hKLambdaPos : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos2
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) hHNonneg) hKLambdaPos.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ hKLambdaPos, hKDef,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ hDenomPos]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hTailSpec hLengthMulBound fun P _ hP => ?_
    have h1 : dist (w.reduce2 P (coneSum s fun i => c i • x i)) (w.reduce2 P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.local_map_dist_le P _ _).trans ?_
      rw [dist_comm]
      exact hDependsY
    have h3 : dist ((s.toList.map fun i => w.reduce2 P (z i)).foldr (· ⊞₂ ·) 0)
        (coneSum s fun i => c i • w.reduce2 P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (coneSum s fun i => w.reduce2 P (z i)) _ ≤ _
      refine (dist_finset_box_sum_le_sum_dist s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.reduce2 P (z i)) (c i • w.reduce2 P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← w.prime_reduction_smul]
            exact (w.local_map_dist_le P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ hNPos).le
        _ = e₁ := by field_simp
    rw [hSqrtEq] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.reduce2 P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.reduce2 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem exists_weighted_sum_approximant {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.RationalApproximantFamily ω β q n (a i) R₀ B₀ e₀ τ ε₀) (hω : w.Support2 ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, IsDecreasingProfile n (a i)) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (hBaseErrorLeOne : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.RationalApproximantFamily ω β q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = coneSum s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hNPos7 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : Uniform2 X) => w.weighted_box_sum_path_approx s hs hN (fun i => (J i).Y X) c ω hω
    (fun i _ => RationalApproximantFamily.mean2 w (J i) hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ hBaseErrorLeOne he₁ hS hΛ
  refine ⟨{ Y := fun X => coneSum s fun i => c i • (J i).Y X
            eqv := ?_
            outputNode := fun X hX => w.fixed_polar_weighted_box_sum s c _ fun i _ => (J i).outputNode X hX
            fix := ?_
            approx := fun X hX => PathApproximation.mono w (hsum X hX).1 le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • coneSum s (fun i => c i • (J i).Y E) = coneSum s fun i => c i • (J i).Y (rename2 g E)
    rw [smul_finset_box_sum]
    exact congrArg (coneSum s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • coneSum s (fun i => c i • (J i).Y X) = coneSum s fun i => c i • (J i).Y X
    rw [smul_finset_box_sum]
    exact congrArg (coneSum s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have hUniformPrimeEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj ω s (fun _ => ε₀)
      (fun i P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n), w.nearResidues P n τ E (fun o => lift2 (w.galoisConjugateBasis β) (X o)) →
        dist (w.reduce2 P ((J i).Y X)) (w.toBase5.cone2 P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    unfold Setup2.EncodesPermutation
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hUniformPrimeEstimate (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      have hRenamed : Uniform2 E ∧ _ := hE
      show dist (w.reduce2 P (coneSum s fun i => c i • (J i).Y X))
        (w.toBase5.cone2 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.toBase5.cone_finset_weighted_sum P s a c ha hRenamed.1]
      have h3 : dist (coneSum s fun i => c i • w.reduce2 P ((J i).Y X)) (coneSum s fun i => c i • w.toBase5.cone2 P n (a i) E) ≤
          s.card * e₀ := by
        refine (dist_finset_box_sum_le_sum_dist s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.reduce2 P ((J i).Y X)) (c i • w.toBase5.cone2 P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              erw [AuxiliaryTheory.MetricCone.dist_smul_smul]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (coneSum s fun i => c i • w.reduce2 P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

private theorem weighted_sum_parameter_bounds {d supportedSet N T G e Λ G₀ e₀ : ℝ} (hOneLeCardD2 : 1 ≤ d) (hdc : d ≤ supportedSet) (hNPos7 : 1 ≤ N)
    (hT : 100 ≤ T) (hTLeG : T ≤ G) (hePos : 0 < e) (hELeInvT : e ≤ 1 / T) (hRatioPowLeLambda2 : (G / e) ^ 20 ≤ Λ) (he₀ : 0 < e₀)
    (hBaseErrorLeOne : e₀ ≤ 1) (hG₀ : 1 ≤ G₀) (hLogRatioLeT : Real.log (G₀ / e₀) ≤ T) (hN' : N ≤ Real.exp T)
    (hG : 50 * supportedSet * N ^ 2 * T * G₀ ≤ G) :
    2 * (N * (G₀ + 2)) ≤ G ∧
      N * G₀ + supportedSet * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀) ≤ G ∧
      d * (8 * (N * (G₀ + 2)) * N ^ 3 *
        (N * G₀ + supportedSet * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀))) / (e / 2) ^ 3 ≤ Λ := by
  set S := N * (G₀ + 2) with hSEq3
  have hOneLeCoeff2 : (1 : ℝ) ≤ supportedSet := hOneLeCardD2.trans hdc
  have hTPos4 : 0 < T := by linarith
  have he1 : e ≤ 1 := hELeInvT.trans (by rw [div_le_one hTPos4]; linarith)
  have hGPos : 0 < G := by linarith
  have hOneLeNT : (1 : ℝ) ≤ N * T := by nlinarith
  have hOneLeTGZero : (1 : ℝ) ≤ T * G₀ := by nlinarith
  have hScaledNSqTGNonneg : 0 ≤ supportedSet * N ^ 2 * T * G₀ := by positivity
  have hNSqLeNSqTG : N ^ 2 ≤ N ^ 2 * T * G₀ := by
    have : N ^ 2 * 1 ≤ N ^ 2 * (T * G₀) := mul_le_mul_of_nonneg_left hOneLeTGZero (by positivity)
    linarith [show N ^ 2 * (T * G₀) = N ^ 2 * T * G₀ by ring]
  have hNSqTGLeScaled : N ^ 2 * T * G₀ ≤ supportedSet * N ^ 2 * T * G₀ := by
    have : (0 : ℝ) ≤ N ^ 2 * T * G₀ := by positivity
    nlinarith
  have hNGLeNSqTG : N * G₀ ≤ N ^ 2 * T * G₀ := by
    have : N * G₀ * 1 ≤ N * G₀ * (N * T) := mul_le_mul_of_nonneg_left hOneLeNT (by nlinarith)
    nlinarith
  have hS0 : 0 < S := by rw [hSEq3]; nlinarith
  have hScaleBound34 : S ≤ 3 * N * G₀ := by rw [hSEq3]; nlinarith
  have hLogRatioNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by nlinarith))
  have hLogNLeT : Real.log N ≤ T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have hLogRatioLeThreeT : Real.log (2 * S / e₀) ≤ 3 * T := by
    have hRatioLeBound : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have hG0DivE0Pos : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hRatioLeBound
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) hG0DivE0Pos.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + T + T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * T := by linarith
  have hmid : supportedSet * N * S * Real.log (2 * S / e₀) ≤ supportedSet * N * (3 * N * G₀) * (3 * T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hScaleBound34 (by positivity)) hLogRatioLeThreeT hLogRatioNonneg (by positivity)
  have hProductEqNineScaled : supportedSet * N * (3 * N * G₀) * (3 * T) = 9 * (supportedSet * N ^ 2 * T * G₀) := by ring
  have hH : N * G₀ + supportedSet * N * S * Real.log (2 * S / e₀) ≤ G := by
    linarith [hNGLeNSqTG, hNSqTGLeScaled, hmid, hProductEqNineScaled, hG, hScaledNSqTGNonneg]
  have hTwoSLeG : 2 * S ≤ G := by linarith [hScaleBound34, hNGLeNSqTG, hNSqTGLeScaled, hG, hScaledNSqTGNonneg]
  refine ⟨hTwoSLeG, hH, ?_⟩
  refine le_trans ?_ hRatioPowLeLambda2
  have hN2 : N ^ 2 ≤ G := by linarith [hNSqLeNSqTG, hNSqTGLeScaled, hG, hScaledNSqTGNonneg]
  have hNCubeLeGSq : N ^ 3 ≤ G ^ 2 := by
    calc N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hNPos7 (by norm_num)
      _ = (N ^ 2) ^ 2 := by ring
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
  have hSLeG : S ≤ G := by linarith
  have hDLeG : d ≤ G := by
    have hN1 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hNPos7
    have hOneLeNSqTG : (1 : ℝ) ≤ N ^ 2 * T * G₀ := by linarith
    have : supportedSet * 1 ≤ supportedSet * (N ^ 2 * T * G₀) := mul_le_mul_of_nonneg_left hOneLeNSqTG (by linarith)
    linarith [show supportedSet * (N ^ 2 * T * G₀) = supportedSet * N ^ 2 * T * G₀ by ring]
  have hSumNonneg : 0 ≤ N * G₀ + supportedSet * N * S * Real.log (2 * S / e₀) := by positivity
  have hnum : d * (8 * S * N ^ 3 * (N * G₀ + supportedSet * N * S * Real.log (2 * S / e₀))) ≤ 8 * G ^ 5 := by
    calc d * (8 * S * N ^ 3 * (N * G₀ + supportedSet * N * S * Real.log (2 * S / e₀))) ≤
          G * (8 * G * G ^ 2 * G) := by
          refine mul_le_mul hDLeG (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSLeG (by norm_num)) hNCubeLeGSq
            (by positivity) (by positivity)) hH hSumNonneg (by positivity)) (by positivity) hGPos.le
      _ = 8 * G ^ 5 := by ring
  have hHalfECubePos : 0 < (e / 2) ^ 3 := by positivity
  have hGLeGDivE : G ≤ G / e := le_div_self hGPos.le hePos he1
  calc d * (8 * S * N ^ 3 * (N * G₀ + supportedSet * N * S * Real.log (2 * S / e₀))) / (e / 2) ^ 3 ≤
        8 * G ^ 5 / (e / 2) ^ 3 := div_le_div_of_nonneg_right hnum hHalfECubePos.le
    _ = 64 * (G / e) ^ 3 * G ^ 2 := by field_simp; ring
    _ ≤ 64 * (G / e) ^ 3 * (G / e) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hGPos.le hGLeGDivE 2)
          (mul_nonneg (by norm_num) (pow_nonneg (div_pos hGPos hePos).le 3))
    _ = 64 * (G / e) ^ 5 := by ring
    _ ≤ (G / e) ^ 15 * (G / e) ^ 5 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos hGPos hePos).le 5)
        have hr' : (100 : ℝ) ≤ G / e := by linarith
        calc (64 : ℝ) ≤ G / e := by linarith
          _ ≤ (G / e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    _ = (G / e) ^ 20 := by ring

theorem exists_weighted_sum_vanishing_weights {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.RationalApproximantFamily sc.ω β q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hω : w.Support2 sc.ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, IsDecreasingProfile sc.n (a i)) (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hc : ∀ i ∈ s, c i ≤ 1) (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀)
    (hε : N * ε₀ + sc.e / 2 ≤ sc.e) (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.supportedSet * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (hMeasurable2 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q)
    (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J' : w.VanishingWeights sc β q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = coneSum s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.hundred_le_T
  have hePos := sc.tPowInvPos
  have hELeInvT := sc.power_bound
  have hNPos7 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hTPos4 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hELeInvT.trans (by rw [div_le_one hTPos4]; linarith)
  have hNe : (N : ℝ) * e₀ ≤ 1 := by linarith
  have hBaseErrorLeOne : e₀ ≤ 1 := by
    have : e₀ ≤ (N : ℝ) * e₀ := le_mul_of_one_le_left he₀.le hNPos7
    linarith
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  obtain ⟨hTwoSLeG, hH, hΛ⟩ := weighted_sum_parameter_bounds hOneLeCardD2 w.card_index_le_scale hNPos7 hT sc.threshold_le_half hePos hELeInvT sc.card_le2 he₀ hBaseErrorLeOne hG₀
    hLogRatioLeT hN' hG
  obtain ⟨J', hJ'⟩ := w.exists_weighted_sum_approximant s hs hN a c J hω hε₀ ha hc hG₀ (by linarith) he₀ hBaseErrorLeOne (half_pos hePos)
    rfl hΛ
  obtain ⟨hMonoLeft, hMonoRight⟩ := RationalApproximantFamily.mono w J' (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    hTwoSLeG hH (by linarith) le_rfl (by linarith)
  have hSumEqListSum : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toRationalApproximantFamily := hMonoLeft, supported4 := hω, toBoundedStep := ?_, le_one := hle, supp := ?_, hat := hMeasurable2, q_le := hq },
    fun X => ?_⟩
  · rw [hSumEqListSum]
    exact bounded_step_list_sum _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul hTermNeZero)
  · show hMonoLeft.Y X = _
    rw [hMonoRight]
    exact hJ' X

theorem RationalApproximantFamily.raise_order_of_vanishing {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile 1 a)
    {R B e τ ε : ℝ} (J : w.RationalApproximantFamily ω β q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.RationalApproximantFamily ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, outputNode := J.outputNode, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have hNamesX := J.names X hX
  unfold Setup2.EncodesPermutation at hNamesX ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hNamesX le_rfl fun P _ hP E hE => ?_
  have hRenamed : Uniform2 E ∧ prob (fun o => E o ≠ w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (X o))) ≤ τ := hE
  have hReducedENondeg : Uniform2 (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) 1 ∘ E) := hRenamed.1.comp (balanced_reduce (p := (P : ℕ)) hn)
  have hGatherLiftEqImp : ∀ o, E o = w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (X o)) →
      (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) 1 ∘ E) o = w.primePowerReduction P 1 (lift2 (w.galoisConjugateBasis β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, AuxiliaryTheory.PrimeCoordinates.reduce2]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.SubFamily
    · rw [← w.castHom_gatherAt hP' hn, ZMod.castHom_apply]
    · simp [Setup2.primePowerReduction, hP']
  have hpr : prob (fun o => (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) 1 ∘ E) o ≠ w.primePowerReduction P 1 (lift2 (w.galoisConjugateBasis β) (X o))) ≤
      prob (fun o => E o ≠ w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (hGatherLiftEqImp o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.toBase5.cone2 P n a E = w.toBase5.cone2 P 1 a (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) 1 ∘ E) := by
    unfold ZeroEstimates.Setup2.cone2
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.layered_digit_sum_truncate (w.toBase5.sys P h7) ha hn hRenamed.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.nearResidues P 1 τ (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) 1 ∘ E) (fun o => lift2 (w.galoisConjugateBasis β) (X o)) :=
    ⟨hReducedENondeg, hpr.trans hRenamed.2⟩
  exact hP _ hH

end Setup2

end ZeroEstimates.Field.Quantitative2
