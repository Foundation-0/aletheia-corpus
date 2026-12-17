/- Reading edition
Selects exponents from finite valuations and combines local triples, height estimates and
root constraint expansions to construct period representations with binary polynomial
certificates.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.Arithmetic.C.ConstraintFormDegreeBounds
import P.Arithmetic.W.WeightedLocalContributionEstimates
import P.NumberFields.B.BoundedIntegralPowerDecompositionPart2
import P.NumberFields.N.NumberFieldHeightRecursionProperties
import P.NumberFields.L.LogHouseProductAndNormBoundsPart2
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

open scoped BigOperators
open Classical
noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain
open ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace PeriodCoverReduction
variable {F : Type} [Field F] [NumberField F]

def IsFiberStable (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

def selectedExponent (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

def selectedMultiplicity (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

def finiteRelationIndex (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : RelationIndex3 r :=
  (j, some ⟨min (selectedExponent r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

theorem finite_relation_exponent_eq (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (finiteRelationIndex r (by omega) j o).e = selectedExponent r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [finiteRelationIndex, RelationIndex3.e, Option.elim, selectedExponent]
  split_ifs with h <;> omega

theorem selected_multiplicity_bounds {r o δ : ℕ} (hr : 2 ≤ r) (h : IsFiberStable r o δ) :
    0 < selectedMultiplicity r o ∧ δ ≤ selectedMultiplicity r o ∧ selectedExponent r o * selectedMultiplicity r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [selectedMultiplicity, selectedExponent]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

theorem eight_mul_scale_le_height {x : F} {t : ℕ} (hsize : (heightBoundFactor t : ℝ) * taylorJetHeightBound (order t) F ≤ StatementData.ht x)
    (hJetLarge : 40 ≤ taylorJetHeightBound (order t) F) : 8 * taylorJetHeightBound (order t) F ≤ StatementData.ht x := by
  have : (8 : ℝ) ≤ heightBoundFactor t := by
    have : 8 ≤ heightBoundFactor t := by
      simp only [heightBoundFactor, clippedFloor, exponentR2]; nlinarith [Nat.zero_le (order t)]
    exact_mod_cast this
  nlinarith

theorem four_mul_r_le_height_add_jet_bound {x : F} {t : ℕ} (hsize : (heightBoundFactor t : ℝ) * taylorJetHeightBound (order t) F ≤ StatementData.ht x)
    (hJetLarge : 40 ≤ taylorJetHeightBound (order t) F) : 4 * (clippedFloor t : ℝ) ≤ StatementData.ht x + taylorJetHeightBound (order t) F := by
  have : (clippedFloor t : ℝ) ≤ heightBoundFactor t := by
    have : clippedFloor t ≤ heightBoundFactor t := by
      have hm1 : 1 ≤ clippedFloor t := by unfold clippedFloor exponentR2; omega
      have h2 : 1 ≤ clippedFloor t ^ 2 + order t := by nlinarith
      simp only [heightBoundFactor]
      calc clippedFloor t = clippedFloor t * 1 := (mul_one _).symm
        _ ≤ clippedFloor t * (clippedFloor t ^ 2 + order t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ clippedFloor t := Nat.cast_nonneg _
  nlinarith

theorem rename_inl_frobenius_lift {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hCoordinateDependence : ∀ k : Fin 2, constantDepth 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) :
    rename (AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.mapCoordIndex Sum.inl hCoordinateDependence) (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) (PrimeFieldClosure p) h) =
      wittFrobeniusSubstitution p (fun _ : Fin 2 ⊕ ι => m + 1) (PrimeFieldClosure p) (rename Sum.inl h) := by
  have key : (rename (AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.mapCoordIndex Sum.inl hCoordinateDependence)).comp (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) (PrimeFieldClosure p)) =
      (wittFrobeniusSubstitution p (fun _ : Fin 2 ⊕ ι => m + 1) (PrimeFieldClosure p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow,
      ← AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.wittMap_rename_genericWitt (p := p) (K := PrimeFieldClosure p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (depPrime := constantDepth 2 (m + 1)) (φ := Sum.inl) hCoordinateDependence y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

theorem log_house_pow_le10 (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  induction n with
  | zero => simp [logHouse, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(CoordDual.log_house_product_and_norm_bounds F (x ^ n) x).1]

theorem prime_multiplicity_mul2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeMultiplicity2 v (x * y) = primeMultiplicity2 v x + primeMultiplicity2 v y := by
  unfold primeMultiplicity2
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem valuation_order_one13 (v : HeightOneSpectrum (𝓞 F)) : primeMultiplicity2 v (1 : 𝓞 F) = 0 := by
  unfold primeMultiplicity2; rw [Ideal.span_singleton_one]
  have hNotUnitIdeal : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hNotUnitIdeal (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem prime_multiplicity_pow (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : primeMultiplicity2 v (x ^ n) = n * primeMultiplicity2 v x := by
  induction n with
  | zero => simp [valuation_order_one13]
  | succ n ih => rw [pow_succ, prime_multiplicity_mul2 v (pow_ne_zero _ hx) hx, ih]; ring

theorem mem_prime_pow_of_le_valuation (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ primeMultiplicity2 v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem place_pos_of_ne_zero {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

theorem log_place_le_log_house2 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ logHouse x :=
  (Real.log_le_iff_le_exp (place_pos_of_ne_zero hx v)).2 (ArithmeticCore.NumberFields.CoordDual.Data2.BoundedPowerDecomposition.place_le_exp_logHouse v x)

theorem total_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ mass2 v := by
  have hWitness : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hWitness)

theorem two_le_ideal_approximation_constant : 2 ≤ idealApproximationConstant F := by
  unfold idealApproximationConstant
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (log_root_discriminant_nonneg F)
  have hOneLeSq : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

theorem pow_mul_exp_le_of_log_bounds {scale35 growth11 lv θ R G weight18 : ℝ} (projectiveDenominator : 0 < scale35) (hGrowthPos2 : 0 < growth11) (hR : 0 < R) (hG : 0 ≤ G) (hWeightNonneg18 : 0 ≤ weight18)
    (h1 : R * Real.log scale35 ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log growth11) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = weight18) :
    scale35 ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * weight18 + weight18 * (R + 1) * θ) ≤ growth11 ^ k * Real.exp (G * θ) := by
  have hLogLe : G * Real.log scale35 ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have hSumEq : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have hMulLe : weight18 * ((R + 1) * θ - 2 * R) ≤ weight18 * Real.log growth11 := mul_le_mul_of_nonneg_left h2 hWeightNonneg18
  have e1 : scale35 ^ n = Real.exp (n * Real.log scale35) := by rw [Real.exp_nat_mul, Real.exp_log projectiveDenominator]
  have e2 : growth11 ^ k = Real.exp (k * Real.log growth11) := by rw [Real.exp_nat_mul, Real.exp_log hGrowthPos2]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

theorem lift_mem_C {t : ℕ} (hCE : RootConstraintExpansion) (hAuxExists2 : auxiliaryPolynomialFamilyExists 3 (rootAuxiliaryOffset 3) (certificateDepth 3) (certificateSizeBound 3))
    (c : WeightedPolynomialPlaceData F (order t) (certificateWeightBound t) (Constraint (clippedFloor t)) (RelationIndex3 (clippedFloor t)) (RelationIndex3 (clippedFloor t)) Unit)
    (hρ : c.ρ = RelationIndex3.constraintPolynomial) (hw : c.w = lossWeight (clippedFloor t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)))
    (hLamLowerBound : ∀ f, c.lam f = depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) * f.lossWeight 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.multiplicityExponent (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)))
    (hMuEq6 : ∀ f, c.mu f = fun _ => f.multiplicityExponent (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) * f.lossWeight 0)
    (hUseUniv : ∀ f, c.use f = Finset.univ) (hE : c.E = auxiliaryDegreeAllowance (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t))) :
    ∀ (p : ℕ) [Fact p.Prime], certificateWeightBound t < p →
      ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ certificateWeightBound t ∧
        wittFrobeniusSubstitution p (fun _ : Constraint (clippedFloor t) => order t) (PrimeFieldClosure p) (rename .inl h) ∈
          Submodule.span (PrimeFieldClosure p) {P | c.admitsExpansions p P} * weightAtMost p _ (PrimeFieldClosure p) 1 (certificateWeightBound t) := by
  intro p _ hp
  have hr1 : 1 ≤ (clippedFloor t) := by unfold clippedFloor exponentR2; omega
  obtain ⟨hn1, -, hn3, hOrderBound, hDegBound⟩ := ConstraintFormBounds.DegreeEstimates3 t
  have hcd : certificateSizeBound 3 (certificateLevel t) ≤ certificateWeightBound t := Nat.le_add_left _ _
  have hsq := ConstraintFormBounds.twenty_mul_clipped_sq_le_degree t
  have hSqLtP : (clippedFloor t) ^ 2 < p := by omega
  have hNodeLtP : certificateSizeBound 3 (certificateLevel t) < p := by omega
  have hDegLe : ((auxiliaryDegreeAllowance (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) : ℕ) : ℝ) ≤ certificateWeightBound t := by
    exact_mod_cast hn3.trans (ConstraintFormBounds.depth_scaled_weight_le_degree t)
  have hk : 4 * ((clippedFloor t) ^ 2 + 2) * depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) + 1 ≤ certificateWeightBound t := by
    generalize depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) = C at hOrderBound hDegBound ⊢
    generalize clippedFloor t ^ 2 = hVolumeBound at hn1 hDegBound ⊢
    generalize certificateWeightBound t = k at hDegBound ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((periodSlopes v : ResidueClosureWittVectors p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : ResidueClosureWittVectors p)).coeff 0 = (z : PrimeFieldClosure p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) z
    have h2 : (2 : PrimeFieldClosure p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [periodSlopes] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, hhNonzero, hhom, hδ, hmem⟩ := hAuxExists2 (certificateLevel t) p (PrimeFieldClosure p) (fun j => (periodSlopes j : ResidueClosureWittVectors p)) ((clippedFloor t) ^ 2) hinj hSqLtP hNodeLtP
  refine ⟨h, δ, hhNonzero, hhom, hδ.trans hcd, ?_⟩
  have hCoordinateDependence : ∀ k : Fin 2, constantDepth 2 ((certificateDepth 3 (certificateLevel t)) + 1) k = (fun _ : Constraint (clippedFloor t) => (certificateDepth 3 (certificateLevel t)) + 1) (Sum.inl k) := fun _ => rfl
  have hEvalEq : ev (PrimeFieldClosure p) (constantDepth 2 ((certificateDepth 3 (certificateLevel t)) + 1)) (fun i => wittVariables p (fun _ : Constraint (clippedFloor t) => (certificateDepth 3 (certificateLevel t)) + 1) (PrimeFieldClosure p) (.inl i)) =
      rename (AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.mapCoordIndex Sum.inl hCoordinateDependence) :=
    AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.ev_genericWitt_eq_rename (p := p) (K := PrimeFieldClosure p) (dep := fun _ : Constraint (clippedFloor t) => (certificateDepth 3 (certificateLevel t)) + 1)
      (depPrime := constantDepth 2 ((certificateDepth 3 (certificateLevel t)) + 1)) (φ := Sum.inl) hCoordinateDependence
  have ho : order t = certificateDepth 3 (certificateLevel t) + 1 := rfl
  have hRenameEq : wittFrobeniusSubstitution p (fun _ : Constraint (clippedFloor t) => order t) (PrimeFieldClosure p) (rename .inl h) =
      rename (AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.mapCoordIndex Sum.inl hCoordinateDependence) (wittFrobeniusSubstitution p (constantDepth 2 ((certificateDepth 3 (certificateLevel t)) + 1)) (PrimeFieldClosure p) h) :=
    (rename_inl_frobenius_lift (ι := RelationIndex3 (clippedFloor t) × Fin 3) p (certificateDepth 3 (certificateLevel t)) hCoordinateDependence h).symm
  rw [hRenameEq]
  refine Submodule.span_induction (p := fun x _ => rename (AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.mapCoordIndex Sum.inl hCoordinateDependence) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ weightAtMost p (constantDepth 2 ((certificateDepth 3 (certificateLevel t)) + 1)) (PrimeFieldClosure p) 1 (2 * ((baseMultiplicity (certificateDepth 3 (certificateLevel t)) : ℝ) * ((certificateLevel t) + (rootAuxiliaryOffset 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.rename_mem_weightedSubmodule (p := p) (K := PrimeFieldClosure p)
          (dep := fun _ : Constraint (clippedFloor t) => (certificateDepth 3 (certificateLevel t)) + 1) (depPrime := constantDepth 2 ((certificateDepth 3 (certificateLevel t)) + 1)) (φ := Sum.inl) (ω := 1) hCoordinateDependence fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((baseMultiplicity (certificateDepth 3 (certificateLevel t)) : ℝ) * ((certificateLevel t : ℝ) + (rootAuxiliaryOffset 3 : ℝ)))) =
            ((auxiliaryDegreeAllowance (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) : ℕ) : ℝ) := by
          push_cast [auxiliaryDegreeAllowance]; ring
        exact h1.trans (h2.le.trans hDegLe)
      · have := hCE p (clippedFloor t) (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) (certificateWeightBound t) f P hr1 hk hP
        rw [hEvalEq] at this
        rw [hρ, hw, hΛ, hLamLowerBound, hμ, hMuEq6, hUseUniv, hE]
        exact this
    · refine AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding.rename_mem_weightedSubmodule (p := p) (K := PrimeFieldClosure p)
          (dep := fun _ : Constraint (clippedFloor t) => (certificateDepth 3 (certificateLevel t)) + 1) (depPrime := constantDepth 2 ((certificateDepth 3 (certificateLevel t)) + 1)) (φ := Sum.inl) (ω := 1) hCoordinateDependence fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ certificateWeightBound t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end PeriodCoverReduction

theorem period_cover_reduction : PeriodCoverReduction := by
  intro hFE hBase hTruncFiber hFiberLimit hValuationAux hCE hAuxExists2 F _ _ x t hx0 hx1 hsize hMemRadical
  set r := clippedFloor t with hrDef
  set l := certificateLevel t with hlEq2
  set m := certificateDepth 3 (certificateLevel t) with hValMul
  set s := rootAuxiliaryOffset 3 with hsDef2
  set C := depthScaledWeightBound s l m with hCDef
  have hrGeTwo : 2 ≤ r := by simp only [hrDef, clippedFloor, exponentR2]; omega
  obtain ⟨Δ, hDeltaNe, hDeltaNorm, hDeltaDiv, hJetLarge⟩ := hFE F (order t) (by simp [order])
  set ν := taylorJetHeightBound (order t) F with hNuDef2
  have hHtLower : 8 * ν ≤ StatementData.ht x := PeriodCoverReduction.eight_mul_scale_le_height hsize hJetLarge
  obtain ⟨a, b, hB, hN⟩ := hBase F x Δ ν hx0 hx1 hDeltaNe hDeltaDiv hHtLower
  set θ := StatementData.ht x + ν with hwDef2
  have hThetaLower : 4 * (r : ℝ) ≤ θ := PeriodCoverReduction.four_mul_r_le_height_add_jet_bound hsize hJetLarge
  obtain ⟨S0, j, j', hS0Spec, hjSpec, hIndexBound11, hjBound⟩ := hValuationAux F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => primeMultiplicity2 v (joinedRays (j v) a b) with hoDef
  set S := S0.filter (fun v => PeriodCoverReduction.IsFiberStable r (o v) (primeMultiplicity2 v Δ)) with hSDef
  set cls : HeightOneSpectrum (𝓞 F) → RelationIndex3 r := fun v => PeriodCoverReduction.finiteRelationIndex r (by omega) (j v) (o v) with hClsDef
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => PeriodCoverReduction.selectedMultiplicity r (o v) with hyDef
  have hRelExists : ∀ f : RelationIndex3 r, ∃ coeffTriple : Fin 3 → 𝓞 F, AdmissibleTriple f Δ θ a b coeffTriple ∧
      (∀ v ∈ S, cls v = f → primeMultiplicity2 v (coeffTriple 0) = y v ∧ primeMultiplicity2 v (coeffTriple 2) = primeMultiplicity2 v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (coeffTriple 0)) ≤ (r - 1) * θ +
        Real.log (v ((joinedRays f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (coeffTriple 2))) := by
    intro f
    obtain ⟨baseIndex, i⟩ := f
    cases i with
    | none =>
      obtain ⟨coeffTriple, hF, hWitness⟩ := hFiberLimit F x Δ θ a b r baseIndex hrGeTwo hThetaLower hB
      exact ⟨coeffTriple, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, PeriodCoverReduction.finiteRelationIndex]), fun _ => hWitness⟩
    | some i =>
      obtain ⟨coeffTriple, hF, hWitness⟩ := hTruncFiber F x Δ θ a b r (baseIndex, some i) (S.filter (fun v => cls v = (baseIndex, some i))) y hB rfl
        (fun v hWitness => by
          obtain ⟨hMemFilter7, hc⟩ := Finset.mem_filter.1 hWitness
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 hMemFilter7
          have hj : j v = baseIndex := congrArg Prod.fst hc
          have he : RelationIndex3.e ((baseIndex, some i) : RelationIndex3 r) = PeriodCoverReduction.selectedExponent r (o v) := by
            rw [← hc]; exact PeriodCoverReduction.finite_relation_exponent_eq r hrGeTwo _ hk.1
          obtain ⟨h1, h2, h3⟩ := PeriodCoverReduction.selected_multiplicity_bounds hrGeTwo hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨coeffTriple, hF, fun v hMemFilter7 hc => hWitness v (Finset.mem_filter.2 ⟨hMemFilter7, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using hRelExists
  set z : Constraint r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with hzDef2
  set g : RelationIndex3 r → ℕ := fun f => f.multiplicityExponent s l m with hgDef2
  set placeGap : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((joinedRays (j' v) a b : 𝓞 F) : F)) with hEvalDef4
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : RelationIndex3 r) * placeGap v / r - 2 * r * C with hVDef2
  have hNuNonneg : 0 ≤ ν := by linarith
  have hHtNonneg : 0 ≤ StatementData.ht x := by linarith
  have hThetaNonneg : 0 ≤ θ := by linarith
  have hDeltaDvdOrder : ∀ w : 𝓞 F, Δ ∣ w → HasConstantTaylorJet (order t) w := by
    rintro w ⟨c, rfl⟩; exact hDeltaNorm c
  have hParams : taylorJetHeightBound (order t) F ≤ θ ∧ auxiliaryDegreeAllowance s l m ≤ certificateWeightBound t ∧ ∀ q, 0 < lossWeight r q ∧ lossWeight r q ≤ certificateWeightBound t ∧
      HasConstantTaylorJet (order t) (z q) ∧ logHouse (z q) ≤ lossWeight r q * θ := by
    refine ⟨by linarith, (ConstraintFormBounds.DegreeEstimates3 t).2.2.1.trans (ConstraintFormBounds.depth_scaled_weight_le_degree t), fun q => ?_⟩
    obtain ⟨hw1, hWeightTwo2⟩ := ConstraintFormBounds.loss_weight_pos_le_certificate_weight_bound t q
    refine ⟨hw1, hWeightTwo2, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact hDeltaDvdOrder _ hB.mem.1
        · exact hDeltaDvdOrder _ hB.mem.2.1
      · exact hDeltaDvdOrder _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show logHouse a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show logHouse b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [joinedRays, periodSlopes] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : RelationIndex3 r, (∃ D, BoundedWeightedHomogeneous (certificateWeightBound t) (lossWeight r) (RelationIndex3.constraintPolynomial f) D) ∧
      aeval z (RelationIndex3.constraintPolynomial f) = 0 := fun f => ⟨⟨_, ConstraintFormBounds.is_form_relation_poly t f⟩, by
    have h := (hF f).2
    simp only [RelationIndex3.constraintPolynomial, joinedRays, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (periodSlopes f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [joinedRays] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : RelationIndex3 r, BoundedWeightedHomogeneous (certificateWeightBound t) (lossWeight r) (X (.inr (f, 2)) ^ C) (C * f.lossWeight 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (Constraint r) ℤ) ≠ 0 ∧
      logHouse (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (Constraint r) ℤ)) ≤ ((C * f.lossWeight 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨ConstraintFormBounds.is_form_variable_pow t _ (ConstraintFormBounds.depth_scaled_weight_le_degree t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (PeriodCoverReduction.log_house_pow_le10 _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * logHouse (z (.inr (f, 2))) ≤ C * (f.lossWeight 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.lossWeight 2 * θ := by ring
  have hRelHolds : ∀ f : RelationIndex3 r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      BoundedWeightedHomogeneous (certificateWeightBound t) (lossWeight r) (X (.inr (f, 0)) ^ g f) (g f * f.lossWeight 0) ∧
      logHouse (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (Constraint r) ℤ)) ≤ ((g f * f.lossWeight 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨ConstraintFormBounds.is_form_variable_pow t _ (ConstraintFormBounds.exponent_le_certificate_weight_bound t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (PeriodCoverReduction.log_house_pow_le10 _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * logHouse (z (.inr (f, 0))) ≤ g f * (f.lossWeight 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.lossWeight 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (Constraint r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v hWitness _ _
    rw [map_pow, aeval_X]
    refine PeriodCoverReduction.mem_prime_pow_of_le_valuation v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [PeriodCoverReduction.prime_multiplicity_pow v h0]
    have h1 := (hfin (cls v) v hWitness rfl).1
    show g (cls v) * y v ≤ g (cls v) * primeMultiplicity2 v (tt (cls v) 0)
    rw [h1]
  have hInfinitePlace : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : RelationIndex3 r), 0)) ^ g (j' v, none) : MvPolynomial (Constraint r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * RelationIndex3.lossWeight ((j' v, none) : RelationIndex3 r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : RelationIndex3 r), 2)) ^ C : MvPolynomial (Constraint r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * RelationIndex3.lossWeight ((j' v, none) : RelationIndex3 r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : RelationIndex3 r) rfl v
    have hzZeroNe : z (.inr (((j' v, none) : RelationIndex3 r), 0)) ≠ 0 := ((hF _).1 0).1
    have hzTwoNe : z (.inr (((j' v, none) : RelationIndex3 r), 2)) ≠ 0 := ((hF _).1 2).1
    have hPlaceBound := PeriodCoverReduction.place_pos_of_ne_zero hzZeroNe v
    have hGrowthPos2 := PeriodCoverReduction.place_pos_of_ne_zero hzTwoNe v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hWeightTwo2 : RelationIndex3.lossWeight ((j' v, none) : RelationIndex3 r) 2 = r + 1 := rfl
    have hw0 : RelationIndex3.lossWeight ((j' v, none) : RelationIndex3 r) 0 = 1 := rfl
    have hb := PeriodCoverReduction.pow_mul_exp_le_of_log_bounds hPlaceBound hGrowthPos2 hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [hWeightTwo2, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [hVDef2, hEvalDef4])
    all_goals ring
  have hClsCases : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = clippedFloor t ∧ y v = o v / clippedFloor t ∧ clippedFloor t ^ 2 ≤ o v := by
    intro v hWitness
    have hk := (Finset.mem_filter.1 hWitness).2
    have he := PeriodCoverReduction.finite_relation_exponent_eq r hrGeTwo (j v) hk.1
    simp only [PeriodCoverReduction.selectedExponent] at he
    by_cases ho : o v < r ^ 2
    · left; rw [if_pos ho] at he; exact ⟨he, by simp [y, PeriodCoverReduction.selectedMultiplicity, ho]⟩
    · right; rw [if_neg ho] at he; exact ⟨he, by show PeriodCoverReduction.selectedMultiplicity r (o v) = o v / r; simp [PeriodCoverReduction.selectedMultiplicity, ho], Nat.le_of_not_lt ho⟩
  have hOrderOffS : ∀ v ∈ S0, v ∉ S → o v ≤ clippedFloor t ^ 2 * primeMultiplicity2 v Δ := by
    intro v hWitness hMemFilter7
    have hnk : ¬ PeriodCoverReduction.IsFiberStable r (o v) (primeMultiplicity2 v Δ) := fun hk => hMemFilter7 (Finset.mem_filter.2 ⟨hWitness, hk⟩)
    unfold PeriodCoverReduction.IsFiberStable at hnk
    push_neg at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (primeMultiplicity2 v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * logHouse Δ ≤ ν := by
    have := PeriodCoverReduction.two_le_ideal_approximation_constant (F := F)
    have h3 : 0 ≤ Real.log (3 * idealApproximationConstant F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hGapNonneg : ∀ v, 0 ≤ placeGap v := fun v => by
    have h1 := PeriodCoverReduction.log_place_le_log_house2 (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := LocalContributionBounds.weighted_place_contribution_bounds t (Finset.filter_subset _ S0) o (fun v => primeMultiplicity2 v Δ) y cls mass2 j'
    (fun v => (v.mult : ℝ)) placeGap (fun v => PeriodCoverReduction.total_nonneg v) (fun v => Nat.cast_nonneg _) hd hGapNonneg hClsCases
    hOrderOffS hS0Spec hjSpec hIndexBound11 hjBound hL (LocalContributionBounds.clipped_floor_le_taylor_jet_height t F) hsize hMemRadical
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * mass2 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((certificateWeightBound t : ℝ) ^ 3 * θ) := hb'
  have hOrderPow : ∀ v ∈ S, primeMultiplicity2 v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (Constraint r) ℤ)) = C * primeMultiplicity2 v Δ := by
    intro v hWitness
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, PeriodCoverReduction.prime_multiplicity_pow v h0]
    show C * primeMultiplicity2 v (tt (cls v) 2) = _
    rw [(hfin (cls v) v hWitness rfl).2]
  have hDegTheta : (finrank ℚ F : ℝ) * (((auxiliaryDegreeAllowance s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - primeMultiplicity2 v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (Constraint r) ℤ))) *
        mass2 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v hWitness => ?_
    rw [hOrderPow v hWitness]
  refine ⟨WeightedPolynomialPlaceData.mk θ (lossWeight r) z RelationIndex3.constraintPolynomial (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.lossWeight 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.lossWeight 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (auxiliaryDegreeAllowance s l m)
      hParams hrel hlead hRelHolds hfinite hInfinitePlace hbounded hDegTheta, ?_, ?_, ?_⟩
  · show StatementData.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * taylorJetHeightBound (order t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (StatementData.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact PeriodCoverReduction.lift_mem_C hCE hAuxExists2 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end ArithmeticCore.Flat.One
