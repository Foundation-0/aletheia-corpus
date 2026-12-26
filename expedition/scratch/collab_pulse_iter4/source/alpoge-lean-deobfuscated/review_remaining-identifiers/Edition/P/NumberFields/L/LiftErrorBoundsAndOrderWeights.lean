/- Reading edition
Establishes numerical bounds for lifting errors, assembles basic lift properties, and
computes cumulative weights, masses, and pairings for bounded coordinate orders.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

namespace RepresentationTransfer
variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem two_le_rho (h : L.ParameterConditions) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hTwoLe34 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast hTwoLe34.trans hρ

private theorem two_le_epsilon_div_ten (h : L.ParameterConditions) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have hTwentyLeUPow : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [LiftParameters.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem twice_G_div_rho_sub_one_le (h : L.ParameterConditions) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hLamPos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := two_le_rho h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have hTwoLe34 : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have hHalfProductLeRhoSubOne : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have hUFifthPos : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.kappa_nonneg3
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [LiftParameters.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [LiftParameters.ε]; positivity
        gcongr
end RepresentationTransfer

open RepresentationTransfer in
theorem lift_transfer_of_inputs : representationTransferReduction := by
  intro hMost hInitial hAssume hDistBound A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk compatibility_of_successive_data hD
    rep weightedColumnBlocks loc off hRestrict22 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with hCDef8
  have two := two_le_rho h
  have cpos : 0 < c := by rw [hCDef8]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.isFiniteBasic (k⁻¹ • y) := compatibility_of_successive_data.smul k⁻¹
  obtain ⟨y₃, f₃, hYThreeAux, D₃, d₃⟩ :=
    A.exists_scaled_step_approx (f1.truncate2 c) (Filtration2.truncate_supportedIn (k⁻¹ • y) c) 1
  have hYThreeRho : LocalModels.IsIntegerStep y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, hCDef8, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at hYThreeAux
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.D_smul_translate k⁻¹ 0 y
    rw [Filtration2.translate_zero] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.modularAction g, FiltrationApproximation.isIntegerStep_actOn hYThreeRho g, ?_⟩, ?_⟩
  · change A.D (A.toEquivariantModel.actOn g y₃) ≤ D
    rw [A.D_modularAction g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).truncate2 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.D_truncate_le f1 c
      _ ≤ D := hD1
  refine (hMost L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.piBound2.1
  have hπ' : L.π ≤ 1 / 1000 := h.piBound2.2.1
  have m1 := (hDistBound L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have hInvKMulKE : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [hInvKMulKE] at m1
  have hYThreeEstimate : L.S.IsFrameApproximationAtPrime P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := hAssume L.S P w E hP m1.1 hE.1
    have hWeightNonneg : 0 ≤ weightDist L.S a 0 := Real.sqrt_nonneg _
    have hWeightSqLe : weightDist L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have hNMulKappaNonneg : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.kappa_nonneg3
      calc weightDist L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hWeightNonneg (hInitial L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hNMulKappaNonneg]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have hDistLeEpsDiv : dist ((L.S.point2 w a P E).truncate2 c) (L.S.point2 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := twice_G_div_rho_sub_one_le h hWeightSqLe
      rwa [hCDef8, NNReal.coe_natCast]
    have d1 : dist (A.reduceFiltration P y₃) (A.reduceFiltration P ((k⁻¹ • y).truncate2 c)) ≤ 2 := by
      refine ((A.lipschitz_reduce P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.reduceFiltration P ((k⁻¹ • y).truncate2 c)) ((L.S.point2 w a P E).truncate2 c) ≤ e := by
      rw [A.reduce_truncate]
      refine ((Filtration2.lipschitz_truncate c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.reduceFiltration P y₃) (A.reduceFiltration P ((k⁻¹ • y).truncate2 c)) (L.S.point2 w a P E),
      dist_triangle (A.reduceFiltration P ((k⁻¹ • y).truncate2 c)) ((L.S.point2 w a P E).truncate2 c) (L.S.point2 w a P E)]
  have hDistAtYThree := (hDistBound L.S P Z w a y₃ _ _ hP hYThreeEstimate).controlled_approx_of_same_point y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := weightedColumnBlocks P hP
  have hResetDist := (hDistBound L.S P Z w a y₃ _ _ hP hDistAtYThree).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    hRestrict22 (by linarith)
  have hRadiusValueNonneg : 0 ≤ L.S.entropyErrorBound (L.π + L.π + 100 * L.π) := by
    unfold IntervalDimensionModel.entropyErrorBound; positivity
  have hRadiusEstimate := h.piBound2.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have hCardAPrimeLeN : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.entropyErrorBound (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.entropyErrorBound (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := two_le_epsilon_div_ten h
  refine (hDistBound L.S P Z' w' a (g • y₃) _ _ hP hResetDist).controlled_approx_of_same_point (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace BasicLiftProperties

variable {A : LocalExpansionData} {n : ℕ}

theorem epsilon_nonneg3 (L : LiftParameters A n) : 0 ≤ L.ε := by
  unfold LiftParameters.ε
  positivity

theorem h_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.h := by
  have hJNonneg : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftParameters.h
  positivity

theorem mu_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.levelBounds3.2.2.1

theorem witt_representation_mono (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.IsWittRepresentation Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.IsWittRepresentation Z w a y e' p' m' := by
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim2)),
    fun P hP hPMem10 => ⟨(hq P hP hPMem10).1, fun E hE => ((hq P hP hPMem10).2 E ?_).trans he⟩⟩
  unfold ModApprox at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : LiftParameters A n} (hL : L.ParameterConditions) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z hDataZ
  obtain ⟨y, ⟨compatibility_of_successive_data, hYCondition, hYSpec⟩, hr⟩ := h Z hDataZ
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨compatibility_of_successive_data, hYCondition, hYSpec.trans hD⟩, witt_representation_mono _ hr (mul_le_mul_of_nonneg_right hc' (epsilon_nonneg3 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (mu_nonneg hL))⟩

theorem topPath (hp : ModelPointGeometry) (L : LiftParameters A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoordPolynomial) (hw : ∀ P, IsFrameAtPrime P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨LocalExpansionData.isFiniteBasic.topPath, LocalModels.IsIntegerStep.mono PrimeCoordinates.GenericFiberSampling.isIntegerStep_zero (Nat.zero_le _),
    by simp [A.D_zero]⟩, ?_⟩
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have hMetricAux := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : weightDist L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [weightDist, blockMinGramForm]
  rw [h0, normOf_eq_zero] at hMetricAux
  have hEvalZero : A.reduceFiltration P 0 = 0 := normOf_eq_zero.1 (by rw [LocalExpansionData.norm_reduce]; exact normOf_eq_zero.2 rfl)
  rw [hMetricAux, hEvalZero, dist_self]
  simp

theorem lift_of_injective_reindex (hp : ModelPointGeometry) {L : LiftParameters A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z hDataZ
  obtain ⟨y, hy, hr⟩ := h Z hDataZ
  refine ⟨y, hy, ?_⟩
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP hPMem10 => ⟨(hq P hP hPMem10).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP hPMem10).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP hPMem10).2 E hE

theorem coordinateVectors (hm : FrameApproximationLawsHold) {L : LiftParameters A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.CoordPolynomial) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, tripleForm w' α v = tripleForm w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hDataZ : JointLawApproximation (Z' ∘ f) z 0 := by
    have := ArithmeticCore.E.witt_coordinate_laws.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hDataZ
  refine ⟨y, hy, ?_⟩
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP hPMem10 => ?_⟩
  have off : IsAdapted (renameFamily2 1 (Z' ∘ f)) (map_mem2 (fun v => v ∘ f) Z') 0 := by
    change PrimeCoordinates.prob (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [PrimeCoordinates.prob]
  have hRestrict22 : IsRowFormPullback (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP hPMem10)).carry Z' _ w' 1 0 (fun α => hDataZ.1 α) off hRestrict22

theorem single_coordinate_lift_of_base (hf : RepresentationTransfer) (hb : CoordinateShiftProfileEstimates) {L : LiftParameters A n} (hL : L.ParameterConditions) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hDataZ
  obtain ⟨y, R, ⟨compatibility_of_successive_data, -, hy⟩, hr⟩ := hB j Z hDataZ
  have hπ : 0 < L.π := hL.piBound2.1
  have hPiCondition : L.S.StructuralData Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.piBound2.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.piBound2.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hDataZ).1 L.S (fun _ => hz) P hP
    unfold ModApprox at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.IsWittRepresentation Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact witt_representation_mono _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [h_nonneg hL]
  have off : IsAdapted (renameFamily2 1 (map_mem2 id Z)) Z L.π := by
    change PrimeCoordinates.prob (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [PrimeCoordinates.prob] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.sizes2.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos compatibility_of_successive_data hD hrep hPiCondition
    (fun α => hDataZ.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.piBound2.2.2.2.2.1) hsum
  refine ⟨y', hy', witt_representation_mono _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [mu_nonneg hL]

end BasicLiftProperties

theorem basic_lift_properties_of_inputs : representationConsequence := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => BasicLiftProperties.single_coordinate_lift_of_base hf hb hL z hz hB j, fun z w =>
    ⟨BasicLiftProperties.topPath hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => BasicLiftProperties.mono hL h hD hc, fun f hf ha => BasicLiftProperties.lift_of_injective_reindex hp h f hf ha,
        fun f z' w' hf hz hw => BasicLiftProperties.coordinateVectors hm h f z' w' hf hz hw⟩⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels

variable {n : ℕ} {σ : Type}

private theorem sum_succ_eq_indicator {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sum_order_weight_mul (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (orderIndicator o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sum_succ_eq_indicator ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [orderIndicator]
  split_ifs <;> simp

private theorem order_weight_tail_eq_indicator (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    tailWeight (fun j : Fin n => orderIndicator o (α, j)) l = if l < o α then 1 else 0 := by
  rw [tailWeight, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [orderIndicator]; split_ifs <;> rfl,
    sum_succ_eq_indicator ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem order_weight_mass (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    GrowthScaleModels.weightedLevelMass n κ (fun j : Fin n => orderIndicator o (α, j)) = o α * κ := by
  rw [GrowthScaleModels.weightedLevelMass, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sum_order_weight_mul o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem order_weight_pairing_eq_sum_min [Fintype σ] [DecidableEq σ] {A : LocalExpansionData} (S : IntervalDimensionModel A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    blockMinGramForm S (fun q => (orderIndicator o q : ℝ)) (fun q => (orderIndicator o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [blockMinGramForm, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (orderIndicator o (α, i) : ℝ) * blockMinGram σ n S.κ (α, i) (β, j) * orderIndicator o' (β, j) =
        (orderIndicator o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [blockMinGram, Ne.symm hβ]) (by simp),
      ← sum_order_weight_mul o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockMinGram, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sum_order_weight_mul o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem order_weight_identities : weightVectorGramStatement := by
  intro A n S σ _ _ o ho
  have hSSpec := S.kappa_nonneg3
  refine ⟨?_, ?_, fun α l => order_weight_tail_eq_indicator o (ho α) l, fun o' ho' => order_weight_pairing_eq_sum_min S ho ho', ?_⟩
  · simp only [weightDist, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [order_weight_pairing_eq_sum_min S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (orderIndicator o (α, i) : ℝ)).symm,
      sum_order_weight_mul o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [order_weight_tail_eq_indicator o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [order_weight_mass o (ho _), activeTopCount, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
