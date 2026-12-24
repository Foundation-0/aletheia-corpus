/- Reading edition
Defines family scores summing local pairings over enumerated projective points, proves
integrability and averaging over discretization shifts, then shows supermodularity under
join and meet and monotonicity under pushforward.
-/

module
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing
public import P.Analytic.S.SingleModuleReexportJ
public import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace ShiftDiscretize
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem chartMatrix_det_ne_zero (v : OnePoint K) : (chartMatrix v).det ≠ 0 := by
  induction v using OnePoint.rec <;> simp [chartMatrix, Matrix.det_fin_two]

theorem chartMatrix_rows_independent {v w : OnePoint K} (h : v ≠ w) :
    chartMatrix v 0 0 * chartMatrix w 0 1 ≠ chartMatrix v 0 1 * chartMatrix w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [chartMatrix, eq_comm]

structure PointEnumeration (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem point_enumeration_equiv_fin_symm (N : Finset (OnePoint K)) : PointEnumeration N fun i : Fin N.card => (N.equivFin.symm i).1 :=
  ⟨fun _ _ e => N.equivFin.symm.injective (Subtype.ext e),
    fun v => ⟨fun hMem => ⟨N.equivFin ⟨v, hMem⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem PointEnumeration.sum_eq_sum_enum {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : PointEnumeration N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

def chartData {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStep (z v) (R v)) : Data2 M k where
  g v := chartMatrix (nd v)
  det _ := chartMatrix_det_ne_zero _
  pairwise_first_rows_independent _ _ h := chartMatrix_rows_independent (inj.ne h)
  z := z
  R := R
  int := int

def familyScore (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v, 𝔟.localPairing (chartMatrix (nd v)) (z v) - 𝔟.degree4

theorem chartData_familyScore {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStep (z v) (R v)) (𝔟 : SaturatedFamily M) : (chartData inj z R int).familyScore 𝔟 = familyScore nd z 𝔟 :=
  congrArg (· - 𝔟.degree4) <| Finset.sum_congr rfl fun v _ =>
    (SaturatedFamily.localPairing_eq_truncated (chartMatrix_det_ne_zero (nd v)) 𝔟 (int v)).symm

def shiftDiscretize (θ : ℝ) (z : M.F) : M.F := (z.translate2 θ).discretize 1 0 one_pos

theorem shiftDiscretize_step (θ : ℝ) (z : M.F) (a : ℝ) : (shiftDiscretize θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [shiftDiscretize]

theorem shiftDiscretize_boundedBy {z : M.F} {R : ℝ} (h : z.SupportedIn R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStep (shiftDiscretize θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by rw [shiftDiscretize_step, shiftDiscretize_step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [shiftDiscretize_step]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem monotone_localPairing_shift (𝔟 : SaturatedFamily M) (v : OnePoint K) (z : M.F) :
    Monotone fun θ => 𝔟.localPairing (chartMatrix v) (shiftDiscretize θ z) := fun θ θ' hθ =>
  SaturatedFamily.localPairing_mono2 (chartMatrix_det_ne_zero v) 𝔟 fun a => by
    simpa only [shiftDiscretize_step] using z.anti (by linarith)

private theorem monotone_sum_localPairing_shift (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    Monotone fun θ => ∑ v, 𝔟.localPairing (chartMatrix (nd v)) (shiftDiscretize θ (z v)) := fun _ _ hθ =>
  Finset.sum_le_sum fun v _ => monotone_localPairing_shift 𝔟 (nd v) (z v) hθ

theorem intervalIntegrable_localPairing (𝔟 : SaturatedFamily M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.localPairing (chartMatrix v) (shiftDiscretize θ z)) volume 0 1 :=
  (monotone_localPairing_shift 𝔟 v z).intervalIntegrable

theorem intervalIntegrable_sum_localPairing (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.localPairing (chartMatrix (nd v)) (shiftDiscretize θ (z v))) volume 0 1 :=
  (monotone_sum_localPairing_shift nd z 𝔟).intervalIntegrable

theorem intervalIntegrable_familyScore (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => familyScore nd (fun v => shiftDiscretize θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ => sub_le_sub_right (monotone_sum_localPairing_shift nd z 𝔟 hθ) _

theorem familyScore_eq_integral (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    familyScore nd z 𝔟 = ∫ θ in (0 : ℝ)..1, familyScore nd (fun v => shiftDiscretize θ (z v)) 𝔟 := by
  simp [familyScore, intervalIntegral.integral_sub (intervalIntegrable_sum_localPairing nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ => intervalIntegrable_localPairing 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ => SaturatedFamily.localPairing_eq_integral_discretize (chartMatrix_det_ne_zero _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 otherFamily4 : SaturatedFamily M}

theorem familyScore_add_le_join_inf (inj : Function.Injective nd) (hz : ∀ v, (z v).SupportedIn R) (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    familyScore nd z 𝔟 + familyScore nd z otherFamily4 ≤ familyScore nd z (𝔟.join2 otherFamily4) + familyScore nd z (𝔟.inf2 otherFamily4) := by
  have I := intervalIntegrable_familyScore nd z
  simp only [familyScore_eq_integral nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ => ?_
  simpa only [chartData_familyScore] using (chartData inj _ _ fun v => shiftDiscretize_boundedBy (hz v) hθ).familyScore_add_le_join_inf h h'

theorem familyScore_le_pushforward {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).SupportedIn R)
    (hz' : ∀ v, (d.toFiltration3 (z v)).SupportedIn R) (h : 𝔟.HasFiniteDegree) :
    familyScore nd z 𝔟 ≤ familyScore nd (fun v => d.toFiltration3 (z v)) (𝔟.pushforward2 d) := by
  rw [familyScore_eq_integral, familyScore_eq_integral]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_familyScore _ _ _)
    (intervalIntegrable_familyScore _ _ _) fun θ hθ => ?_
  simpa only [chartData_familyScore] using (chartData inj _ _ fun v => shiftDiscretize_boundedBy (hz v) hθ).familyScore_le_pushforward d
    (chartData inj _ _ fun v => shiftDiscretize_boundedBy (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : FrobeniusData K)

omit [Infinite K] in
theorem Q_zero : Λ.Q 0 = 1 := by simp [FrobeniusData.Q]
omit [Infinite K] in
theorem Q_succ (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [FrobeniusData.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem frobeniusRoot_injective (f : ℕ) : Function.Injective (Λ.onePointInverseIterate f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

def normalizedDegreeScore (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v ∈ N, 𝔟.normalizedEvalAt Λ f v (z v) - 𝔟.degree4 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem PointEnumeration.frobeniusFamilyScore_eq_div (hN : PointEnumeration N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) :
    normalizedDegreeScore Λ N z f 𝔟 = familyScore (Λ.onePointInverseIterate f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [normalizedDegreeScore, familyScore, SaturatedFamily.normalizedEvalAt, sub_div, Finset.sum_div, hN.sum_eq_sum_enum]
  rfl

theorem frobeniusFamilyScore_supermodular (hz : ∀ v, (z v).SupportedIn R) (f : ℕ) (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    normalizedDegreeScore Λ N z f 𝔟 + normalizedDegreeScore Λ N z f otherFamily4 ≤ normalizedDegreeScore Λ N z f (𝔟.join2 otherFamily4) + normalizedDegreeScore Λ N z f (𝔟.inf2 otherFamily4) := by
  have hE := point_enumeration_equiv_fin_symm N
  simp only [hE.frobeniusFamilyScore_eq_div Λ z f, ← add_div]
  gcongr ?_ / _
  exact familyScore_add_le_join_inf ((frobeniusRoot_injective Λ f).comp hE.inj) (fun _ => (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem supported_in_to_filtration {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') {y : M.F} (h : y.SupportedIn R) : (d.toFiltration3 y).SupportedIn R :=
  ⟨fun a ha => (congrArg (d.inducedMap Unit) (h.low a ha)).trans (d.graph_subgroup_top_eq Unit),
    fun a ha => (congrArg (d.inducedMap Unit) (h.high a ha)).trans d.split_bot⟩

theorem frobeniusFamilyScore_le_pushforward {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (hz : ∀ v, (z v).SupportedIn R) (f : ℕ) (h : 𝔟.HasFiniteDegree) :
    normalizedDegreeScore Λ N z f 𝔟 ≤ normalizedDegreeScore Λ N (fun v => d.toFiltration3 (z v)) f (𝔟.pushforward2 d) := by
  have hE := point_enumeration_equiv_fin_symm N
  rw [hE.frobeniusFamilyScore_eq_div Λ z f, hE.frobeniusFamilyScore_eq_div Λ _ f]
  gcongr
  simpa only [FiniteRankModel.DimensionPreservingMap.transfer_smul] using familyScore_le_pushforward d ((frobeniusRoot_injective Λ f).comp hE.inj)
    (fun _ => (hz _).smul (Λ.Q f)) (fun _ => supported_in_to_filtration d ((hz _).smul (Λ.Q f))) h

end ShiftDiscretize
end LocalModels
end AuxiliaryTheory
