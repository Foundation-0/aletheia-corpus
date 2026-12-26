/- Reading edition
Defines rescaled truncations and interpolations along Frobenius iterates, proves the
approximations form a Cauchy sequence, and defines the fibre limit with Lipschitz bounds,
stabilization and continuity in the inputs.
-/

module
public import P.PrimeCoordinates.P.ProjectiveChartInterpolation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

section AdmissibleFamily
variable (Λ : FrobeniusData K)

theorem frobeniusScale_ne_zero (f : ℕ) : Λ.Q f ≠ 0 := (Λ.qpow_pos f).ne'
theorem frobeniusScale_add (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  simp only [FrobeniusData.Q, pow_add, Nat.cast_mul, mul_comm]
theorem scale_smul_inv_smul (f : ℕ) (x : TriBits M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (frobeniusScale_ne_zero Λ f) x
theorem inv_Q_smul_Q_smul (f : ℕ) (x : TriBits M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := inv_smul_smul₀ (frobeniusScale_ne_zero Λ f) x

theorem frobIter_add (f e : ℕ) (s : OnePoint K) : Λ.onePointInverseIterate (f + e) s = Λ.onePointInverseIterate f (Λ.onePointInverseIterate e s) := by
  simp [FrobeniusData.onePointInverseIterate, Function.iterate_add, OnePoint.map_comp]

theorem up_frobIter_add (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.onePointInverseIterate (f + e) s) = Λ.onePointInverseIterate f s := by
  rw [add_comm, frobIter_add, FrobeniusData.up_down2]

def frobIterEmbedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.onePointInverseIterate f, Function.LeftInverse.injective (Λ.up_down2
    f)⟩

def component2 (f : ℕ) (x : TriBits M) : TriBits M := (Λ.Q f)⁻¹ • normalizeTrunc (f * Λ.q ^ f) (Λ.Q f • x)

def ExtendedGridPoint (f : ℕ) (w : Fin k → TriBits M) (R : ℕ) : Prop := ∀ v, IsIntegerStep (Λ.Q f • w v) R

theorem gridPoint_shiftedStep (f : ℕ) (y : Fin k → TriBits M) : ExtendedGridPoint Λ f (fun v => component2 Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [component2, scale_smul_inv_smul] using boundedBy_rounded_truncation (f * Λ.q ^ f) (Λ.Q f • y v)

variable {Λ} in
theorem ExtendedGridPoint.lift {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (e : ℕ) : ExtendedGridPoint Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [frobeniusScale_add, mul_smul]
  exact (h v).smul (Λ.q ^ e)

theorem dist_shiftedStep_le (f : ℕ) (x : TriBits M) : dist x (component2 Λ f x) ≤ √M.mass2 / Λ.Q f + dist x (x.truncate2 f) := by
  have hQ := frobeniusScale_ne_zero Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [FrobeniusData.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.truncate2 f) _).trans (add_le_add le_rfl ?_)
  rw [component2, normalizeTrunc, hc, Filtration2.truncate_smul hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.truncate2 f)]
  rw [MetricCone.dist_smul_smul2, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (Filtration2.dist_discretize_le one_pos _).trans_eq (one_mul _)

variable [Infinite K]

def binaryEquiv (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → TriBits M) (R : ℕ) (s : OnePoint K) : TriBits M :=
  (Λ.Q f)⁻¹ • chartInterp (nd.trans (frobIterEmbedding Λ f)) (fun v => Λ.Q f • w v) R (Λ.onePointInverseIterate f s)

def approxFibre (nd : Fin k ↪ OnePoint K) (y : Fin k → TriBits M) (s : OnePoint K) (f : ℕ) : TriBits M :=
  binaryEquiv Λ f nd y (f * Λ.q ^ f) s

theorem approxFibre_eq_shifted (nd : Fin k ↪ OnePoint K) (y : Fin k → TriBits M) (s : OnePoint K) (f : ℕ) :
    approxFibre Λ nd y s f = binaryEquiv Λ f nd (fun v => component2 Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [approxFibre, binaryEquiv]
  rw [← genericFiber_eq_chartInterp _ _ _ _ (chartInterpolationData _ (fun v => Λ.Q f • component2 Λ f (y v)) _) (chartData_ratio_vanishes _ _ _)]
  · rfl
  intro v
  simpa only [chartInterpolationData, component2, scale_smul_inv_smul] using (boundedBy_rounded_truncation _ (Λ.Q f • y v)).normalizeTrunc

variable {Λ} in
theorem dist_scaledInterp_le {f R R' : ℕ} {w w' : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (h' : ExtendedGridPoint Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (binaryEquiv Λ f nd w R s) (binaryEquiv Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [binaryEquiv]
  rw [MetricCone.dist_smul_smul2, NNReal.coe_inv]
  grw [dist_chartInterp_le]
  apply le_of_eq
  simp only [Finset.mul_sum, (h _).normalizeTrunc, (h' _).normalizeTrunc, MetricCone.dist_smul_smul2, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (frobeniusScale_ne_zero Λ f)), one_mul]
end AdmissibleFamily

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => FrobeniusData.iterateFrobenius2 K p

omit [Infinite K] in
theorem frobeniusScale_eq_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [FrobeniusData.Q, FrobeniusData.iterateFrobenius2]

omit [Infinite K] in
theorem tendsto_frobeniusScale_atTop : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [frobeniusScale_eq_pow, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_rescaled_truncation (x : TriBits M) : Tendsto (fun f => component2 Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => (dist_comm _ _).trans_le (dist_shiftedStep_le _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.mass2)).div_atTop (tendsto_frobeniusScale_atTop (K := K) p)
    |>.add (Filtration2.tendsto_dist_truncate x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → TriBits M) (s : OnePoint K)
variable {p}

theorem scaledInterp_lift {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (e : ℕ) :
    binaryEquiv Λ (f + e) nd w (p ^ e * R) s = binaryEquiv Λ f nd w R s := by
  have hQ : (Λ).Q e = (p : ℝ≥0) ^ e := frobeniusScale_eq_pow p e
  simp only [binaryEquiv]
  rw [chartInterp_frobenius_scale (p := p) (e := e) (nd := nd.trans (frobIterEmbedding Λ f)) (y := fun v => (Λ).Q f • w v) (R := R)
      (nodeEmbedding := nd.trans (frobIterEmbedding Λ (f + e))) (h := fun v => (up_frobIter_add _ f e (nd v)).symm),
    up_frobIter_add, frobeniusScale_add, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (frobeniusScale_ne_zero _ e),
    mul_one]
  intro v
  rw [(h v).normalizeTrunc, frobeniusScale_add, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).normalizeTrunc

theorem dist_scaledInterp_le_of_levels {f f' R R' : ℕ} {w w' : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (h' : ExtendedGridPoint Λ f' w' R') :
    dist (binaryEquiv Λ f nd w R s) (binaryEquiv Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← scaledInterp_lift nd s h f', ← scaledInterp_lift nd s h' f, add_comm f' f]
  exact dist_scaledInterp_le (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_approxFibre_le (f f' : ℕ) :
    dist (approxFibre Λ nd y s f) (approxFibre Λ nd y' s f') ≤ ∑ v, dist (component2 Λ f (y v)) (component2 Λ f' (y' v)) := by
  rw [approxFibre_eq_shifted, approxFibre_eq_shifted]
  exact dist_scaledInterp_le_of_levels nd s (gridPoint_shiftedStep _ f y) (gridPoint_shiftedStep _ f' y')

theorem cauchySeq_approxFibre : CauchySeq (approxFibre Λ nd y s) := by
  have hu := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_iff_dist_tendsto_zero.1 (tendsto_rescaled_truncation p (y v))
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn => (dist_approxFibre_le nd y y s n N).trans_lt ?_⟩
  refine (Finset.sum_le_sum fun v _ => dist_triangle_right _ _ (y v)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

variable (p) in
def fibreLimit : TriBits M :=
  haveI : Nonempty (TriBits M) := ⟨0⟩
  limUnder atTop (approxFibre Λ nd y s)

variable (p) in
theorem tendsto_fibreLimit : Tendsto (approxFibre Λ nd y s) atTop (𝓝 (fibreLimit p nd y s)) :=
  (cauchySeq_approxFibre nd y s).tendsto_limUnder

theorem dist_fibreLimit_scaledInterp_le {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) :
    dist (fibreLimit p nd y s) (binaryEquiv Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) := by
  refine le_of_tendsto_of_tendsto' ((tendsto_fibreLimit p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_rescaled_truncation p (y v)).dist tendsto_const_nhds) fun g => ?_
  rw [approxFibre_eq_shifted]
  exact dist_scaledInterp_le_of_levels nd s (gridPoint_shiftedStep _ g y) h

theorem fibreLimit_eq_scaledInterp {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w
    R) : fibreLimit p nd w s = binaryEquiv Λ f nd w R s :=
  dist_le_zero.1 ((dist_fibreLimit_scaledInterp_le nd w s h).trans_eq (by simp))

variable (p)

theorem dist_fibreLimit_le : dist (fibreLimit p nd y s) (fibreLimit p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_fibreLimit p nd y s).dist (tendsto_fibreLimit p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_rescaled_truncation p (y v)).dist (tendsto_rescaled_truncation p (y' v)))
    fun f => dist_approxFibre_le nd y y' s f f

theorem tendsto_fibreLimit_of_tendsto {α : Type*} {l : Filter α} {w : α → Fin k → TriBits M} {y : Fin k → TriBits M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => fibreLimit p nd (w n) s) l (𝓝 (fibreLimit p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_fibreLimit_le p nd (w n) y s) ?_
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
