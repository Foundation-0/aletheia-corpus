/- Reading edition
Transfers interpolation properties to the fibre limit by passing to limits, obtaining
agreement on integral data, extension invariance, pairing bounds, monotonicity,
translation, small cases, Frobenius scaling and GL2 invariance.
-/

module
public import P.PrimeCoordinates.F.FrobeniusRescaledFibreLimit
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => FrobeniusData.iterateFrobenius2 K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → TriBits M) (s : OnePoint K)

private theorem approxFibre_eq_scaled_chartInterp (f : ℕ) : approxFibre Λ nd y s f =
    ((Λ).Q f)⁻¹ • chartInterp (nd.trans (frobIterEmbedding Λ f)) (fun v => (Λ).Q f • y v) (f * (Λ).q ^ f) ((Λ).onePointInverseIterate f s) := rfl

private theorem fibreLimit_eq_of_tendsto {x : TriBits M} (h : Tendsto (approxFibre Λ nd y s) atTop (𝓝 x)) : fibreLimit p nd y s = x :=
  tendsto_nhds_unique (tendsto_fibreLimit p nd y s) h

theorem fibreLimit_eq_chartInterp_of_grid {R : ℕ} (h : ∀ v, IsIntegerStep (y v) R) : fibreLimit p nd y s = chartInterp nd y R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [FrobeniusData.Q]
  have hr : ∀ t, (Λ).onePointInverseIterate 0 t = t := fun t => by simp [FrobeniusData.onePointInverseIterate]
  rw [fibreLimit_eq_scaledInterp nd s (f := 0) fun v => by rw [hQ, one_smul]; exact h v]
  simp only [binaryEquiv, hQ, hr, inv_one, one_smul, show nd.trans (frobIterEmbedding Λ 0) = nd from Function.Embedding.ext fun v => hr _]

theorem fibreLimit_extend_zero {nodeEmbedding : Fin k' ↪ OnePoint K} {y' : Fin k' → TriBits M} (e : Fin k ↪ Fin k') (hn : ∀ v, nodeEmbedding (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : fibreLimit p nodeEmbedding y' s = fibreLimit p nd y s := by
  refine fibreLimit_eq_of_tendsto p nodeEmbedding y' s ((tendsto_fibreLimit p nd y s).congr fun f => ?_)
  rw [approxFibre_eq_scaled_chartInterp, approxFibre_eq_scaled_chartInterp, chartInterp_extend_zero (nd.trans (frobIterEmbedding Λ f)) (fun v => (Λ).Q f • y v) _ _ e
    (y' := fun v => (Λ).Q f • y' v) (fun v => by simp [hn]) (fun v => by simp [hy]) fun w hw => by simp [h0 w hw]]

theorem sum_gram_le_fibreLimit (u : TriBits M) : ∑ v, pairing2 (y v) u ≤ pairing2 (fibreLimit p nd y s) u := by
  have hip : ∀ {x : ℕ → TriBits M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => pairing2 (x f) u) atTop (𝓝 (pairing2 x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((MetricCone.continuous_inner2 (X := TriBits M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (tendsto_rescaled_truncation p (y v)))
    (hip (tendsto_fibreLimit p nd y s)) fun f => ?_
  simp only [approxFibre_eq_scaled_chartInterp, component2, inner_smul_left2, ← Finset.mul_sum]
  gcongr
  exact sum_gram_le_chartInterp _ _ _ _ u

theorem firstMoment_fibreLimit : (fibreLimit p nd y s).mean2 = ∑ v, (y v).mean2 := by
  refine tendsto_nhds_unique ((Filtration2.continuous_degree.tendsto _).comp (tendsto_fibreLimit p nd y s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (Filtration2.continuous_degree.tendsto _).comp (tendsto_rescaled_truncation p (y v))).congr fun f => ?_
  simp only [Function.comp_apply, approxFibre_eq_scaled_chartInterp, component2, Filtration2.degree_smul, firstMoment_chartInterp, Finset.mul_sum]

theorem groupLaw_fibreLimit_indep (s' : OnePoint K) : (fibreLimit p nd y s).extendedGroupLaw = (fibreLimit p nd y s').extendedGroupLaw :=
  Filtration2.extendedGroupLaw_eq_of_tendsto (tendsto_fibreLimit p nd y s) (tendsto_fibreLimit p nd y s') fun f a => by
    rw [approxFibre_eq_scaled_chartInterp, approxFibre_eq_scaled_chartInterp, Filtration2.smul_step_of_ne_zero (inv_ne_zero (frobeniusScale_ne_zero _ f)), Filtration2.smul_step_of_ne_zero (inv_ne_zero (frobeniusScale_ne_zero _ f)),
      chartInterp_step_val_indep]

theorem fibreLimit_mono (h : ∀ v, y v ≤ y' v) : fibreLimit p nd y s ≤ fibreLimit p nd y' s :=
  Filtration2.isClosed_le2.mem_of_tendsto ((tendsto_fibreLimit p nd y s).prodMk_nhds (tendsto_fibreLimit p nd y' s)) <|
    .of_forall fun f => by
      simp only [Set.mem_ofPred_eq, approxFibre_eq_scaled_chartInterp]
      exact Filtration2.smul_mono2 _ (chartInterp_mono _ _ _ _ _ fun v => Filtration2.smul_mono2 _ (h v))

omit [Infinite K] in
private theorem normalizeTrunc_eq_of_integerStep {x : TriBits M} {R R' : ℕ} (h : IsIntegerStep x R) (hR : R ≤ R') : normalizeTrunc R' x = x := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, NNReal.coe_natCast, sub_zero, div_one, one_mul, zero_add]
  rw [h.1 a]
  split_ifs with h1 h2
  · have : (R : ℝ) ≤ R' := mod_cast hR
    exact (top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith)))).symm
  · rfl
  · have : (R' : ℤ) < ⌈a⌉ := by exact_mod_cast not_le.1 h2
    exact (le_bot_iff.1 ((x.anti (by exact_mod_cast (by omega : (R : ℤ) + 1 ≤ ⌈a⌉))).trans h.2.2.le)).symm

omit [Infinite K] in
private theorem integerStep_translate {x : TriBits M} {R R' : ℕ} (h : IsIntegerStep x R) (q : ℤ) (hR : R + q.natAbs ≤ R') :
    IsIntegerStep (x.translate2 q) R' := by
  have hq : (R : ℝ) + |(q : ℝ)| ≤ R' := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [Filtration2.step_translate]
  · rw [h.1, Int.ceil_sub_intCast, Int.cast_sub]
  · exact top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith [neg_abs_le (q : ℝ)])))
  · exact le_bot_iff.1 ((x.anti (by linarith [le_abs_self (q : ℝ)])).trans h.2.2.le)

theorem fibreLimit_translate_rational {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (q : Fin k → ℤ) :
    fibreLimit p nd (fun v => (w v).translate2 (q v / (Λ).Q f)) s = (fibreLimit p nd w s).translate2 (∑ v, q v / (Λ).Q f) := by
  have hQ := frobeniusScale_ne_zero Λ f
  have sh : ∀ v, (Λ).Q f • (w v).translate2 (q v / (Λ).Q f) = ((Λ).Q f • w v).translate2 (q v) := fun v => by
    rw [Filtration2.smul_translate hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, IsIntegerStep ((Λ).Q f • (w v).translate2 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact integerStep_translate (h v) _
      (by simpa using Finset.single_le_sum (fun v _ => (q v).natAbs.zero_le) (Finset.mem_univ v))
  have key := chartInterp_translate (nd.trans (frobIterEmbedding Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).translate2 (q v / (Λ).Q f)) R _ ((Λ).onePointInverseIterate f s) q fun v => by
      rw [normalizeTrunc_eq_of_integerStep (h v) le_rfl, normalizeTrunc_eq_of_integerStep (hl v) le_rfl, sh]
  rw [fibreLimit_eq_scaledInterp nd s h, fibreLimit_eq_scaledInterp nd s (w := fun v => (w v).translate2 _) hl, binaryEquiv, binaryEquiv, key,
    Filtration2.smul_translate (inv_ne_zero hQ)]
  simp [Finset.mul_sum, div_eq_inv_mul]

private theorem tendsto_floor_mul_div (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have A : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    exact Int.floor_le _

theorem fibreLimit_translate (c : Fin k → ℝ) :
    fibreLimit p nd (fun v => (y v).translate2 (c v)) s = (fibreLimit p nd y s).translate2 (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (tendsto_floor_mul_div (c v)).comp (tendsto_frobeniusScale_atTop p)
  refine tendsto_nhds_unique (tendsto_fibreLimit_of_tendsto p nd s fun v => Filtration2.tendsto_translate (tendsto_rescaled_truncation p (y v)) (hc v)) ?_
  refine (Filtration2.tendsto_translate (tendsto_fibreLimit_of_tendsto p nd s fun v => tendsto_rescaled_truncation p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (fibreLimit_translate_rational p nd s (gridPoint_shiftedStep _ f y) _).symm

theorem fibreLimit_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → TriBits M) : fibreLimit p nd y s = y 0 ⊞₂ y 1 :=
  fibreLimit_eq_of_tendsto p nd y s <| ((continuous_box.tendsto _).comp
    ((tendsto_rescaled_truncation p (y 0)).prodMk_nhds (tendsto_rescaled_truncation p (y 1)))).congr fun f => by
      simp only [Function.comp_apply, approxFibre_eq_scaled_chartInterp, chartInterp_two, smul_box, component2]

theorem fibreLimit_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → TriBits M) : fibreLimit p nd y s = y 0 :=
  fibreLimit_eq_of_tendsto p nd y s <| (tendsto_rescaled_truncation p (y 0)).congr fun f => by rw [approxFibre_eq_scaled_chartInterp, chartInterp_one]; rfl

theorem fibreLimit_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → TriBits M) : fibreLimit p nd y s = 0 :=
  fibreLimit_eq_of_tendsto p nd y s <| tendsto_const_nhds.congr fun f => by rw [approxFibre_eq_scaled_chartInterp, chartInterp_zero, MetricCone.smul_zero2]

theorem fibreLimit_frob_scale_of_grid {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (e : ℕ) :
    fibreLimit p (nd.trans (frobIterEmbedding Λ e)) (fun v => (Λ).Q e • w v) ((Λ).onePointInverseIterate e s) = (Λ).Q e • fibreLimit p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, frobeniusScale_add, mul_comm]
  have hnd : (nd.trans (frobIterEmbedding Λ e)).trans (frobIterEmbedding Λ f) = nd.trans (frobIterEmbedding Λ (f + e)) :=
    Function.Embedding.ext fun v => (frobIter_add _ f e _).symm
  rw [fibreLimit_eq_scaledInterp _ _ (R := p ^ e * R) fun v => by rw [hQ]; exact h.lift e v, fibreLimit_eq_scaledInterp nd s h,
    ← scaledInterp_lift nd s h e]
  simp only [binaryEquiv, hQ, hnd, ← frobIter_add, smul_smul, frobeniusScale_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (frobeniusScale_ne_zero _ e), one_mul]

theorem fibreLimit_frob_scale (e : ℕ) :
    fibreLimit p (nd.trans (frobIterEmbedding Λ e)) (fun v => (Λ).Q e • y v) ((Λ).onePointInverseIterate e s) = (Λ).Q e • fibreLimit p nd y s := by
  have hs : ∀ {x : ℕ → TriBits M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (MetricCone.continuous_smul2.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (tendsto_fibreLimit_of_tendsto p _ _ fun v => hs (tendsto_rescaled_truncation p (y v))) ?_
  exact (hs (tendsto_fibreLimit_of_tendsto p nd s fun v => tendsto_rescaled_truncation p (y v))).congr fun f =>
    (fibreLimit_frob_scale_of_grid p nd s (gridPoint_shiftedStep _ f y) e).symm

omit [Infinite K] in
theorem frobIter_eq_map_pow (f : ℕ) : (Λ).onePointInverseIterate f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := rfl

theorem fibreLimit_gl_smul [DecidableEq K] (γ : GL (Fin 2) K) {nodeEmbedding : Fin k ↪ OnePoint K} (h : ∀ v, nodeEmbedding v = γ • nd v) :
    fibreLimit p nodeEmbedding y (γ • s) = fibreLimit p nd y s := by
  have hr : ∀ f t, (Λ).onePointInverseIterate f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).onePointInverseIterate f t := fun f t => by
    rw [frobIter_eq_map_pow, OnePoint.map_smul]
  refine fibreLimit_eq_of_tendsto p nodeEmbedding y (γ • s) ((tendsto_fibreLimit p nd y s).congr fun f => ?_)
  rw [approxFibre_eq_scaled_chartInterp, approxFibre_eq_scaled_chartInterp, hr, chartInterp_gl_smul (nd.trans (frobIterEmbedding Λ f)) _ _ _ _ (nodeEmbedding := nodeEmbedding.trans (frobIterEmbedding Λ f)) fun v => by
    change (Λ).onePointInverseIterate f (nodeEmbedding v) = _ • (Λ).onePointInverseIterate f (nd v); rw [h, hr]]

theorem fibreLimit_hom_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) :
    fibreLimit p nd (fun v => FiniteRankModel.mapFiltration φ hφ (y v)) s = FiniteRankModel.mapFiltration φ hφ (fibreLimit p nd y s) :=
  fibreLimit_eq_of_tendsto p nd _ s <| ((FiniteRankModel.isometry_isoTransfer φ hφ).continuous.tendsto _ |>.comp (tendsto_fibreLimit p nd y s)).congr
    fun f => by simp only [Function.comp_apply, approxFibre_eq_scaled_chartInterp, FiniteRankModel.isoTransfer_smul, ← chartInterp_hom_map]

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
