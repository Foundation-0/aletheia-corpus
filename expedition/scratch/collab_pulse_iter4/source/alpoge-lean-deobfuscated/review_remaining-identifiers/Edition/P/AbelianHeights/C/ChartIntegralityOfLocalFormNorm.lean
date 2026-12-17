/- Reading edition
Combines valuation estimates for the local form norm, Kähler expansions in a chart, and
uniqueness of top-form coefficients to show that regular forms have chart-integral
coefficients, yielding a local integrality bound.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.P.PlacesUnderFiniteExtensions
public import P.AbelianHeights.C.CompositumTransitivity
public import P.AbelianHeights.C.ChartStabilityUnderBaseChange

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open NumberField IsDedekindDomain Module Neron2
open scoped NNReal ENNReal

namespace LocalChartIntegrality

theorem valuation_lt_one_iff_not_inv_le_one {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem valuation_embedding_lt_one_iff {s : FinitePlace5} {L : Type} [Field L] [NumberField L] {a : L →+* AlgebraicNumbers3}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.RationalPairAbove a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [valuation_lt_one_iff_not_inv_le_one _ ((map_ne_zero a).2 hc), valuation_lt_one_iff_not_inv_le_one _ hc, ← map_inv₀, hw]

theorem is_above_place_of_compatible_embeddings {s : FinitePlace5} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* AlgebraicNumbers3} {a' : L' →+* AlgebraicNumbers3} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.RationalPairAbove a w) (hw' : s.RationalPairAbove a' w') :
    IsAbovePlace2 w w' := fun c => by
  rw [← valuation_embedding_lt_one_iff hw', ← valuation_embedding_lt_one_iff hw, ← RingHom.comp_apply, hb]

theorem exists_valuation_large_formNorm {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g n : ℕ} {s : FinitePlace5} {φ : F} {x : Fin g → F}
    {r : ℝ≥0} (hn : 0 < n) (h : 1 < (r : ℝ≥0∞) * localFormNorm s φ x ^ n) :
    ∃ (v : Valuation F ℝ≥0) (t : ℝ≥0), isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t ∧ 1 < r * t ^ n := by
  unfold localFormNorm at h
  simp only [ENNReal.iSup_pow_of_ne_zero hn.ne', ENNReal.mul_iSup, lt_iSup_iff] at h
  obtain ⟨v, t, hvt, h⟩ := h
  exact ⟨v, t, hvt, by exact_mod_cast h⟩

theorem exists_differential_expansion_in_chart {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : IsSmoothFrameAbove w O T) (f : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hc.smooth.1 f with hf | hf
  · obtain ⟨a, -, ha⟩ := hc.span f hf
    exact ⟨a, ha⟩
  rcases eq_or_ne f 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨a, -, ha⟩ := hc.span f⁻¹ hf
  refine ⟨fun i => -(f ^ 2) * a i, ?_⟩
  have h1 := (KaehlerDifferential.D L K).leibniz f f⁻¹
  rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero] at h1
  have h2 : f • (f • KaehlerDifferential.D L K f⁻¹ + f⁻¹ • KaehlerDifferential.D L K f) = 0 := by
    rw [← h1, smul_zero]
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h0, one_smul] at h2
  have key : KaehlerDifferential.D L K f = -(f ^ 2) • KaehlerDifferential.D L K f⁻¹ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, sq]
    exact h2
  rw [key, ha, Finset.smul_sum]
  simp only [smul_smul]

theorem exists_tripleForm_eq_in_smooth_frame (hB : TopFormCoordinates) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : IsSmoothFrameAbove w O T) (φ : K)
    (x : Fin g → K) : ∃ e, tripleForm L φ x = tripleForm L e T := by
  choose A hA using fun i => exists_differential_expansion_in_chart hc (x i)
  exact ⟨φ * (Matrix.of A).det, (hB L K g T).1 φ x (Matrix.of A) fun i => by simpa using hA i⟩

theorem tripleForm_coeff_injective (hB : TopFormCoordinates) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    {T : Fin g → F} (hT : AlgebraicIndependent L T) {e e' : F} (h : tripleForm L e T = tripleForm L e' T) : e = e' := by
  have h0 := ((hB L F g T).2.1).1 hT
  have h1 : (e - e') • tripleForm L 1 T = 0 := by
    unfold tripleForm at h ⊢
    rw [one_smul, sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0)

theorem top_form_eq_map (hM : TopFormBaseChange) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L'] [Field F']
    [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F')
    (hψ : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {g : ℕ} {φ e : F} {x T : Fin g → F}
    (h : tripleForm L φ x = tripleForm L e T) : tripleForm L' (ψ φ) (ψ ∘ x) = tripleForm L' (ψ e) (ψ ∘ T) := by
  have h1 := (hM L F L' F' a ψ g 2 ![φ, -e] ![x, T] hψ).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [h]
    unfold tripleForm
    rw [neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  unfold tripleForm at h1 ⊢
  rw [neg_smul, add_neg_eq_zero] at h1
  exact h1

theorem det_mem_of_entries_mem5 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (O : Subalgebra (𝓞 L) K)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  let M' : Matrix (Fin g) (Fin g) O := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap O K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem mem_chart_of_regular_form (hB : TopFormCoordinates) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {g : ℕ} {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K} {T : Fin g → K} (hc : IsSmoothFrameAbove w O T) {e : K}
    (h : RegularOn2 L (O : Set K) (tripleForm L e T)) : e ∈ O := by
  obtain ⟨N, a, f, hmem, hω⟩ := h
  choose B hMemCriterion2 hB' using fun j i => hc.span (f j i) ((hmem j).2 i)
  have hj : ∀ j, tripleForm L (a j) (f j) = tripleForm L (a j * (Matrix.of (B j)).det) T := fun j =>
    (hB L K g T).1 (a j) (f j) (Matrix.of (B j)) fun i => by simpa using hB' j i
  have hsum : tripleForm L e T = tripleForm L (∑ j, a j * (Matrix.of (B j)).det) T := by
    rw [hω]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    unfold tripleForm
    rw [Finset.sum_smul]
  rw [tripleForm_coeff_injective hB hc.indep hsum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hmem j).1
    (det_mem_of_entries_mem5 O _ fun i k => by simpa using hMemCriterion2 j i k)

end LocalChartIntegrality

open LocalChartIntegrality thetaFormIdealBound.scaledChartsAtEachPlace in
public theorem local_chart_integrality_spec : localChartIntegralityStep := by
  intro hB hM hC hD L K F _ _ _ _ _ _ a ψ hPsi g m s w n d hPlaceAbove hlt hn
  obtain ⟨v, t, hvt, h1⟩ := exists_valuation_large_formNorm hn hlt
  obtain ⟨T, phiAlg, hch, hLim, hvSpec⟩ := ((hC F s v g).2 _ t hvt).1
  obtain ⟨L₂, K₂, _, _, _, _, _, b, a', ψ₂, w₂, O, T₂, _, hcomp, hab, hScalarCompat2, hψ₂, hPlaceAbove2, hRecover, hT, -, hO⟩ :=
    hD L K F a ψ hPsi g s v T phiAlg hch
  letI : Algebra L L₂ := b.toAlgebra
  have hw₂ : IsAbovePlace2 w w₂ := is_above_place_of_compatible_embeddings hab hPlaceAbove hPlaceAbove2
  obtain ⟨e, he⟩ := exists_tripleForm_eq_in_smooth_frame hB hRecover (algebraMap K K₂ (m.coeff : K))
    fun j => algebraMap K K₂ (m.coord j : K)
  have heF : ψ₂ e = phiAlg := by
    have h := top_form_eq_map hM a' ψ₂ hScalarCompat2.1 he
    have hx : ψ₂ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => ψ (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hψ₂ _
    rw [hx, hT, show ψ₂ (algebraMap K K₂ (m.coeff : K)) = ψ m.coeff from RingHom.congr_fun hψ₂ _, hLim] at h
    exact (tripleForm_coeff_injective hB hch.frame.basis.1 h).symm
  have hb : ∀ z : L₂, ψ₂ (algebraMap L₂ K₂ z) = algebraMap AlgebraicNumbers3 F (a' z) := fun z =>
    RingHom.congr_fun hScalarCompat2.1 z
  have hAbEq : a' (b d) = a d := RingHom.congr_fun hab d
  have hvy : 1 < v (ψ₂ (algebraMap L₂ K₂ (b d) * e ^ n)) := by
    simp only [map_mul, map_pow, hb, hch.place.const, heF, hvSpec, hAbEq]
    exact h1
  have hy0 : algebraMap L₂ K₂ (b d) * e ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hvy
    exact absurd hvy (not_lt.2 zero_le_one)
  have hInvMem : (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ O := by
    rw [hO, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hvy.le
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := place_compatible_embedding_exists L L₂ w w₂ hw₂
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L'' K'' _ _ _ _ _ b' hbPrime j hj w'' c hc hwSpec
  have hjEq : j = b'.comp a₁ := RingHom.ext fun z =>
    (algebraMap L'' K'').injective (RingHom.congr_fun (hj.trans hbPrime.1) z)
  subst hjEq
  obtain ⟨β, hβ, hBetaSpec⟩ := hL₁ L'' b' w'' hwSpec
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  obtain ⟨κ, hκ, hKappaComp⟩ := formHeightBaseChangeInvariant.compositum_of_tower β (algebraMap L'' K'') (algebraMap K K'') hcomp
    (by rw [hβ]; exact hbPrime)
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₂ L'')
  letI : Algebra L₂ L'' := β.toAlgebra
  letI : Algebra K₂ K'' := κ.toAlgebra
  obtain ⟨hExtSpec, hValuationSpec, hMapMem6⟩ := chart_baseChange_stable L₂ K₂ g w₂ O T₂ hRecover L'' K'' w'' hKappaComp hBetaSpec
  have hFormEq : m.formIn2 L'' K'' = tripleForm L'' (κ e) (algebraMap K₂ K'' ∘ T₂) := by
    have h := top_form_eq_map hM β κ hKappaComp.1 he
    have hx : κ ∘ (fun j => algebraMap K K₂ (m.coord j : K)) = fun j => algebraMap K K'' (m.coord j : K) := by
      funext j
      exact RingHom.congr_fun hκ _
    rw [hx, show κ (algebraMap K K₂ (m.coeff : K)) = algebraMap K K'' (m.coeff : K) from
      RingHom.congr_fun hκ _] at h
    exact h
  have hreg : RegularOn2 L'' (hExtSpec : Set K'')
      (tripleForm L'' (algebraMap L'' K'' c * κ e) (algebraMap K₂ K'' ∘ T₂)) := by
    have h := hc hExtSpec hValuationSpec.smooth fun r => (hValuationSpec.above _).2 (w''.valuation_le_one (K := L'') r)
    rw [hFormEq] at h
    unfold tripleForm at h ⊢
    rwa [smul_smul] at h
  have hce : algebraMap L'' K'' c * κ e ∈ hExtSpec := mem_chart_of_regular_form hB hValuationSpec hreg
  have hInvMem14 : κ (algebraMap L₂ K₂ (b d) * e ^ n)⁻¹ ∈ hExtSpec := hMapMem6 _ hInvMem
  have hKappaEq : κ (algebraMap L₂ K₂ (b d)) = algebraMap L'' K'' ((b'.comp a₁) d) := by
    rw [← RingHom.congr_fun hβ d]
    exact RingHom.congr_fun hKappaComp.1 (b d)
  have hKappaNe : κ (algebraMap L₂ K₂ (b d) * e ^ n) ≠ 0 := (map_ne_zero κ).2 hy0
  rw [map_mul, map_pow, hKappaEq] at hKappaNe
  have hCompNe : (b'.comp a₁) d ≠ 0 := fun h0 => hKappaNe (by rw [h0, map_zero, zero_mul])
  have he0 : κ e ≠ 0 := fun h0 => hKappaNe (by rw [h0, zero_pow hn.ne', mul_zero])
  have hmem : algebraMap L'' K'' (c ^ n / (b'.comp a₁) d) ∈ hExtSpec := by
    have h := hExtSpec.mul_mem (hExtSpec.pow_mem hce n) hInvMem14
    rw [map_inv₀, map_mul, map_pow, hKappaEq] at h
    convert h using 1
    rw [map_div₀, map_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (pow_ne_zero n he0), mul_one]
  rw [hValuationSpec.above, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hCompNe))] at hmem
  exact hmem

end ArithmeticCore.AbelianHeights2.Dual
