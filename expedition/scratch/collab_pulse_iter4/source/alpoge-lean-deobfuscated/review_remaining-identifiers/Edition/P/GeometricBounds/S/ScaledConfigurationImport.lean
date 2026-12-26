/- Reading edition
Combines configuration weights, transformed sections, nonvanishing and slope comparisons
to establish the scaled import statement for normalized configurations with canonical
weights.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X]

private lemma is_affine_pair_cover_id2 {m : ℕ} (U : BranchedDomain X m) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

private lemma configuration_weight_mem (hl : BoxEstimates) (hCurvature : ConfigurationWeightAndCoverFacts) {m d : ℕ} {U : BranchedDomain X m} {y : X → ComplexVec (d + 2)}
    {κ : X → ℝ} (hU : U.IsFiniteCover) (hy : U.IsNormalizedConfiguration y) (hκ : U.IsAdmissibleWeight2 y κ) (v : ℤ × ℤ × ℤ) :
    U.IsAdmissibleFunction (U.integerWeightCombination y κ v) := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.hData27 m X U hU
  have hψ := (hCurvature m d X U y hU hy).1
  obtain ⟨c, hc⟩ := hκ.free
  have hSpanSub2 : ∀ B, U.IsLogSumOfSquares B → U.IsAdmissibleFunction B := fun B hB => Submodule.subset_span hB
  have hKappaNonvanishing : U.IsAdmissibleFunction κ := by
    have : κ = (κ + (c : ℝ) • U.α) - (c : ℝ) • U.α := by abel
    rw [this]
    exact Submodule.sub_mem _ (hSpanSub2 _ hc) (Submodule.smul_mem _ _ (hSpanSub2 _ hα))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hSpanSub2 _ hα))
    (Submodule.smul_mem _ _ (hSpanSub2 _ hψ))) (Submodule.smul_mem _ _ hKappaNonvanishing)

private lemma exists_sections_sum_norm_sq_eq (hl : BoxEstimates) {m : ℕ} {U V : BranchedDomain X m} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hUV : U.IsLeadingScaledAuto V J) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) {h : X → ℂ} (hh : h ∈ V.boundedStepPoints (φ - V.α)) :
    ∃ σ : Fin (m + 1) → X → ℂ, (∀ i, σ i ∈ U.boundedStepPoints φ) ∧ ∀ x ∈ V.Ω, exists_lattice_matrix_factorization σ x = ‖h x‖ ^ 2 * (1 + normSq2 (V.p x)) := by
  obtain ⟨hRegular2, hSupport, C, hC⟩ := hh
  have hNormSqNonneg : ∀ x, 0 ≤ normSq2 (V.p x) := fun x => Finset.sum_nonneg fun j _ => by positivity
  have hExpAlpha : ∀ x, Real.exp (V.α x) = 1 + normSq2 (V.p x) := fun x => by
    unfold BranchedDomain.α
    rw [Real.exp_log]
    linarith [hNormSqNonneg x]
  have hNormBound : ∀ x ∈ V.Ω, ‖h x‖ ^ 2 * (1 + normSq2 (V.p x)) ≤ C * Real.exp (φ x) := by
    intro x hx
    have h1 := hC x hx
    rw [← hExpAlpha, show φ x = (φ - V.α) x + V.α x by simp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hCoordProp : ∀ i : Fin m, V.IsRegularAlong fun x => V.p x i := by
    intro i O σ' hσ'
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiable.differentiableOn).congr
      fun ξ hξ => ?_
    simp [(hσ'.2.2 ξ hξ).2]
  let f : Fin (m + 1) → X → ℂ := Fin.cons h (fun i x => h x * V.p x i)
  have hFZero : f 0 = h := rfl
  have hFSucc : ∀ i : Fin m, f i.succ = fun x => h x * V.p x i := fun i => rfl
  have hfb : ∀ i, ∀ x ∈ V.Ω, ‖f i x‖ ^ 2 ≤ ‖h x‖ ^ 2 * (1 + normSq2 (V.p x)) := by
    intro i x hx
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hFZero]
      nlinarith [hNormSqNonneg x, sq_nonneg ‖h x‖]
    · rw [hFSucc, norm_mul, mul_pow]
      have hj : ‖V.p x j‖ ^ 2 ≤ normSq2 (V.p x) :=
        Finset.single_le_sum (f := fun j => ‖V.p x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hFMem : ∀ i, f i ∈ V.boundedStepPoints φ := by
    intro i
    refine ⟨?_, ?_, C, fun x hx => (hfb i x hx).trans (hNormBound x hx)⟩
    · refine Fin.cases hRegular2 (fun j => ?_) i
      rw [hFSucc]
      intro O σ' hσ'
      exact (hRegular2 O σ' hσ').mul (hCoordProp j O σ' hσ')
    · intro x hx
      refine Fin.cases (hSupport x hx) (fun j => ?_) i
      simp [hFSucc, hSupport x hx]
  have hChangeF := fun i => (((hl.change m X U V J hU hUV).2.2.2 X id 1 (is_affine_pair_cover_id2 U)).2.2.2.2 φ hφ).2.1 (f i)
    (hFMem i)
  choose σ hσ hEqOn10 using hChangeF
  refine ⟨σ, fun i => hσ i, fun x hx => ?_⟩
  have hEq84 : ∀ i, σ i x = f i x := fun i => hEqOn10 i hx
  simp only [exists_lattice_matrix_factorization, normSq2, hEq84, Fin.sum_univ_succ, hFZero, hFSucc, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

private lemma exists_ne_zero_of_scaled_auto (hl : BoxEstimates) {m : ℕ} {V T : BranchedDomain X m} {J : X → ℂ} (hV : V.IsConnectedFiniteCover)
    (hRestrict19 : V.IsLeadingScaledAuto T J) {h : X → ℂ} (hh : V.IsRegularAlong h) (hx : ∃ x ∈ V.Ω, h x ≠ 0) : ∃ x ∈ T.Ω, h x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, hFiberAux, -⟩ := hl.hAddition3 m X V hV.1
  obtain ⟨k, hk, hOmegaEq, -⟩ := hRestrict19.2.2.1
  obtain ⟨x₀, hx₀⟩ := hRestrict19.2.1
  rw [hOmegaEq] at hx₀ ⊢
  obtain ⟨hxZeroV, hxZeroAux⟩ := hx₀
  have hDense := (hFiberAux hV.2.isPreconnected h hh hx).1 hxZeroV
  have hContAt : ContinuousWithinAt k V.Ω x₀ := hcont k hk.1 x₀ hxZeroV
  have hmem : k ⁻¹' {0}ᶜ ∈ 𝓝[V.Ω] x₀ :=
    hContAt.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds hxZeroAux)
  obtain ⟨t, ht, hInterSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨y, hyT, hyV, hy⟩ := mem_closure_iff_nhds.1 hDense t ht
  exact ⟨y, ⟨hyV, hInterSub ⟨hyT, hyV⟩⟩, hy⟩

private lemma exists_nonzero_section_of_quotient_bound {m l : ℕ} {T : BranchedDomain X m} {h q : X → ℂ} (hh : T.IsRegularAlong h) (hq : T.IsRegularAlong q)
    (hqNe18 : ∀ x ∈ T.Ω, q x ≠ 0) {ψ : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ T.Ω, ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x)) (hx : ∃ x ∈ T.Ω, h x ≠ 0) :
    ∃ g ∈ T.boundedStepPoints ψ, g ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, hNeZero⟩ := hx
  refine ⟨fun x => if x ∈ T.Ω then h x * (q x)⁻¹ ^ l else 0, ⟨?_, ?_, K, ?_⟩, ?_⟩
  · intro O σ hσ
    have hd : DifferentiableOn ℂ (fun ξ => h (σ ξ) * (q (σ ξ))⁻¹ ^ l) O :=
      (hh O σ hσ).mul (((hq O σ hσ).inv fun ξ hξ => hqNe18 _ (hσ.2.2 ξ hξ).1).pow l)
    refine hd.congr fun ξ hξ => ?_
    simp [Function.comp, (hσ.2.2 ξ hξ).1]
  · intro x hx
    simp [hx]
  · intro x hxMem26
    have hQ : 0 < (‖q x‖ ^ 2) ^ l := pow_pos (pow_pos (norm_pos_iff.2 (hqNe18 x hxMem26)) 2) l
    have e : ‖h x * (q x)⁻¹ ^ l‖ ^ 2 = ‖h x‖ ^ 2 / (‖q x‖ ^ 2) ^ l := by
      rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      ring
    simp only [hxMem26, ite_true]
    rw [e, div_le_iff₀ hQ]
    calc ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x) := hb x hxMem26
      _ = K * Real.exp (ψ x) * (‖q x‖ ^ 2) ^ l := by ring
  · intro h0
    have := congrFun h0 x₀
    simp [hx₀, hNeZero, hqNe18 x₀ hx₀] at this

private lemma bound_of_rpow_and_exp_estimates {l c : ℕ} (hl : 0 < l) {a s u w q t C C₂ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h₁ : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) ≤ C * w)
    (h₂ : w * (1 + u) ≤ C₂ * (q * (1 + t))) :
    a ≤ (max C 0 * max C₂ 0) ^ l * q ^ l *
      Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) := by
  have hA : 0 ≤ a * (1 + s) := mul_nonneg ha (by linarith)
  have hExpLog : Real.exp (Real.log (1 + u)) = 1 + u := Real.exp_log (by linarith)
  have h1s : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log (by linarith)
  have h1t : Real.exp (Real.log (1 + t)) = 1 + t := Real.exp_log (by linarith)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hR : 0 ≤ (a * (1 + s)) ^ (l : ℝ)⁻¹ := Real.rpow_nonneg hA _
  have h3 : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) ≤
      max C 0 * max C₂ 0 * (q * (1 + t)) := by
    have e : Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) = Real.exp (c * Real.log (1 + u)) * (1 + u) := by
      rw [add_mul, one_mul, Real.exp_add, hExpLog]
    rw [e, ← mul_assoc]
    calc (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) * (1 + u)
        ≤ (max C 0 * w) * (1 + u) :=
          mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
            (by linarith)
      _ = max C 0 * (w * (1 + u)) := by ring
      _ ≤ max C 0 * (max C₂ 0 * (q * (1 + t))) :=
          mul_le_mul_of_nonneg_left
            (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hq (by linarith)))) hC
      _ = max C 0 * max C₂ 0 * (q * (1 + t)) := by ring
  have h4 := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) h3 l
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by omega), ← Real.exp_nat_mul] at h4
  have hE : 0 < Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have hExpEq : Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) =
      (1 + t) ^ l / (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s)) := by
    rw [show (l : ℝ) * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s) =
        l * Real.log (1 + t) - (l * ((c + 1 : ℝ) * Real.log (1 + u)) + Real.log (1 + s)) by ring,
      Real.exp_sub, Real.exp_add, h1s, Real.exp_nat_mul, h1t]
  rw [hExpEq, ← mul_div_assoc, le_div_iff₀ hE]
  calc a * (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s))
      = a * (1 + s) * Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) := by ring
    _ ≤ (max C 0 * max C₂ 0 * (q * (1 + t))) ^ l := h4
    _ = (max C 0 * max C₂ 0) ^ l * q ^ l * (1 + t) ^ l := by
      rw [mul_pow (max C 0 * max C₂ 0), mul_pow q, ← mul_assoc]

private lemma degree_eq_of_restrict (hl : BoxEstimates) {n : ℕ} {V W : BranchedDomain X (n + 1)} (hV : V.IsFiniteCover) (hW : W.IsFiniteCover)
    (hp : W.p = V.p) (hDomainSubset : W.Ω ⊆ V.Ω) (hNonzero : V.Ω.Nonempty) (hDimEq19 : W.indexWeight = V.indexWeight) {φ : X → ℝ}
    (hφ : V.IsAdmissibleFunction φ) : W.genericLineDegree φ = V.genericLineDegree φ := by
  have hpos : 1 ≤ V.indexWeight := by
    obtain ⟨x, hx⟩ := hNonzero
    have hcard := (hl.hAddition3 (n + 1) X V hV).2.1 (V.p x) (hV.2.1 x hx)
    have hfin : (V.stableLead (V.p x)).Finite := hV.2.2.2 _
    have hmem : x ∈ V.stableLead (V.p x) := ⟨hx, rfl⟩
    rw [← hcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨x, hmem⟩).ne'
  have hDegEq25 : ∀ᶠ L in genericFlagFilter n, (W.joinedRays L).degree3 φ = (V.joinedRays L).degree3 φ := by
    filter_upwards [(hl.line n).2.2.2.2.2 X V hV, (hl.line n).2.2.2.2.2 X W hW] with L hLine4 relativeDegreeError
    obtain ⟨hRestrict, hLocSnd, -, -, -, hPhiMem, -, -⟩ := hLine4
    obtain ⟨hCAux, hCSnd, -⟩ := relativeDegreeError
    obtain ⟨a, c, hac⟩ := ((hl.degree X (V.joinedRays L) hRestrict).2.2.2.2 φ (hPhiMem φ hφ)).1
    refine (hl.degree X (W.joinedRays L) hCAux).1 φ _ ⟨a, c, fun s hs hsa => ?_⟩
    have hsub : (W.joinedRays L).stableLead s ⊆ (V.joinedRays L).stableLead s := by
      rintro x ⟨⟨hxW, hxL⟩, hxs⟩
      refine ⟨⟨hDomainSubset hxW, ?_⟩, ?_⟩
      · rw [hp] at hxL; exact hxL
      · simp only [BranchedDomain.joinedRays, Set.mem_preimage, Set.mem_singleton_iff] at hxs ⊢
        rw [← hp]; exact hxs
    have hFiberEq := (hl.hAddition3 1 X (W.joinedRays L) hCAux).2.1 s hs
    have hne' : ((W.joinedRays L).stableLead s).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [hFiberEq, hCSnd, hDimEq19]; omega
    obtain ⟨z, hz⟩ := hne'
    have hzV := hsub hz
    have hEvalNe : MvPolynomial.eval s (V.joinedRays L).Δ ≠ 0 := by
      have h1 := hRestrict.2.1 z hzV.1
      have h2 : (V.joinedRays L).p z = s := hzV.2
      rwa [h2] at h1
    have hFiberV := (hl.hAddition3 1 X (V.joinedRays L) hRestrict).2.1 s hEvalNe
    have heq : (W.joinedRays L).stableLead s = (V.joinedRays L).stableLead s :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hFiberEq, hFiberV, hCSnd, hLocSnd, hDimEq19]) (hRestrict.2.2.2 s)
    rw [heq]
    exact hac s hEvalNe hsa
  unfold BranchedDomain.genericLineDegree
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    filter_upwards [hb, hDegEq25] with L h1 h2
    rw [← h2]; exact h1
  · intro hb
    filter_upwards [hb, hDegEq25] with L h1 h2
    rw [h2]; exact h1

theorem scaled_import_step : ScaledImportStep := by
  intro hl hCommon _ hvc hSection hCartan hDegEq25 hUnfold hCurvature n d X _ U y κ hD
  obtain ⟨hUSpec, -, hy, -, hcan⟩ := hD
  have hUs := hUSpec.1
  obtain ⟨c₀, hex⟩ := hcan.exact
  refine ⟨c₀ + 1, fun v V' l hlPos hbelow => ?_⟩
  obtain ⟨⟨J', hUV'⟩, h', hh', hhNe⟩ := hbelow
  have hWeightMem := configuration_weight_mem hl hCurvature hUs hy hcan v
  obtain ⟨-, -, -, -, -, -, hCoordNondeg, -, htc⟩ := hl.hData27 (n + 1) X U hUs
  have hSpanSubAll : ∀ {W : BranchedDomain X (n + 1)} {B}, W.IsLogSumOfSquares B → W.IsAdmissibleFunction B := fun hB => Submodule.subset_span hB
  have hSmulMem8 : U.IsAdmissibleFunction ((l : ℝ) • U.integerWeightCombination y κ v) := Submodule.smul_mem _ _ hWeightMem
  obtain ⟨hVQuot, hChangeAux, hChangeSpan, -⟩ := hl.change (n + 1) X U V' J' hUSpec hUV'
  obtain ⟨σ, hσ, hEq84⟩ := exists_sections_sum_norm_sq_eq hl hUSpec hUV' (htc _ hSmulMem8).1 hh'
  obtain ⟨C, hC⟩ := hex v l (n + 2) σ hlPos hσ
  have hφ₀ : U.IsAdmissibleFunction (U.integerWeightCombination y κ v + (c₀ : ℝ) • U.α) :=
    Submodule.add_mem _ hWeightMem (Submodule.smul_mem _ _ (hSpanSubAll hCoordNondeg))
  obtain ⟨r, W, hW, hWNeZero2⟩ := (hDegEq25 (n + 1) X U _ hUs hφ₀).2
  have hdom : ∀ x ∈ U.Ω, exists_lattice_matrix_factorization σ x ^ (l : ℝ)⁻¹ * Real.exp (c₀ * U.α x) ≤ C * exists_lattice_matrix_factorization W x := by
    intro x hx
    obtain ⟨f, hf, hfb, hfx⟩ := hC x hx
    exact hfx.trans (hWNeZero2 f C hf (fun z hz => by simpa using hfb z hz) x hx)
  have hSupport2 : ∀ x ∉ V'.Ω, h' x = 0 := hh'.2.1
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hhNe
  have hxOneMem : x₁ ∈ V'.Ω := by
    by_contra hx
    exact hx₁ (hSupport2 x₁ hx)
  obtain ⟨k', -, hOmegaEq2, -⟩ := hUV'.2.2.1
  have hOmegaSub : V'.Ω ⊆ U.Ω := fun x hx => by rw [hOmegaEq2] at hx; exact hx.1
  have hWNeZero : W ≠ 0 := by
    rintro rfl
    have h1 := hdom x₁ (hOmegaSub hxOneMem)
    have hZeroEval : exists_lattice_matrix_factorization (0 : Fin r → X → ℂ) x₁ = 0 := by simp [exists_lattice_matrix_factorization, normSq2]
    rw [hZeroEval, mul_zero, hEq84 x₁ hxOneMem] at h1
    have hpos : 0 < ‖h' x₁‖ ^ 2 * (1 + normSq2 (V'.p x₁)) := by
      have : 0 ≤ normSq2 (V'.p x₁) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 < ‖h' x₁‖ := norm_pos_iff.2 hx₁
      positivity
    have := mul_pos (Real.rpow_pos_of_pos hpos (l : ℝ)⁻¹) (Real.exp_pos (c₀ * U.α x₁))
    linarith
  obtain ⟨V, hM, C₂, hMSpec, hMProp, hMb⟩ := hUnfold (n + 1) r X U _ W hUSpec hφ₀ hW hWNeZero
  have hShiftEq7 : U.integerWeightCombination y κ v + (c₀ : ℝ) • U.α + U.α = U.integerWeightCombination y κ (v + (((c₀ + 1 : ℕ) : ℤ), 0, 0)) := by
    funext x
    simp only [BranchedDomain.integerWeightCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  rw [hShiftEq7] at hMSpec
  refine ⟨V, hMSpec, ?_⟩
  obtain ⟨⟨J, hUV⟩, -⟩ := hMSpec
  obtain ⟨hValuation, hChangeMono, -, -⟩ := hl.change (n + 1) X U V J hUSpec hUV
  obtain ⟨T, I, I', hTCommon, hRestrict19, hTV⟩ := hCommon (n + 1) X U V V' J J' hUSpec hUV hUV'
  obtain ⟨hTAux, hChangeT, hNonvanT, -⟩ := hl.change (n + 1) X V T I hValuation hRestrict19
  obtain ⟨-, -, hNonvanTV, -⟩ := hl.change (n + 1) X V' T I' hVQuot hTV
  obtain ⟨T₂, I₂, -, hT2Eq, hT2T, -⟩ := hCommon (n + 1) X V' T T I' I' hVQuot hTV hTV
  obtain ⟨hT2Aux, -, -, -⟩ := hl.change (n + 1) X T T₂ I₂ hTAux hT2T
  have hsub : ∀ {A B : BranchedDomain X (n + 1)} {K : X → ℂ}, A.IsLeadingScaledAuto B K → B.Ω ⊆ A.Ω := by
    intro A B K hAB x hx
    obtain ⟨k, -, hk, -⟩ := hAB.2.2.1
    rw [hk] at hx
    exact hx.1
  have hT2Sub : T₂.Ω ⊆ T.Ω := hsub hT2T
  have hTSubV2 : T.Ω ⊆ V.Ω := hsub hRestrict19
  have hTSubVPrime : T.Ω ⊆ V'.Ω := hsub hTV
  have hVU : V.Ω ⊆ U.Ω := hsub hUV
  set c : ℕ := c₀ + 1 with hc
  set φ : X → ℝ := V.α - (c : ℝ) • U.α with hφ
  have hAlphaBounded : V.IsLogSumOfSquares V.α := by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.hData27 (n + 1) X V hValuation.1
    exact h
  have hPhiNonvan : T.IsAdmissibleFunction φ := Submodule.sub_mem _ (hSpanSubAll (hChangeT _ hAlphaBounded))
    (Submodule.smul_mem _ _ (hSpanSubAll (hChangeT _ (hChangeMono _ hCoordNondeg))))
  have hAlphaT : T.IsLogSumOfSquares U.α := hChangeT _ (hChangeMono _ hCoordNondeg)
  have hAlphaEq : T₂.α = V'.α := by
    funext x
    simp only [BranchedDomain.α, hT2Eq]
  have hRegular : V'.IsRegularFunction h' := by
    have hDiffMem : V'.IsAdmissibleFunction ((l : ℝ) • U.integerWeightCombination y κ v - V'.α) :=
      Submodule.sub_mem _ (hChangeSpan _ hSmulMem8) (hSpanSubAll (by
        obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.hData27 (n + 1) X V' hVQuot.1
        exact h))
    exact ((hl.chartAux (n + 1) X V' hVQuot.1).2 _ hDiffMem).2.2.1 h' (Or.inr hh')
  have hRegularT : T.IsRegularFunction h' := hTV.2.2.2.1 h' hRegular
  have hRegularT2 : T₂.IsRegularFunction h' := hT2T.2.2.2.1 h' hRegularT
  have hRegularM : T₂.IsRegularFunction hM := hT2T.2.2.2.1 _ (hRestrict19.2.2.2.1 _ (hUV.2.2.2.1 _ hMProp))
  obtain ⟨x₂, hx₂, hxTwoNe⟩ := exists_ne_zero_of_scaled_auto hl hVQuot hTV hRegular.1 ⟨x₁, hxOneMem, hx₁⟩
  obtain ⟨x₃, hx₃, hxThreeNe⟩ := exists_ne_zero_of_scaled_auto hl hTAux hT2T hRegularT.1 ⟨x₂, hx₂, hxTwoNe⟩
  have hbound : ∀ x ∈ T₂.Ω, ‖h' x‖ ^ 2 ≤ (max C 0 * max C₂ 0) ^ l * (‖hM x‖ ^ 2) ^ l *
      Real.exp (((l : ℝ) • φ - T₂.α) x) := by
    intro x hx
    have hxMem26 := hT2Sub hx
    have hxV := hTSubV2 hxMem26
    have hxVPrime := hTSubVPrime hxMem26
    have hxU := hVU hxV
    have h1 := hdom x hxU
    rw [hEq84 x hxVPrime] at h1
    have h2 := (hMb x hxV).2
    have hn : ∀ {k : ℕ} (z : Fin k → ℂ), 0 ≤ normSq2 z := fun z => Finset.sum_nonneg fun i _ => by positivity
    have hPowBound : (‖h' x‖ ^ 2 * (1 + normSq2 (V'.p x))) ^ (l : ℝ)⁻¹ * Real.exp (c₀ * Real.log (1 + normSq2 (U.p x))) ≤
        C * exists_lattice_matrix_factorization W x := h1
    have key := bound_of_rpow_and_exp_estimates (c := c₀) (a := ‖h' x‖ ^ 2) (s := normSq2 (V'.p x)) (u := normSq2 (U.p x)) (w := exists_lattice_matrix_factorization W x)
      (q := ‖hM x‖ ^ 2) (t := normSq2 (V.p x)) hlPos (sq_nonneg _) (hn _) (hn _) (hn _) (sq_nonneg _) (hn _) hPowBound h2
    convert key using 3
    simp only [hφ, hAlphaEq, hc, BranchedDomain.α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hg, hg0⟩ := exists_nonzero_section_of_quotient_bound hRegularT2.1 hRegularM.1
    (fun x hx => ((hMb x (hTSubV2 (hT2Sub hx))).1)) hbound ⟨x₃, hx₃, hxThreeNe⟩
  have hSubLevel : T.ImportedBelow T₂ ((l : ℝ) • φ) := ⟨⟨I₂, hT2T⟩, g, hg, hg0⟩
  have hlPos2 : (0 : ℝ) < l := by exact_mod_cast hlPos
  have hCartanBound := hCartan n X T T₂ φ U.α l (c : ℝ) hTAux hPhiNonvan hAlphaT hlPos2 hSubLevel
  have hφc : φ + (c : ℝ) • U.α = V.α := by simp [hφ]
  rw [hφc] at hCartanBound
  have hα' : V'.IsAdmissibleFunction V'.α := hSpanSubAll (by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.hData27 (n + 1) X V' hVQuot.1
    exact h)
  have hT2Field : T₂.indexWeight = V'.indexWeight := by
    have e1 := (hSection n X T₂ hT2Aux).2.1
    have e2 := (hSection n X V' hVQuot).2.1
    have hVcT2 := (hvc n X T T₂ I₂ V'.α hTAux hT2T (hNonvanTV _ hα')).1
    have hVcV := (hvc n X V' T I' V'.α hVQuot hTV hα').1
    rw [hAlphaEq] at e1
    exact_mod_cast e1.symm.trans (hVcT2.trans (hVcV.trans e2))
  have hT2Restrict : T₂.genericLineDegree U.α = V'.genericLineDegree U.α :=
    degree_eq_of_restrict hl hVQuot.1 hT2Aux.1 hT2Eq (hT2Sub.trans hTSubVPrime) hUV'.2.1 hT2Field (hSpanSubAll (hChangeAux _ hCoordNondeg))
  have hVcT := (hvc n X V T I V.α hValuation hRestrict19 (hSpanSubAll hAlphaBounded)).1
  have hSectionV := (hSection n X V hValuation).2.1
  rw [hT2Field, hT2Restrict, hVcT, hSectionV] at hCartanBound
  exact hCartanBound

end ArithmeticCore.MilnorWood2.Normalization2
