/- Reading edition
Combines monotonicity of size bounds with iterated growth estimates to prove that twice
the logarithmic height of scaled theta embedding points is controlled by the field
discriminant plus an iterated growth term.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.AbelianHeights.T.ThetaHeightDiscriminantAssembly
public import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module CyclotomicSpecialization

namespace discriminantHeightBound3

private theorem bounded_mono198 {σ : Type} {s s' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) (hs : s ≤ s') :
    Bounded2 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem restrictedPolynomial_mono {σ : Type} {s s' : ℕ} {I : Ideal (MvPolynomial σ ℤ)} (h : Specialization12.BoundedGeneratorsAfterInvertingFactorial s I)
    (hs : s ≤ s') : Specialization12.BoundedGeneratorsAfterInvertingFactorial s' I := by
  obtain ⟨f, hf, hfSpec⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < s
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, bounded_mono198 (hf _).2 hs⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded2]⟩
  · obtain ⟨a, ha⟩ := hfSpec F hF
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hs
    have hsub : Ideal.span (Set.range f) ≤
        Ideal.span (Set.range fun j : Fin s' => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le j.2 hs⟩, by simp [j.2]⟩
    refine ⟨a, ?_⟩
    rw [hk, mul_pow, mul_comm, ← smul_smul]
    exact nsmul_mem (hsub ha) _

private theorem sized_mono {𝒞 : Cone} {g : ℕ} {𝓗 : ConePolynomialData 𝒞 g} {s s' : ℕ} (h : 𝓗.Sized2 s) (hs : s ≤ s') :
    𝓗.Sized2 s' where
  baseLe3 := h.baseLe3.trans hs
  forms2 := ⟨fun f => bounded_mono198 (h.forms2.1 f) hs, fun E => bounded_mono198 (h.forms2.2.1 E) hs,
    fun a e e' c => bounded_mono198 (h.forms2.2.2.1 a e e' c) hs, fun α => bounded_mono198 (h.forms2.2.2.2 α) hs⟩
  generated := restrictedPolynomial_mono h.generated hs
  integral y := by
    obtain ⟨q, hq, hb, hI⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hs, fun k => bounded_mono198 (hb.2 k) hs⟩, hI⟩

private theorem lift_bound_mono {𝒞 : Cone} {g : ℕ} {𝓗 : ConePolynomialData 𝒞 g} {N s s' : ℕ} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {y : 𝒞.θ → L} {x : 𝒞.θ ⊕ 𝒞.η → L'} {a₀ : 𝒞.θ}
    {E₀ : Fin g → 𝓗.E} (h : 𝓗.Good N s y x a₀ E₀) (hs : s ≤ s') : 𝓗.Good N s' y x a₀ E₀ := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hr : (s : ℝ) * finrank ℚ L' ≤ s' * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
  have hy : 0 ≤ Real.log |(discr L : ℝ)| + logHeight y + 1 := by
    have := log_abs_discr_nonneg48 L
    have := logHeight_nonneg y
    linarith
  exact ⟨h.degree.trans hs, h.base, h.one, h.isOpen, h.ne_zero, h.injective, h.frames.trans (by linarith),
    h.hHeightIneq.trans (by linarith), fun D hD Ψ hΨ hh => le_trans (by linarith) (h.positive D hD Ψ hΨ hh),
    h.hHeight12.trans (by linarith), h.discriminant.trans (mul_le_mul_of_nonneg_right hs' hy)⟩

private theorem nested_growth_le_iterate {G : ℕ → ℕ} (hG : V.Vojta.Good G) {g n M d s : ℕ} (hs : s ≤ G (g + M + G (g + M))) :
    G (G (s + goodConditionParameter g n + d) + G s + n) ≤ G^[11] (g + n + M + d) := by
  have hB : g + n + M + d + 2 ≤ G^[1] (g + n + M + d) := by
    rw [Function.iterate_one]; exact hG.add_two_le_growth _
  have h0 : g + M ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hd : d ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hn : n ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hg1 : g + 1 ≤ G^[1] (g + n + M + d) := by omega
  have hn1 : n + 1 ≤ G^[1] (g + n + M + d) := by omega
  have h1 : G (g + M) ≤ G^[1] (g + n + M + d) := hG.growth_le_step h0
  have h2 : g + M + G (g + M) ≤ G^[2] (g + n + M + d) := hG.val_add_le (hG.up h0 (by norm_num)) h1
  have h3 : s ≤ G^[3] (g + n + M + d) := hs.trans (hG.growth_le_step h2)
  have h100LeIter3 : 100 ≤ G^[3] (g + n + M + d) := hG.up ((by norm_num : 100 ≤ 1000).trans (hG.thousand_le_iterate _)) (by norm_num)
  have hsq : (g + 1) ^ 2 ≤ G^[3] (g + n + M + d) := by
    rw [sq]; exact hG.val_prod_le_add (i := 2) (hG.up hg1 (by norm_num)) (hG.up hg1 (by norm_num))
  have h4 : 100 * (g + 1) ^ 2 ≤ G^[4] (g + n + M + d) := hG.val_prod_le_add (i := 3) h100LeIter3 hsq
  have hN : goodConditionParameter g n ≤ G^[5] (g + n + M + d) := hG.val_prod_le_add (i := 4) h4 (hG.up hn1 (by norm_num))
  have hSumLeIter6 : s + goodConditionParameter g n ≤ G^[6] (g + n + M + d) := hG.val_add_le (i := 5) (hG.up h3 (by norm_num)) hN
  have h7 : s + goodConditionParameter g n + d ≤ G^[7] (g + n + M + d) := hG.val_add_le (i := 6) hSumLeIter6 (hG.up hd (by norm_num))
  have hGLeIter8 : G (s + goodConditionParameter g n + d) ≤ G^[8] (g + n + M + d) := hG.growth_le_step h7
  have hGsLeIter4 : G s ≤ G^[4] (g + n + M + d) := hG.growth_le_step h3
  have hSumLeIter9 : G (s + goodConditionParameter g n + d) + G s ≤ G^[9] (g + n + M + d) := hG.val_add_le (i := 8) hGLeIter8 (hG.up hGsLeIter4 (by norm_num))
  have hSumNLeIter10 : G (s + goodConditionParameter g n + d) + G s + n ≤ G^[10] (g + n + M + d) :=
    hG.val_add_le (i := 9) hSumLeIter9 (hG.up hn (by norm_num))
  exact hG.growth_le_step hSumNLeIter10

private theorem twice_log_height_le_log_discr_add_growth (hL : BoxEstimatesHold) {M₁ : ℕ → ℕ} {M₂ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : V.Vojta.Good G)
    (hC : AdmissibleConesExist G M₁) (hR : GradientRelationsExist G) (hS : ConeDataSized G) (hData8 : ColumnExchangeHolds G)
    (hP : ScaledThetaLiftExistence M₂ G) (hA : UniformImportedBelow G) {g n M : ℕ} (hg : 2 ≤ g) (hM : 0 < M)
    (hdvd : M₁ g * M₂ g (goodConditionParameter g n) ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : ThetaCharacteristic g M → L}
    (hy : isScaledEmbedding i (thetaConstant M τ) y) :
    2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
      (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
  have hD := log_abs_discr_nonneg48 L
  have hK : (0 : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    have : (0 : ℝ) ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  set y₁ : ThetaCharacteristic g M → L := (y c₀)⁻¹ • y with hy₁
  have hh₁ : logHeight y₁ = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hc₀)
  have hp₁ : isScaledEmbedding i (thetaConstant M τ) y₁ := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ * i (y c₀), funext fun c => ?_⟩
    rw [hκ]
    simp only [hy₁, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [mul_assoc, mul_inv_cancel_left₀ ((map_ne_zero i).mpr hc₀)]
  have hy1c0 : y₁ c₀ = 1 := by simp [hy₁, hc₀]
  have hM₁ : M₁ g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hM₂ : M₂ g (goodConditionParameter g n) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hBase, hcone⟩ := (hC g hg).2 M hM hM₁
  obtain ⟨s, hs₀, hsle, T, hT⟩ := hcone (G (g + M))
  obtain ⟨R, hRSpec⟩ := hR g M hM (dvd_trans (by norm_num) hBase.2.2.1)
  have hRs : IsGradientRelationFamily s R := fun a e e' =>
    ⟨fun c => ⟨bounded_mono198 ((hRSpec a e e').1 c).1 hs₀, ((hRSpec a e e').1 c).2⟩, (hRSpec a e e').2⟩
  obtain ⟨f, -, -, -, hα⟩ := hT.toChartAtlas
  choose hAlphaProp2 U hU using fun α => (hα α).2
  have hUs : ∀ α, Bounded2 s (U α) ∧ ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • U α := fun α =>
    ⟨(hU α).2.2.1, hAlphaProp2 α, (hU α).1.choose, (hU α).1.choose_spec, (hU α).2.1⟩
  have hThetaBound : (thetaConeData T R U).Sized2 (G s) := hS g M s T R U hBase hT hRs hUs
  have hThetaProp : (thetaConeData T R U).BoxEstimates := hL g M s T R U hBase hT hRs hUs
  obtain ⟨b, hb, hcol⟩ := hData8 g M s T R U hBase hT hRs hUs
  obtain ⟨L', _, _, _, x, E₀, hLiftSpec⟩ := hP g M s T R U hBase hT hRs hUs (goodConditionParameter g n) hM₂ τ hτ L i y₁
    (T.thetaEquiv.symm c₀) hp₁ (by simpa using hy1c0)
  have hThetaBoundB : (thetaConeData T R U).HasWeightedFrobeniusRelations b (G (s + goodConditionParameter g n + finrank ℚ L) + G s + n) := by
    intro p _ hp
    exact hcol p (by omega)
  have hbelow := hA _ g n b T.cone (thetaConeData T R U) L L' (y₁ ∘ T.thetaEquiv) x (T.thetaEquiv.symm c₀) E₀
    (sized_mono hThetaBound (by omega)) hThetaProp (by omega) hThetaBoundB (lift_bound_mono hLiftSpec (by omega))
  beta_reduce at hbelow
  unfold ImportedBelow at hbelow
  rw [logHeight_comp_equiv, hh₁] at hbelow
  have hc : (G (G (s + goodConditionParameter g n + finrank ℚ L) + G s + n) : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
    exact_mod_cast nested_growth_le_iterate hG hsle
  linarith

end discriminantHeightBound3

open discriminantHeightBound3 in
public theorem discriminantHeightBound_holds : discriminantHeightBound3 := by
  intro hdiag hL M₁ M₂ G G' hGG' hM₂ hC hR hS hData8 hP hA g n
  have hG := hGG'.1
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have hpos : 0 < M₁ 2 * M₂ 2 (goodConditionParameter 2 n) := Nat.mul_pos (hC 2 le_rfl).1 (hM₂ 2 (goodConditionParameter 2 n) le_rfl)
    interval_cases g
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have hD := log_abs_discr_nonneg48 L
      have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
      have : (0 : ℝ) ≤ (G' (0 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      linarith
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      change M₁ 2 * M₂ 2 (goodConditionParameter 2 n) ∣ M at hdvd
      have hD := log_abs_discr_nonneg48 L
      have he : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by positivity
      have hK0 : (0 : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        push_cast
        linarith
      obtain ⟨hs, hDiagSpec⟩ := hdiag M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : ThetaCharacteristic 2 M → L :=
        (fun q : ThetaCharacteristic 1 M × ThetaCharacteristic 1 M => y q.1 * y q.2) ∘ splitGenusTwoCharacteristic M with hY
      have hY' : isScaledEmbedding i (thetaConstant M (doubleDiagonalPeriod τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [hDiagSpec c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := twice_log_height_le_log_discr_add_growth hL hG hC hR hS hData8 hP hA le_rfl hM hdvd hs hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have h1 : 2 + n + M + finrank ℚ L ≤ G^[1] (1 + n + M + finrank ℚ L) := by
        rw [Function.iterate_one]
        have := hG.add_two_le_growth (1 + n + M + finrank ℚ L)
        omega
      have hc : (G^[11] (2 + n + M + finrank ℚ L) : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := by
        exact_mod_cast hGG'.le (hG.iterate_mono_step 11 h1) (by norm_num)
      have hk : (((2 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      have hk' : (((1 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| / 2 + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      rw [hk] at hb
      rw [hk']
      have h0 := logHeight_nonneg y
      linarith
  · simp only [max_eq_left hg]
    refine ⟨Nat.mul_pos (hC g hg).1 (hM₂ g _ hg), fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
    have hb := twice_log_height_le_log_discr_add_growth hL hG hC hR hS hData8 hP hA hg hM hdvd hτ hy
    have hc : ((G^[11] (g + n + M + finrank ℚ L) : ℕ) : ℝ) ≤ (G' (g + n + M + finrank ℚ L) : ℕ) := by
      exact_mod_cast hGG'.le le_rfl (by norm_num)
    linarith

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
