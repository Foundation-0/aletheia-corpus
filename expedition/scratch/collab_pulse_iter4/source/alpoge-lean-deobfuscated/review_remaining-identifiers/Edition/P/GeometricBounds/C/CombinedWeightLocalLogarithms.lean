/- Reading edition
Uses holomorphic restriction, configuration norm estimates, and logarithm identities to
establish continuity and local logarithmic representations for combined weights.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open Metric Set

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem is_affine_pair_cover_id_one4 (U : BranchedDomain X n) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit (univ : Set X)).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private theorem BranchedDomain.holomorphic_on_adapted_chart (additionLawsExistIff : BoxEstimates) {U V : BranchedDomain X n} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hV : U.IsLeadingScaledAuto V J) {f : X → ℂ} (hf : U.IsRegularAlong f) : V.IsRegularAlong f :=
  ((additionLawsExistIff.change n X U V J hU hV).2.2.2 X id 1 (is_affine_pair_cover_id_one4 U)).2.1 f hf

private theorem one_le_sum_norm_sq_of_coord_eq_one {d : ℕ} (w : ComplexVec d) (l : Fin d) (h : w l = 1) : 1 ≤ normSq2 w := by
  unfold Hyperbolic2.normSq2
  calc (1 : ℝ) = ‖w l‖ ^ 2 := by simp [h]
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

private theorem sum_norm_sq_le_dim_mul_sq {d : ℕ} (w : ComplexVec d) {C : ℝ} (h : ‖w‖ ≤ C) : normSq2 w ≤ d * C ^ 2 := by
  unfold Hyperbolic2.normSq2
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = d * C ^ 2 := by simp

private theorem sum_norm_sq_smul2 {d : ℕ} (t : ℂ) (w : ComplexVec d) : normSq2 (t • w) = ‖t‖ ^ 2 * normSq2 w := by
  simp only [Hyperbolic2.normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem log_norm_sq_zpow (s : ℂ) (m : ℤ) : Real.log (‖s ^ m‖ ^ 2) = m * Real.log (‖s‖ ^ 2) := by
  rw [Real.log_pow, Real.log_pow, norm_zpow, Real.log_zpow]
  push_cast
  ring

private theorem log_norm_sq_mul {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log (‖s * t‖ ^ 2) = Real.log (‖s‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))]

theorem combined_weight_properties : CombinedWeightReduction := by
  intro additionLawsExistIff n d N c X _ U y κ T σ a hU hy hA v
  have mod := additionLawsExistIff.hData27 n X U hU.1
  have mem : ∀ {B : X → ℝ}, U.IsLogSumOfSquares B → B ∈ Submodule.span ℝ {B | U.IsLogSumOfSquares B} :=
    fun h => Submodule.subset_span h
  have hα : U.IsLogSumOfSquares U.α := mod.2.2.2.2.2.2.1
  have hψ : U.IsLogSumOfSquares (energy y) := ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ =>
    ⟨lt_of_lt_of_le one_pos (one_le_sum_norm_sq_of_coord_eq_one (y x) 1 (hy.2.1 x).2.2), rfl⟩⟩
  have hκ : κ ∈ Submodule.span ℝ {B | U.IsLogSumOfSquares B} := by
    have := Submodule.sub_mem _ (mem hA.free) (Submodule.smul_mem _ (c : ℝ) (mem hα))
    simpa using this
  have hMemCombo : U.IsAdmissibleFunction (U.integerWeightCombination y κ v) :=
    add_mem (add_mem (Submodule.smul_mem _ _ (mem hα)) (Submodule.smul_mem _ _ (mem hψ)))
      (Submodule.smul_mem _ _ hκ)
  refine ⟨hMemCombo, (mod.2.2.2.2.2.2.2.2 _ hMemCombo).1, fun γ => ?_⟩
  obtain ⟨hch, -, hCover⟩ := hA.covers.1 γ
  obtain ⟨C₁, h₁⟩ := hA.hTransport17 γ
  obtain ⟨C₃, h₃⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hY, hMonomial⟩ := hA.monomial γ
  have hσ : DifferentiableOn ℂ (σ γ ∘ (T γ).ι) (T γ).regularLocus :=
    BranchedDomain.holomorphic_on_adapted_chart additionLawsExistIff hU hch (hA.hSections9 γ) _ _ hCover
  have hYDiff : DifferentiableOn ℂ ((fun x => y x l) ∘ (T γ).ι) (T γ).regularLocus :=
    (hch.2.2.2.1 _ (hy.2.2 l)).1 _ _ hCover
  have hJDiff : DifferentiableOn ℂ ((T γ).J ∘ (T γ).ι) (T γ).regularLocus := hch.2.2.2.2.1.1 _ _ hCover
  have hDiff : Differentiable ℂ (supportProduct (a γ) : ComplexVec n → ℂ) := by
    unfold supportProduct
    fun_prop
  have hNodeNe : ∀ ζ ∈ (T γ).regularLocus, supportProduct (a γ) ζ ≠ 0 := fun ζ hζ => (div_ne_zero_iff.mp (h₃ ζ hζ).1).2
  have hu : DifferentiableOn ℂ (fun ζ => (T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ) (T γ).regularLocus :=
    (hJDiff.mul (hDiff.differentiableOn.inv hNodeNe)).congr fun ζ _ => by simp [div_eq_mul_inv]
  have hYOne2 : ∀ ζ ∈ (T γ).regularLocus, y ((T γ).ι ζ) l ≠ 0 ∧ Y ζ l = 1 := by
    intro ζ hζ
    have h1 := congrFun (hY ζ hζ) 1
    have hl := congrFun (hY ζ hζ) l
    simp only [Pi.smul_apply, smul_eq_mul, (hy.2.1 _).2.2] at h1 hl
    have hNonzero : y ((T γ).ι ζ) l ≠ 0 := fun h0 => by simp [h0] at h1
    exact ⟨hNonzero, by
      have : y ((T γ).ι ζ) l * 1 = y ((T γ).ι ζ) l * Y ζ l := by rw [mul_one]; exact hl
      exact (mul_left_cancel₀ hNonzero this).symm⟩
  set B₂ := Real.log ((d + 2 : ℕ) * C₂ ^ 2)
  have h₂ : ∀ ζ ∈ (T γ).regularLocus, |energy y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)| ≤ B₂ := by
    intro ζ hζ
    obtain ⟨hNonzero, hYMem⟩ := hYOne2 ζ hζ
    have hpos : 0 < normSq2 (Y ζ) := lt_of_lt_of_le one_pos (one_le_sum_norm_sq_of_coord_eq_one _ l hYMem)
    have hLogEq : energy y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2) = Real.log (normSq2 (Y ζ)) := by
      have hn : normSq2 (y ((T γ).ι ζ)) = ‖y ((T γ).ι ζ) l‖ ^ 2 * normSq2 (Y ζ) := by rw [← sum_norm_sq_smul2, ← hY ζ hζ]
      rw [energy, hn, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hNonzero)) hpos.ne']
      ring
    rw [hLogEq, abs_of_nonneg (Real.log_nonneg (one_le_sum_norm_sq_of_coord_eq_one _ l hYMem))]
    exact Real.log_le_log hpos (sum_norm_sq_le_dim_mul_sq _ (hMonomial ζ hζ.1).1)
  refine ⟨fun ζ => σ γ ((T γ).ι ζ) ^ v.1 * y ((T γ).ι ζ) l ^ v.2.1 *
      ((T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ) ^ v.2.2, ?_, |(v.1 : ℝ)| * C₁ + |(v.2.1 : ℝ)| * B₂ + |(v.2.2 : ℝ)| * C₃,
    fun ζ hζ => ?_⟩
  · exact ((hσ.zpow (Or.inl fun ζ hζ => (h₁ ζ hζ).1)).mul (hYDiff.zpow (Or.inl fun ζ hζ => (hYOne2 ζ hζ).1))).mul
      (hu.zpow (Or.inl fun ζ hζ => (h₃ ζ hζ).1))
  obtain ⟨hs, e₁⟩ := h₁ ζ hζ
  obtain ⟨hu0, e₃⟩ := h₃ ζ hζ
  have ht := (hYOne2 ζ hζ).1
  have e₂ := h₂ ζ hζ
  simp only [Function.comp_apply] at hs e₁
  refine ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0), ?_⟩
  rw [log_norm_sq_mul (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0),
    log_norm_sq_mul (zpow_ne_zero _ hs) (zpow_ne_zero _ ht), log_norm_sq_zpow, log_norm_sq_zpow, log_norm_sq_zpow]
  simp only [BranchedDomain.integerWeightCombination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = |(v.1 : ℝ) * (U.α ((T γ).ι ζ) - Real.log (‖σ γ ((T γ).ι ζ)‖ ^ 2)) +
        (v.2.1 : ℝ) * (energy y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)) +
        (v.2.2 : ℝ) * (κ ((T γ).ι ζ) - Real.log (‖(T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ _ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr

end ArithmeticCore.MilnorWood2.ArithmeticModel
