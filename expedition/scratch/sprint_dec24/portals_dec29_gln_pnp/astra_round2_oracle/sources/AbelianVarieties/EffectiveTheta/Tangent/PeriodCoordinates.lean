import AbelianVarieties.EffectiveTheta.Tangent.Defs

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem period_add_smul (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) : period M (ξ + t • v) = period M ξ + t • period M v := by
  ext i j
  simp only [period, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem isSymm_period (ξ : Sym2 (Fin g) → ℂ) : (period M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [period, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def periodMap (g M : ℕ) : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := period M
  map_add' ξ v := by simpa using period_add_smul ξ v 1
  map_smul' t v := by
    have h0 : period M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [period]
    simpa [h0] using period_add_smul (M := M) 0 v t

private theorem period_iff :
    InSiegelHalfSpace₂ (period M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (period M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨isSymm_period ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((isSymm_period ξ).map _)

private theorem form_period_shift (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (period M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (period M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (period M fun j => ξ j + t).map Complex.im = (period M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [period, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem eq_zero_of_period_eq_zero (hM : M ≠ 0) (h : period M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [period, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [period, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem exists_period_eq (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) : ∃ ξ, period M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [period, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2) (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem isOpen_period : IsOpen {ξ : Sym2 (Fin g) → ℂ | InSiegelHalfSpace₂ (period M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (period M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => period M z.1 :=
      (periodMap g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (period M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (period_iff.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine period_iff.2 fun x hx => ?_
  have r0 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left r0).1 ((mul_pos_iff_of_pos_left r0).1 h3)

theorem isPreconnected_period : IsPreconnected {ξ : Sym2 (Fin g) → ℂ | InSiegelHalfSpace₂ (period M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => period_iff.2 fun x hx => ?_
  have e : (period M (a • ξ + b • η)).map Complex.im =
      a • (period M ξ).map Complex.im + b • (period M η).map Complex.im := by
    have e1 : period M (a • ξ + b • η) = (a : ℂ) • period M ξ + (b : ℂ) • period M η := by
      have := (periodMap g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (period_iff.1 hξ x hx) (period_iff.1 hη x hx) ha hb hab

theorem isCompact_preimage_period (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)} (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | period M ξ ∈ K} := by
  exact ((periodMap g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => eq_zero_of_period_eq_zero hM h)).isCompact_preimage hK

theorem period_shift (h : InSiegelHalfSpace₂ (period M ξ)) {t : ℂ} (ht : 0 ≤ t.im) : InSiegelHalfSpace₂ (period M fun j => ξ j + t) := by
  refine period_iff.2 fun x hx => ?_
  rw [form_period_shift]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (period_iff.1 h x hx) (by positivity)

theorem ImAtLeast.sg {ε : ℝ} (hε : 0 < ε) (h : ImAtLeast ε (period M ξ)) : InSiegelHalfSpace₂ (period M ξ) := by
  refine period_iff.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem ImAtLeast.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B) (h : ImAtLeast (2 / R) (period M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : ImAtLeast (1 / R) (period M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [form_period_shift, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end ThetaBound
