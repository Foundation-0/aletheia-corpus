import AbcConjecture.NumberFields.CurveHeightBound.WittAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open MvPolynomial

variable {K : Type} [Field K]

theorem weight_one_eq_add_fin_two (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem eq_single_one_of_apply_zero {d : Fin 2 →₀ ℕ} {k : ℕ} (h0 : d 0 = 0) (hk : d 0 + d 1 = k) :
    d = Finsupp.single 1 k := by
  ext i
  fin_cases i <;> simp_all

theorem isHomogeneous_C_mul_of {φ : MvPolynomial (Fin 2) K} {m : ℕ} (hφ : φ.IsHomogeneous m) (c : K) :
    (C c * φ).IsHomogeneous m := by
  have h := (isHomogeneous_C (Fin 2) c).mul hφ
  rwa [zero_add] at h

theorem eval_zero_one_eq_coeff_single {P : MvPolynomial (Fin 2) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    eval ![0, 1] P = P.coeff (Finsupp.single 1 k) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 1 k)]
  · simp [Finsupp.single_apply]
  · intro b hb hne
    have hw := hP (mem_support_iff.1 hb)
    rw [weight_one_eq_add_fin_two] at hw
    have h0 : b 0 ≠ 0 := fun h0 => hne (eq_single_one_of_apply_zero h0 hw)
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    rw [mem_support_iff, not_not] at h
    simp [h]

theorem exists_eq_X_zero_mul {R : MvPolynomial (Fin 2) K} (h : ∀ d ∈ R.support, 1 ≤ d 0) :
    ∃ Q, R = X 0 * Q := by
  refine ⟨∑ d ∈ R.support, monomial (d - Finsupp.single 0 1) (R.coeff d), ?_⟩
  rw [Finset.mul_sum]
  refine R.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
  rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (h d hd))]

theorem isHomogeneous_of_X_zero_mul {Q : MvPolynomial (Fin 2) K} {k : ℕ}
    (h : (X 0 * Q).IsHomogeneous k) : Q.IsHomogeneous (k - 1) := by
  intro d hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [weight_one_eq_add_fin_two] at hw ⊢
  simp at hw
  all_goals omega

theorem eq_zero_of_X_zero_mul {Q : MvPolynomial (Fin 2) K} (h : (X 0 * Q).IsHomogeneous 0) : Q = 0 := by
  ext d
  by_contra hd
  have hd' : Q.coeff d ≠ 0 := by simpa using hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [weight_one_eq_add_fin_two] at hw
  simp at hw

theorem exists_eq_C_mul_X_one_pow_add {P : MvPolynomial (Fin 2) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous (k - 1) ∧ (k = 0 → Q = 0) ∧
      P = C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k + X 0 * Q := by
  have hm : (C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k : MvPolynomial (Fin 2) K).IsHomogeneous k :=
    isHomogeneous_C_mul_of (isHomogeneous_X_pow _ _) _
  have hR := hP.sub hm
  have hsupp : ∀ d ∈ (P - C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k).support, 1 ≤ d 0 := by
    intro d hd
    by_contra h0
    have hw := hR (mem_support_iff.1 hd)
    rw [weight_one_eq_add_fin_two] at hw
    have hd' := eq_single_one_of_apply_zero (by omega) hw
    subst hd'
    exact (mem_support_iff.1 hd) (by simp [coeff_X_pow])
  obtain ⟨Q, hQ⟩ := exists_eq_X_zero_mul hsupp
  rw [hQ] at hR
  refine ⟨Q, isHomogeneous_of_X_zero_mul hR, fun hk => ?_, ?_⟩
  · subst hk
    exact eq_zero_of_X_zero_mul hR
  · rw [← hQ]
    ring

theorem mem_span_pow_of_homogeneous : CoprimeForms := by
  intro K _ Δ δ T n L hΔ h01 hL F hF
  have hz : ∀ m, (0 : MvPolynomial (Fin 2) K).IsHomogeneous m := fun m d hd => absurd (by simp) hd
  let M : MvPolynomial (Fin 2) K → Prop := fun G => ∃ A B : MvPolynomial (Fin 2) K,
    G = A * Δ ^ T + B * X 0 ^ (n + 1) ∧ A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))
  have hM0 : M 0 := ⟨0, 0, by ring, hz _, hz _⟩
  have hMadd : ∀ G G', M G → M G' → M (G + G') := by
    rintro G G' ⟨A, B, rfl, hA, hB⟩ ⟨A', B', rfl, hA', hB'⟩
    exact ⟨A + A', B + B', by ring, hA.add hA', hB.add hB'⟩
  have hMsub : ∀ G G', M G → M G' → M (G - G') := by
    rintro G G' ⟨A, B, rfl, hA, hB⟩ ⟨A', B', rfl, hA', hB'⟩
    exact ⟨A - A', B - B', by ring, hA.sub hA', hB.sub hB'⟩
  have hMC : ∀ (c : K) G, M G → M (C c * G) := by
    rintro c G ⟨A, B, rfl, hA, hB⟩
    exact ⟨C c * A, C c * B, by ring, isHomogeneous_C_mul_of hA c, isHomogeneous_C_mul_of hB c⟩
  have hΔT : (Δ ^ T).IsHomogeneous (T * δ) := by
    rw [mul_comm]
    exact hΔ.pow T
  obtain ⟨G, hG, hG0, hdec⟩ := exists_eq_C_mul_X_one_pow_add hΔT
  rw [← eval_zero_one_eq_coeff_single hΔT, map_pow] at hdec
  have hc : eval ![0, 1] Δ ^ T ≠ 0 := pow_ne_zero _ h01
  have hcc : C (eval ![0, 1] Δ ^ T)⁻¹ * C (eval ![0, 1] Δ ^ T) = (1 : MvPolynomial (Fin 2) K) := by
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  have key : ∀ r i, L - i = r → i ≤ L → ∀ H : MvPolynomial (Fin 2) K, H.IsHomogeneous (L - i) →
      M (X 0 ^ i * H) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro i hr hi H hH
    by_cases hin : n + 1 ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + (n + 1) := ⟨i - (n + 1), by omega⟩
      have hB := (isHomogeneous_X_pow (R := K) (0 : Fin 2) j).mul hH
      have e : j + (L - (j + (n + 1))) = L - (n + 1) := by omega
      rw [e] at hB
      exact ⟨0, X 0 ^ j * H, by ring, hz _, hB⟩
    · obtain ⟨H', hH', hH'0, hHdec⟩ := exists_eq_C_mul_X_one_pow_add hH
      obtain ⟨m, hm⟩ : ∃ m, L - i = m + T * δ := ⟨L - i - T * δ, by omega⟩
      have h2 : M (X 0 ^ (i + 1) * H') := by
        by_cases hLi : L - i = 0
        · rw [hH'0 hLi, mul_zero]
          exact hM0
        · have e : L - i - 1 = L - (i + 1) := by omega
          rw [e] at hH'
          exact ih (L - (i + 1)) (by omega) (i + 1) rfl (by omega) H' hH'
      have h1 : M (X 0 ^ i * X 1 ^ (L - i)) := by
        have hA := isHomogeneous_C_mul_of ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
          (isHomogeneous_X_pow (R := K) (1 : Fin 2) m)) (eval ![0, 1] Δ ^ T)⁻¹
        have e : i + m = L - T * δ := by omega
        rw [e] at hA
        have hfirst : M (C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m) * Δ ^ T) :=
          ⟨_, 0, by ring, hA, hz _⟩
        have hsecond : M (C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ (i + 1) * (X 1 ^ m * G))) := by
          refine hMC _ _ ?_
          by_cases hTδ : T * δ = 0
          · rw [hG0 hTδ, mul_zero, mul_zero]
            exact hM0
          · have hXG := (isHomogeneous_X_pow (R := K) (1 : Fin 2) m).mul hG
            have e' : m + (T * δ - 1) = L - (i + 1) := by omega
            rw [e'] at hXG
            exact ih (L - (i + 1)) (by omega) (i + 1) rfl (by omega) _ hXG
        have heq : X 0 ^ i * X 1 ^ (L - i) = C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m) * Δ ^ T -
            C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ (i + 1) * (X 1 ^ m * G)) := by
          rw [hm]
          linear_combination (-(C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m))) * hdec +
            (-(X 0 ^ i * X 1 ^ m * X 1 ^ (T * δ))) * hcc
        rw [heq]
        exact hMsub _ _ hfirst hsecond
      have e : X 0 ^ i * H = C (H.coeff (Finsupp.single 1 (L - i))) * (X 0 ^ i * X 1 ^ (L - i)) +
          X 0 ^ (i + 1) * H' := by
        conv_lhs => rw [hHdec]
        ring
      rw [e]
      exact hMadd _ _ (hMC _ _ h1) h2
  have hF' : F.IsHomogeneous (L - 0) := by rwa [Nat.sub_zero]
  obtain ⟨A, B, hAB, hA, hB⟩ := key (L - 0) 0 rfl (Nat.zero_le L) F hF'
  rw [pow_zero, one_mul] at hAB
  exact ⟨A, B, hAB, hA, hB⟩

end AbcNumberFields.D
