module
public import AbcConjecture.Preliminaries.WittJets.HighMultiplicityFactors
public import AbcConjecture.Preliminaries.WittJets.HasseDerivatives
public import AbcConjecture.Preliminaries.WittJets.Elimination

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

theorem exists_weightedDegreeLe_constantCoeff_eq_zero (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, Shifts w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → WeightedDegreeLe w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ WeightedDegreeLe w D H ∧
        ∀ τ, Tri rk τ → Comm T τ → WeightGe w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using WeightedDegreeLe.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, hHw, hPU, hUH, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.of_dvd hP hd
    have hl₁ := supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := partner (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, hRl, hRN, hs'', hM'', hRτ⟩ :=
      elim hT.w_pos hT.rk_inj hP₁ hPQ hl₁ hQl hN₁ hQN hs' hM'
    obtain ⟨H', hH', hH'w, hH'τ⟩ := hD hT R N' s' hR hRl hRN hs'' hM''
    refine ⟨H * H', mul_ne_zero hH hH', hHw.mul hH'w, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hUH
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.of_mul hU
      rw [hH'τ τ ht hc (hRτ τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end WittJetsTheory
