import AbcConjecture.NumberFields.Calculus.GridStatement
import AbcConjecture.Preliminaries.WittJets.BoundedDegree
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.IntegerGrid
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.Substitution

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC

section PropR
open WittJetsTheory MvPolynomial
open scoped Polynomial

theorem constantCoeff_eq_zero_explicit_bound (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, Shifts w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → WeightedDegreeLe w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ WeightedDegreeLe w (iteratedQuadraticBound l M) H ∧
        ∀ τ, Tri rk τ → Comm T τ → WeightGe w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [iteratedQuadraticBound] using WeightedDegreeLe.C (w := w) 0 (1 : k)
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
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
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
    obtain ⟨H', hH', hH'w, hH'τ⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR hRl hRN hs'' hM''
    refine ⟨H * H', mul_ne_zero hH hH', ?_, fun τ ht hc h => ?_⟩
    · show WeightedDegreeLe w (2 * M + iteratedQuadraticBound l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact hHw.mul hH'w
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hUH
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.of_mul hU
      rw [hH'τ τ ht hc (hRτ τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end PropR

section ExplicitGridLemmas
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

theorem grid_expl (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], gridSizeBound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : O K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightedDegreeLE p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridSizeBound d n M) → Q ∈ indGt _ K (auxiliaryPoint p K ω) 1 θ) → Q = 0 := by
  intro p _ hDp K _ _ _ N θ Q hθ hN hQ hω
  have hDp' : iteratedQuadraticBound (n * d) M < p := hDp
  by_contra hQ0
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNs : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hHw, hHτ⟩ := constantCoeff_eq_zero_explicit_bound (n * d) M (WittJetsTheory.shifts_witt (p := p) (n := d) (k := K)) (rename GridSpan.vl Q) _ _
    (fun h => hQ0 (rename_injective GridSpan.vl GridSpan.injective_vl_constDepth (by simpa using h)))
    (GridSpan.rename_supported Q) (GridSpan.weightLe_rename hQ) (Nat.succ_pos _) hNs
  obtain ⟨H₀, rfl, hdeg⟩ := WittJetsTheory.ModPAux.level_zero hDp' hHw
  refine hH ?_
  rw [GridSpan.eq_zero_of_grid hDp' hdeg fun ω h => ?_, map_zero]
  have h2 := hHτ (WittJetsTheory.trans (auxiliaryPoint p K ω)) (WittJetsTheory.tri_trans _) (WittJetsTheory.comm_trans _) (by
    rw [GridSpan.trans_rename]
    exact GridSpan.weightGe_rename hθ (hω ω h))
  rw [WittJetsTheory.constantCoeff_trans, WittJetsTheory.ev, aeval_rename] at h2
  simpa [Function.comp_def, coeff_zero_integerPoint, aeval_eq_eval] using h2

theorem c2 : C2 := by
  unfold C2
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hΞ hθ hN hQ hω z
  refine mem_indGt.2 fun I hI => ?_
  have hdeg : D p K I Q ∈ weightedDegreeLE p dep K 1 N := mem_dLe.2 fun a ha =>
    (mem_dLe.1 (D_dLe I hQ) a ha).trans (sub_le_self _ (deg_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridSizeBound d n M) →
      D p K I Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_dGt.2 fun a ha => by
    have h1 := mem_dGt.1 (D_indGt I (hω ω h)) a ha
    have h2 : deg p (towerIndicator T) a ≤ deg p 1 a := deg_mono (fun l => by unfold towerIndicator; split_ifs <;> simp) a
    linarith
  have h0 := grid_expl d n M p hp K _ θ _ hθ hN (GridSpan.subst_dLe hn hΞ hdeg)
    fun ω h => GridSpan.subst_indGt hn ω (hind ω h)
  rw [← GridSpan.ev_subst hn z, h0, map_zero]

end ExplicitGridLemmas

end AbcNumberFields.BlockC
