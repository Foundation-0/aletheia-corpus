import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels
import AbcConjecture.NumberFields.Vojta.Cover.LiftToCover

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcFoundations AbcNumberFields.V AbcNumberFields.V.Cover Polynomial NumberField

theorem conclusionAtLifts : ConclusionAtLifts := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE et hτ hℬ hB F _ _ J c t ϑ a b hD hc hcJ htJ hϑ hDne hW hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hWϑ : (𝒜.W.map (evalAt c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (evalAt c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact et F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalRoot, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := aeval_weightSum_eq_one hN hE hτ F
  have hBD : evalAt c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne hWϑ hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hv := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hv
  rw [ht't] at hv
  simp only [show t' (.inr none) = ϑ from rfl] at hv
  obtain ⟨u, hu, -, hv⟩ := hv
  have hη : (𝒜.W.map (evalAt c t)).eval ϑ * u = 0 := by rw [hWϑ, zero_mul]
  have hAD : evalAt c t 𝒜.D ≠ 0 := hDne
  have hβeq : ∀ f, evalRoot c t' 0 (ℬ.β f) / evalAt c t' ℬ.D = evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D := by
    intro f
    obtain ⟨-, hβv, -⟩ := hv f
    have h := hβv (evalRoot c t' 0 (ℬ.β f) / evalAt c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F), (∀ w, evalAt c t' ℬ.D * Z w = evalRoot c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D := by
    intro f Z hZ
    obtain ⟨hβu, -, hZv⟩ := hv f
    obtain ⟨h1, h2, h3, h4⟩ := hZv Z hZ
    simp only [hη, neg_zero] at h1 h2 h3
    have hβϑ : ((𝒜.β f).map (evalAt c t)).eval ϑ ≠ 0 := hβu.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hβϑ (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hβϑ)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZ : ∀ f w, evalAt c t' ℬ.D * (evalRoot c t' 0 (ℬ.z f w) / evalAt c t' ℬ.D) = evalRoot c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have hht : AbcVojtaHyperbolicity.ht (0 : F) ≤ C * J := by
    have h0 : AbcVojtaHyperbolicity.ht (0 : F) = 0 := by simp [AbcVojtaHyperbolicity.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcVojtaHyperbolicity.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hϑ
  refine hB F J c t' 0 a b hD hc hcJ ?_ hht hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hϑ, htJ _]
  · rw [evalRoot, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hβeq f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact finitePlace_le_one w (hzf w) (key (b w) _ (hZ (b w)) i)
  · intro v i
    exact infinitePlace_le_one v (hzi v) (key (a v) _ (hZ (a v)) i)
  · rw [show (fun f => evalRoot c t' 0 (ℬ.β f) / evalAt c t' ℬ.D) = _ from funext hβeq]
    exact hδ

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
