import Ising.Shared.Lattice.Clusters.PolymerRecursion

/-!
# Dobrushin's criterion: a polymer bound implies that the partition function does not vanish
-/

namespace Ising3D

/-- Removing a set `T` of sites from `Λ` changes `‖gasZ v Λ‖` by at most a factor `e^{α |T|}`,
provided removing one site from any subregion of `Λ` costs at most a factor `e^α`. -/
theorem norm_gasZ_sdiff_le_of_erase_bound (v : Fin 3 → ℂ) {α : ℝ} (hα : 0 ≤ α)
    {Λ : Finset Site}
    (H : ∀ R ⊆ Λ, ∀ y ∈ R, ‖gasZ v (R.erase y)‖ ≤ Real.exp α * ‖gasZ v R‖)
    (T : Finset Site) :
    ‖gasZ v (Λ \ T)‖ ≤ Real.exp (α * T.card) * ‖gasZ v Λ‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    rw [Finset.card_insert_of_notMem hy, Nat.cast_succ, mul_add, mul_one, Real.exp_add,
      Finset.sdiff_insert]
    by_cases hyR : y ∈ Λ \ T
    · calc ‖gasZ v ((Λ \ T).erase y)‖ ≤ Real.exp α * ‖gasZ v (Λ \ T)‖ :=
            H _ Finset.sdiff_subset y hyR
        _ ≤ Real.exp α * (Real.exp (α * T.card) * ‖gasZ v Λ‖) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos α).le
        _ = Real.exp (α * T.card) * Real.exp α * ‖gasZ v Λ‖ := by ring
    · rw [Finset.erase_eq_of_notMem hyR]
      have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα
      calc ‖gasZ v (Λ \ T)‖ ≤ Real.exp (α * T.card) * 1 * ‖gasZ v Λ‖ := by
            rw [mul_one]; exact ih
        _ ≤ Real.exp (α * T.card) * Real.exp α * ‖gasZ v Λ‖ := by gcongr

/-- **Dobrushin's criterion.** If for every region and every site the polymers through the
site satisfy `Σ_γ |w(γ)| e^{α(|V(γ)| - 1)} ≤ 1 - e^{-α}`, then no `gasZ v Λ` vanishes. -/
theorem gasZ_ne_zero_of_polymer_bound (v : Fin 3 → ℂ) (α : ℝ) (hα : 0 < α)
    (hKP : ∀ (Λ : Finset Site) (x : Site), ∑ γ ∈ polymersAt Λ x,
      ‖bondWeight v γ‖ * Real.exp (α * (((sitesOf γ).card : ℝ) - 1)) ≤ 1 - Real.exp (-α))
    (Λ : Finset Site) : gasZ v Λ ≠ 0 := by
  classical
  have key : ∀ Λ : Finset Site, gasZ v Λ ≠ 0 ∧
      ∀ x ∈ Λ, ‖gasZ v (Λ.erase x)‖ ≤ Real.exp α * ‖gasZ v Λ‖ := by
    intro Λ
    induction Λ using Finset.strongInduction with
    | H Λ ih =>
      have hstep : ∀ x ∈ Λ, Real.exp (-α) * ‖gasZ v (Λ.erase x)‖ ≤ ‖gasZ v Λ‖ := by
        intro x hx
        have hsub : Λ.erase x ⊂ Λ := Finset.erase_ssubset hx
        have hrem := norm_gasZ_sdiff_le_of_erase_bound v hα.le (Λ := Λ.erase x)
          (fun R hR y hy ↦ (ih R (hR.trans_ssubset hsub)).2 y hy)
        have hpoly : ∀ γ ∈ polymersAt Λ x, ‖bondWeight v γ * gasZ v (Λ \ sitesOf γ)‖ ≤
            ‖bondWeight v γ‖ * Real.exp (α * (((sitesOf γ).card : ℝ) - 1)) *
              ‖gasZ v (Λ.erase x)‖ := by
          intro γ hγ
          have hxγ := mem_sitesOf_of_mem_polymersAt hγ
          have h1 : Λ \ sitesOf γ = Λ.erase x \ (sitesOf γ).erase x := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_erase]
            by_cases hyx : y = x
            · subst hyx
              simp [hxγ]
            · simp [hyx]
          have h2 : (((sitesOf γ).erase x).card : ℝ) = (sitesOf γ).card - 1 := by
            rw [Finset.card_erase_of_mem hxγ,
              Nat.cast_sub (Finset.card_pos.2 ⟨x, hxγ⟩), Nat.cast_one]
          rw [norm_mul, h1, mul_assoc]
          gcongr
          rw [← h2]
          exact hrem _
        have hdiff : ‖gasZ v Λ - gasZ v (Λ.erase x)‖ ≤
            (1 - Real.exp (-α)) * ‖gasZ v (Λ.erase x)‖ := by
          rw [gasZ_eq_erase_add_sum_polymers v Λ x, add_sub_cancel_left]
          calc _ ≤ ∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ * gasZ v (Λ \ sitesOf γ)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ *
                Real.exp (α * (((sitesOf γ).card : ℝ) - 1)) * ‖gasZ v (Λ.erase x)‖ :=
                Finset.sum_le_sum hpoly
            _ = (∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ *
                Real.exp (α * (((sitesOf γ).card : ℝ) - 1))) * ‖gasZ v (Λ.erase x)‖ :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right (hKP Λ x) (norm_nonneg _)
        have htri := norm_sub_norm_le (gasZ v (Λ.erase x)) (gasZ v Λ)
        rw [norm_sub_rev] at htri
        linarith
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp [gasZ_empty]
        · intro h0
          have h := hstep x hx
          have hne := (ih _ (Finset.erase_ssubset hx)).1
          rw [h0, norm_zero] at h
          have := mul_pos (Real.exp_pos (-α)) (norm_pos_iff.2 hne)
          linarith
      · calc ‖gasZ v (Λ.erase x)‖
            = Real.exp α * (Real.exp (-α) * ‖gasZ v (Λ.erase x)‖) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp α * ‖gasZ v Λ‖ :=
              mul_le_mul_of_nonneg_left (hstep x hx) (Real.exp_pos α).le
  exact (key Λ).1

end Ising3D
