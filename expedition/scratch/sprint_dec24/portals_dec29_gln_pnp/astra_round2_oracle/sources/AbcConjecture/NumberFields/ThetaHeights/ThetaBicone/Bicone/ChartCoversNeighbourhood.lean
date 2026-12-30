module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ChartCovers

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

private def symWeight (p : SiegelIndex g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def symCoord (p : SiegelIndex g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  symWeight p * X p.1.1 p.1.2

private lemma sum_symCoord_smul {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : SiegelIndex g, symCoord p X • siegelDirection p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : SiegelIndex g)]
  · simp only [Matrix.smul_apply, siegelDirection, Matrix.add_apply, Matrix.single_apply,
      symCoord, symWeight, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ hne
    simp only [Matrix.smul_apply, siegelDirection, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact hne (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact hne (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma norm_symWeight_le (p : SiegelIndex g) : ‖symWeight p‖ ≤ 1 := by
  unfold symWeight
  split_ifs <;> norm_num

private lemma norm_symCoord_lt {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : SiegelIndex g => symCoord p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold symCoord
  rw [norm_mul]
  calc ‖symWeight p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact norm_symWeight_le p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma siegelChart_symCoord {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hτ'' : τ''.IsSymm) : siegelChart τ (fun p => symCoord p (τ'' - τ)) = τ'' := by
  unfold siegelChart
  rw [sum_symCoord_smul (hτ''.sub hτ)]
  abel

theorem biconeChartCoversNearOf_holds : BiconeChartCoversNearOf := by
  intro hImg hChi hPar g
  obtain ⟨M₁, hM₁, hImgM⟩ := hImg g
  obtain ⟨M₂, hM₂, hParM⟩ := hPar g
  refine ⟨4 * M₁ * M₂, Nat.mul_pos (Nat.mul_pos (by norm_num) hM₁) hM₂,
    fun M hM hdvd τ z₀ hτ hz₀ U hU => ?_⟩
  have h1 : M₁ ∣ M := dvd_trans ⟨4 * M₂, by ring⟩ hdvd
  have h2 : M₂ ∣ M := dvd_trans (Dvd.intro_left _ rfl) hdvd
  have h4 : 4 ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨T, hT, hTne⟩ := hChi g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, hO₂, hpar⟩ := hParM M hM h2 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (Characteristic g M ⊕ Characteristic g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have hO₁ : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (chiProduct T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : biconeValue M τ z₀ ∈ O₁ := ⟨hTne, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (hO₁.mem_nhds hp₀) hO₂, ?_⟩
  rintro x ⟨hxZ, hxO₁, hxO₂⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := hImgM M hM h1 x hxZ ⟨T, hT, hxO₁.1⟩ ⟨c, hxO₁.2⟩
  obtain ⟨τ'', z', s', r', hτ'', heq, hτε, hzε, hsε, hrε⟩ := hpar τ' z s r hτ' hxO₂
  refine ⟨(fun p => symCoord p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨norm_symCoord_lt hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, hsε, hrε⟩
    · simpa only [Matrix.sub_apply] using hτε i j
    · simpa only [Pi.sub_apply] using hzε j
  · show biconeScaled M (siegelChart τ _) z' s' r' = _
    rw [siegelChart_symCoord hτ.1 hτ''.1]
    exact heq

end AbcNumberFields.ThetaHeights
