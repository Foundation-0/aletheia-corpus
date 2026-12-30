import AbcConjecture.NumberFields.Effective.Correspondence.Statement

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

section VolCopies
variable {B : Type} [Fintype B]

theorem vol_reg_shift' {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (Reg τ c' N') ≤ volume.real (Reg τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let far : Set (B → ℝ) := (fun x => x + e) ⁻¹' Reg τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfar : volume far = volume (Reg τ c N) := measure_preimage_add_right _ _ _
  have hthin : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : Reg τ c' N' ⊆ far ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (reg_subset τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (far ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hfar ▸ vol_reg_ne_top τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (Reg τ c' N') ≤ volume.real (far ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real far + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [hthin, measureReal_def, hfar, measureReal_def]

theorem thin_le_share' [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (Spx B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hv := pow_le_volume_simplex (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end VolCopies

theorem countConstant_nonneg (b : ℕ) : 0 ≤ cV b := by unfold cV; positivity

theorem volLipE : VolLipE := by
  intro B _ N s hN hs hsN
  unfold cV
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : Spx B (N + s) ⊆ Spx B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (vol_reg_ne_top _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := vol_reg_shift' (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (thin_le_share' hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := vol_reg_shift' (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (thin_le_share' hN hs hsN))

theorem countAllE : CountAllE := by
  intro lip ι _ _ dep S
  have hC := countConstant_nonneg (nb dep)
  have hb0 : (0 : ℝ) ≤ (Fintype.card (WittPolynomials.Var dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨vol_le_count (TriangularImage.one_le_pow S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.N_pos
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.Δ_eq ▸ S.Δ_ge
  have hbN : (Fintype.card (WittPolynomials.Var dep) : ℝ) / S.P.N ≤
      (Fintype.card (WittPolynomials.Var dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hbN' : (Fintype.card (WittPolynomials.Var dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (hbN.trans (TriangularImage.bε_le S))
    linarith
  refine (count_le_vol (TriangularImage.one_le_pow S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [TriangularImage.reg_zero (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((lip (WittPolynomials.Var dep) _ _ hN hb0 hbN').1.trans ?_) S.blockPowerProduct_pos.le
  unfold cA
  rw [mul_assoc]
  gcongr

theorem countLowE : CountLowE := by
  intro lip ι _ _ dep S
  have hC := countConstant_nonneg (nb dep)
  have hb0 : (0 : ℝ) ≤ (Fintype.card (WittPolynomials.Var dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WittPolynomials.Var dep) : ℕ) : ℝ) with hbdef
  set s := 4 * b * S.P.Δ with hs
  have hN := S.N_pos
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.Δ_eq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [TriangularImage.bε_le S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (Spx (WittPolynomials.Var dep) (S.P.N - s)) ≤
      volume.real (Spx (WittPolynomials.Var dep) S.P.N) :=
    vol_reg_mono le_rfl (by linarith)
  refine ⟨volume.real (Spx (WittPolynomials.Var dep) (S.P.N - s)),
    vol_le_count (TriangularImage.one_le_pow S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (lip (WittPolynomials.Var dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : cV (nb dep) * (s / (S.P.N - s)) * volume.real (Spx (WittPolynomials.Var dep) (S.P.N - s)) ≤
      cV (nb dep) * (8 * b * S.P.ε) * volume.real (Spx (WittPolynomials.Var dep) S.P.N) := by gcongr
  have e : cLo (nb dep) = cV (nb dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem layerE : LayerE := by
  intro lip ι _ _ dep S τ c hτ
  have hC := countConstant_nonneg (nb dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.Δ_ge]
  have hε := S.ok.ε_pos
  have layer := (lip (WittPolynomials.Var dep) S.P.N (4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) S.N_pos
    (by positivity) (by linarith [MirrorLengths.card_mul_Δ_le S, S.N_pos])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (WittPolynomials.Var dep) * S.P.ε := by
    rw [S.ok.Δ_eq, div_eq_iff S.N_pos.ne']
    ring
  rw [ratio] at layer
  have scaled := mul_le_mul_of_nonneg_left layer S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (MirrorLengths.r_mul_volume_simplex_le S)
    (show 0 ≤ cV (nb dep) * (4 * Fintype.card (WittPolynomials.Var dep) * S.P.ε) by positivity)
  have e : layerCountConst (nb dep) = 8 * (Fintype.card (WittPolynomials.Var dep) : ℝ) * cV (nb dep) := rfl
  rw [e]
  unfold MirrorLengths.rv
  linarith

theorem cntLeE : CntLeE := by
  intro layer ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ layerCountConst (nb dep) := by
    unfold layerCountConst; have := countConstant_nonneg (nb dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.l0_pos
  have count := mul_le_mul_of_nonneg_right (count_le_vol (w := fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2)
    (fun β => TriangularImage.one_le_pow S _) hτ.1 c S.P.N) (RkLat.val_nonneg (S.cell t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (MirrorLengths.mass_near h)).2 (measureReal_nonneg (μ := volume)
    (s := Reg τ (c + Fintype.card (WittPolynomials.Var dep)) (S.P.N + Fintype.card (WittPolynomials.Var dep))))
  have wide : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.Var dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have near := (MirrorLengths.regionVolume_mono S τ hc (N₁ := S.P.N + Fintype.card (WittPolynomials.Var dep)) (by linarith)).trans
    (layer dep S τ c' hτ)
  have small : layerCountConst (nb dep) * S.P.ε * S.X.l0 S.P ≤ layerCountConst (nb dep) * 1 * S.X.l0 S.P := by
    gcongr; exact MirrorLengths.ε_le_one S
  have bound : MirrorLengths.rv S τ (c + Fintype.card (WittPolynomials.Var dep))
      (S.P.N + Fintype.card (WittPolynomials.Var dep)) ≤ (2 + layerCountConst (nb dep)) * S.X.l0 S.P := by
    linarith [MirrorLengths.rv_le_two_mul_l0 S τ c']
  have scaled := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold cCnt
  unfold MirrorLengths.rv MirrorLengths.cnt BlockActionData.BlockPowerProduct at *
  rw [val_eq_length] at count
  linarith

end AbcNumberFields.E.EffectiveCorrespondence
