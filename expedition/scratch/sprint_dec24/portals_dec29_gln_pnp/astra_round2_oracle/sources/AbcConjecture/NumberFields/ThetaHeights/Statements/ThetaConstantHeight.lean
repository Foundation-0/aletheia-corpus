module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField Height Module

def TopTheta : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      finrank ℚ L = d → ProportionalTo i (thetaConstant M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

def FrameGain (g M : ℕ) (a : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : Characteristic g M → L) (w : Frame g M → L'),
      ProportionalTo i (thetaConstant M τ) (algebraMap L L' ∘ y) →
      ProportionalTo i (frameJacobian M τ) w →
        a * logHeight y ≤ relHeight L w + C (finrank ℚ L)

def FrameGainOut : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ C : ℕ → ℝ, FrameGain g M ((frameDegree g : ℝ) - ε) C

def FrameAlgebraic (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
          (w : Frame g M → L'), i'.comp (algebraMap L L') = i ∧
            ProportionalTo i' (frameJacobian M τ) w

def FrameAlgebraicOut : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → FrameAlgebraic g M

def SectionBound (g M : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : Characteristic g M → L) (w : Frame g M → L'),
      ProportionalTo i (thetaConstant M τ) (algebraMap L L' ∘ y) →
      ProportionalTo i (frameJacobian M τ) w →
        g * relHeight L w ≤ ((g : ℝ) * frameDegree g - 2) * logHeight y +
          g * Real.log |(discr L : ℝ)| +
          ε * logHeight y + C (finrank ℚ L)

def SectionBoundOut : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → ℝ, SectionBound g M ε C

lemma two_mul_le_of_gain {h D K g ε η : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hε : 0 < ε)
    (hη₀ : 0 ≤ η) (hη : η * (g + ε) ≤ ε) (hmain : (2 - η) * h ≤ g * D + K) :
    2 * h ≤ (g + ε) * D + 2 * |K| := by
  have hη₁ : η ≤ 1 := by nlinarith
  have hpos : 0 < 2 - η := by linarith
  have e2 : 2 * g ≤ (g + ε) * (2 - η) := by nlinarith
  have e3 : 2 * g * D ≤ (g + ε) * (2 - η) * D := mul_le_mul_of_nonneg_right e2 hD
  have e4 : 2 * K ≤ (2 - η) * (2 * |K|) := by nlinarith [le_abs_self K, abs_nonneg K]
  have e5 : (2 - η) * (2 * h) ≤ (2 - η) * ((g + ε) * D + 2 * |K|) := by nlinarith
  exact le_of_mul_le_mul_left e5 hpos

lemma log_abs_discr_nonneg (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

def diagonalPair (τ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => τ 0 0

def characteristicSplit (M : ℕ) : Characteristic 2 M ≃ Characteristic 1 M × Characteristic 1 M where
  toFun c := ((fun _ => c.1 0, fun _ => c.2 0), (fun _ => c.1 1, fun _ => c.2 1))
  invFun q := (![q.1.1 0, q.2.1 0], ![q.1.2 0, q.2.2 0])
  left_inv c := by
    ext i <;> fin_cases i <;> rfl
  right_inv q := by
    ext i <;> fin_cases i <;> rfl

def ThetaDiagonal : Prop :=
  ∀ (M : ℕ) (τ : Matrix (Fin 1) (Fin 1) ℂ), 0 < M → Siegel τ → Siegel (diagonalPair τ) ∧
    ∀ c : Characteristic 2 M, thetaConstant M (diagonalPair τ) c =
      thetaConstant M τ (characteristicSplit M c).1 * thetaConstant M τ (characteristicSplit M c).2

theorem topTheta_of_two_le (h₁ : FrameGainOut) (h₂ : FrameAlgebraicOut) (h₈ : SectionBoundOut)
    (g : ℕ)
    (hg2 : 2 ≤ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
        finrank ℚ L = d → ProportionalTo i (thetaConstant M τ) y →
          2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C := by
  set η : ℝ := ε / (g + ε) with hηdef
  have hgε : 0 < (g : ℝ) + ε := by positivity
  have hη₀ : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by rw [hηdef, div_mul_cancel₀ _ hgε.ne']
  obtain ⟨M₁, hM₁, hgain⟩ := h₁ g hg2 (η / (2 * (g + 1))) (by positivity)
  obtain ⟨M₂, hM₂, halg⟩ := h₂ g hg2
  obtain ⟨M₈, hM₈, hsec⟩ := h₈ g hg2
  refine ⟨M₁ * M₂ * M₈, by positivity, fun M hMpos hM d => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₈, by ring⟩ hM
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₈, by ring⟩ hM
  have d₈ : M₈ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hM
  obtain ⟨C₁, hC₁⟩ := hgain M hMpos d₁
  obtain ⟨C₈, hC₈⟩ := hsec M hMpos d₈ (η / 2) (by positivity)
  refine ⟨2 * |C₈ d + g * C₁ d|, fun τ hτ L _ _ i y hd hy => ?_⟩
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M hMpos d₂ τ hτ L i y hy
  have hy' : ProportionalTo i' (thetaConstant M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hC₁ τ hτ L L' i' y w hy' hw
  have a₈ := hC₈ τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmain : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + (C₈ d + g * C₁ d) := by
    have h0 := logHeight_nonneg y
    nlinarith
  exact two_mul_le_of_gain (log_abs_discr_nonneg L) hg hε hη₀ hη hmain

theorem topTheta_of_blocks (h₁ : FrameGainOut) (h₂ : FrameAlgebraicOut) (h₈ : SectionBoundOut)
    (hd : ThetaDiagonal) : TopTheta := by
  intro g ε hε
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨1, one_pos, fun M _ _ d => ⟨0, fun τ _ L _ _ i y _ _ => ?_⟩⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := log_abs_discr_nonneg L
      push_cast
      nlinarith
    · obtain ⟨M₀, hM₀, h2⟩ := topTheta_of_two_le h₁ h₂ h₈ 2 le_rfl (2 * ε) (by positivity)
      refine ⟨M₀, hM₀, fun M hM hdvd d => ?_⟩
      obtain ⟨C', hC'⟩ := h2 M hM hdvd d
      refine ⟨|C'| / 2, fun τ hτ L _ _ i y hdeg hy => ?_⟩
      have hD := log_abs_discr_nonneg L
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have := abs_nonneg C'
        push_cast
        nlinarith
      obtain ⟨hs, hprod⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : Characteristic 2 M → L :=
        (fun q : Characteristic 1 M × Characteristic 1 M => y q.1 * y q.2) ∘ characteristicSplit M
        with hY
      have hY' : ProportionalTo i (thetaConstant M (diagonalPair τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [hprod c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := hC' (diagonalPair τ) hs L i Y hdeg hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have := le_abs_self C'
      push_cast at hb ⊢
      nlinarith
  · exact topTheta_of_two_le h₁ h₂ h₈ g hg ε hε

end AbcNumberFields.ThetaHeights
