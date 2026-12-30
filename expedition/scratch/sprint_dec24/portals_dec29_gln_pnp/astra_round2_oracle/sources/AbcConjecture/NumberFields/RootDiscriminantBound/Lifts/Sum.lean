import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

variable {A : Host} {n : ℕ} {L : LiftScale A n}

private theorem two_le_U (h : L.Units) : (2 : ℝ) ≤ L.U := by
  have h100 : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_ge.1
  linarith

private theorem two_le_pow (h : L.Units) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (two_le_U h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_U h)) hk.ne')

private theorem one_le_pow (h : L.Units) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_U h))

private theorem one_le_lam (h : L.Units) : (1 : ℝ) ≤ L.S.lam := (one_le_pow h 30).trans h.lam.1

private theorem J_nonneg (h : L.Units) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem h_nonneg (h : L.Units) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (J_nonneg h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem top_nonneg (h : L.Units) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (J_nonneg h)

private theorem steps_le_top (h : L.Units) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (J_nonneg h)) (one_le_pow h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (h_nonneg h) (Nat.cast_nonneg _)
    _ = L.top := by rw [LiftScale.top]; ring

private theorem low_of_obj (h : L.Units) {y : A.M.F} {E : ℝ} (hy : A.Obj L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.Low y := by
  obtain ⟨fin, lab, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.Rm :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.U_ge.1]) 15)).trans h.low.1
  have hDm : 2 * L.top ≤ L.S.Dm :=
    (mul_le_mul_of_nonneg_right (two_le_pow h (by norm_num : 0 < 16)) (top_nonneg h)).trans
      h.low.2.1
  exact ⟨fin, HarderNarasimhan.IsIntegerLabel.mono lab hρ, hD.trans (hE.trans hDm)⟩

private theorem margin_le_stepHeight (h : L.Units) : L.S.mg ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (h_nonneg h)
  have hR : (1 : ℝ) ≤ L.S.Rm := by exact_mod_cast L.S.one_le
  have hU3 : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [two_le_U h]) 3
  have hsq : (L.S.Rm : ℝ) ^ 2 ≤ (L.S.Rm : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h57 : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := two_le_pow h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this hU3.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.Rm : ℝ) ^ 3 := by positivity
  have hJ : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (J_nonneg h) (one_le_pow₀ (one_le_lam h))
  rw [LiftScale.h, le_div_iff₀ hU3, Window.mg]
  calc 2 * L.S.c₀ * (L.S.Rm : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.Rm : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h57 hc₀
    _ ≤ L.J := h.margin
    _ ≤ _ := hJ

private theorem tr_le (h : L.Units) : L.S.tr ≤ L.ε / 2 := by
  have hU5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [two_le_U h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [LiftScale.ε, le_div_iff₀ hU5]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (two_le_pow h (by norm_num)) hU5.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem lost_le (h : L.Units) (h0 : 0 ≤ L.S.lost) : L.S.lost ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (one_le_pow h 15)).trans h.lost.1

private theorem fam_le (h : L.Units) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.lP - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.lP - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.lP - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.lP - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (two_le_pow h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.prob.2.2.1

private theorem off_le (h : L.Units) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (fam_le h hk)
  have : 0 ≤ (n : ℝ) * L.S.lP := mul_nonneg (Nat.cast_nonneg _) h.prob.2.2.2.1
  linarith

theorem liftSumOf : LiftSumOf := by
  intro pairCountingLawsOf transfer boxFacts repBlock finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hZ
  have K := pairCountingLawsOf L.S
  have hconf₁ : IsConfiguration₂ (Z ∘ Sum.inl) z 0 := AbcNumberFields.E.varTop.1 Z _ 0 hZ .inl
  have hconf₂ : IsConfiguration₂ (Z ∘ Sum.inr) z' 0 := AbcNumberFields.E.varTop.1 Z _ 0 hZ .inr
  obtain ⟨y₁, obj₁, rep₁⟩ := lift _ hconf₁
  obtain ⟨y₂, obj₂, rep₂⟩ := lift' _ hconf₂
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.cnt
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.cnt
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.cnt
  have ht := ok.ht
  have low₁ : L.S.Low y₁ := low_of_obj hL obj₁ (by linarith [steps_le_top hL hc₁])
  have low₂ : L.S.Low y₂ := low_of_obj hL obj₂ (by linarith [steps_le_top hL hc₂])
  obtain ⟨hDbox, lost₀, tmost⟩ := transfer L.S y₁ y₂ low₁ low₂
  have rep : L.S.IsRep Z (blockRows w w') (blockWeights a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.tr) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.lost) := by
    refine K.mono (K.and (K.and rep₁ rep₂) tmost) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := repBlock L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => hZ.1 _) (fun α => hZ.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, near⟩ := r
    refine ⟨fr, fun E hE => near E ?_⟩
    obtain ⟨u, pe⟩ := hE
    exact ⟨u, pe.trans (by linarith [hL.prob.1])⟩
  have fam : L.S.Fam Z L.π := by
    intro P hP
    obtain ⟨E, u, pe⟩ := (boxFacts Z _ L.x hZ).1 L.S ok.big P hP
    exact ⟨E, u, pe.trans (fam_le hL ok.card)⟩
  obtain ⟨g, hg⟩ := (boxFacts Z _ L.x hZ).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : app (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [app]
  rw [e] at hg
  have off : Off (mvF g (app id Z)) Z L.π := le_trans hg (off_le hL ok.card)
  have hDle : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [margin_le_stepHeight hL]
  obtain ⟨fin₁, -, -⟩ := obj₁
  obtain ⟨fin₂, -, -⟩ := obj₂
  obtain ⟨y, objy, repy⟩ := finish L hL Z Z id (blockRows w w') (blockRows w w')
    (blockWeights a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.tr) (c * L.μ₁ + c' * L.μ₁ + L.S.lost)
    one_pos (fin₁.box fin₂) hDle (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) fam hZ.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, objy, K.mono repy (by push_cast; linarith [lost_le hL lost₀]) fun P _ hq => ?_⟩
  obtain ⟨fr, near⟩ := hq
  exact ⟨fr, fun E hE => (near E hE).trans (by push_cast; linarith [tr_le hL])⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
