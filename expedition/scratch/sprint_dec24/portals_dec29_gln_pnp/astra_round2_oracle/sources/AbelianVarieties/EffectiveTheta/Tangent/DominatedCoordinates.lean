import AbelianVarieties.EffectiveTheta.Tangent.Conjugates

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M} {γ : Move (Fin g)}

theorem congruent_pt_level (b : ThetaIndex (Fin g) N) : Congruent N (pt b) (0 : V (Fin g)) := by
  simpa using congruent_add_pt (0 : V (Fin g)) b

theorem Move.norm_row_eq_norm_jet (γ : Move (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.jetRow Ω a j‖ = ‖jet Ω (γ.map a) j‖ := by
  rw [Move.jetRow, norm_mul, γ.norm_phase, one_mul]

theorem norm_family_inr_inr (I : Option (Fin g) → ThetaIndex (Fin g) N) (b : ThetaIndex (Fin g) M) :
    ‖family N M a χ (γ.jetRow Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖wronskian Ω fun i => γ.map (a + pt (I i))‖) ^ detPower g * ‖γ.jetRow Ω (pt b) none‖ := by
  have e : (of fun i j => ex (sym (pt (I i)) a) * γ.jetRow Ω (a + pt (I i)) j) =
      of fun i j => (ex (sym (pt (I i)) a) * γ.phase (a + pt (I i))) * jet Ω (γ.map (a + pt (I i))) j := by
    ext i j
    simp only [of_apply, Move.jetRow, mul_assoc]
  have p : ‖∏ i, ex (sym (pt (I i)) a) * γ.phase (a + pt (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_ex_real, γ.norm_phase, one_mul]
  simp only [family]
  rw [e, det_mul_jet, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem Move.exists_norm_wronskian_eq (hP : JetPeriodic) (γ : Move (Fin g)) (hN : N ≠ 0) (hΩ : InSiegelHalfSpace₂ Ω) (a : V (Fin g))
    (I : Option (Fin g) → ThetaIndex (Fin g) N) : ∃ J : Option (Fin g) → ThetaIndex (Fin g) N,
      ‖wronskian Ω fun i => γ.map (a + pt (J i))‖ = ‖wronskian Ω fun i => γ.map a + pt (I i)‖ := by
  choose J hJ using fun i => γ.exists_pt a hN (I i)
  exact ⟨J, norm_wronskian_congr hP hΩ hJ⟩

theorem exists_hasDerivAt_of_mul {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem Estimates.family_ne_zero (hP : JetPeriodic) (hA : ModularAction) (hC : NullInClass) (h : Estimates N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (hΩ : InSiegelHalfSpace₂ Ω) : family N M a χ (γ.jetRow Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.exists_wronskian_ne hP hA hN₀ hΩ (γ.map a)
  obtain ⟨J, hJ⟩ := γ.exists_norm_wronskian_eq hP hN₀ hΩ a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω hΩ 0
  obtain ⟨b, hb⟩ := γ.exists_pt_zero hM h₂ (hq.of_dvd hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.exists_jet_eq hP
  intro e
  have e' : ‖family N M a χ (γ.jetRow Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_family_inr_inr, hJ, γ.norm_row_eq_norm_jet, hj Ω hΩ, norm_mul, hη, one_mul, (hP g Ω hΩ q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem Estimates.trace_le (hP : JetPeriodic) (hB : JetBound) (h : Estimates N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : MeetsClasses χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖family N M a χ (γ.jetRow Ω) ∘ .inr ∘ .inr‖ ≤ ‖family N M a χ (γ.jetRow Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with hBdef
  set A : ℝ := δ * ((M ^ g * c) ^ detPower g * (1 / 2)) with hAdef
  set K : ℝ := (C * B ^ (Fintype.card (ThetaIndex (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * detPower g + 1) with hKdef
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have hApos : 0 < A := by positivity
  have hu : 0 < 4 * t - detPower g * s := by
    simp only [detPower, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - detPower g * s), fun Ω hΩ b hb => ?_⟩
  have hS := h.siegel Ω hΩ
  obtain ⟨hW, q, hq, hT⟩ := hd Ω hΩ
  set T := Ω.trace.im
  have him : ImAtLeast (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.imAtLeast Ω hΩ x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hrow : ∀ x, ‖γ.jetRow Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_row_eq_norm_jet]
    exact hB g R Ω hR him _ _
  have low : A * Real.exp (-(detPower g * s) * T) ≤ δ * ‖family N M a χ (γ.jetRow Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, hJ⟩ := γ.exists_norm_wronskian_eq hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.exists_row hP hM h₂ hN hΩ γ
    have e : A * Real.exp (-(detPower g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ detPower g * (1 / 2)) := by
      rw [show -(detPower g * s) * T = detPower g * (-s * T) by ring, Real.exp_nat_mul, hAdef]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖family N M a χ (γ.jetRow Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_family_inr_inr, hJ]
    gcongr
  have up : ‖family N M a χ (γ.jetRow Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : Congruent 4 (γ.map.symm q) 0 := by
      rw [← γ.congruent, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.of_dvd (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.congruent, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.jetRow Ω (pt (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_row_eq_norm_jet, (hP g Ω hS _).1]
      exact hT _ hc₀
    have rest : ∏ c ∈ Finset.univ.erase c₀, ‖γ.jetRow Ω (pt (χ c)) none‖ ≤ B ^ (Fintype.card (ThetaIndex (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hrow _
    have all : ‖∏ c, γ.jetRow Ω (pt (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (ThetaIndex (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small rest (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (ThetaIndex (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * detPower g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, hKdef]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [family]
    rw [norm_mul, norm_pow, norm_pow]
    have := hrow (pt b)
    gcongr
  have key : A * Real.exp ((4 * t - detPower g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - detPower g * s) * T = -(detPower g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ hApos]
  have := Real.add_one_le_exp ((4 * t - detPower g * s) * T)
  nlinarith

theorem Estimates.eq_zero_of_hasDerivAt (hP : JetPeriodic) (h : Estimates N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (hΩ : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z.IsSymm)
    (near : ∀ᶠ t : ℂ in nhds 0, InSiegelHalfSpace₂ (Ω + t • Z))
    (diff : ∀ b : ThetaIndex (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => ThetaSeriesValue (Ω + t • Z) (pt b)) 0)
    (ne : family N M a χ (γ.jetRow Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => family N M a χ (γ.jetRow (Ω + t • Z)) (.inr (.inr l)))
      (c * family N M a χ (γ.jetRow Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, hne⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.jetRow (Ω + t • Z) (pt b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.exists_row_eq hP hM h₂ (congruent_pt_level b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [near] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := exists_hasDerivAt_of_mul (c := c) (b₀ := b₀)
    (f := fun (b : ThetaIndex (Fin g) M) (t : ℂ) => γ.jetRow (Ω + t • Z) (pt b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (pt (I i)) a) * γ.jetRow (Ω + t • Z) (a + pt (I i)) j).det) ^
      detPower g)
    (fun b => by simpa only [family, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [family, zero_smul, add_zero, Function.comp, Pi.zero_apply] using hne)
  refine h.immersion Ω hΩ c' Z hZ fun b => ?_
  obtain ⟨b', hb'⟩ := γ.exists_pt_zero hM h₂ ((congruent_pt_level b).of_dvd hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.exists_jet_eq hP
  have hu : γ.phase (pt b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.norm_phase, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', InSiegelHalfSpace₂ Ω' → ThetaSeriesValue Ω' (pt b) = (γ.phase (pt b') * η)⁻¹ * γ.jetRow Ω' (pt b') none := fun Ω' h' => by
    rw [Move.jetRow, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (pt b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => ThetaSeriesValue (Ω + t • Z) (pt b)) (by
      filter_upwards [near] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.siegel Ω hΩ), zero_smul, add_zero]
  ring

end ThetaBound
