import Mathlib
import ZilberPink.ModularCurves.Analysis.DominationMonotonicity
import ZilberPink.ModularCurves.Analysis.CoverGrouping
import ZilberPink.ModularCurves.Analysis.PolynomialEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.DominationCoverEstimate

open Polynomial Metric ZilberPinkModularCurves.A.FlatTaylorEstimate

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def bW (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖taylorCoeffTupleAtZero K g (w a α) l i‖

def TaylorCoeffPolynomial (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  polyOfCoeffs (fun i => taylorCoeffTupleAtZero K g (w a α) l i)

def LeadingPolynomialRoots (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (TaylorCoeffPolynomial K g w x.1 x.2.1 x.2.2).roots.toFinset)

def NatExponents (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def HighDominatedSet (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖ee u‖ ≤ 1 ∧
    (∀ a, Good (bW K g w a) (NatExponents K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ LeadingPolynomialRoots K g w, 1 ≤ ‖u - z‖}

theorem good_pow {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((NatExponents K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((NatExponents K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖ee u‖ ^ (l : ℕ) ≤ b k * ‖ee u‖ ^ (k : ℕ) := by
  intro l hl
  rw [norm_expTwoPiI₄, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [NatExponents] using h l hl

theorem head_eq {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    head K g v u = ∑ l : Fin (K + 1), ee u ^ (l : ℕ) * ∑ i, taylorCoeffTupleAtZero K g v l i * u ^ (i : ℕ) := by
  unfold head TruncatedExpPolynomial
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qParamOne_natCast_mul]
  ring

theorem high_cover (hA5 : A5) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L CT Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (hη0 : 0 ≤ η) (hL4 : 4 ≤ L) (hCT : 0 ≤ CT) (hY : 1 ≤ Y)
    (hJ : ∀ a, Fintype.card (J a) ≤ m)
    (hLbig : (CT + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖ee u‖ ≤ 1 / 4 → ‖polynomialPeriodicSum g (w a α) u - head K g (w a α) u‖ ≤
      CT * ‖taylorCoeffTupleAtZero K g (w a α)‖ * ‖ee u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (hne : ∀ a, ∃ α, taylorCoeffTupleAtZero K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ UpperHalfPlaneSet₅, c a u α = polynomialPeriodicSum g (w a α) u) :
    Cov c r η (HighDominatedSet K g w L Y) ((LeadingPolynomialRoots K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have hσ0 : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have h0Z : (0 : ℂ) ∈ LeadingPolynomialRoots K g w := by unfold LeadingPolynomialRoots; exact Finset.mem_insert_self _ _
  have hrootZ : ∀ a α l, ∀ z ∈ (TaylorCoeffPolynomial K g w a α l).roots, z ∈ LeadingPolynomialRoots K g w := by
    intro a α l z hz
    unfold LeadingPolynomialRoots
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have hmin : ∀ u : ℂ, ∃ z ∈ LeadingPolynomialRoots K g w, ∀ z' ∈ LeadingPolynomialRoots K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (LeadingPolynomialRoots K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, h0Z⟩
  choose zm hzm hzm' using hmin
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : Good (bW K g w a) (NatExponents K) L (-2 * Real.pi * u.im) then h.choose else 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Sν, hSν, hSνm⟩ := int_count (Real.log 2) 0 (Real.log (Y + 1)) hlog2
  have hb0 : ∀ a l, 0 ≤ bW K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hHnorm : ∀ u ∈ HighDominatedSet K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have hHd : ∀ u ∈ HighDominatedSet K g w L Y, 1 ≤ ‖u - zm u‖ ∧ ‖u - zm u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (hzm u), (hzm' u 0 h0Z).trans (by simpa using hHnorm u hu)⟩
  have hq : ∀ u ∈ HighDominatedSet K g w L Y, 0 < ‖ee u‖ ∧ ‖ee u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖ee u‖ := by rw [norm_expTwoPiI₄]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ HighDominatedSet K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * bW K g w a l * ‖ee u‖ ^ (l : ℕ) ≤ bW K g w a (kf u a) * ‖ee u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact good_pow _ L u _ h.choose_spec
  have hbpos : ∀ u ∈ HighDominatedSet K g w L Y, ∀ a, 0 < bW K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := hne a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < bW K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖taylorCoeffTupleAtZero K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖taylorCoeffTupleAtZero K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * bW K g w a l * ‖ee u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < bW K g w a (kf u a) * ‖ee u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ LeadingPolynomialRoots K g w, 1 ≤ ‖u0 - z‖) →
      bW K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (TaylorCoeffPolynomial K g w a α k).eval u0)‖)) := by
    intro a k u0 hfar
    have hterm : ∀ α i, ‖taylorCoeffTupleAtZero K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (TaylorCoeffPolynomial K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (TaylorCoeffPolynomial K g w a α k).coeff i = taylorCoeffTupleAtZero K g (w a α) k i := polyOfCoeffs_coeff _ i
      rw [← hc']
      refine (coeff_le_eval _ u0 (fun z hz => hfar z (hrootZ a α k z hz)) _).trans ?_
      have hd : (TaylorCoeffPolynomial K g w a α k).natDegree ≤ δ := polyOfCoeffs_natDegree_le _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (TaylorCoeffPolynomial K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (TaylorCoeffPolynomial K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have e3 : ‖(TaylorCoeffPolynomial K g w a α k).eval u0‖ ≤ ‖(fun α => (TaylorCoeffPolynomial K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (TaylorCoeffPolynomial K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (TaylorCoeffPolynomial K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (TaylorCoeffPolynomial K g w a α k).natDegree * ‖(TaylorCoeffPolynomial K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(TaylorCoeffPolynomial K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold bW
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => hterm α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine cov_group c r η _ (fun u => (zm u, ⌊Real.log ‖u - zm u‖ / Real.log 2⌋, kf u))
    (LeadingPolynomialRoots K g w ×ˢ Sν ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨hd1, hd2⟩ := hHd u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hzm u, hSνm _ (Real.log_nonneg hd1) (Real.log_le_log (by linarith) hd2)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at hSν
    push_cast
    have : (0 : ℝ) ≤ (LeadingPolynomialRoots K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((LeadingPolynomialRoots K g w).card : ℝ) * ((Sν.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (LeadingPolynomialRoots K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, kv⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have exists_place_above₆ : ∀ u ∈ {u | u ∈ HighDominatedSet K g w L Y ∧
        (zm u, ⌊Real.log ‖u - zm u‖ / Real.log 2⌋, kf u) = (ζ, n, kv)},
        u ∈ HighDominatedSet K g w L Y ∧ zm u = ζ ∧ kf u = kv ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have hd1 := (hHd u hu).1
      have hdp : 0 < ‖u - zm u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - zm u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - zm u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ hlog2] at hfl
      rw [div_lt_iff₀ hlog2] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log hdp]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log hdp]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have hfar : ∀ u ∈ {u | u ∈ HighDominatedSet K g w L Y ∧
        (zm u, ⌊Real.log ‖u - zm u‖ / Real.log 2⌋, kf u) = (ζ, n, kv)},
        ∀ a α, ∀ z ∈ (TaylorCoeffPolynomial K g w a α (kv a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, hh1, -⟩ := exists_place_above₆ u hu
      rw [← hz'] at hh1
      exact hh1.trans (hzm' u z (hrootZ a α _ z hz))
    apply hA5 ι J c (fun a z α => (TaylorCoeffPolynomial K g w a α (kv a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) hσ0 hr0 hη0
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (exists_place_above₆ u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := exists_place_above₆ u0 hu0
      have hlow := hFn a (kv a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have hbp := hbpos u0 hH a
        rw [hk] at hbp
        have h0' : (fun α => (TaylorCoeffPolynomial K g w a α (kv a)).eval u0) = 0 := h0
        rw [h0', norm_zero] at hlow
        simp at hlow
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (poly_ratio_two (TaylorCoeffPolynomial K g w a α (kv a)) (polyOfCoeffs_natDegree_le _) u0 z h
          (fun ρ' hρ' => hfar u0 hu0 a α ρ' hρ') hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (TaylorCoeffPolynomial K g w a α (kv a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := exists_place_above₆ u hu
      obtain ⟨hH0, -, -, -⟩ := exists_place_above₆ u0 hu0
      have hlow := hFn a (kv a) u0 hH0.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(ee u ^ (kv a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (R_subset_Hc hH.1), TaylorCoeffPolynomial, polyOfCoeffs_eval]
      have hgood := hkf u hH a
      rw [hk] at hgood
      have hest := est (taylorCoeffTupleAtZero K g (w a α)) (bW K g w a) (kv a) L CT (ee u) u (polynomialPeriodicSum g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖taylorCoeffTupleAtZero K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) hCT (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 hgood
        (by rw [← head_eq]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (TaylorCoeffPolynomial K g w a α (kv a)).eval u0)‖ with hX
      have hX0 : 0 ≤ X := norm_nonneg _
      have hY2 : ∀ v ∈ HighDominatedSet K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v hv =>
        pow_le_pow_left₀ (by positivity) (by linarith [hHnorm v hv]) δ
      have hL0 : 0 < L := by linarith
      rw [div_le_iff₀ hL0]
      have hBk := hb0 a (kv a)
      have hlow' : bW K g w a (kv a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine hlow.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast hJ a
        have := hY2 u0 hH0
        gcongr
      have hpow : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [hpow] at hLbig
      have hK0 : (0 : ℝ) ≤ CT + K := by positivity
      calc (1 + ‖u‖) ^ δ * bW K g w a (kv a) * (CT + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (CT + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hY2 u hH) hlow' hBk (by positivity)) hK0
        _ = ((CT + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right hLbig hX0
        _ = η * X * L := by ring

end

end

end ZilberPinkModularCurves.A.DominationCoverEstimate
