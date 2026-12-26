import Conjectures.JeffriesDiceTournaments.TiesGen
import Conjectures.JeffriesDiceTournaments.TiesThreshold
import Conjectures.JeffriesDiceTournaments.TiesSpan
import Conjectures.JeffriesDiceTournaments.TiesAxis
import Conjectures.JeffriesDiceTournaments.TiesTailBound
import Mathlib.Tactic

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

theorem phi_eq_exp_Fcx (R : Finset ℤ) (q : ℤ → ℝ) (μ θ : ℝ) :
    phi R q θ = Complex.exp (((μ * θ : ℝ) : ℂ) * I) * Fcx R q μ ((θ : ℂ) * I) := by
  unfold phi Fcx
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, mul_comm _ (q y : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem g_form (R : Finset ℤ) (q : ℤ → ℝ) (a d : ℤ) (hd : 0 < d) (n : ℕ) (r : ℤ)
    (hr : (n * a) % d = r) (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    E R q n (fun m => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ) =
      (I * Kb ((r : ℝ) / d) ((θ : ℂ) * I) * Fcx R q (-(a : ℝ) / d) ((θ : ℂ) * I) ^ n).im := by
  rw [E_W_eq n _ _ θ hs]
  set F := Fcx R q (-(a : ℝ) / d) ((θ : ℂ) * I) with hF
  set qq : ℤ := (n * a) / d with hqq
  have hdr : (d : ℝ) * qq + r = n * a := by
    have := Int.emod_add_mul_ediv (n * a) d
    rw [hr] at this
    have h2 : ((r + d * qq : ℤ) : ℝ) = ((n * a : ℤ) : ℝ) := by rw [this]
    push_cast at h2; linarith
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hphase : Complex.exp (((qq : ℝ) * θ : ℝ) * I) * phi R q θ ^ n =
      Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I)) * F ^ n := by
    rw [phi_eq_exp_Fcx R q (-(a : ℝ) / d) θ, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    have : (n : ℝ) * (-(a : ℝ) / d) = -(qq : ℝ) - r / d := by
      field_simp; linarith
    have thisC : (n : ℂ) * (-(a : ℂ) / d) = -(qq : ℂ) - (r : ℂ) / d := by exact_mod_cast this
    push_cast
    linear_combination ((θ : ℂ) * I) * thisC
  rw [hphase]
  set X := Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I)) * F ^ n with hX
  have hI := I_mul_Kc θ hs
  have hKb : I * Kb ((r : ℝ) / d) ((θ : ℂ) * I) * F ^ n =
      (((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) +
        I * (if (r:ℝ) / d ≠ 0 then 1 else 0)) * X := by
    unfold Kb
    rw [hX]
    have : I * ((Kc ((θ : ℂ) * I) + (if (r:ℝ) / d ≠ 0 then 1 else 0)) *
        Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I))) * F ^ n =
        (I * Kc ((θ : ℂ) * I) + I * (if (r:ℝ) / d ≠ 0 then 1 else 0)) *
          (Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I)) * F ^ n) := by ring
    rw [this, hI]
  rw [hKb]
  have hif : ((if (n * a) % d ≠ 0 then (1:ℝ) else 0)) = if (r:ℝ) / d ≠ 0 then 1 else 0 := by
    rw [hr]
    have : ((r : ℝ) / d ≠ 0) ↔ r ≠ 0 := by
      rw [div_ne_zero_iff]; constructor
      · exact fun h h0 => h.1 (by simp [h0])
      · exact fun h => ⟨by exact_mod_cast h, hd0⟩
    simp only [this]
  rw [hif]
  set e : ℝ := if (r:ℝ) / d ≠ 0 then 1 else 0
  have : ((if (r:ℝ) / d ≠ 0 then (1:ℂ) else 0)) = (e : ℂ) := by
    simp only [e]; split_ifs <;> simp
  rw [this]
  simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem tail_W_bound {R : Finset ℤ} {q : ℤ → ℝ} (hn : ∀ z, 0 ≤ q z) (hsum : ∑ z ∈ R, q z = 1)
    (hap : Aperiodic R q) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    ∃ ρ K : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ K ∧ ∀ (n : ℕ) (e : ℝ) (qq : ℤ), 0 ≤ e → e ≤ 1 →
      |∫ θ in δ..Real.pi, E R q n (fun m => W e (m + qq) θ)| ≤ K * ρ ^ n := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_phi_bound hn hsum hδπ (fun θ hθ => sep_of_aperiodic hsum hap
    (lt_of_lt_of_le hδ hθ.1) (by linarith [hθ.2, Real.pi_pos]))
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ Real.pi ⟨hδπ, le_rfl⟩)
  have hs : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  refine ⟨ρ, (1 / Real.sin (δ / 2) + 1) * Real.pi, hρ0, hρ1, by positivity, fun n e qq he0 he1 => ?_⟩
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
    (f := fun θ => E R q n (fun m => W e (m + qq) θ))
    (C := (1 / Real.sin (δ / 2) + 1) * ρ ^ n) (by
      intro θ hθ
      have hθ' : θ ∈ Set.Icc δ Real.pi := by
        rw [Set.uIoc_of_le hδπ] at hθ; exact ⟨hθ.1.le, hθ.2⟩
      have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hθ'.1]) (by linarith [hθ'.2, Real.pi_pos])).ne'
      rw [E_W_eq n e qq θ hsin, Real.norm_eq_abs]
      have hX : ‖Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n‖ ≤ ρ ^ n := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hρ θ hθ') n
      have h1 := Complex.abs_im_le_norm (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n)
      have h2 := Complex.abs_re_le_norm (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n)
      calc _ ≤ |(Real.cos (θ / 2) / Real.sin (θ / 2)) *
            (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n).im| +
            |e * (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n).re| := abs_add_le _ _
        _ ≤ 1 / Real.sin (δ / 2) * ρ ^ n + 1 * ρ ^ n := by
          apply add_le_add
          · rw [abs_mul]
            exact mul_le_mul (abs_sin_cot_bound hδ hθ'.1 hθ'.2) (h1.trans hX) (abs_nonneg _)
              (by positivity)
          · rw [abs_mul, abs_of_nonneg he0]
            exact mul_le_mul he1 (h2.trans hX) (abs_nonneg _) zero_le_one
        _ = _ := by ring)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδπ)] at key
  refine key.trans ?_
  have : 0 ≤ (1 / Real.sin (δ / 2) + 1) * ρ ^ n := by positivity
  have hp : Real.pi - δ ≤ Real.pi := by linarith
  calc _ ≤ (1 / Real.sin (δ / 2) + 1) * ρ ^ n * Real.pi := mul_le_mul_of_nonneg_left hp this
    _ = _ := by ring

theorem redLaw_sum_gen {S : Finset ℤ} {p : ℤ → ℝ} {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a)
    (F : ℤ → ℝ) :
    ∑ y ∈ redSupp S a d, redLaw p a d y * F y = ∑ z ∈ S, p z * F ((z - a) / d) := by
  have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
    intro z hz z' hz' h
    have h1 := Int.ediv_mul_cancel (hdiv z hz)
    have h2 := Int.ediv_mul_cancel (hdiv z' hz')
    simp only at h
    rw [h] at h1
    omega
  unfold redSupp
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold redLaw
  have := Int.mul_ediv_cancel' (hdiv z hz)
  rw [show a + d * ((z - a) / d) = z by omega]

theorem periodic_dichotomy {S : Finset ℤ} {p : ℤ → ℝ} (hn : ∀ z, 0 ≤ p z)
    (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, (z : ℝ) * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z : ℝ) ^ 2) (hS : ∀ z ∈ S, p z ≠ 0) {a : ℤ} (ha : a ∈ S)
    (hz : ∃ z ∈ S, z ≠ a) (r : ℤ) :
    ∃ s Γ : ℂ → ℂ, LocalFactsG (Kb ((r : ℝ) / (span S a : ℤ)))
        (redSupp S a (span S a)) (redLaw p a (span S a)) (-(a : ℝ) / (span S a : ℤ)) s Γ ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) ∨
        ∀ᶠ n : ℕ in atTop, (n * a) % span S a = r → imbalance S p n ≠ 0) := by
  set d := span S a with hd
  have hd0 : d ≠ 0 := span_ne_zero hz
  have hdpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
  have hdiv : ∀ z ∈ S, d ∣ z - a := fun z hz => span_dvd z hz
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hcast : ∀ z ∈ S, (((z - a) / d : ℤ) : ℝ) = ((z : ℝ) - a) / d := by
    intro z hz
    have := Int.cast_div (α := ℝ) (hdiv z hz) hdR
    simpa using this
  have hsumR : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := by
    rw [redLaw_sum hdiv]; exact hsum
  have hsumR' : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := hsumR
  have hmeanR : ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) = 0 := by
    rw [redLaw_sum_gen hdiv (fun y => (y : ℝ) - (-(a : ℝ) / d))]
    have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) = (1 / d) * ((z : ℝ) * p z) := by
      intro z hz; rw [hcast z hz]; field_simp; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hmean, mul_zero]
  have hvarR : 0 < ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) ^ 2 := by
    rw [redLaw_sum_gen hdiv (fun y => ((y : ℝ) - (-(a : ℝ) / d)) ^ 2)]
    have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) ^ 2 =
        (1 / (d : ℝ) ^ 2) * (p z * (z : ℝ) ^ 2) := by
      intro z hz; rw [hcast z hz]; field_simp; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    exact mul_pos (by positivity) hvar
  have hap : Aperiodic (redSupp S a d) (redLaw p a d) := aperiodic_redLaw hS ha hz
  have hsumR2 : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := hsumR
  have hmeanR2 : ∑ y ∈ redSupp S a d, (redLaw p a d y) * ((y : ℝ) - (-(a : ℝ) / d)) = 0 := hmeanR
  -- reorder products to `q y * (y - μ)` form already; variance likewise
  obtain ⟨s, Γ, hfacts, hres⟩ := local_dichotomy_gen (redSupp S a d) (redLaw p a d)
    (-(a : ℝ) / d) (Kb ((r : ℝ) / d)) hsumR hmeanR hvarR (Kb_pole _)
    (fun n => imbalance S p n)
    (fun n θ => E (redSupp S a d) (redLaw p a d) n
      (fun m => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ))
    (fun n => by
      unfold E
      exact continuous_finsetSum _ (fun f _ => continuous_const.mul (continuous_W _ _)))
    (fun n => (n * a) % d = r)
    (fun n hN θ h0 hπ => by
      refine g_form _ _ a d hdpos n r hN θ ?_
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne')
    (fun n => imbalance_eq_integral_reduced hdpos hdiv n)
    (fun δ hδ hδπ => by
      obtain ⟨ρ, K, h1, h2, h3, h4⟩ := tail_W_bound (fun z => hn _) hsumR hap hδ hδπ
      refine ⟨ρ, K, h1, h2, h3, fun n _ => h4 n _ _ ?_ ?_⟩ <;> split_ifs <;> norm_num)
  exact ⟨s, Γ, hfacts, hres⟩

end JeffriesDiceTournaments.Ties
