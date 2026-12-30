module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Summable

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

theorem monomialWeight_cons (j : Fin g) (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    monomialWeight (j ::ₘ s) u = (u j : ℂ) * monomialWeight s u := by
  simp [monomialWeight]

theorem norm_monomialWeight (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    ‖monomialWeight s u‖ = (s.map fun j => |u j|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [monomialWeight]
  | cons j s ih => rw [monomialWeight_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons, Complex.norm_real,
      Real.norm_eq_abs]

theorem thetaTerm_add_smul (τ : Matrix (Fin g) (Fin g) ℂ) (z v : Fin g → ℂ) (t : ℂ) (u : Fin g → ℝ) :
    thetaTerm τ (z + t • v) u =
      thetaTerm τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ v) * t) := by
  rw [thetaTerm, thetaTerm, ← Complex.exp_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

theorem dotProduct_siegelDirection_mulVec (p : SiegelIndex g) (x : Fin g → ℂ) :
    x ⬝ᵥ siegelDirection p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
  simp [siegelDirection, add_mulVec, single_mulVec, dotProduct, Function.update_apply]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem thetaTerm_add_smul_siegelDirection (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p : SiegelIndex g)
    (t : ℂ) (u : Fin g → ℝ) :
    thetaTerm (τ + t • siegelDirection p) z u =
      thetaTerm τ z u * exp (2 * Real.pi * I * ((u p.1.1 : ℂ) * u p.1.2) * t) := by
  rw [thetaTerm, thetaTerm, ← Complex.exp_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_siegelDirection_mulVec, smul_eq_mul]
  congr 1
  ring

theorem hasDerivAt_tsum_mul_exp {ι : Type*} (A c : ι → ℂ) (t₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (hu : Summable fun n => ‖A n‖ * ‖c n‖ * Real.exp ((‖t₀‖ + r) * ‖c n‖))
    (h0 : Summable fun n => A n * exp (c n * t₀)) :
    HasDerivAt (fun t => ∑' n, A n * exp (c n * t)) (∑' n, A n * (c n * exp (c n * t₀))) t₀ := by
  refine hasDerivAt_tsum_of_isPreconnected (g' := fun n y => A n * (c n * exp (c n * y))) hu
    Metric.isOpen_ball (convex_ball t₀ r).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
    (Metric.mem_ball_self hr) h0 (Metric.mem_ball_self hr)
  · have := (((hasDerivAt_id' y).const_mul (c n)).cexp).const_mul (A n)
    convert this using 1
    ring
  · have hy' : ‖y‖ ≤ ‖t₀‖ + r := by
      have h1 := norm_sub_norm_le y t₀
      have h2 : ‖y - t₀‖ < r := by simpa [dist_eq_norm] using hy
      linarith
    rw [norm_mul, norm_mul, norm_exp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    calc (c n * y).re ≤ ‖c n * y‖ := re_le_norm _
      _ = ‖c n‖ * ‖y‖ := norm_mul _ _
      _ ≤ ‖c n‖ * (‖t₀‖ + r) := by gcongr
      _ = (‖t₀‖ + r) * ‖c n‖ := mul_comm _ _

theorem neg_dotProduct_im_le (u : Fin g → ℝ) (z : Fin g → ℂ) :
    -(u ⬝ᵥ fun j => (z j).im) ≤ ‖z‖ * ∑ j, |u j| := by
  rw [dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
    _ = |u j| * |(z j).im| := abs_mul _ _
    _ ≤ |u j| * ‖z‖ := by gcongr; exact (abs_im_le_norm _).trans (norm_le_pi_norm z j)
    _ = ‖z‖ * |u j| := mul_comm _ _

theorem norm_weight_mul_exp_le (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} {δ : ℝ}
    (hY : ∀ x : Fin g → ℝ, δ * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) (z : Fin g → ℂ) (R : ℝ)
    (u : Fin g → ℝ) :
    ‖monomialWeight s u‖ * ‖thetaTerm τ z u‖ *
        Real.exp (Real.pi * δ / 2 * ∑ j, u j ^ 2 + R * ∑ j, |u j|) ≤
      (s.map fun j => |u j|).prod *
        Real.exp (-(Real.pi * δ / 2) * ∑ j, u j ^ 2 + (2 * Real.pi * ‖z‖ + R) * ∑ j, |u j|) := by
  rw [norm_monomialWeight, norm_thetaTerm, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Multiset.prod_nonneg fun x hx => ?_)
  · have h1 := mul_le_mul_of_nonneg_left (hY u) Real.pi_pos.le
    have h2 := mul_le_mul_of_nonneg_left (neg_dotProduct_im_le u z) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    nlinarith
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _

theorem summable_norm_weight_mul_exp (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hY : ∀ x : Fin g → ℝ, δ * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) (a : Fin g → ℝ) (z : Fin g → ℂ)
    (R : ℝ) :
    Summable fun n : Fin g → ℤ =>
      ‖monomialWeight s (fun j => n j + a j)‖ * ‖thetaTerm τ z fun j => n j + a j‖ *
        Real.exp (Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 + R * ∑ j, |(n j : ℝ) + a j|) := by
  have key : ∀ (n : Fin g → ℤ) j, a j + 1 * (n j : ℝ) = n j + a j := fun n j => by ring
  have hsum : Summable fun n : Fin g → ℤ => (s.map fun j => |(n j : ℝ) + a j|).prod *
      Real.exp (-(Real.pi * δ / 2) * ∑ j, ((n j : ℝ) + a j) ^ 2 +
        (2 * Real.pi * ‖z‖ + R) * ∑ j, |(n j : ℝ) + a j|) := by
    simpa only [key] using
      summable_prod_abs_mul_exp s (δ := Real.pi * δ / 2) (by positivity) one_ne_zero (2 * Real.pi * ‖z‖ + R) a
  exact hsum.of_nonneg_of_le (fun n => by positivity) fun n => norm_weight_mul_exp_le s hY z R _

theorem abs_mul_abs_le_sum_sq (u : Fin g → ℝ) (j k : Fin g) : |u j| * |u k| ≤ ∑ i, u i ^ 2 := by
  have hj : u j ^ 2 ≤ ∑ i, u i ^ 2 :=
    Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hk : u k ^ 2 ≤ ∑ i, u i ^ 2 :=
    Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  nlinarith [sq_nonneg (|u j| - |u k|), sq_abs (u j), sq_abs (u k)]

theorem thetaFunction_eq_levelMoment (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Characteristic g M) : thetaFunction M τ z c = levelMoment 0 M τ z c := by
  rw [thetaFunction, levelMoment, thetaMoment]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    push_cast
    ring
  simp only [monomialWeight, Multiset.map_zero, Multiset.prod_zero, one_mul, thetaTerm, hu]

theorem hasDerivAt_thetaMoment_line (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (a : Fin g → ℝ) (z v : Fin g → ℂ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => thetaMoment s τ a (z + t • v))
      (2 * Real.pi * I * ∑ j, v j * thetaMoment (j ::ₘ s) τ a (z + t • v)) t := by
  obtain ⟨δ, hδ, hY⟩ := hτ.exists_mul_sum_sq_le
  have hf : (fun t : ℂ => thetaMoment s τ a (z + t • v)) = fun t => ∑' n : Fin g → ℤ,
      (monomialWeight s (fun j => n j + a j) * thetaTerm τ z fun j => n j + a j) *
        exp (2 * Real.pi * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ v) * t) := by
    funext t
    refine tsum_congr fun n => ?_
    rw [thetaTerm_add_smul]
    ring
  have hc : ∀ u : Fin g → ℝ, ‖2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ v)‖ ≤
      2 * Real.pi * ‖v‖ * ∑ j, |u j| := fun u => by
    have hdot : ‖(fun j => (u j : ℂ)) ⬝ᵥ v‖ ≤ ‖v‖ * ∑ j, |u j| := by
      rw [dotProduct, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (abs_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_two, mul_one]
    have := mul_le_mul_of_nonneg_left hdot (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  rw [hf]
  refine (hasDerivAt_tsum_mul_exp _ _ t one_pos ?_ ?_).congr_deriv ?_
  · refine (summable_norm_weight_mul_exp s hδ hY a z ((‖t‖ + 1 + 1) * (2 * Real.pi * ‖v‖))).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_
    have hx := hc fun j => (n j : ℝ) + a j
    set x := ‖2 * Real.pi * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ v)‖
    have hx0 : 0 ≤ x := norm_nonneg _
    have hS : 0 ≤ Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 := by positivity
    have h1 : x * Real.exp ((‖t‖ + 1) * x) ≤ Real.exp (Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 +
        (‖t‖ + 1 + 1) * (2 * Real.pi * ‖v‖) * ∑ j, |(n j : ℝ) + a j|) := by
      calc x * Real.exp ((‖t‖ + 1) * x) ≤ Real.exp x * Real.exp ((‖t‖ + 1) * x) := by
            gcongr
            linarith [Real.add_one_le_exp x]
        _ = Real.exp ((‖t‖ + 1 + 1) * x) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ ‖t‖ + 1 + 1)
            nlinarith
    calc _ = ‖monomialWeight s fun j => (n j : ℝ) + a j‖ * ‖thetaTerm τ z fun j => (n j : ℝ) + a j‖ *
          (x * Real.exp ((‖t‖ + 1) * x)) := by rw [norm_mul]; ring
      _ ≤ _ := by gcongr
  · exact ((summable_norm_thetaMoment s hτ a (z + t • v)).of_norm).congr fun n => by
      rw [thetaTerm_add_smul]
      ring
  · have hs : ∀ j ∈ Finset.univ, Summable fun n : Fin g → ℤ =>
        v j * (monomialWeight (j ::ₘ s) (fun i => n i + a i) * thetaTerm τ (z + t • v) fun i => n i + a i) :=
      fun j _ => ((summable_norm_thetaMoment (j ::ₘ s) hτ a (z + t • v)).of_norm).mul_left (v j)
    simp only [thetaMoment, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum hs, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [monomialWeight_cons, thetaTerm_add_smul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem hasDerivAt_thetaMoment_siegelDirection (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (p : SiegelIndex g) :
    HasDerivAt (fun t : ℂ => thetaMoment s (τ + t • siegelDirection p) a z)
      (2 * Real.pi * I * thetaMoment (p.1.1 ::ₘ p.1.2 ::ₘ s) τ a z) 0 := by
  obtain ⟨δ, hδ, hY⟩ := hτ.exists_mul_sum_sq_le
  have hf : (fun t : ℂ => thetaMoment s (τ + t • siegelDirection p) a z) = fun t => ∑' n : Fin g → ℤ,
      (monomialWeight s (fun j => n j + a j) * thetaTerm τ z fun j => n j + a j) *
        exp (2 * Real.pi * I * ((((n p.1.1 : ℝ) + a p.1.1 : ℝ) : ℂ) * (((n p.1.2 : ℝ) + a p.1.2 : ℝ) : ℂ)) * t) := by
    funext t
    refine tsum_congr fun n => ?_
    rw [thetaTerm_add_smul_siegelDirection]
    ring
  rw [hf]
  refine (hasDerivAt_tsum_mul_exp _ _ 0 (by positivity : (0 : ℝ) < δ / 4) ?_ ?_).congr_deriv ?_
  · refine ((summable_norm_weight_mul_exp (p.1.1 ::ₘ p.1.2 ::ₘ s) hδ hY a z 0).mul_left
      (2 * Real.pi)).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hq := abs_mul_abs_le_sum_sq (fun j => (n j : ℝ) + a j) p.1.1 p.1.2
    have hc : ‖2 * Real.pi * I * ((((n p.1.1 : ℝ) + a p.1.1 : ℝ) : ℂ) * (((n p.1.2 : ℝ) + a p.1.2 : ℝ) : ℂ))‖ =
        2 * Real.pi * (|(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2|) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_two, mul_one]
    rw [hc, norm_zero, zero_add, norm_mul, norm_monomialWeight, norm_monomialWeight, Multiset.map_cons,
      Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, zero_mul, add_zero]
    have he : Real.exp (δ / 4 * (2 * Real.pi * (|(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2|))) ≤
        Real.exp (Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ Real.pi * δ / 2)
      nlinarith [Real.pi_pos]
    have hP : 0 ≤ (s.map fun j => |(n j : ℝ) + a j|).prod :=
      Multiset.prod_nonneg fun x hx => by
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
        exact abs_nonneg _
    have hA : 0 ≤ |(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2| := by positivity
    calc _ = 2 * Real.pi * ((|(n p.1.1 : ℝ) + a p.1.1| * (|(n p.1.2 : ℝ) + a p.1.2| *
            (s.map fun j => |(n j : ℝ) + a j|).prod)) * ‖thetaTerm τ z fun j => (n j : ℝ) + a j‖ *
            Real.exp (δ / 4 * (2 * Real.pi * (|(n p.1.1 : ℝ) + a p.1.1| * |(n p.1.2 : ℝ) + a p.1.2|)))) := by
          ring
      _ ≤ _ := by gcongr
  · exact ((summable_norm_thetaMoment s hτ a z).of_norm).congr fun n => by simp
  · simp only [mul_zero, Complex.exp_zero, mul_one, thetaMoment, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [monomialWeight_cons]
    ring

theorem thetaConstantDeriv_eq_levelMoment (M : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (c : Characteristic g M) (p : SiegelIndex g) :
    thetaConstantDeriv M τ c p = levelMoment {p.1.1, p.1.2} M τ 0 c := by
  have h := hasDerivAt_thetaMoment_siegelDirection 0 hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  have hf : (fun t : ℂ => thetaConstant M (τ + t • siegelDirection p) c) =
      fun t => thetaMoment 0 (τ + t • siegelDirection p) (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    funext t
    rw [thetaConstant, thetaFunction_eq_levelMoment]
    rfl
  rw [thetaConstantDeriv, hf, h.deriv, mul_div_cancel_left₀ _ Complex.two_pi_I_ne_zero]
  rfl

end AbcNumberFields.ThetaHeights
