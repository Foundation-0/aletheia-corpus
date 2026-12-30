import PCurvature.AbelianIntegrals.PolynomialNorm
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries Set Matrix
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] [CharZero K] {w : PowerSeries K} {O : Subring K⸨X⸩} {M : Subalgebra K (MvPowerSeries σ K)} {g : ℕ}
  {μ : Fin g → MvPowerSeries σ K} {f f' : MvPowerSeries σ K⸨X⸩}

def pol (μ : Fin g → MvPowerSeries σ K) : (MvPowerSeries σ K)[X] := 1 - ∑ i : Fin g, Polynomial.monomial (i + 1) (μ i)

theorem coeff_pol_zero : (pol μ).coeff 0 = 1 := by simp [pol, Polynomial.coeff_monomial]

theorem coeff_pol_succ (i : Fin g) : (pol μ).coeff (i + 1) = -μ i := by simp [pol, Polynomial.coeff_monomial, Polynomial.coeff_one, Fin.val_inj]

theorem natDegree_pol_le : (pol μ).natDegree ≤ g :=
  (Polynomial.natDegree_sub_le _ _).trans <| max_le (by simp) <|
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans i.2

theorem natDegree_pol (h : ∀ i, μ i ≠ 0) : (pol μ).natDegree = g := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero natDegree_pol_le ?_
  obtain _ | g := g
  · simp [coeff_pol_zero]
  · exact (coeff_pol_succ (Fin.last g)).trans_ne (neg_ne_zero.2 (h _))

theorem pol_ne_zero : pol μ ≠ 0 := fun h => by simpa [h] using coeff_pol_zero (μ := μ)

theorem ev_pol : ev (pol μ) = 1 - ∑ i : Fin g, up (μ i) * xp (-(i + 1 : ℕ)) := by simp only [pol, map_sub, map_one, map_sum, ev_monomial]

theorem co_ev_pol (i : Fin g) : co (-(i + 1 : ℕ)) (ev (pol μ)) = -μ i := by
  rw [co_ev, ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast, coeff_pol_succ]

theorem constantCoeff_ev_pol (h : ∀ i, constantCoeff (μ i) = 0) : constantCoeff (ev (pol μ)) = 1 := by simp [ev_pol, constantCoeff_up, h]

theorem Supp.exists_pol (h : Supp (Ico (-g : ℤ) 0) (f - 1)) (h1 : constantCoeff f = 1) :
    ∃ μ : Fin g → _, (∀ i, constantCoeff (μ i) = 0) ∧ ev (pol μ) = f := by
  refine ⟨fun i => -co (-(i + 1 : ℕ)) f, fun i => ?_, co_ext fun k => ?_⟩
  · rw [map_neg, constantCoeff_co, h1, HahnSeries.coeff_one, ite_eq_right (by omega), neg_zero]
  by_cases hk : k ∈ Ico (-g : ℤ) 0
  · obtain ⟨i, rfl⟩ : ∃ i : Fin g, k = -(i + 1 : ℕ) := ⟨⟨k.natAbs - 1, by grind⟩, by grind⟩
    rw [co_ev_pol, neg_neg]
  · rw [sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h k hk)), co_one, co_ev]
    split_ifs with _ h0
    · simp [h0, coeff_pol_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (natDegree_pol_le.trans_lt (by grind))
    · omega
    · rfl

theorem coeff_single_mul (hf : constantCoeff f = 1) (hf' : constantCoeff f' = 1) (i : σ) :
    coeff (.single i 1) (f * f') = coeff (.single i 1) f + coeff (.single i 1) f' := by
  have (f : MvPowerSeries σ K⸨X⸩) : coeff (.single i 1) f = constantCoeff (pderiv i f) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
  simp [this, hf, hf', add_comm]

theorem coeff_single_pow (hf : constantCoeff f = 1) (i : σ) (m : ℕ) : coeff (.single i 1) (f ^ m) = m • coeff (.single i 1) f := by
  classical
  induction m with
  | zero => simp [coeff_one]
  | succ m ih => rw [pow_succ, coeff_single_mul (by simp [hf]) hf, ih, succ_nsmul]

theorem exists_solve (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) {N : ℕ} (A : Matrix (Fin N) (Fin N) M) (b : Fin N → M)
    (h : (A.map (constantCoeff ·.1)).det ≠ 0) : ∃ c, A *ᵥ c = b := by
  have h0 : constantCoeff A.det.1 ≠ 0 := (RingHom.map_det (constantCoeff.comp M.val.toRingHom) A).trans_ne h
  have e := MvPowerSeries.mul_inv_cancel _ h0
  have : IsUnit A.det := .of_mul_eq_one ⟨A.det.1⁻¹, hM _ A.det.2 (left_ne_zero_of_mul_eq_one e) _ (e ▸ one_mem M)⟩ (Subtype.ext e)
  exact mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 this) b

theorem IsCurve.exists_function (hO : IsCurve w O) (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) (hg : ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n)
    {N : ℕ} (hf : Supp (Icc (-N : ℤ) 0) f) (h1 : constantCoeff f = 1) (e : f * f' = 1) (hc : ∀ h ∈ O, ∀ k, co k (C h * f') ∈ M)
    (hd : ∀ i, ∀ k < (-g : ℤ), (coeff (.single i 1) f).coeff k = 0) :
    ∃ G, Supp (Ici (-g : ℤ)) G ∧ constantCoeff G = 1 ∧ Comb M (hO.poles (N + g + 1)) (f * G) ∧ ∀ i, coeff (.single i 1) (f * G) = 0 := by
  classical
  choose h hh ho using fun j : Fin N => hg (g + 1 + j) (by omega)
  have h1' : constantCoeff f' = 1 := by simpa [h1] using congrArg constantCoeff e
  let A₀ : Matrix (Fin N) (Fin N) K := .of fun k j => (h j).coeff (-(g + 1 + k : ℕ))
  have det : A₀.det ≠ 0 := by
    rw [det_of_isUpperTriangular (M := A₀) fun k j (hj : j < k) => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    have : h j ≠ 0 := fun h0 => by have := ho j; simp only [h0, HahnSeries.order_zero] at this; omega
    simpa only [A₀, of_apply, ← ho, ne_eq, HahnSeries.coeff_order_eq_zero]
  obtain ⟨c, eq⟩ := exists_solve hM (.of fun k j => ⟨_, hc _ (hh j) (-(g + 1 + k : ℕ))⟩) (fun k => -⟨_, hc 1 (one_mem O) (-(g + 1 + k : ℕ))⟩) (by
    convert det; ext k j; simp [constantCoeff_co, h1', A₀])
  set H := ∑ j, up (c j).1 * C (h j) with hH
  have zero (α) (hα : ∀ k : Fin N, (coeff α H).coeff (-(g + 1 + k : ℕ)) = 0) : coeff α H = 0 := by
    have := congrFun (eq_zero_of_mulVec_eq_zero det (v := fun j => coeff α (c j).1) (funext fun k => by
      rw [Pi.zero_apply, ← hα k, ← coeff_co]; simp [H, A₀, mulVec, dotProduct, co_up_mul, co_C, mul_comm (coeff α _)]))
    simp_all only [Pi.zero_apply, map_sum, coeff_mul_C, coeff_up, map_zero, zero_mul, Finset.sum_const_zero]
  have low (j) (k : ℤ) (hk : k < -N - g) : (h j).coeff k = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)
  have mid (k : Fin N) : co (-(g + 1 + k : ℕ)) ((1 + H) * f') = 0 := by
    have := congrArg M.val (congrFun eq k)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_neg, of_apply, Subalgebra.val_apply, map_one, mul_comm _ (c _).1] at this
    simp only [H, add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, co_up_mul, this, add_neg_cancel]
  have fG : f * ((1 + H) * f') = 1 + H := by linear_combination (1 + H) * e
  have H0 : constantCoeff H = 0 := zero 0 fun k => by
    have := congrArg constantCoeff (mid k)
    rwa [constantCoeff_co, map_mul, h1', mul_one, map_add, map_one, HahnSeries.coeff_add, HahnSeries.coeff_one, ite_eq_right (by omega), zero_add] at this
  generalize (1 + H) * f' = G at mid fG
  have G1 : constantCoeff G = 1 := by simpa [h1, H0] using congrArg constantCoeff fG
  refine ⟨G, ?_, G1, ?_, fun i => ?_⟩
  · obtain ⟨G', hG⟩ := exists_part (-g) G
    have s1 : Supp (Ici (-g : ℤ)) G' := fun k hk => by rw [hG, ite_eq_right (by grind)]
    have s2 : Supp (Iio (-N - g : ℤ)) (G - G') := fun k hk => by
      rw [map_sub, hG]
      split_ifs
      · exact sub_self _
      · obtain ⟨j, rfl⟩ : ∃ j : Fin N, k = -(g + 1 + j : ℕ) := ⟨⟨k.natAbs - 1 - g, by grind⟩, by grind⟩
        rw [mid, sub_self]
    have s3 : Supp (Ici (-N - g : ℤ)) (f * (G - G')) := by
      rw [mul_sub, fG]; exact (Supp.add supp_one (supp_sum _ fun j k hk => low j k (by grind))).sub (hf.mul s1)
    have s4 : Supp (Iio (-N - g : ℤ)) (f * (G - G')) := hf.mul s2
    have : f * (G - G') = 0 := co_ext fun k => if hk : k < -N - g then s3 k (by grind) else s4 k hk
    rwa [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (ne_zero_of_one h1))]
  · refine ⟨Option (Fin N), inferInstance, (·.elim 1 c), (·.elim 1 h), ?_, by simp [fG, H]⟩
    rintro (_ | j)
    · exact hO.mem_poles (one_mem O) (by simp only [Option.elim_none, HahnSeries.order_one]; omega)
    · exact ⟨hh j, fun k hk => low j k (by omega)⟩
  · have : coeff (.single i 1) (f * G) = coeff (.single i 1) H := by simp [fG, coeff_one]
    refine this.trans (zero _ fun k => ?_)
    rw [← this, coeff_single_mul h1 G1, HahnSeries.coeff_add, hd i _ (by omega), ← coeff_co, mid, map_zero, add_zero]

def integral (w : PowerSeries K) (f : MvPowerSeries σ K⸨X⸩) : MvPowerSeries σ K := -co (-1) (C (w : K⸨X⸩) * Log f)

theorem IsCurve.integral_eq_zero (hO : IsCurve w O) {n} (h : Comb M (hO.poles n) f) (h1 : constantCoeff f = 1) : integral w f = 0 := by
  obtain ⟨f', rfl⟩ : ∃ f', MvPowerSeries.map O.subtype f' = f := by
    refine ⟨fun α => ⟨coeff α f, ?_⟩, rfl⟩
    obtain ⟨ι, _, c, b, hb, rfl⟩ := h
    simp only [map_sum, coeff_mul_C, coeff_up]
    exact sum_mem fun j _ => mul_mem (hO.const _) (hb j).1
  refine neg_eq_zero.2 (MvPowerSeries.ext fun α => ?_)
  rw [coeff_co, coeff_C_mul, mul_comm]
  refine Log_vanish ((HahnSeries.coeff.addMonoidHom (-1)).comp (.mulRight (w : K⸨X⸩))) h1 α fun d _ => hO.res _ ?_
  rw [← map_one (MvPowerSeries.map O.subtype), ← map_sub, ← map_pow, coeff_map]
  exact Subtype.prop _

theorem coeff_mem_of_mul {P Q : (MvPowerSeries σ K)[X]} (h0 : P.coeff 0 = 1) (hP : ∀ k, P.coeff k ∈ M) (h : ∀ k, (Q * P).coeff k ∈ M) (k) :
    Q.coeff k ∈ M := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  have := h k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * P.coeff j), Finset.sum_range_succ, Nat.sub_self, h0,
    mul_one] at this
  exact (add_mem_cancel_left (sum_mem fun i hi => mul_mem (ih i (by simpa using hi)) (hP _))).1 this

theorem IsCurve.exists_expanding (hO : IsCurve w O) {M : Subalgebra K (MvPowerSeries (Fin g) K)} (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M)
    (hX : ∀ i, X i ∈ M) (hg : ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n) {m : ℕ} (hm : 0 < m) {f' : MvPowerSeries (Fin g) K⸨X⸩}
    (e : ev (pol X) ^ m * f' = 1) (hc : ∀ h ∈ O, ∀ k, co k (C h * f') ∈ M) :
    ∃ μ : Fin g → MvPowerSeries (Fin g) K, (∀ j, constantCoeff (μ j) = 0) ∧ (∀ i j, coeff (.single i 1) (μ j + m • X j) = 0) ∧ (∀ j, μ j ∈ M) ∧
      integral w (ev (pol μ)) = -(m • integral w (ev (pol X))) := by
  have f1 : constantCoeff (ev (pol (X : Fin g → MvPowerSeries (Fin g) K))) = 1 := constantCoeff_ev_pol (by simp)
  have fm : constantCoeff (ev (pol (X : Fin g → MvPowerSeries (Fin g) K)) ^ m) = 1 := by simp [f1]
  obtain ⟨G, sG, G1, hF, d1⟩ := hO.exists_function hM hg (N := m * g) (by rw [← map_pow]; exact supp_ev (Polynomial.natDegree_pow_le_of_le m natDegree_pol_le))
    fm e hc fun i k hk => by simp [-nsmul_eq_mul, coeff_single_pow f1, ← coeff_co, supp_ev (n := g) (natDegree_pol_le (μ := (X : Fin g → MvPowerSeries (Fin g) K))) k (by grind)]
  obtain ⟨E, v, rfl, E1, v1, sE, sv⟩ := sG.exists_factor G1
  obtain ⟨μ, μ0, rfl⟩ := sE.exists_pol E1
  have first (i j) : coeff (.single i 1) (μ j + m • X j) = 0 := by
    have := congrArg (·.coeff (-(j + 1 : ℕ))) (d1 i)
    simp only [coeff_single_mul fm G1, coeff_single_mul E1 v1, coeff_single_pow f1, HahnSeries.coeff_add, HahnSeries.coeff_smul, ← coeff_co, co_ev_pol,
      sv (-(j + 1 : ℕ)) (by grind), map_neg, map_zero, HahnSeries.coeff_zero] at this
    rw [map_add, map_nsmul]
    linear_combination -this
  refine ⟨μ, μ0, first, fun j => ?_, ?_⟩
  · have deg : (pol (X : Fin g → MvPowerSeries (Fin g) K) ^ m * pol μ).natDegree = m * g + g := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ pol_ne_zero) pol_ne_zero, Polynomial.natDegree_pow,
        natDegree_pol fun i h => by simpa using congrArg (coeff (.single i 1)) h,
        natDegree_pol fun i h => by have := first i i; rw [h, zero_add, map_nsmul] at this; simp [hm.ne'] at this]
    have mem := hO.coeff_mem hM (P := pol X ^ m * pol μ) (v := v) (by rwa [deg, map_mul, map_pow, mul_assoc]) (ne_zero_of_one v1) sv (by simp [f1, E1])
      (by simp only [← Polynomial.constantCoeff_apply, map_mul, map_pow]; simp [coeff_pol_zero])
    have hP (k) : (pol X).coeff k ∈ M := by
      simp only [pol, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact sub_mem (by split_ifs <;> simp) (sum_mem fun i _ => by split_ifs <;> simp [hX])
    have key (m : ℕ) : (∀ k, (pol X ^ m * pol μ).coeff k ∈ M) → ∀ k, (pol μ).coeff k ∈ M := by
      induction m with
      | zero => simp
      | succ m ih => exact fun h => ih (coeff_mem_of_mul coeff_pol_zero hP (by rwa [mul_right_comm, ← pow_succ]))
    simpa [coeff_pol_succ] using key m mem (j + 1)
  · have := hO.integral_eq_zero hF (by rw [map_mul, fm, G1, mul_one])
    have sw : Supp (σ := Fin g) (Ici 0) (C (w : K⸨X⸩)) := fun k hk => by rw [co_C, PowerSeries.coeff_coe, ite_eq_left (by grind), map_zero]
    have z := (sw.mul ((sv.sub supp_one).log v1) : Supp (Ici 0) _) (-1) (by simp)
    simp only [integral, Log_mul fm G1, Log_mul E1 v1, Log_pow f1, mul_add, mul_smul_comm, map_add, map_nsmul, z] at this ⊢
    linear_combination this

end PCurvatureTheory.Abel
