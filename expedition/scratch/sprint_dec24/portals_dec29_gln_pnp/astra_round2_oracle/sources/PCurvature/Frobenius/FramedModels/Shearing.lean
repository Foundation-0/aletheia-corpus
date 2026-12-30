import PCurvature.Frobenius.FramedModels.SIntegralDescent
import PCurvature.Basic.FundamentalMatrix
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace PCurvatureTheory.Frob.Modelling
open Polynomial Matrix Filter Topology
open scoped PowerSeries LaurentSeries Nat
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {S : Sys F ι}

local instance instCharZeroLaurentSeries : CharZero F⸨X⸩ := (RingHom.charZero_iff (HahnSeries.C : F →+* F⸨X⸩).injective).1 inferInstance

theorem basis : (𝓝 (0 : F⸨X⸩)).HasBasis (fun _ : ℤ => True) fun n => {f | Ord n f} := by
  have h (n : ℤ) (f : F⸨X⸩) : Ord n f ↔ Valued.v f ≤ WithZero.exp (-n) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]; simp [Ord]
  refine (Valued.hasBasis_nhds_zero _ _).to_hasBasis (fun γ _ => ?_) fun n _ => ?_
  · refine ⟨1 - WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1), trivial, fun f k => ?_⟩
    exact (Valuation.restrict_lt_iff_lt_embedding _).2 (((h _ _).1 k).trans_lt ((WithZero.lt_log_iff_exp_lt (by simp)).1 (by omega)))
  · exact ⟨.mk0 (Valued.v.restrict (.single n 1 : F⸨X⸩)) (by simp), trivial, fun f k =>
      (h _ _).2 (((Valuation.restrict_lt_iff _).1 k).le.trans (LaurentSeries.valuation_single_zpow F n).le)⟩

theorem continuous_theta : Continuous (theta (R := F)) :=
  continuous_of_tendsto_nhds_zero theta ((basis.tendsto_iff basis).2 fun n _ => ⟨n, trivial, fun _ => Ord.theta⟩)

theorem dense_tidy : Dense (tidy F : Set F⸨X⸩) := by
  refine Dense.mono (Set.range_subset_iff.2 fun f => ?_) LaurentSeries.coe_range_dense
  have h (P : F[X]) : ((P : RatFunc F) : F⸨X⸩) ∈ tidy F := by
    rw [← RatFunc.coe_coe]; simpa [loc_some] using loc_mem (some 0) P
  rw [← f.num_div_denom, map_div₀]
  exact div_mem (h _) (h _)

def pulled (S : Sys F ι) (a : Option F) : Matrix ι ι F⸨X⸩ := (theta (loc a X) / loc a S.q) • S.A.map (loc a)

theorem shear {u : F[X]} {B : Matrix ι ι F[X]} {P : Matrix ι ι F⸨X⸩} (h : Puiseux u B) (hu : u ≠ 0)
    (hP : ∀ i j, ((B i j : F⟦X⟧) : F⸨X⸩) = ((u : F⟦X⟧) : F⸨X⸩) * P i j) :
    ∃ (H : Matrix ι ι F⸨X⸩) (e : ι → ℚ), H.det ≠ 0 ∧ (∀ i, 0 ≤ e i ∧ e i < 1) ∧ P * H - H.map theta = H * diagonal fun i => (e i : F⸨X⸩) := by
  obtain ⟨H, e, h0, h⟩ := h
  have inj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
  have th (f : F⟦X⟧) : theta (f : F⸨X⸩) = (.X * PowerSeries.derivative f : F⟦X⟧) := by
    ext k
    simp only [coeff_theta, PowerSeries.coeff_coe]
    split_ifs with c
    · simp
    lift k to ℕ using not_lt.1 c
    rw [Int.natAbs_natCast]
    cases k <;> simp [PowerSeries.coeff_derivative, mul_comm (_ + 1 : F)]
  have ra (r : ℚ) : ((algebraMap ℚ F⟦X⟧ r : F⟦X⟧) : F⸨X⸩) = r := eq_ratCast ((HahnSeries.ofPowerSeries ℤ F).comp (algebraMap ℚ F⟦X⟧)) r
  refine ⟨H.map (HahnSeries.ofPowerSeries ℤ F) * diagonal fun i => .single ⌊e i⌋ 1, fun i => Int.fract (e i), ?_,
    fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Matrix.ext fun i j => ?_⟩
  · rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact mul_ne_zero ((map_ne_zero_iff _ inj).2 h0) (by simp [Finset.prod_eq_zero_iff])
  have h : (P * H.map (HahnSeries.ofPowerSeries ℤ F)) i j = theta (H i j : F⸨X⸩) + H i j * e j := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ inj).2 (coe_eq_zero_iff.not.2 hu))
    have h := congr(HahnSeries.ofPowerSeries ℤ F ($h i j))
    simp only [Matrix.smul_apply, Matrix.add_apply, mul_diagonal, smul_eq_mul] at h
    simpa only [mul_apply, map_apply, map_sum, map_mul, map_add, ra, th, hP, Finset.mul_sum, mul_assoc] using h.symm
  have s (n : ℤ) : theta (.single n 1 : F⸨X⸩) = n * .single n 1 := by
    rw [← map_intCast (HahnSeries.C : F →+* F⸨X⸩), HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, theta_single]
  simp only [← Matrix.mul_assoc, Matrix.sub_apply, map_apply, mul_diagonal, h, theta_mul, s, Int.fract, Rat.cast_sub, Rat.cast_intCast]
  ring

theorem exists_solution (h : S.Tame) (a : Option F) : ∃ (H : Matrix ι ι F⸨X⸩) (e : ι → ℚ), H.det ≠ 0 ∧ (∀ i, 0 ≤ e i ∧ e i < 1) ∧
    pulled S a * H - H.map theta = H * diagonal fun i => (e i : F⸨X⸩) := by
  have q0 := loc_ne_zero a S.q_ne_zero
  cases a with
  | some s =>
    refine shear (h.2.1 s) (by simpa using S.q_ne_zero) fun i j => ?_
    have e : theta (loc (some s) X) = .single 1 1 := by simp [loc_some_X]
    simp only [pulled, map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_X, map_mul, PowerSeries.coe_X, ← loc_some, e]
    field_simp
  | none =>
    refine shear h.2.2 (by simpa using S.q_ne_zero) fun i j => ?_
    have e : theta (loc none (X : F[X])) = -loc none X := by simp [loc_none_X]
    have r (P : F[X]) (l : P.natDegree ≤ S.deg) : ((reflect S.deg P : F⟦X⟧) : F⸨X⸩) = .single (S.deg : ℤ) 1 * loc none P := by
      refine induction_with_natDegree_le (fun P : F[X] => ((reflect S.deg P : F⟦X⟧) : F⸨X⸩) = .single (S.deg : ℤ) 1 * loc none P) S.deg
        (by simp) (fun n c _ l => ?_) (fun f g _ _ h k => by simp [h, k, mul_add]) P l
      rw [reflect_C_mul_X_pow, revAt_le l]
      simp [loc_none_X, l, sub_eq_add_neg]
    have r' := r (X * S.A i j) ((natDegree_mul_le_of_le natDegree_X_le le_rfl).trans (by have := S.natDegree_A_lt i j; omega))
    simp only [pulled, map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_neg, map_neg, r', r _ S.natDegree_q_lt.le, map_mul, e]
    field_simp

theorem inv_mem_tidy {H : Matrix ι ι F⸨X⸩} (h : ∀ i j, H i j ∈ tidy F) (i j : ι) : H⁻¹ i j ∈ tidy F := by
  obtain ⟨G, rfl⟩ : ∃ G, (tidy F).subtype.mapMatrix G = H := ⟨fun i j => ⟨_, h i j⟩, rfl⟩
  rw [Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Ring.inverse_eq_inv]
  exact mul_mem (inv_mem G.det.2) (G.adjugate i j).2

theorem exists_frame (h : S.Tame) (a : Option F) : ∀ᶠ n in atTop, ∃ (H B : Matrix ι ι F⸨X⸩) (e : ι → ℕ), H.det ≠ 0 ∧ (∀ i, e i < n !) ∧
    (∀ i j, Ord 1 (B i j)) ∧ (∀ i j, H i j ∈ tidy F) ∧ (∀ i j, B i j ∈ tidy F) ∧
    (n ! : F⸨X⸩) • H.map theta + H * (diagonal (fun i => (e i : F⸨X⸩)) + B) = (n ! : F⸨X⸩) • (pulled S a * H) := by
  obtain ⟨Y, e, Y0, he, hY⟩ := exists_solution h a
  let B (H : Matrix ι ι F⸨X⸩) := H⁻¹ * (pulled S a * H - H.map theta - H * diagonal fun i => (e i : F⸨X⸩))
  have c : ContinuousAt B Y := (continuousAt_matrix_inv Y (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ Y0)).mul
    (((continuous_const.matrix_mul continuous_id).sub (continuous_id.matrix_map continuous_theta)).sub
      (continuous_id.matrix_mul continuous_const)).continuousAt
  have z : B Y = 0 := by simp [B, hY]
  have near : ∀ᶠ H in 𝓝 Y, H.det ≠ 0 ∧ ∀ i j, Ord 1 (B H i j) := by
    refine (continuous_id.matrix_det.continuousAt.eventually_ne Y0).and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    rw [ContinuousAt, z] at c
    exact (((continuous_id.matrix_elem i j).tendsto 0).comp c).eventually (basis.mem_of_mem (i := 1) trivial)
  obtain ⟨H, hH, H0, hB⟩ := (dense_pi .univ fun (_ : ι) _ => dense_pi .univ fun (_ : ι) _ => dense_tidy (F := F)).inter_nhds_nonempty near
  change Matrix ι ι F⸨X⸩ at H
  have hH (i j) : H i j ∈ tidy F := hH i trivial j trivial
  have den (i : ι) : ∀ᶠ n in atTop, ∃ k : ℕ, k = n ! * e i := by
    filter_upwards [eventually_ge_atTop (e i).den] with n l
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (e i).den_pos l
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (he i).1)
    exact ⟨r * k, by simp [hk, mul_right_comm _ _ (e i), hr]⟩
  filter_upwards [eventually_all.2 den] with n hn
  choose k hk using hn
  refine ⟨H, (n ! : F⸨X⸩) • B H, k, H0, fun i => ?_, fun i j => by simpa using (Ord.natCast n !).mul (hB i j), hH, fun i j => ?_, ?_⟩
  · exact_mod_cast (hk i).trans_lt (mul_lt_of_lt_one_right (by positivity) (he i).2)
  · refine mul_mem (natCast_mem _ _) (sum_mem fun l _ => mul_mem (inv_mem_tidy hH _ _) (sub_mem (sub_mem ?_ (theta_mem (hH _ _))) ?_))
    · exact sum_mem fun _ _ => mul_mem (mul_mem (div_mem (theta_mem (loc_mem _ _)) (loc_mem _ _)) (loc_mem _ _)) (hH _ _)
    · rw [mul_diagonal]; exact mul_mem (hH _ _) (SubfieldClass.ratCast_mem _ _)
  · have : diagonal (fun i => (k i : F⸨X⸩)) = (n ! : F⸨X⸩) • diagonal fun i => (e i : F⸨X⸩) := by
      rw [← diagonal_smul]; congr 1; funext i; simpa using congrArg (Rat.cast : ℚ → F⸨X⸩) (hk i)
    rw [this, ← smul_add, Matrix.mul_smul, ← smul_add, Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (Ne.isUnit H0), add_sub_cancel, add_sub_cancel]

end PCurvatureTheory.Frob.Modelling
