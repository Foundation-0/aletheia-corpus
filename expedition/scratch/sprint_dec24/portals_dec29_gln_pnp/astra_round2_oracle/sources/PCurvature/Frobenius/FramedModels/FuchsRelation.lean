import PCurvature.Frobenius.LaurentSeries
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section
namespace PCurvatureTheory.Frob.Modelling
open Polynomial Matrix
open scoped PowerSeries LaurentSeries
variable {R F ι κ : Type} [CommRing R] [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem le_order {f : R⸨X⸩} {n : ℤ} (h : Ord n f) (h0 : f ≠ 0) : n ≤ f.order :=
  not_lt.1 fun l => h0 (HahnSeries.coeff_order_eq_zero.1 (h _ (by exact_mod_cast l)))

theorem order_eq {f : R⸨X⸩} {n : ℤ} (h : Ord n f) (h0 : f.coeff n ≠ 0) : f.order = n :=
  (HahnSeries.order_le_of_coeff_ne_zero h0).antisymm (le_order h (HahnSeries.ne_zero_of_coeff_ne_zero h0))

theorem loc_ne_zero (a : Option R) {P : R[X]} (h : P ≠ 0) : loc a P ≠ 0 := (map_ne_zero_iff _ (loc_injective a)).2 h

theorem order_loc_none {P : R[X]} (h : P ≠ 0) : (loc none P).order = -P.natDegree :=
  order_eq (by simpa using ord_loc_none.2 le_rfl) (by simpa [coeff_loc_none])

theorem order_loc_some (s : R) {P : R[X]} (h : P ≠ 0) : (loc (some s) P).order = P.rootMultiplicity s := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  refine order_eq (fun k l => ?_) (by simpa [coeff_loc_some])
  obtain c | c := lt_or_ge k 0
  · exact Ord.loc_some s P k (by exact_mod_cast c)
  · lift k to ℕ using c
    rw [coeff_loc_some]; exact coeff_eq_zero_of_lt_natTrailingDegree (by exact_mod_cast l)

theorem theta_loc_eq (a : Option R) (P : R[X]) : theta (loc a P) = theta (loc a X) * loc a (derivative P) := by
  induction P using Polynomial.induction_on with
  | C c => simp
  | add P Q h k => simp [h, k, mul_add]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ n = P at h
    simp [theta_mul, h]; ring

theorem theta_prod (s : Finset ι) (f : ι → R⸨X⸩) : theta (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then theta (f i) else f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, theta_mul, ih, ite_true, Finset.mul_sum]
    rw [add_comm, mul_comm]
    congr 1
    · exact congrArg _ (Finset.prod_congr rfl fun i m => (ite_eq_right (by grind)).symm)
    · exact Finset.sum_congr rfl fun i m => by rw [ite_eq_right (by grind)]

theorem theta_det (H : Matrix ι ι R⸨X⸩) : theta H.det = (H.adjugate * H.map theta).trace := by
  have (j : ι) : (H.adjugate * H.map theta) j j = (H.updateCol j fun i => theta (H i j)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
  simp only [Matrix.trace, diag_apply, this, det_apply, map_sum, Units.smul_def, map_zsmul, theta_prod, Finset.smul_sum, updateCol_apply]
  rw [Finset.sum_comm]
  congr! 5 with j _ σ _ i _ h
  rw [h]

def Starts (f : F⸨X⸩) (r : ℤ) : Prop := Ord 1 (f - (r : F⸨X⸩))

theorem Starts.add {f g : F⸨X⸩} {r s : ℤ} (h : Starts f r) (k : Starts g s) : Starts (f + g) (r + s) := by
  simpa [Starts, add_sub_add_comm] using Ord.add h k

theorem Starts.sub {f g : F⸨X⸩} {r s : ℤ} (h : Starts f r) (k : Starts g s) : Starts (f - g) (r - s) := by
  rw [Starts, Int.cast_sub, sub_sub_sub_comm]; exact Ord.sub h k

theorem order_inv (f : F⸨X⸩) : f⁻¹.order = -f.order := by
  obtain rfl | h := eq_or_ne f 0
  · simp
  · rw [eq_neg_iff_add_eq_zero, ← HahnSeries.order_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, HahnSeries.order_one]

theorem ord_inv (f : F⸨X⸩) : Ord (-f.order) f⁻¹ := by simpa [order_inv] using Ord.order f⁻¹

theorem starts_log {f : F⸨X⸩} (h : f ≠ 0) : Starts (theta f / f) f.order := by
  have : Ord (f.order + 1) (theta f - (f.order : F⸨X⸩) * f) := fun k l => by
    have l : k < f.order + 1 := by exact_mod_cast l
    rw [← zsmul_eq_mul]
    obtain rfl | c := (Int.le_of_lt_add_one l).eq_or_lt
    · simp [-zsmul_eq_mul, zsmul_eq_mul (f.coeff _)]
    · simp [-zsmul_eq_mul, HahnSeries.coeff_eq_zero_of_lt_order c]
  simpa [Starts, sub_mul, h, div_eq_mul_inv] using this.mul (ord_inv f)

theorem starts_trace {H B P : Matrix ι ι F⸨X⸩} {e : ι → ℕ} {m : ℕ} (hH : H.det ≠ 0) (hB : ∀ i j, Ord 1 (B i j))
    (h : (m : F⸨X⸩) • H.map theta + H * (diagonal (fun i => (e i : F⸨X⸩)) + B) = (m : F⸨X⸩) • (P * H)) :
    Starts ((m : F⸨X⸩) * P.trace) (m * H.det.order + ∑ i, (e i : ℤ)) := by
  have h := congr((H.adjugate * $h).trace)
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul, ← theta_det, ← Matrix.mul_assoc, adjugate_mul,
    trace_mul_comm H.adjugate, Matrix.mul_assoc, mul_adjugate] at h
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_smul, trace_add, trace_diagonal, smul_eq_mul] at h
  have := (((Ord.natCast m).mul (starts_log hH)).mono (zero_add 1).ge).add (Ord.sum (s := .univ) fun i _ => hB i i)
  rw [Starts]
  convert this using 1
  change _ = _ + B.trace
  push_cast
  field_simp
  linear_combination -h

theorem eq_zero_of_regular [CharZero F] {D Q : F[X]} {r : ℤ} (hQ : Q ≠ 0) (hs : Q.Splits)
    (h : ∀ s, Q.IsRoot s → Starts (theta (loc (some s) X) * loc (some s) D / loc (some s) Q) 0)
    (k : Starts (theta (loc none X) * loc none D / loc none Q) r) : D = 0 ∧ r = 0 := by
  classical
  obtain ⟨E, rfl⟩ : Q ∣ D := by
    obtain rfl | hD := eq_or_ne D 0
    · simp
    refine hs.dvd_of_roots_le_roots hQ (Multiset.le_iff_count.2 fun s => ?_)
    by_cases c : Q.IsRoot s
    swap; simp [rootMultiplicity_eq_zero c]
    have h : Ord (1 : ℤ) (.single 1 1 * loc (some s) D * (loc (some s) Q)⁻¹) := by simpa [Starts, loc_some_X, div_eq_mul_inv] using h s c
    have h1 := loc_ne_zero (some s) hD
    have h2 := loc_ne_zero (some s) hQ
    have := le_order h (by simp [h1, h2])
    rw [HahnSeries.order_mul (by simpa) (by simpa), HahnSeries.order_mul (by simp) h1, order_inv, order_loc_some s hD, order_loc_some s hQ,
      HahnSeries.order_single one_ne_zero] at this
    simp only [count_roots]; omega
  have k : Ord 1 (loc none (-(X * E) - (r : F[X]))) := by
    have := loc_ne_zero none hQ
    have e : theta (loc none (X : F[X])) = -loc none X := by simp [loc_none_X]
    rw [Starts, e] at k
    convert k using 1
    simp only [map_sub, map_neg, map_mul, map_intCast]
    field_simp
  obtain rfl : r = 0 := by simpa using (coeff_loc_none _ 0).symm.trans (k _ (by simp))
  have : -(X * E) - ((0 : ℤ) : F[X]) = 0 := Polynomial.ext fun n =>
    (coeff_loc_none _ n).symm.trans (k _ (by exact_mod_cast (by omega : -(n : ℤ) < 1)))
  simp_all

theorem rootMultiplicity_prod {pt : κ → F} (h : pt.Injective) (n : κ → ℕ) (a : κ) : (∏ a, (X - C (pt a)) ^ n a).rootMultiplicity (pt a) = n a := by
  classical
  rw [← count_roots, roots_prod _ _ (by simp [Finset.prod_eq_zero_iff, X_sub_C_ne_zero])]
  simp [Multiset.count_bind, Multiset.count_singleton, h.eq_iff]

theorem exists_log [CharZero F] {q w : F[X]} {pt : κ → F} {r : Option κ → ℤ} (hq : q ≠ 0) (hs : q.Splits) (hi : pt.Injective)
    (hr : ∀ s, q.IsRoot s ↔ s ∈ Set.range pt) (h : ∀ a, Starts (theta (loc (a.map pt) X) * loc (a.map pt) w / loc (a.map pt) q) (r a)) :
    ∑ a, r a = 0 ∧ ∃ (u v : F[X]) (n : ℕ), u * v ∣ q ^ n ∧ w * u * v = q * (derivative u * v - u * derivative v) := by
  have ex (n : κ → ℕ) : ∃ u : F[X], u ≠ 0 ∧ u ∣ q ^ ∑ a, n a ∧ u.natDegree = ∑ a, n a ∧ ∀ a, u.rootMultiplicity (pt a) = n a := by
    refine ⟨_, by simp [Finset.prod_eq_zero_iff, X_sub_C_ne_zero], ?_, ?_, rootMultiplicity_prod hi n⟩
    · rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun a _ => pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 ((hr _).2 ⟨a, rfl⟩)) _
    · rw [natDegree_prod _ _ (by simp [X_sub_C_ne_zero])]; simp
  obtain ⟨u, u0, uq, ud, um⟩ := ex fun a => (r a).toNat
  obtain ⟨v, v0, vq, vd, vm⟩ := ex fun a => (-r a).toNat
  obtain ⟨n, hn⟩ : ∃ n, u * v ∣ q ^ n := ⟨_, pow_add q _ _ ▸ mul_dvd_mul uq vq⟩
  have hd : u * v * q ∣ q ^ (n + 1) := mul_dvd_mul_right hn q
  have key (a : Option κ) : Starts (theta (loc (a.map pt) X) * loc (a.map pt) (w * u * v - q * (derivative u * v - u * derivative v)) /
      loc (a.map pt) (u * v * q)) (r a - (loc (a.map pt) u).order + (loc (a.map pt) v).order) := by
    have h1 := loc_ne_zero (a.map pt) u0
    have h2 := loc_ne_zero (a.map pt) v0
    have h3 := loc_ne_zero (a.map pt) hq
    convert ((h a).sub (starts_log h1)).add (starts_log h2) using 1
    simp only [theta_loc_eq _ u, theta_loc_eq _ v, map_mul, map_sub]
    field_simp
    ring
  obtain ⟨e, z⟩ := eq_zero_of_regular (by simp [u0, v0, hq]) ((hs.pow _).of_dvd (pow_ne_zero _ hq) hd) (fun s c => by
    obtain ⟨a, rfl⟩ := (hr s).1 (by simpa using c.dvd hd)
    have := key (some a)
    rw [Option.map_some, order_loc_some _ u0, order_loc_some _ v0, um, vm] at this
    convert this using 1
    omega) (key none)
  refine ⟨?_, u, v, n, hn, sub_eq_zero.1 e⟩
  rw [Option.map_none, order_loc_none u0, order_loc_none v0, ud, vd] at z
  have : ∑ a : κ, r a = ∑ a : κ, (((r a).toNat : ℤ) - (-r a).toNat) := Finset.sum_congr rfl fun a _ => by omega
  rw [Fintype.sum_option, this, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

end PCurvatureTheory.Frob.Modelling
