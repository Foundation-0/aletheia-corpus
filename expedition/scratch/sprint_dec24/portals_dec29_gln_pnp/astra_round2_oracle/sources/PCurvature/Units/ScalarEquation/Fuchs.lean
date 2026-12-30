import PCurvature.Basic.LinearDescent
import PCurvature.KatzTheorems.EulerOperator

noncomputable section
namespace PCurvatureTheory.Diag.Scalar
open Polynomial Katz Matrix
open HahnSeries (single ofPowerSeries)
open scoped LaurentSeries PowerSeries
variable {K : Type*} [Field K] {k : ℕ} {a m : ℤ} {α β : K⸨X⸩} {e : Fin k → K} {y v : Fin k → K⸨X⸩}

theorem deep_add (h : Deep m α) (h' : Deep m β) : Deep m (α + β) := fun i hi => by simp [h i hi, h' i hi]

theorem deep_cancel (h : Deep (a + m) (α * β)) (hα : α.coeff a ≠ 0) : Deep m β := fun i hi => by
  by_contra hβ
  have h₁ := HahnSeries.ne_zero_of_coeff_ne_zero hα
  have h₂ := HahnSeries.ne_zero_of_coeff_ne_zero hβ
  have := HahnSeries.order_le_of_coeff_ne_zero hα
  have := HahnSeries.order_le_of_coeff_ne_zero hβ
  exact mul_ne_zero h₁ h₂ (HahnSeries.coeff_order_eq_zero.1 (h _ (by rw [HahnSeries.order_mul h₁ h₂]; omega)))

def dx (e : Fin k → K) : (Fin k → K⸨X⸩) →+ Fin k → K⸨X⸩ :=
  .mk' (fun y j => single 1 (-1) * (euler (y j) + single 0 (e j) * y j)) fun _ _ => funext fun _ => by simp only [Pi.add_apply, map_add]; ring

theorem localDerivative_apply (j) : dx e y j = single 1 (-1) * (euler (y j) + single 0 (e j) * y j) := rfl

theorem deep_leibniz (i : ℕ) (hα : Deep a α) (hy : ∀ n, Deep m ((dx e)^[n] y ⬝ᵥ v)) :
    Deep (a + (m + 1)) ((dx e)^[i] (α • y) ⬝ᵥ v - α * ((dx e)^[i] y ⬝ᵥ v)) := by
  induction i generalizing a α y with
  | zero => intro _ _; simp
  | succ i ih =>
    have h := (deep_single 1 (-1 : K)).mul hα.euler
    have : dx e (α • y) = (single 1 (-1) * euler α) • y + α • dx e y := funext fun j => by
      simp only [localDerivative_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, euler_mul]; ring
    convert deep_add (deep_add ((ih h hy).mono (by omega)) ((h.mul (hy i)).mono (by omega))) (ih (y := dx e y) hα fun n => hy (n + 1)) using 1
    simp only [Function.iterate_succ_apply, this, iterate_map_add, add_dotProduct]; ring

theorem vanishes {α : Fin (k + 1) → K⸨X⸩} (hα : ∀ n, Deep a (α n)) (rel : ∑ n, α n • (dx e)^[n] y = 0) {n₀ : Fin (k + 1)}
    (low : ∀ n < n₀, Deep (a + 1) (α n)) (ne : (α n₀).coeff a ≠ 0) (hv : ∀ n < n₀.1, (dx e)^[n] y ⬝ᵥ v = 0) (n : ℕ) :
    (dx e)^[n] y ⬝ᵥ v = 0 := by
  obtain ⟨c, -, hc⟩ := exists_deep y
  obtain ⟨c', -, hc'⟩ := exists_deep v
  have h (n : ℕ) (j) : Deep (n + c) ((dx e)^[n] y j) := by
    induction n with
    | zero => simpa using hc j
    | succ n ih =>
      rw [Function.iterate_succ_apply', localDerivative_apply]
      exact ((deep_single 1 _).mul (deep_add ih.euler (((deep_single 0 _).mul ih).mono (by omega)))).mono (by omega)
  have decay (n : ℕ) : Deep (n + c + c') ((dx e)^[n] y ⬝ᵥ v) := .sum fun j => (h n j).mul (hc' j)
  have step (m : ℤ) (hm : ∀ n, Deep m ((dx e)^[n] y ⬝ᵥ v)) (r : ℕ) : ∀ n : ℕ, m < n + r + c + c' → Deep (m + 1) ((dx e)^[n] y ⬝ᵥ v) := by
    induction r with
    | zero => exact fun n hn => (decay n).mono (by omega)
    | succ r ih =>
      intro n hn
      obtain h | h := lt_or_ge n n₀
      · rw [hv n h]; exact fun _ _ => rfl
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
      refine deep_cancel (fun t ht => ?_) ne
      have key (n : Fin (k + 1)) := deep_leibniz (e := e) (v := v) (y := (dx e)^[n] y) i (hα n)
        (fun j => by rw [← Function.iterate_add_apply]; exact hm _) t ht
      simp only [HahnSeries.coeff_sub, sub_eq_zero, ← Function.iterate_add_apply] at key
      let φ : (Fin k → K⸨X⸩) →+ K := .mk' (fun z => ((dx e)^[i] z ⬝ᵥ v).coeff t) fun _ _ => by simp [add_dotProduct]
      have : ∑ n, φ (α n • (dx e)^[n] y) = 0 := by rw [← map_sum, rel, map_zero]
      refine (key n₀).symm.trans (Eq.trans (.symm ?_) this)
      refine Fintype.sum_eq_single n₀ fun n hn => (key n).trans ?_
      obtain h | h := lt_or_gt_of_ne hn
      exacts [(low n h).mul (hm _) t (by omega), (hα n).mul (ih _ (by have : n₀.1 < n := h; omega)) t ht]
  have all (r : ℕ) : ∀ n, Deep (c + c' + r) ((dx e)^[n] y ⬝ᵥ v) := by
    induction r with
    | zero => exact fun n => (decay n).mono (by omega)
    | succ r ih => exact fun n => (step _ ih (r + 1) n (by omega)).mono (by omega)
  exact eq_zero_of_deep (a := c + c') fun m => (all m.toNat n).mono (by omega)

def atInfty : K[X] →+* K⸨X⸩ := eval₂RingHom HahnSeries.C (single (-1) 1)

theorem atInfty_monomial (n : ℕ) (c : K) : atInfty (monomial n c) = single (-n : ℤ) c := by
  simp [atInfty, HahnSeries.single_mul_single]

theorem coeff_atInfty (P : K[X]) (i : ℤ) : (atInfty P).coeff i = if i ≤ 0 then P.coeff i.natAbs else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, HahnSeries.coeff_add, hP, hQ, coeff_add]; split_ifs <;> simp
  | monomial n c => simp only [atInfty_monomial, HahnSeries.coeff_single, coeff_monomial]; split_ifs <;> first | rfl | omega

theorem atInfty_derivative (P : K[X]) : atInfty (derivative P) = single 1 (-1) * euler (atInfty P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add]
  | monomial n c =>
    rw [derivative_monomial, atInfty_monomial, atInfty_monomial, euler_single, ← map_intCast (HahnSeries.C : K →+* K⸨X⸩), HahnSeries.C_apply,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    cases n with
    | zero => simp
    | succ n => exact congr_arg₂ (fun (i : ℤ) (c : K) => HahnSeries.single i c) (by omega) (by push_cast; ring)

theorem coe_reflect {P : K[X]} {d : ℕ} (h : P.natDegree ≤ d) : ofPowerSeries ℤ K (reflect d P : K[X]) = single (d : ℤ) 1 * atInfty P := by
  ext i
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_atInfty, PowerSeries.coeff_coe, coeff_coe, coeff_reflect]
  split_ifs
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rfl
  · rw [revAt_le (by omega)]; congr 1; omega
  · rw [revAt_eq_self_of_lt (by omega)]; exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coe_euler (f : K⟦X⟧) : ofPowerSeries ℤ K (.X * PowerSeries.derivative f) = euler (ofPowerSeries ℤ K f) := by
  ext i
  rw [coeff_euler, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with h
  · simp
  lift i to ℕ using by omega
  rw [Int.natAbs_natCast]
  cases i <;> simp [PowerSeries.coeff_derivative, mul_comm (PowerSeries.coeff _ f)]

variable [CharZero K] {S : Sys K (Fin k)}

theorem exists_frame (hS : S.Tame) : ∃ (H : Matrix (Fin k) (Fin k) K⸨X⸩) (e : Fin k → K), H.det ≠ 0 ∧
    ∀ i j, atInfty S.q * dx e (H i) j = ∑ l, atInfty (S.A i l) * H l j := by
  obtain ⟨H, e, h0, h⟩ := puiseux_iff.1 hS.2.2
  refine ⟨(ofPowerSeries ℤ K).mapMatrix H, fun j => e j, ?_, fun i j => ?_⟩
  · rwa [← RingHom.map_det, map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective]
  have hA (l) : (X * S.A i l).natDegree ≤ S.deg := natDegree_mul_le.trans (by have := S.natDegree_A_lt i l; rw [natDegree_X]; omega)
  have := congr_arg (ofPowerSeries ℤ K) (h i j)
  rw [map_mul, map_add, coe_euler] at this
  simp only [map_sum, map_mul, map_apply, Polynomial.coe_neg, map_neg, coe_reflect (hA _), coe_reflect S.natDegree_q_lt.le, neg_mul, mul_assoc,
    Finset.sum_neg_distrib, ← Finset.mul_sum, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply] at this
  have hX : (single 1 (-1) : K⸨X⸩) * atInfty X = -1 := by simp [atInfty, HahnSeries.single_mul_single]
  apply mul_left_cancel₀ (HahnSeries.single_ne_zero (a := (S.deg : ℤ)) (one_ne_zero (α := K)))
  simp only [localDerivative_apply, RingHom.mapMatrix_apply, map_apply]
  linear_combination single 1 (-1) * this - single (S.deg : ℤ) 1 * (∑ l, atInfty (S.A i l) * ofPowerSeries ℤ K (H l j)) * hX

def Chain (S : Sys K (Fin k)) (n : ℕ) (w : ℕ → Fin k → K[X]) : Prop :=
  ∀ i < n, ∀ j, S.q * w (i + 1) j = S.q * derivative (w i j) + ∑ l, w i l * S.A l j

theorem fuchs (hS : S.Tame) {w : ℕ → Fin k → K[X]} (hw : Chain S k w) (hW : (Matrix.of fun n : Fin k => w n).det ≠ 0)
    {a : Fin (k + 1) → K[X]} (rel : ∀ j, ∑ n, a n * w n j = 0) {d : ℕ} (hd : ∀ n, (a n).natDegree ≤ d) (n₀ : Fin (k + 1)) (hn : n₀.1 < k) :
    (a n₀).coeff d = 0 := by
  obtain ⟨H, e, h0, hH⟩ := exists_frame hS
  let z (n : ℕ) (j) := ∑ l, atInfty (w n l) * H l j
  have hz (n) (hn : n ≤ k) : (dx e)^[n] (z 0) = z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]; funext j
      have hq : atInfty S.q ≠ 0 := fun h => S.unit.ne_zero (by simpa [h] using (coeff_atInfty S.q 0).symm)
      apply mul_left_cancel₀ hq
      trans ∑ l, (atInfty S.q * atInfty (derivative (w n l)) * H l j + atInfty (w n l) * (atInfty S.q * dx e (H l) j))
      · simp only [localDerivative_apply, z, map_sum, euler_mul, atInfty_derivative, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [z, hH, Finset.mul_sum, ← mul_assoc, ← map_mul, hw n hn, map_add, map_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
  have hu : IsUnit (atInfty.mapMatrix (Matrix.of fun n : Fin k => w n) * H) := by
    rw [isUnit_iff_isUnit_det, det_mul, ← RingHom.map_det]
    exact (mul_ne_zero (fun h => hW (Polynomial.ext fun i => by
      simpa [h] using (coeff_atInfty (Matrix.of fun n : Fin k => w n).det (-i)).symm)) h0).isUnit
  induction n₀ using WellFoundedLT.induction with | _ n₀ ih
  by_contra ne
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2 hu fun n => if n.1 = n₀ then 1 else 0
  have hv (n) (hn : n < k) : (dx e)^[n] (z 0) ⬝ᵥ v = if n = n₀ then 1 else 0 := by rw [hz n hn.le]; exact congr_fun hv ⟨n, hn⟩
  have deep (n) : Deep (-d) (atInfty (a n)) := fun i hi => by
    rw [coeff_atInfty, coeff_eq_zero_of_natDegree_lt ((hd n).trans_lt (by omega)), ite_self]
  have := vanishes (e := e) (y := z 0) (v := v) (n₀ := n₀) deep ?_ (fun n h i hi => ?_) (by simpa [coeff_atInfty])
    (fun n h => by simp [hv n (by omega), h.ne]) n₀
  · simp [hv _ hn] at this
  · funext j
    simp only [Finset.sum_apply, hz _ (Fin.is_le _), Pi.smul_apply, smul_eq_mul]
    simp only [z, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, rel, map_zero, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  · obtain rfl | hi' := eq_or_ne i (-d)
    · simpa [coeff_atInfty] using ih n h (lt_trans h hn)
    · exact deep n i (by omega)

end PCurvatureTheory.Diag.Scalar
