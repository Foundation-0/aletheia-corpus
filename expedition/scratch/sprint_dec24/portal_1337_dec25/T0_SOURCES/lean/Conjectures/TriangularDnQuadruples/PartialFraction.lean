import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Partial fractions with three poles

For three distinct real points `a 0, a 1, a 2` and multiplicities `m l ≥ 1` this file proves the
partial fraction decomposition of `1 / ∏ (z - a l) ^ (m l)` and turns it into the generating
function identity
`(∑_N V_N u^N) * ∏ (1 - a l u) ^ (m l) = u ^ (D - 1)`, `D = ∑ m l`,
for the "residue sums" `V_N` used in the Padé construction (`Rickert.lean`).
-/

namespace TriangularDnQuadruples

open Polynomial Finset

noncomputable section

/-- The explicit power series inverse of `(c + X) ^ m`. -/
def invPow (c : ℝ) (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ((n + m - 1).choose n : ℝ) * (-c⁻¹) ^ n * c⁻¹ ^ m

theorem invPow_mul (c : ℝ) (hc : c ≠ 0) (m : ℕ) :
    invPow c m * (PowerSeries.C c + PowerSeries.X) ^ m = 1 := by
  rcases m with _ | d
  · ext n
    rcases n with _ | n <;> simp [invPow, PowerSeries.coeff_one]
  · have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := ℝ) (d := d)
    have h2 := congrArg (PowerSeries.rescale (-c⁻¹)) h
    rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X,
      PowerSeries.rescale_mk] at h2
    have e1 : (PowerSeries.C c + PowerSeries.X : PowerSeries ℝ) =
        PowerSeries.C c * (1 - PowerSeries.C (-c⁻¹) * PowerSeries.X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]
      simp [hc]
    have e2 : invPow c (d + 1) = PowerSeries.C (c⁻¹ ^ (d + 1)) *
        PowerSeries.mk fun n => (-c⁻¹) ^ n * ((d + n).choose d : ℝ) := by
      ext n
      simp only [invPow, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
      rw [show n + (d + 1) - 1 = d + n by omega, Nat.choose_symm_add]
      ring
    rw [e1, e2, mul_pow, ← map_pow]
    calc PowerSeries.C (c⁻¹ ^ (d + 1)) * (PowerSeries.mk fun n => (-c⁻¹) ^ n *
          ((d + n).choose d : ℝ)) * (PowerSeries.C (c ^ (d + 1)) *
          (1 - PowerSeries.C (-c⁻¹) * PowerSeries.X) ^ (d + 1))
        = PowerSeries.C (c⁻¹ ^ (d + 1) * c ^ (d + 1)) * ((PowerSeries.mk fun n => (-c⁻¹) ^ n *
          ((d + n).choose d : ℝ)) * (1 - PowerSeries.C (-c⁻¹) * PowerSeries.X) ^ (d + 1)) := by
          rw [map_mul]; ring
      _ = 1 := by rw [h2, ← mul_pow, inv_mul_cancel₀ hc]; simp

variable (a : Fin 3 → ℝ) (m : Fin 3 → ℕ)

/-- `∏_{l' ≠ l} (X + (a l - a l')) ^ (m l')`: the cofactor of the pole `a l`, shifted to `0`. -/
def hsh (l : Fin 3) : ℝ[X] := ∏ l' ∈ univ.erase l, (X + C (a l - a l')) ^ (m l')

/-- The power series inverse of `hsh l`. -/
def gser (l : Fin 3) : PowerSeries ℝ := ∏ l' ∈ univ.erase l, invPow (a l - a l') (m l')

/-- Its coefficients. -/
def gco (l : Fin 3) (s : ℕ) : ℝ := PowerSeries.coeff s (gser a m l)

theorem gser_mul_hsh (ha : Function.Injective a) (l : Fin 3) :
    gser a m l * (hsh a m l : PowerSeries ℝ) = 1 := by
  unfold gser hsh
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, ← prod_mul_distrib]
  apply prod_eq_one
  intro l' hl'
  have hne : a l - a l' ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_mem_erase hl') (ha h).symm)
  simp only [map_pow, map_add, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
    Polynomial.coe_C]
  rw [add_comm PowerSeries.X]
  exact invPow_mul _ hne _

/-- `T_l(z) = ∑_{s < m l} g_{l,s} (z - a l) ^ s`. -/
def Tpol (l : Fin 3) : ℝ[X] := ∑ s ∈ range (m l), C (gco a m l s) * (X - C (a l)) ^ s

/-- `H_l(z) = ∏_{l' ≠ l} (z - a l') ^ (m l')`. -/
def Hpol (l : Fin 3) : ℝ[X] := ∏ l' ∈ univ.erase l, (X - C (a l')) ^ (m l')

/-- The full denominator `∏ (z - a l) ^ (m l)`. -/
def Den : ℝ[X] := ∏ l, (X - C (a l)) ^ (m l)

theorem taylor_Tpol (l : Fin 3) :
    taylor (a l) (Tpol a m l) = PowerSeries.trunc (m l) (gser a m l) := by
  ext d
  simp only [Tpol, map_sum, taylor_mul, taylor_C, taylor_pow, map_sub, taylor_X, add_sub_cancel_right,
    finsetSum_coeff, coeff_C_mul_X_pow, PowerSeries.coeff_trunc, gco]
  rw [sum_ite_eq]
  simp [mem_range]

theorem taylor_Hpol (l : Fin 3) : taylor (a l) (Hpol a m l) = hsh a m l := by
  unfold Hpol hsh
  rw [show taylor (a l) (∏ l' ∈ univ.erase l, (X - C (a l')) ^ m l') =
    ∏ l' ∈ univ.erase l, taylor (a l) ((X - C (a l')) ^ m l') from
    map_prod (taylorAlgHom (a l) : ℝ[X] →ₐ[ℝ] ℝ[X]) _ _]
  refine prod_congr rfl fun l' _ => ?_
  rw [taylor_pow, map_sub, taylor_X, taylor_C, add_sub_assoc, ← C_sub]

theorem X_pow_dvd_trunc_mul_sub (n : ℕ) (G : PowerSeries ℝ) (h : ℝ[X])
    (hG : G * (h : PowerSeries ℝ) = 1) : X ^ n ∣ PowerSeries.trunc n G * h - 1 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  have e := congrArg (PowerSeries.coeff d) hG
  rw [PowerSeries.coeff_mul] at e
  rw [coeff_sub, coeff_mul, coeff_one, ← PowerSeries.coeff_one, ← e]
  rw [sub_eq_zero]
  refine sum_congr rfl fun x hx => ?_
  have hx1 : x.1 < n := by have := mem_antidiagonal.mp hx; omega
  rw [PowerSeries.coeff_trunc, ite_eq_left hx1, Polynomial.coeff_coe]

theorem dvd_of_taylor_dvd (r : ℝ) (n : ℕ) (f : ℝ[X]) (h : X ^ n ∣ taylor r f) :
    (X - C r) ^ n ∣ f := by
  obtain ⟨q, hq⟩ := h
  refine ⟨taylor (-r) q, ?_⟩
  have := congrArg (taylor (-r)) hq
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X] at this
  rw [this, C_neg, ← sub_eq_add_neg]

theorem pole_dvd (ha : Function.Injective a) (l : Fin 3) :
    (X - C (a l)) ^ (m l) ∣ Tpol a m l * Hpol a m l - 1 := by
  apply dvd_of_taylor_dvd
  rw [map_sub, taylor_mul, taylor_Tpol, taylor_Hpol, taylor_one, C_1]
  exact X_pow_dvd_trunc_mul_sub _ _ _ (gser_mul_hsh a m ha l)

theorem natDegree_Tpol (l : Fin 3) : (Tpol a m l).natDegree ≤ m l - 1 := by
  unfold Tpol
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_pow_le).trans ?_
  rw [natDegree_X_sub_C, mul_one]
  have := mem_range.mp hs
  omega

theorem natDegree_Hpol (l : Fin 3) : (Hpol a m l).natDegree ≤ ∑ l' ∈ univ.erase l, m l' := by
  unfold Hpol
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun l' _ => ?_)
  refine (natDegree_pow_le).trans ?_
  rw [natDegree_X_sub_C, mul_one]

theorem sum_erase_add_m (l : Fin 3) : ∑ l' ∈ univ.erase l, m l' + m l = ∑ l', m l' :=
  Finset.sum_erase_add _ _ (mem_univ l)

theorem natDegree_Den : (Den a m).natDegree = ∑ l, m l := by
  unfold Den
  rw [natDegree_prod_of_monic _ _ (fun l _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]

/-- **Partial fractions**: `∑_l T_l H_l = 1`. -/
theorem partial_fraction (ha : Function.Injective a) (hm : ∀ l, 1 ≤ m l) :
    ∑ l, Tpol a m l * Hpol a m l = 1 := by
  rw [← sub_eq_zero]
  apply eq_zero_of_dvd_of_natDegree_lt (p := Den a m)
  · unfold Den
    apply prod_dvd_of_coprime
    · intro l _ l' _ hll'
      exact ((pairwise_coprime_X_sub_C ha) hll').pow
    · intro l _
      rw [← Finset.sum_erase_add _ _ (mem_univ l),
        show ∀ A B : ℝ[X], A + B - 1 = (B - 1) + A from fun A B => by ring]
      refine dvd_add (pole_dvd a m ha l) (dvd_sum fun l' hl' => ?_)
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_prod_of_mem _ (mem_erase.mpr ⟨fun h => (ne_of_mem_erase hl') h.symm, mem_univ _⟩)
  · rw [natDegree_Den]
    have hD : 1 ≤ ∑ l, m l := (hm 0).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0))
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_one, max_eq_left (Nat.zero_le _)]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := ∑ l, m l - 1) fun l _ => ?_)
      (by omega)
    refine (natDegree_mul_le).trans ?_
    have h1 := natDegree_Tpol a m l
    have h2 := natDegree_Hpol a m l
    have h3 := sum_erase_add_m m l
    have := hm l
    omega

/-- The reversed partial fraction polynomial `u ^ (D - 1) ∑ T_l(1/u) H_l(1/u)`. -/
def Qpol : ℝ[X] := ∑ l, ∑ s ∈ range (m l), C (gco a m l s) * X ^ (m l - 1 - s) *
  (1 - C (a l) * X) ^ s * ∏ l' ∈ univ.erase l, (1 - C (a l') * X) ^ (m l')

theorem Qpol_eq (ha : Function.Injective a) (hm : ∀ l, 1 ≤ m l) :
    Qpol a m = X ^ (∑ l, m l - 1) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := {u : ℝ | u ≠ 0})
  · intro u hu
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hP := congrArg (eval u⁻¹) (partial_fraction a m ha hm)
    rw [eval_one, eval_finsetSum] at hP
    rw [eval_pow, eval_X, ← mul_one (u ^ _), ← hP, mul_sum]
    unfold Qpol
    rw [eval_finsetSum]
    refine sum_congr rfl fun l _ => ?_
    have hD : ∑ l, m l - 1 = (m l - 1) + ∑ l' ∈ univ.erase l, m l' := by
      have := sum_erase_add_m m l; have := hm l; omega
    rw [hD, pow_add, Tpol, Hpol]
    simp only [eval_finsetSum, eval_prod, eval_mul]
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hs' : s ≤ m l - 1 := by have := mem_range.mp hs; omega
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    have e1 : u ^ (m l - 1) = u ^ (m l - 1 - s) * u ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hs']
    rw [e1, ← prod_pow_eq_pow_sum]
    symm
    have e2 : ∀ (b : ℝ) (e : ℕ), u ^ e * (u⁻¹ - b) ^ e = (1 - b * u) ^ e := by
      intro b e; rw [← mul_pow]; congr 1; field_simp
    calc u ^ (m l - 1 - s) * u ^ s * (∏ l' ∈ univ.erase l, u ^ m l') *
          (gco a m l s * (u⁻¹ - a l) ^ s * ∏ l' ∈ univ.erase l, (u⁻¹ - a l') ^ m l')
        = gco a m l s * u ^ (m l - 1 - s) * (u ^ s * (u⁻¹ - a l) ^ s) *
          ∏ l' ∈ univ.erase l, (u ^ m l' * (u⁻¹ - a l') ^ m l') := by
          rw [prod_mul_distrib]; ring
      _ = _ := by
          rw [e2]; congr 1
          exact prod_congr rfl fun l' _ => e2 _ _
  · exact Set.infinite_of_finite_compl (by simp)

/-- The series of `(1 - a X) ^ (-(t+1))`. -/
def Wser (b : ℝ) (t : ℕ) : PowerSeries ℝ := PowerSeries.mk fun N => ((N + t).choose t : ℝ) * b ^ N

theorem Wser_mul (b : ℝ) (t : ℕ) :
    Wser b t * (1 - PowerSeries.C b * PowerSeries.X) ^ (t + 1) = 1 := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := ℝ) (d := t)
  have h2 := congrArg (PowerSeries.rescale b) h
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_mk] at h2
  have e : Wser b t = PowerSeries.mk fun n => b ^ n * ((t + n).choose t : ℝ) := by
    ext N; simp [Wser, add_comm, mul_comm]
  rw [e]; exact h2

/-- The residue sums `V_N = ∑_l ∑_{t < m l} binom(N,t) a_l^(N-t) g_{l, m l - 1 - t}`. -/
def Vco (N : ℕ) : ℝ :=
  ∑ l, ∑ t ∈ range (m l), (N.choose t : ℝ) * a l ^ (N - t) * gco a m l (m l - 1 - t)

/-- The reversed denominator `∏ (1 - a l X) ^ (m l)`. -/
def Dcheck : PowerSeries ℝ := ∏ l, (1 - PowerSeries.C (a l) * PowerSeries.X) ^ (m l)

theorem coeff_X_pow_mul_Wser (b : ℝ) (t N : ℕ) :
    PowerSeries.coeff N (PowerSeries.X ^ t * Wser b t) = (N.choose t : ℝ) * b ^ (N - t) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · simp [Wser, Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **Generating function of the residue sums**: `(∑ V_N X^N) * Ď = X ^ (D - 1)`. -/
theorem Vco_gen (ha : Function.Injective a) (hm : ∀ l, 1 ≤ m l) :
    PowerSeries.mk (Vco a m) * Dcheck a m = PowerSeries.X ^ (∑ l, m l - 1) := by
  have h1 : PowerSeries.mk (Vco a m) = ∑ l, ∑ t ∈ range (m l),
      PowerSeries.C (gco a m l (m l - 1 - t)) * (PowerSeries.X ^ t * Wser (a l) t) := by
    ext N
    simp only [Vco, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul, coeff_X_pow_mul_Wser]
    refine sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
  have h2 : ∀ l, ∀ t ∈ range (m l), PowerSeries.X ^ t * Wser (a l) t * Dcheck a m =
      PowerSeries.X ^ t * (1 - PowerSeries.C (a l) * PowerSeries.X) ^ (m l - 1 - t) *
        ∏ l' ∈ univ.erase l, (1 - PowerSeries.C (a l') * PowerSeries.X) ^ (m l') := by
    intro l t ht
    have ht' : m l = (t + 1) + (m l - 1 - t) := by have := mem_range.mp ht; omega
    unfold Dcheck
    rw [← Finset.mul_prod_erase _ _ (mem_univ l)]
    conv_lhs => rw [ht', pow_add]
    calc PowerSeries.X ^ t * Wser (a l) t * ((1 - PowerSeries.C (a l) * PowerSeries.X) ^ (t + 1) *
          (1 - PowerSeries.C (a l) * PowerSeries.X) ^ (m l - 1 - t) *
          ∏ l' ∈ univ.erase l, (1 - PowerSeries.C (a l') * PowerSeries.X) ^ m l')
        = PowerSeries.X ^ t * (Wser (a l) t * (1 - PowerSeries.C (a l) * PowerSeries.X) ^ (t + 1)) *
          (1 - PowerSeries.C (a l) * PowerSeries.X) ^ (m l - 1 - t) *
          ∏ l' ∈ univ.erase l, (1 - PowerSeries.C (a l') * PowerSeries.X) ^ m l' := by ring
      _ = _ := by rw [Wser_mul, mul_one]
  have h3 : (Polynomial.coeToPowerSeries.ringHom (Qpol a m) : PowerSeries ℝ) =
      PowerSeries.X ^ (∑ l, m l - 1) := by
    rw [Qpol_eq a m ha hm, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  simp only [Qpol, map_sum, map_mul, map_pow, map_prod, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at h3
  rw [← h3, h1, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul, ← Finset.sum_range_reflect _ (m l)]
  refine sum_congr rfl fun t ht => ?_
  have ht2 : m l - 1 - t ∈ range (m l) := mem_range.mpr (by have := mem_range.mp ht; omega)
  rw [mul_assoc, h2 l _ ht2]
  have ht' : m l - 1 - (m l - 1 - t) = t := by have := mem_range.mp ht; omega
  rw [ht']
  ring

end

end TriangularDnQuadruples
