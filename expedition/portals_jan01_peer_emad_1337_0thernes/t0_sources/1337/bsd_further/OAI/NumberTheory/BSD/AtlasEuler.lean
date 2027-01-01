/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! Identify the Atlas coefficients with the formal Euler product prime power by prime power. -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Classic.Atlas

open Filter PowerSeries ArithmeticFunction

variable (A : Atlas)

private lemma mk_pp (p : Nat.Primes) :
    PowerSeries.mk (A.pp p) = (A.poly p : PowerSeries ℤ).invOfUnit 1 := by
  simp only [poly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_pow]
  apply left_inv_eq_right_inv _ (mul_invOfUnit _ _ (by simp))
  rw [mul_add, mul_sub, mul_one, sq]
  simp only [← mul_assoc]
  ext (_ | _ | n)
  all_goals simp only [map_add, map_sub, PowerSeries.coeff_one, coeff_succ_mul_X, coeff_zero_mul_X,
    coeff_mul_C, coeff_mk]
  · simp
  · simp
  · rw [Atlas.pp, ite_eq_right (by omega)]
    ring

private lemma euler_pp (p : Nat.Primes) (k : ℕ) :
    (eulerProduct fun q : Nat.Primes => ofPowerSeries q (PowerSeries.mk (A.pp q))) (p.val ^ k) =
      A.pp p k := by
  let c := fun q => PowerSeries.mk (A.pp q)
  let f := fun q : Nat.Primes => ofPowerSeries q (c q)
  have cc (q) : (c q).constantCoeff = 1 := by simp [c]
  have peel {q : Nat.Primes} (hne : q ≠ p) (g : ArithmeticFunction ℤ) :
      (f q * g) (p.val ^ k) = g (p.val ^ k) := by
    conv_rhs => rw [← one_mul g]
    rw [mul_apply, mul_apply]
    refine Finset.sum_congr rfl ?_
    rintro ⟨m, n⟩ h
    have dv : m ∣ p.val^k := ⟨n, (Nat.mem_divisorsAntidiagonal.mp h).1.symm⟩
    dsimp
    congr 1
    by_cases hm : m = 1
    · simp [f, hm, cc]
    unfold f
    rw [one_apply_ne hm, ofPowerSeries_apply q.prop.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨j, rfl⟩
      have dq := q.prop.dvd_of_dvd_pow
        ((dvd_pow_self q.val (show j ≠ 0 by rintro rfl; simp at hm)).trans dv)
      exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp dq))
  have : Northcott (fun q : Nat.Primes => q.val) :=
    ⟨fun b => (Set.finite_Iic b).preimage (Subtype.val_injective.injOn)⟩
  have H := tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes => q.val) c cc (p.val ^ k)
  obtain ⟨s, hs, hp⟩ := (H.and (eventually_finset_mem_atTop p)).exists
  refine hs.symm.trans ?_
  change (∏ q ∈ s, f q) _ = _
  rw [← Finset.prod_erase_mul _ _ hp]
  -- Away from p, each factor acts trivially at p^k against any right factor.
  -- This property is closed under products by associativity.
  have away := Finset.prod_induction (s := s.erase p) f
    (fun a => ∀ g : ArithmeticFunction ℤ, (a * g) (p.val ^ k) = g (p.val ^ k))
    (fun a b ha hb g => by rw [mul_assoc, ha, hb])
    (fun g => by rw [one_mul])
    (fun q hq => peel (Finset.mem_erase.mp hq).1)
  rw [away]
  exact (ofPowerSeries_apply_pow p.prop.one_lt ..).trans (coeff_mk ..)

public theorem coeff_euler {ι : Type*} (e : ι ≃ Nat.Primes)
    : (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ)
      = eulerProduct fun i => ofPowerSeries (e i) ((A.poly (e i) : PowerSeries ℤ).invOfUnit 1) := by
  let : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  simp_rw [← A.mk_pp]
  refine Eq.trans ?_
    (e.tprod_eq (fun q : Nat.Primes => ofPowerSeries q (PowerSeries.mk (A.pp q)))).symm
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ⟨A.coeff_one, fun h => A.coeff_mul h⟩ _
    (isMultiplicative_eulerProduct _ fun q =>
      isMultiplicative_ofPowerSeries_of_isPrimePow _ q.prop.isPrimePow _ (by simp))).mpr
  intro p i hp
  exact (A.coeff_pp ⟨p, hp⟩ i).trans (A.euler_pp ⟨p, hp⟩ i).symm

end OAI.NumberTheory.RankCircuits.XL.Classic.Atlas
