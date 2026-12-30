import PCurvature.KatzTheorems.Reduction
import PCurvature.Statement.Curvature
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace PCurvatureTheory.Katz
open Polynomial Filter
open HahnSeries (single)
open scoped LaurentSeries PowerSeries
variable {K ι : Type*} [Field K] {q a : K[X]} {A : Matrix ι ι K[X]} (ε : ℤˣ)

def subst : K[X] →+* K⸨X⸩ := eval₂RingHom HahnSeries.C (single (ε : ℤ) 1)

theorem subst_C (c : K) : subst ε (C c) = single 0 c := eval₂_C ..

theorem subst_X : subst ε (X : K[X]) = single (ε : ℤ) 1 := eval₂_X ..

theorem subst_one (a : K[X]) : subst 1 a = HahnSeries.ofPowerSeries ℤ K a :=
  RingHom.congr_fun (g := (HahnSeries.ofPowerSeries ℤ K).comp coeToPowerSeries.ringHom)
    (ringHom_ext (by simp [subst_C]) (by simp [subst_X])) a

theorem subst_reflect {d : ℕ} (h : a.natDegree ≤ d) : subst 1 (reflect d a) * subst (-1) X ^ d = subst (-1) a := by
  let _ : Invertible (single (-1) 1 : K⸨X⸩) := ⟨single 1 1, by simp, by simp⟩
  rw [subst_X]
  have := eval₂_reflect_mul_pow HahnSeries.C (single (-1) 1 : K⸨X⸩) d a h
  rw [invOf_eq_right_inv (b := single 1 1) (by simp)] at this
  simpa only [subst, coe_eval₂RingHom, Units.val_neg, Units.val_one] using this

theorem subst_ne_zero (h : a ≠ 0) : subst ε a ≠ 0 := by
  have h1 {a : K[X]} (h : a ≠ 0) : subst 1 a ≠ 0 := by
    rwa [subst_one, map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective, Ne, coe_eq_zero_iff]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact h1 h
  rw [← subst_reflect le_rfl]
  exact mul_ne_zero (h1 (by simpa)) (by simp [subst_X])

theorem euler_subst (a : K[X]) : euler (subst ε a) = ((ε : ℤ) : K⸨X⸩) * subst ε X * subst ε (derivative a) := by
  induction a using Polynomial.induction_on with
  | C c => simp [subst_C, euler_single]
  | add a b h h' => simp only [map_add, h, h', mul_add]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, euler_mul, h, derivative_mul (g := X)]
    simp only [map_add, map_mul, subst_X, euler_single, derivative_X, mul_one]; ring

theorem subst_mem_global [CharZero K] (h : ∀ k, IsAlgebraic ℤ (a.coeff k)) : subst ε a ∈ global K := by
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (single_mem_global (h k) 0) (pow_mem (single_mem_global isAlgebraic_one _) _)

def factor (q : K[X]) : K⸨X⸩ := ((ε : ℤ) : K⸨X⸩) * subst ε X / subst ε q

def conn (q : K[X]) (A : Matrix ι ι K[X]) : Matrix ι ι K⸨X⸩ := A.map fun a => factor ε q * subst ε a

def ratio (u : K[X]) (B : Matrix ι ι K[X]) : Matrix ι ι K⸨X⸩ := B.map fun a => subst 1 a / subst 1 u

theorem ratio_zero : ratio q (A.map (X * ·)) = conn 1 q A := Matrix.ext fun i j => by
  simp [ratio, conn, factor, mul_div_right_comm]

theorem ratio_infty {d : ℕ} (hq : q.natDegree < d) (hA : ∀ i j, (A i j).natDegree < d) :
    ratio (reflect d q) (A.map fun a => -reflect d (X * a)) = conn (-1) q A := Matrix.ext fun i j => by
  have h := subst_reflect (a := X * A i j) (d := d) (natDegree_mul_le.trans (by have := hA i j; rw [natDegree_X]; omega))
  simp only [ratio, conn, factor, Matrix.map_apply]
  rw [← mul_div_mul_right _ _ (pow_ne_zero d (subst_ne_zero (-1) X_ne_zero)), map_neg, neg_mul, h, subst_reflect hq.le, map_mul]
  push_cast; ring

def falling (n : ℕ) : ℤ[X] := ∏ i ∈ Finset.range n, (X - C (i * ε : ℤ))

theorem monic_falling (n : ℕ) : (falling ε n).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem falling_dvd {p : ℕ} [CharP K p] (hp : p.Prime) : (falling ε p).map (Int.castRingHom K) ∣ X ^ p - X := by
  have := Fact.mk hp
  simp only [falling, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_dvd_of_coprime (fun i hi j hj h => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun e => h ?_).isUnit) fun i _ => ?_
  · rw [map_mul, map_mul, (ε.isUnit.map _).mul_left_inj, map_natCast, map_natCast] at e
    exact CharP.natCast_injOn_Iio K p (by simpa using hi) (by simpa using hj) e
  · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact map_intCast (frobenius K p) _

variable [Fintype ι] [DecidableEq ι]

theorem aeval_falling (hq : q ≠ 0) (n : ℕ) (i : ι) :
    aeval (nabla (conn ε q A)) (falling ε n) (Pi.single i 1) = factor ε q ^ n • fun j => subst ε (higher q A n i j) := by
  have h0 : factor ε q * subst ε q = ((ε : ℤ) : K⸨X⸩) * subst ε X := div_mul_cancel₀ _ (subst_ne_zero ε hq)
  have h1 : euler (factor ε q) = (((ε : ℤ) : K⸨X⸩) - factor ε q * subst ε (derivative q)) * factor ε q := by
    have h := congrArg euler h0
    rw [← zsmul_eq_mul, map_zsmul] at h
    simp only [euler_mul, euler_subst, ← h0, derivative_X, map_one, zsmul_eq_mul] at h
    exact mul_right_cancel₀ (subst_ne_zero ε hq) (by linear_combination h)
  have h2 (n : ℕ) : euler (factor ε q ^ n) = n * (((ε : ℤ) : K⸨X⸩) - factor ε q * subst ε (derivative q)) * factor ε q ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, euler_mul, ih, h1]; push_cast; ring
  induction n with
  | zero => funext j; simp [falling, higher, Matrix.one_apply, Pi.single_apply, eq_comm]
  | succ n ih =>
    rw [falling, Finset.prod_range_succ_comm, map_mul, Module.End.mul_apply, ← falling, ih, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      nabla_smul, eq_intCast, Module.End.intCast_apply]
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    simp only [smul_eq_mul, zsmul_eq_mul, nabla_apply, h2, euler_subst, ← h0, conn, higher, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, map_add, map_sub, map_mul, map_sum, map_natCast]
    rw [Finset.sum_congr rfl fun _ _ => mul_left_comm .., ← Finset.mul_sum]
    push_cast; ring

def Arith (q : K[X]) (A : Matrix ι ι K[X]) : Prop := ∀ k, IsAlgebraic ℤ (q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((A i j).coeff k)

def Vanishes (v : ValuationSubring K) (q : K[X]) (A : Matrix ι ι K[X]) (n : ℕ) : Prop := ∀ i j k, v.valuation ((higher q A n i j).coeff k) < 1

variable [CharZero K]

theorem factor_mem_global (h : ∀ k, IsAlgebraic ℤ (q.coeff k)) : factor ε q ∈ global K :=
  div_mem (mul_mem (intCast_mem _ _) (by rw [subst_X]; exact single_mem_global isAlgebraic_one _)) (subst_mem_global ε h)

omit [Fintype ι] [DecidableEq ι] in
theorem Arith.conn (h : Arith q A) (i j : ι) : conn ε q A i j ∈ global K :=
  mul_mem (factor_mem_global ε fun k => (h k).1) (subst_mem_global ε fun k => (h k).2 i j)

omit [Fintype ι] in
theorem row_mem_global (i j : ι) : (Pi.single i 1 : ι → K⸨X⸩) j ∈ global K := by
  by_cases h : j = i <;> simp [h]

theorem Arith.falling (h : Arith q A) (hq : q ≠ 0) (i : ι) : ∀ᶠ v in large K, ∀ n, Vanishes v q A n →
    ∀ j k, v.valuation ((aeval (nabla (Katz.conn ε q A)) (falling ε n) (Pi.single i 1) j).coeff k) < 1 := by
  filter_upwards [(factor_mem_global ε fun k => (h k).1).2] with v hv n hn j k
  rw [aeval_falling ε hq, Pi.smul_apply, smul_eq_mul, subst, coe_eval₂RingHom, eval₂_eq_sum_range, Finset.mul_sum, HahnSeries.coeff_sum]
  refine v.valuation.map_sum_lt one_ne_zero fun l _ => ?_
  rw [mul_left_comm, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, map_mul]
  exact (mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2
    (mul_mem (pow_mem hv n) (pow_mem (single_mem_over (one_mem _) ε) l) k))).trans_lt (hn i j l)

theorem Arith.stable (h : Arith q A) (hq : q ≠ 0) (hv : ∃ᶠ v in large K, ∃ n, Vanishes v q A n) (i : ι) :
    ∃ m, Pi.single i 1 ∈ stable (Katz.conn ε q A) m :=
  stable_of_nilpotent (h.conn ε) (row_mem_global i) <| (hv.and_eventually (h.falling ε hq i)).mono
    fun _ ⟨⟨n, hn⟩, h⟩ => ⟨_, monic_falling ε n, h n hn⟩

end PCurvatureTheory.Katz
