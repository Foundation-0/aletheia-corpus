import PCurvature.Basic.BaseChange
import PCurvature.Basic.Operations
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section
namespace PCurvatureTheory.Den
open Polynomial Matrix
open scoped PowerSeries
variable {K ι κ : Type*} [Field K]

theorem int_nat (n : ℕ) : IsIntegral ℤ (n : K) := natCast_mem (integralClosure ℤ K) n

theorem int_dvd {a b : ℕ} {x : K} (h : IsIntegral ℤ (a * x)) (hd : a ∣ b) : IsIntegral ℤ (b * x) := by
  obtain ⟨c, rfl⟩ := hd
  convert (int_nat c).mul h using 1
  push_cast; ring

theorem int_mul {a b c : ℕ} {x y : K} (hx : IsIntegral ℤ (a * x)) (hy : IsIntegral ℤ (b * y)) (hd : a * b ∣ c) :
    IsIntegral ℤ (c * (x * y)) := by
  refine int_dvd ?_ hd
  convert hx.mul hy using 1
  push_cast; ring

theorem int_sum {μ : Type*} {s : Finset μ} {c : K} {f : μ → K} (h : ∀ i ∈ s, IsIntegral ℤ (c * f i)) :
    IsIntegral ℤ (c * ∑ i ∈ s, f i) := by
  rw [Finset.mul_sum]; exact .sum _ h

theorem exists_int {x : K} (h : IsAlgebraic ℤ x) : ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ (M * x) := by
  obtain ⟨a, ha, h⟩ := h.exists_integral_multiple
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · exact ⟨n, by omega, by simpa using h⟩
  · exact ⟨n, by omega, by simpa using h.neg⟩

theorem int_iff {x : K} : IsIntegral ℤ x ↔ ∀ V : ValuationSubring K, x ∈ V := by
  constructor
  · intro h V
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := V))
    exact y.2
  · intro h
    by_contra hx
    have : IsIntegrallyClosedIn (integralClosure ℤ K).toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ K) K)
    obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ K).toSubring) hx
    exact hV (h V)

theorem exists_prime (V : ValuationSubring K) : ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ¬ p ∣ n → ∀ x : K, n * x ∈ V → x ∈ V := by
  suffices ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ¬ p ∣ n → (n : IsLocalRing.ResidueField V) ≠ 0 by
    obtain ⟨p, hp, h⟩ := this
    refine ⟨p, hp, fun n hn x hx => ?_⟩
    obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit (n : V)).1 (by simpa using h n hn)).exists_left_inv
    have : (u : K) * n = 1 := by simpa using congrArg V.subtype hu
    simpa [← mul_assoc, this] using mul_mem u.2 hx
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField V) (ringChar (IsLocalRing.ResidueField V)) with h | h
  · exact ⟨_, h, fun n hn => by rwa [Ne, ringChar.spec]⟩
  · exact ⟨2, Nat.prime_two, fun n hn => by rw [Ne, ringChar.spec, h]; omega⟩

theorem int_taylor {P : K[X]} {n N : ℕ} {a c : K} (hP : P.natDegree ≤ n) (ha : IsIntegral ℤ (N * a))
    (h : ∀ k, IsIntegral ℤ (c * P.coeff k)) (k : ℕ) : IsIntegral ℤ (N ^ n * c * (taylor a P).coeff k) := by
  rw [taylor_coeff, eval_eq_sum_range' (n := n + 1) (by have := natDegree_hasseDeriv_le P k; omega)]
  refine int_sum fun i hi => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  convert (((int_nat ((i + k).choose k)).mul (h (i + k))).mul (ha.pow i)).mul ((int_nat N).pow e) using 1
  rw [hasseDeriv_coeff]; ring

variable (K) in
def alg : Subring K[X] where
  carrier := {f | ∀ k, f.coeff k ∈ Subalgebra.algebraicClosure ℤ K}
  zero_mem' k := by simp
  one_mem' k := by rw [coeff_one]; split_ifs <;> simp
  add_mem' hf hg k := by rw [coeff_add]; exact add_mem (hf k) (hg k)
  neg_mem' hf k := by rw [coeff_neg]; exact neg_mem (hf k)
  mul_mem' hf hg k := by rw [coeff_mul]; exact sum_mem fun i _ => mul_mem (hf _) (hg _)

theorem exists_int_poly {f : K[X]} (h : f ∈ alg K) : ∃ M : ℕ, 0 < M ∧ ∀ k, IsIntegral ℤ (M * f.coeff k) := by
  choose M h0 hM using fun k => exists_int (h k)
  refine ⟨∏ k ∈ f.support, M k, Finset.prod_pos fun k _ => h0 k, fun k => ?_⟩
  by_cases hk : f.coeff k = 0
  · simpa [hk] using isIntegral_zero
  · exact int_dvd (hM k) (Finset.dvd_prod_of_mem _ (mem_support_iff.2 hk))

theorem X_mem : X ∈ alg K := fun k => by rw [coeff_X]; split_ifs <;> simp

theorem comp_mem {f g : K[X]} (hf : f ∈ alg K) (hg : g ∈ alg K) : f.comp g ∈ alg K := by
  rw [comp_eq_sum_left]
  refine sum_mem fun n _ => mul_mem (fun k => ?_) (pow_mem hg _)
  rw [coeff_C]; split_ifs
  exacts [hf n, zero_mem _]

variable {S : Sys K ι} {T : Sys K κ}

theorem arith_iff : S.Arithmetic ↔ S.q ∈ alg K ∧ ∀ i j, S.A i j ∈ alg K :=
  ⟨fun h => ⟨fun k => (h k).1, fun i j k => (h k).2 i j⟩, fun h k => ⟨h.1 k, fun i j => h.2 i j k⟩⟩

theorem arith_sum (h : S.Arithmetic) (hT : T.Arithmetic) : (S.sum T).Arithmetic := by
  rw [arith_iff] at *
  refine ⟨mul_mem h.1 hT.1, ?_⟩
  rintro (i | i) (j | j)
  exacts [mul_mem hT.1 (h.2 i j), zero_mem (alg K), zero_mem (alg K), mul_mem h.1 (hT.2 i j)]

theorem arith_dual (h : S.Arithmetic) : S.dual.Arithmetic := by
  rw [arith_iff] at *
  exact ⟨h.1, fun i j => neg_mem (h.2 j i)⟩

theorem arith_shift (h : S.Arithmetic) {a : K} (ha : IsAlgebraic ℤ a) (hq) : (S.shift a hq).Arithmetic := by
  rw [arith_iff] at *
  have : X + C a ∈ alg K := add_mem X_mem fun k => by rw [coeff_C]; split_ifs; exacts [ha, zero_mem _]
  exact ⟨comp_mem h.1 this, fun i j => comp_mem (h.2 i j) this⟩

theorem arith_expand (h : S.Arithmetic) (n hn) : (S.expand n hn).Arithmetic := by
  rw [arith_iff] at *
  have := pow_mem (X_mem (K := K))
  exact ⟨comp_mem h.1 (this n), fun i j => mul_mem (mul_mem (natCast_mem _ n) (this _)) (comp_mem (h.2 i j) (this n))⟩

variable [DecidableEq ι] [DecidableEq κ]

theorem arith_tensor (h : S.Arithmetic) (hT : T.Arithmetic) : (S.tensor T).Arithmetic := by
  rw [arith_iff] at *
  refine ⟨mul_mem h.1 hT.1, fun i j => add_mem (mul_mem (mul_mem hT.1 (h.2 _ _)) ?_) (mul_mem ?_ (mul_mem h.1 (hT.2 _ _)))⟩ <;>
    rw [Matrix.one_apply] <;> split_ifs <;> simp

variable [Fintype ι] [Fintype κ]

theorem det_adjugate_mem {R : Type*} [CommRing R] {B : Subring R} {Y : Matrix ι ι R} (h : ∀ i j, Y i j ∈ B) :
    Y.det ∈ B ∧ ∀ i j, Y.adjugate i j ∈ B := by
  obtain ⟨Z, rfl⟩ : ∃ Z : Matrix ι ι B, B.subtype.mapMatrix Z = Y := ⟨.of fun i j => ⟨_, h i j⟩, rfl⟩
  rw [← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨Z.det.2, fun i j => (Z.adjugate i j).2⟩

theorem natDegree_le (S : Sys K ι) (n : ℕ) (i j : ι) : (higher S.q S.A n i j).natDegree ≤ n * S.deg :=
  natDegree_higher_le S.natDegree_q_lt.le (fun i j => (S.natDegree_A_lt i j).le) n i j

variable [CharZero K]

theorem int_inv {t : ℕ → ℕ} (h0 : t 0 ≠ 0) (ht : ∀ m n, t m * t n ∣ t (m + n)) {y : K⟦X⟧}
    (hy : ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n + 1) * t n : ℕ) : K) * PowerSeries.coeff n y)) :
    ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n + 1) * t n : ℕ) : K) * PowerSeries.coeff n y⁻¹) := by
  obtain ⟨M, hM, hy⟩ := hy
  have : IsAlgebraic ℤ (PowerSeries.coeff 0 y) :=
    .of_mul (mem_nonZeroDivisors_of_ne_zero (by simp [hM.ne', h0])) (int_nat _).isAlgebraic (hy 0).isAlgebraic
  obtain ⟨N, hN, hc⟩ := exists_int this.inv
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  refine ⟨N * M ^ 2, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih =>
  rw [PowerSeries.coeff_inv]
  split_ifs
  · exact int_dvd hc ⟨M ^ 2 * (N * M ^ 2) ^ n * t n, by ring⟩
  rw [Finset.mul_sum]
  refine int_sum fun ⟨a, b⟩ h => ?_
  obtain rfl : a + b = n := by simpa using h
  split_ifs with hb
  · refine int_mul (a := N) (by simpa using hc.neg) (int_mul (hy a) (ih b hb) dvd_rfl) ?_
    obtain ⟨c, hc⟩ := ht a b
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := a) (by simp at hb; omega)
    exact ⟨c * N ^ a * M ^ a, by rw [hc]; ring⟩
  · simpa using isIntegral_zero

theorem coeff_fund (S : Sys K ι) (n : ℕ) (i j : ι) :
    PowerSeries.coeff n (S.fund i j) = (S.q.coeff 0)⁻¹ ^ n * (higher S.q S.A n i j).coeff 0 / n.factorial := by
  simp [Sys.fund, Algebra.smul_def, div_eq_inv_mul]

theorem within (hS : S.Arithmetic) (hT : T.Arithmetic) (hw : T.Within S) (B : Subring K⟦X⟧)
    (hB : ∀ f ∈ alg K, (f : K⟦X⟧) ∈ B) (hY : ∀ i j, S.fund i j ∈ B) :
    ∃ d ∈ alg K, d ≠ 0 ∧ ∀ i j, (d : K⟦X⟧) * T.fund i j ∈ B := by
  obtain ⟨d, hd, hw⟩ := hw
  let F := algebraicClosure ℚ K
  have hF {x : K} : x ∈ F ↔ IsAlgebraic ℤ x := mem_algebraicClosure_iff.trans (IsFractionRing.isAlgebraic_iff ℤ ℚ K).symm
  have mem {M n : ℕ} {x : K} (hM : 0 < M) (h : IsIntegral ℤ (M ^ n * x)) : x ∈ F := by
    simpa [hM.ne'] using div_mem (hF.2 h.isAlgebraic) (pow_mem (natCast_mem F M) n)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F (leadingCoeff_ne_zero.2 hd)
  have (f : K[X]) : ∃ g : K[X], ∀ k, g.coeff k = l (f.coeff k) := by
    refine ⟨∑ k ∈ f.support, monomial k (l (f.coeff k) : K), fun k => ?_⟩
    simp +contextual [coeff_monomial]
  choose L hL using this
  have alg (f) : L f ∈ alg K := fun k => by rw [hL]; exact hF.1 (l _).2
  have key (f : K[X]) {y : K⟦X⟧} (hy : ∀ k, PowerSeries.coeff k y ∈ F) (k) :
      PowerSeries.coeff k ((L f : K⟦X⟧) * y) = l (PowerSeries.coeff k ((f : K⟦X⟧) * y)) := by
    simp only [PowerSeries.coeff_mul, coeff_coe, hL, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, mul_comm (f.coeff _)]
    have := LinearMap.map_smul l (⟨_, hy a.2⟩ : F) (f.coeff a.1)
    exact (congrArg Subtype.val this).symm
  refine ⟨L d, alg d, fun h => hl (by simpa [h] using (hL d d.natDegree).symm), fun i j => ?_⟩
  obtain ⟨h, e⟩ := S.mem_span.1 (hw i j)
  obtain ⟨M, hM, -, h1⟩ := hS.exists_denominator
  obtain ⟨N, hN, -, h2⟩ := hT.exists_denominator
  have h1 (i j k) : PowerSeries.coeff k (S.fund i j) ∈ F := by
    rw [coeff_fund]
    exact div_mem (mul_mem (pow_mem (inv_mem (hF.2 (hS 0).1)) _) (mem hM ((h1 0).2.2 _ _ _))) (natCast_mem _ _)
  have h2 (k) : PowerSeries.coeff k (T.fund i j) ∈ F := by
    rw [coeff_fund]
    exact div_mem (mul_mem (pow_mem (inv_mem (hF.2 (hT 0).1)) _) (mem hN ((h2 0).2.2 _ _ _))) (natCast_mem _ _)
  have : (L d : K⟦X⟧) * T.fund i j = ∑ a, ∑ b, (L (h a b) : K⟦X⟧) * S.fund a b := by
    ext k
    have : (d : K⟦X⟧) * T.fund i j = d • T.fund i j := by simp [Algebra.smul_def, PowerSeries.algebraMap_apply']
    rw [key _ h2, this, ← e]
    simp only [map_sum, key _ (h1 _ _), IntermediateField.coe_sum]
  rw [this]
  exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (hB _ (alg _)) (hY a b)

end PCurvatureTheory.Den
