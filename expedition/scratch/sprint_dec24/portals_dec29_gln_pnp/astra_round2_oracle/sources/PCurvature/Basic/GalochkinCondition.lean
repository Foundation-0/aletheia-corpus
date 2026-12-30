import PCurvature.Basic.Denominators.SmallDenominators

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix Den
open scoped PowerSeries
variable {K ι κ : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace SmallDenominators
variable {y z : K⟦X⟧}

variable (K) in
def subring : Subring K⟦X⟧ := ((fam K).comap (Pi.constRingHom ℕ K⟦X⟧)).copy {y | SmallDenominators y} (Set.ext fun y => (const_mem (y := y)).symm)

theorem add (hy : SmallDenominators y) (hz : SmallDenominators z) : SmallDenominators (y + z) := (subring K).add_mem hy hz

theorem neg (hy : SmallDenominators y) : SmallDenominators (-y) := (subring K).neg_mem hy

theorem mul (hy : SmallDenominators y) (hz : SmallDenominators z) : SmallDenominators (y * z) := (subring K).mul_mem hy hz

theorem coe {f : K[X]} (h : ∀ k, IsAlgebraic ℤ (f.coeff k)) : SmallDenominators (f : K⟦X⟧) := (eisenstein h).small

theorem derivative (hy : SmallDenominators y) : SmallDenominators (PowerSeries.derivative y) := by
  obtain ⟨D, hD, h⟩ := small_iff.1 hy
  refine small_iff.2 ⟨_, hD.comp 2, fun n k hk => ?_⟩
  simpa [PowerSeries.coeff_derivative, mul_assoc] using (h (2 * n) (k + 1) (by omega)).mul (int_nat (k + 1))

theorem of_derivative (h0 : IsAlgebraic ℤ (PowerSeries.constantCoeff y)) (hy : SmallDenominators (PowerSeries.derivative y)) :
    SmallDenominators y := by
  obtain ⟨D, hD, h⟩ := small_iff.1 hy
  obtain ⟨M, hM, h0⟩ := exists_int h0
  refine small_iff.2 ⟨_, (hD.mul slow_lcm).mul (slow_pow hM), fun n k hk => ?_⟩
  cases k with
  | zero => exact int_dvd (a := M) (by simpa using h0) ((dvd_pow_self M hk.ne').mul_left _)
  | succ k =>
    refine int_dvd (a := D n * (k + 1)) ?_ ((mul_dvd_mul_left _ (Finset.dvd_lcm (f := id) (by simp; omega))).mul_right _)
    convert h n k (by omega) using 1
    rw [PowerSeries.coeff_derivative]; push_cast; ring

theorem of_coe_mul {f : K[X]} (hf : f ≠ 0) (h : ∀ k, IsAlgebraic ℤ (f.coeff k)) (hy : SmallDenominators ((f : K⟦X⟧) * y)) : SmallDenominators y := by
  obtain ⟨g, e, hg⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
  generalize f.rootMultiplicity 0 = m at e
  simp only [map_zero, sub_zero, X_dvd_iff] at e hg
  subst e
  have : SmallDenominators (PowerSeries.X ^ m * y) := by
    convert (eisenstein (f := g) fun k => coeff_X_pow_mul g m k ▸ h (k + m)).inv.small.mul hy using 1
    have := PowerSeries.inv_mul_cancel (g : K⟦X⟧) (by simpa using hg)
    push_cast
    linear_combination -PowerSeries.X ^ m * y * this
  obtain ⟨D, hD, h⟩ := small_iff.1 this
  exact small_iff.2 ⟨_, hD.comp (m + 1), fun n k hk => by simpa using h ((m + 1) * n) (k + m) (by nlinarith)⟩

theorem exists_common {μ : Type*} [Finite μ] {y : μ → K⟦X⟧} (h : ∀ i, SmallDenominators (y i)) :
    ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ i, ∀ k < n, IsIntegral ℤ (D * PowerSeries.coeff k (y i)) := by
  have := Fintype.ofFinite μ
  choose D hD h using fun i => small_iff.1 (h i)
  exact exists_slow.2 ⟨_, slow_prod hD, fun n i k hk => int_dvd (h i n k hk) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩

end SmallDenominators

namespace Sys
variable {S : Sys K ι} {T : Sys K κ}

theorem isG_iff : S.IsG ↔ S.Arithmetic ∧ ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧
    ∀ m < n, ∀ i j k, IsIntegral ℤ (D * (higher S.q S.A m i j).coeff k / m.factorial) := by
  rw [exists_slow]
  refine and_congr_right fun hS => ⟨fun h => ?_, fun ⟨D, hD, h⟩ i j => ?_⟩
  · obtain ⟨hd, ha⟩ := det_adjugate_mem (B := SmallDenominators.subring K) h
    have w0 : PowerSeries.constantCoeff S.fund.det = 1 := by rw [RingHom.map_det, RingHom.mapMatrix_apply, S.constantCoeff_fund, det_one]
    have (i j : ι) : (divided S · i j * S.fund.det) ∈ fam K := by
      convert mul_mem (eisenstein (arith_iff.1 hS).1).pow_mem
        (sum_mem (t := .univ) fun l _ => mul_mem (hasse_mem (h i l)) (const_mem.2 (ha l j))) using 1
      funext m
      have := congrArg (· * S.fund.adjugate) (divided_mul S m)
      simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_mul] at this
      simpa [Matrix.mul_apply, mul_comm S.fund.det] using congrFun₂ this i j
    choose D hD h using fun a : ι × ι => of_mul_mem (d := S.deg)
      (fun m k hk => by simp [divided, coeff_eq_zero_of_natDegree_lt ((Den.natDegree_le S m a.1 a.2).trans_lt hk)]) w0 hd (this a.1 a.2)
    refine ⟨_, slow_prod hD, fun n m hm i j k => ?_⟩
    simpa [divided, mul_div_assoc] using int_dvd (h (i, j) n m hm k) (Finset.dvd_prod_of_mem (D · n) (Finset.mem_univ (i, j)))
  · obtain ⟨M, hM, h0, -⟩ := hS.exists_denominator
    refine small_iff.2 ⟨_, (slow_pow hM).mul hD, fun n k hk => int_dvd ?_ (mul_dvd_mul_right (pow_dvd_pow M hk.le) _)⟩
    convert (h0.pow k).mul (h n k hk i j 0) using 1
    rw [Den.coeff_fund]; push_cast; ring

theorem IsG.within (h : S.IsG) (hT : T.Arithmetic) (hw : T.Within S) : T.IsG := by
  obtain ⟨d, ha, hd, h⟩ := Den.within h.1 hT hw (SmallDenominators.subring K) (fun _ => SmallDenominators.coe) h.2
  exact ⟨hT, fun i j => .of_coe_mul hd ha (h i j)⟩

theorem IsG.sum (h : S.IsG) (hT : T.IsG) : (S.sum T).IsG := by
  refine ⟨arith_sum h.1 hT.1, ?_⟩
  rw [fund_sum]
  rintro (i | i) (j | j)
  exacts [h.2 i j, zero_mem (SmallDenominators.subring K), zero_mem (SmallDenominators.subring K), hT.2 i j]

theorem IsG.dual (h : S.IsG) : S.dual.IsG := by
  obtain ⟨D, hD, hd⟩ := exists_slow.1 (isG_iff.1 h).2
  refine ⟨arith_dual h.1, fun j i => ?_⟩
  let Z (m : ℕ) := (-PowerSeries.X : K⟦X⟧) ^ m • (S.q : K⟦X⟧)⁻¹ ^ m • divided S m
  have hX : Eisenstein (-PowerSeries.X : K⟦X⟧) := by simpa using eisenstein (neg_mem (X_mem (K := K)))
  have hd : (divided S · i j) ∈ fam K := ⟨D, hD, fun n m hm k _ => by simpa [divided, mul_div_assoc] using hd n m hm i j k⟩
  obtain ⟨E, hE, hZ⟩ : (Z · i j) ∈ fam K := mul_mem hX.pow_mem (mul_mem (eisenstein (arith_iff.1 h.1).1).inv.pow_mem hd)
  refine small_iff.2 ⟨E, hE, fun n k hk => ?_⟩
  choose R hR using fun i j => taylor_back (S.fund i j) n
  have : (∑ m ∈ .range n, Z m) * S.fund - 1 = (PowerSeries.X : K⟦X⟧) ^ n • Matrix.of R := by
    have e (m : ℕ) : Z m * S.fund = (-PowerSeries.X : K⟦X⟧) ^ m • S.fund.map (hasse m) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, divided_mul, smul_smul (_⁻¹ ^ m), ← mul_pow,
        PowerSeries.inv_mul_cancel _ (by simpa using S.unit), one_pow, one_smul]
    refine Matrix.ext fun i j => Eq.trans ?_ (hR i j)
    have := congrFun₂ S.constantCoeff_fund i j
    rw [Matrix.map_apply] at this
    simp [Finset.sum_mul, e, Matrix.sum_apply, this, Matrix.one_apply]
  have := congrArg (fun H => PowerSeries.coeff k ((H * S.fund⁻¹) i j)) this
  simp only [sub_mul, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 S.isUnit_fund), one_mul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul', hk.not_ge, ite_false, Matrix.sub_apply, map_sub, sub_eq_zero,
    Matrix.sum_apply, map_sum] at this
  rw [fund_dual, transpose_apply, ← this]
  exact int_sum fun m hm => hZ n m (Finset.mem_range.1 hm) k hk

theorem IsG.tensor (h : S.IsG) (hT : T.IsG) : (S.tensor T).IsG :=
  ⟨arith_tensor h.1 hT.1, fun i j => by rw [fund_tensor]; exact (h.2 _ _).mul (hT.2 _ _)⟩

theorem IsG.shift (h : S.IsG) {a : K} (ha : IsAlgebraic ℤ a) (hq) : (S.shift a hq).IsG := by
  rw [isG_iff, exists_slow] at *
  obtain ⟨N, hN, hi⟩ := exists_int ha
  obtain ⟨hS, D, hD, h⟩ := h
  refine ⟨arith_shift hS ha hq, _, ((slow_pow hN).comp S.deg).mul hD, fun n m hm i j k => ?_⟩
  convert int_taylor (c := (D n : K) / m.factorial) (n := S.deg * n) ((Den.natDegree_le S m i j).trans (by nlinarith)) hi
    (fun k => by rw [div_mul_eq_mul_div]; exact h n m hm i j k) k using 1
  simp only [Sys.shift, higher_taylor, Matrix.map_apply]
  push_cast; ring

theorem IsG.expand (h : S.IsG) (n hn) : (S.expand n hn).IsG := by
  refine ⟨arith_expand h.1 n hn, fun i j => ?_⟩
  obtain ⟨D, hD, h⟩ := small_iff.1 (h.2 i j)
  refine small_iff.2 ⟨D, hD, fun m k hk => ?_⟩
  rw [fund_expand, Matrix.map_apply, PowerSeries.coeff_expand]
  split_ifs
  · exact h _ _ ((Nat.div_le_self k n).trans_lt hk)
  · simpa using isIntegral_zero

theorem exists_norm_fund_le (S : Sys ℂ ι) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n i j, ‖PowerSeries.coeff n (S.fund i j)‖ ≤ C ^ n := by
  have (f : ℂ[X]) : ∃ c : NNReal, ∀ (y : ℂ⟦X⟧) (n : ℕ) (B : ℝ), (∀ k ≤ n, ‖PowerSeries.coeff k y‖ ≤ B) →
      ‖PowerSeries.coeff n ((f : ℂ⟦X⟧) * y)‖ ≤ c * B := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hf hg
      exact ⟨a + b, fun y n B h => by simpa [add_mul] using norm_add_le_of_le (ha y n B h) (hb y n B h)⟩
    | monomial m a =>
      refine ⟨‖a‖₊, fun y n B h => ?_⟩
      rw [← C_mul_X_pow_eq_monomial]; push_cast
      rw [mul_assoc, PowerSeries.coeff_C_mul, norm_mul, PowerSeries.coeff_X_pow_mul']
      gcongr
      split_ifs
      · exact h _ (by omega)
      · simpa using (norm_nonneg _).trans (h n le_rfl)
  choose c hc using this
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (∑ l, (c (S.A i l) : ℝ) + c S.q.divX) / ‖S.q.coeff 0‖
  replace hC (i) := (hC i).trans (le_max_left C 1)
  have h1 := le_max_right C 1
  generalize max C 1 = C at hC h1
  refine ⟨C, h1, fun n i j => ?_⟩
  induction n using Nat.strong_induction_on generalizing i with | _ n ih =>
  cases n with
  | zero => by_cases h : i = j <;> simp [Den.coeff_fund, higher, h, -PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    have ih (i : ι) (k : ℕ) (hk : k ≤ n) := (ih k (by omega) i).trans (pow_le_pow_right₀ h1 hk)
    have q0 := norm_pos_iff.2 S.unit.ne_zero
    have e : PowerSeries.C (S.q.coeff 0) * PowerSeries.derivative (S.fund i j) =
        ∑ l, (S.A i l : ℂ⟦X⟧) * S.fund l j - (S.q.divX : ℂ⟦X⟧) * (PowerSeries.X * PowerSeries.derivative (S.fund i j)) := by
      have h := congrFun₂ S.solves_fund i j
      have g := congrArg (fun f : ℂ[X] => (f : ℂ⟦X⟧)) S.q.divX_mul_X_add
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, smul_eq_mul, Polynomial.coe_add, Polynomial.coe_mul, coe_X, coe_C] at h g
      linear_combination h + PowerSeries.derivative (S.fund i j) * g
    have e := congrArg (fun y => ‖PowerSeries.coeff n y‖) e
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, map_sub, map_sum, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast] at e
    have := e.trans_le (norm_sub_le_of_le (norm_sum_le_of_le _ fun l _ => hc _ _ _ _ (ih l)) (hc _ _ n ((n + 1) * C ^ n) fun k hk => by
      cases k with
      | zero => simp; positivity
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, norm_mul, mul_comm, ← Nat.cast_add_one, Complex.norm_natCast]
        exact mul_le_mul (by norm_cast; omega) (ih i _ hk) (norm_nonneg _) (by positivity)))
    refine le_of_mul_le_mul_right (le_of_mul_le_mul_left (this.trans ?_) q0) (by positivity)
    calc _ ≤ (∑ l, (c (S.A i l) : ℝ) + c S.q.divX) * ((n + 1) * C ^ n) := by
          rw [add_mul (∑ _, _), Finset.sum_mul]
          gcongr
          exact le_mul_of_one_le_left (by positivity) (by simp)
      _ ≤ C * ‖S.q.coeff 0‖ * ((n + 1) * C ^ n) := by gcongr; exact (div_le_iff₀ q0).1 (hC i)
      _ = _ := by push_cast; ring

end Sys
end PCurvatureTheory
