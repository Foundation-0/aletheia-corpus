import PCurvature.Basic.Denominators.DividedDerivatives
import PCurvature.Basic.Denominators.IntegralityByValuations
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix Den
open scoped PowerSeries
variable {K ι κ : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def thin (n : ℕ) : ℕ := ∏ p ∈ Finset.range (n + 1) with p.Prime, p ^ (n / (p * (p - 1)))

theorem thin_pos (n : ℕ) : 0 < thin n := Finset.prod_pos fun _ h => pow_pos (Finset.mem_filter.1 h).2.pos _

theorem factorization_thin {p : ℕ} (hp : p.Prime) (n : ℕ) : (thin n).factorization p = n / (p * (p - 1)) := by
  rw [thin, Nat.factorization_prod_apply fun _ h => pow_ne_zero _ (Finset.mem_filter.1 h).2.ne_zero, Finset.sum_eq_single p]
  · simp [hp]
  · intro q hq h
    simp [(Finset.mem_filter.1 hq).2, h]
  · intro h
    have : n < p := by simpa [hp] using h
    rw [Nat.div_eq_of_lt (this.trans_le (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)))]
    simp

theorem thin_mul_dvd (m n : ℕ) : thin m * thin n ∣ thin (m + n) := by
  refine (Nat.factorization_prime_le_iff_dvd (mul_pos (thin_pos m) (thin_pos n)).ne' (thin_pos _).ne').1 fun p hp => ?_
  simp only [Nat.factorization_mul (thin_pos m).ne' (thin_pos n).ne', Finsupp.add_apply, factorization_thin hp]
  exact Nat.div_add_div_le_add_div

theorem thin_dvd_thin {m n : ℕ} (h : m ≤ n) : thin m ∣ thin n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (dvd_mul_right _ _).trans (thin_mul_dvd m k)

theorem exists_thin_le : ∃ C : ℕ, ∀ n, thin n ≤ C ^ n := by
  let f (p : ℕ) : ℝ := 4 * (p : ℝ) ^ (1 / 2 - 2 : ℝ)
  have hf : Summable f := (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  obtain ⟨C, hC⟩ := exists_nat_ge (Real.exp (∑' p, f p))
  refine ⟨C, fun n => ?_⟩
  suffices (thin n : ℝ) ≤ Real.exp (∑' p, f p) ^ n by exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_nonneg _) hC n)
  grw [← hf.sum_le_tsum {p ∈ Finset.range (n + 1) | p.Prime} fun _ _ => by positivity]
  rw [Real.exp_sum, ← Finset.prod_pow, thin, Nat.cast_prod]
  gcongr with p hp
  have hp := (Finset.mem_filter.1 hp).2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (p / 2 : ℝ) ≤ (p - 1 : ℕ) := by rw [Nat.cast_pred hp.pos]; linarith
  rw [← Real.exp_nat_mul, Nat.cast_pow, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  calc _ ≤ (n / (p * (p / 2)) : ℝ) * (p ^ (1 / 2 : ℝ) / (1 / 2)) := by
        gcongr
        · grw [Nat.cast_div_le, Nat.cast_mul, ← h1]
        · exact Real.log_le_rpow_div (by positivity) (by norm_num)
    _ = _ := by simp only [f, Real.rpow_sub (show (0 : ℝ) < p by positivity), Real.rpow_two]; ring

theorem Den.factorization_factorial_le {p : ℕ} (hp : p.Prime) (n : ℕ) : n.factorial.factorization p ≤ (thin n).factorization p + n / p := by
  have := Fact.mk hp
  rw [factorization_thin hp, Nat.factorization_def _ hp, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul,
    ← Nat.factorization_def _ hp, ← Nat.div_div_eq_div_mul]
  exact Nat.add_le_add_right (Nat.factorization_factorial_le_div_pred hp _) _

def AlmostIntegral (y : K⟦X⟧) : Prop := ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n + 1) * thin n : ℕ) : K) * PowerSeries.coeff n y)

namespace AlmostIntegral
variable {y z : K⟦X⟧}

theorem add (hy : AlmostIntegral y) (hz : AlmostIntegral z) : AlmostIntegral (y + z) := by
  obtain ⟨M, hM, hy⟩ := hy
  obtain ⟨N, hN, hz⟩ := hz
  refine ⟨M * N, by positivity, fun n => ?_⟩
  rw [map_add, mul_add]
  exact (int_dvd (hy n) ⟨N ^ (n + 1), by ring⟩).add (int_dvd (hz n) ⟨M ^ (n + 1), by ring⟩)

theorem neg (hy : AlmostIntegral y) : AlmostIntegral (-y) := by
  obtain ⟨M, hM, hy⟩ := hy
  exact ⟨M, hM, fun n => by simpa using (hy n).neg⟩

theorem mul (hy : AlmostIntegral y) (hz : AlmostIntegral z) : AlmostIntegral (y * z) := by
  obtain ⟨M, hM, hy⟩ := hy
  obtain ⟨N, hN, hz⟩ := hz
  refine ⟨M * N, by positivity, fun n => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine int_sum fun ⟨a, b⟩ h => int_mul (hy a) (hz b) ?_
  obtain rfl : a + b = n := by simpa using h
  obtain ⟨c, hc⟩ := thin_mul_dvd a b
  exact ⟨c * M ^ b * N ^ a, by rw [hc]; ring⟩

theorem coe {f : K[X]} (h : ∀ k, IsAlgebraic ℤ (f.coeff k)) : AlmostIntegral (f : K⟦X⟧) := by
  obtain ⟨M, hM, h⟩ := exists_int_poly (f := f) h
  exact ⟨M, hM, fun n => by rw [coeff_coe]; exact int_dvd (h n) ⟨M ^ n * thin n, by ring⟩⟩

theorem inv (hy : AlmostIntegral y) : AlmostIntegral y⁻¹ := int_inv (thin_pos 0).ne' thin_mul_dvd hy

theorem smallDenominators (hy : AlmostIntegral y) : SmallDenominators y := by
  obtain ⟨M, hM, hy⟩ := hy
  obtain ⟨C, hC⟩ := exists_thin_le
  exact ⟨M * C, fun n => ⟨M ^ n * thin n, mul_pos (pow_pos hM n) (thin_pos n), by grw [hC, mul_pow],
    fun k hk => int_dvd (hy k) (mul_dvd_mul (pow_dvd_pow _ hk) (thin_dvd_thin hk.le))⟩⟩

variable (K) in
def subring : Subring K⟦X⟧ where
  carrier := {y | AlmostIntegral y}
  zero_mem' := by simpa using coe (zero_mem (alg K))
  one_mem' := by simpa using coe (one_mem (alg K))
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul

end AlmostIntegral

namespace Sys
variable {S : Sys K ι} {T : Sys K κ}

theorem Flat.exists_higher (h : S.Flat) : ∃ M : ℕ, 0 < M ∧
    ∀ n i j k, IsIntegral ℤ (((M ^ n * thin n : ℕ) : K) * (higher S.q S.A n i j).coeff k / n.factorial) := by
  obtain ⟨M, hM, h0, h1⟩ := h.1.exists_denominator
  obtain ⟨N, hN, h2⟩ := h.2
  refine ⟨M * N * M, by positivity, fun n i j k => int_iff.2 fun V => ?_⟩
  obtain ⟨p, hp, hV⟩ := exists_prime V
  suffices ∃ b : ℕ, ordProj[p] n.factorial ∣ b ∧ ∃ c ∈ V, (((M * N * M) ^ n * thin n : ℕ) : K) * (higher S.q S.A n i j).coeff k = b * c by
    obtain ⟨_, ⟨b, rfl⟩, c, hc, e⟩ := this
    refine hV _ (Nat.not_dvd_ordCompl hp n.factorial_ne_zero) _ ?_
    convert mul_mem (natCast_mem V b) hc using 1
    have := congrArg (Nat.cast (R := K)) (Nat.ordProj_mul_ordCompl_eq_self n.factorial p)
    rw [e, ← mul_div_assoc, div_eq_iff (by simp [Nat.factorial_ne_zero]), ← this]
    simp only [Nat.cast_mul]; ring
  by_cases bad : p ∣ M * N
  · refine ⟨(M * N) ^ n * thin n, .mul_right (pow_dvd_pow_of_dvd_of_le bad ?_) _, _, int_iff.1 ((h1 k).2.2 n i j) V, by push_cast; ring⟩
    exact (Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self _ _)
  have mem {x : K} (h : IsIntegral ℤ (M * x)) : x ∈ V := hV M (fun h => bad (h.mul_right _)) x (int_iff.1 h V)
  have lift (f : K[X]) (h : ∀ k, IsIntegral ℤ (M * f.coeff k)) : ∃ g : V[X], g.map V.subtype = f :=
    (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, mem (h k)⟩, rfl⟩)
  obtain ⟨q, hq⟩ := lift S.q fun k => (h1 k).1
  choose A hA using fun i j => lift (S.A i j) fun k => (h1 k).2.1 i j
  have e (n i j k) : (higher S.q S.A n i j).coeff k = (higher q (.of A) n i j).coeff k := by
    rw [← hq, ← show (Matrix.of A).map (Polynomial.map V.subtype) = S.A from Matrix.ext hA, higher_map]; simp
  have u : IsUnit (q.coeff 0) := .of_mul_eq_one ⟨_, mem h0⟩ <| Subtype.ext <| by
    have : (q.coeff 0 : K) = S.q.coeff 0 := by simp [← hq]
    simp [this, S.unit.ne_zero]
  obtain ⟨c, hc⟩ := pow_dvd_higher ⟨q, .of A, u⟩ hp (fun i j k => by
    obtain ⟨c, hc, h⟩ := h2 p hp i j k
    have : (N : K) ^ p ≠ 0 := by simp [hN.ne']
    refine ⟨⟨c / N ^ p, hV (N ^ p) (fun h => bad ((hp.dvd_of_dvd_pow h).mul_left _)) _ ?_⟩, Subtype.ext ?_⟩
    · simpa [mul_div_cancel₀ _ this] using int_iff.1 hc V
    · simp [← e, ← mul_div_assoc, ← h, this]) n i j k
  refine ⟨(M * N * M) ^ n * (thin n * p ^ (n / p)), .mul_left ?_ _, c, c.2, by rw [e, hc]; push_cast; ring⟩
  refine (pow_dvd_pow p (factorization_factorial_le hp n)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_right (Nat.ordProj_dvd _ _) _

theorem Flat.exists_fund (h : S.Flat) : ∃ M : ℕ, 0 < M ∧
    ∀ n i j, IsIntegral ℤ (((M ^ n * thin n : ℕ) : K) * PowerSeries.coeff n (S.fund i j)) := by
  obtain ⟨M, hM, h0, -⟩ := h.1.exists_denominator
  obtain ⟨N, hN, h⟩ := h.exists_higher
  refine ⟨M * N, by positivity, fun n i j => ?_⟩
  convert (h0.pow n).mul (h n i j 0) using 1
  rw [Den.coeff_fund]; push_cast; ring

theorem flat_of_X_pow_mul (hS : S.Arithmetic) (e : ℕ) (h : ∀ i j, AlmostIntegral (PowerSeries.X ^ e * S.fund i j)) : S.Flat := by
  obtain ⟨M, hM, -, h1⟩ := hS.exists_denominator
  choose N hN h2 using fun a : ι × ι => h a.1 a.2
  obtain ⟨B, hB, dM, dN, dF⟩ : ∃ B, 0 < B ∧ M ∣ B ∧ (∀ a, N a ∣ B) ∧ (S.deg + e + 2).factorial ∣ B :=
    ⟨M * (∏ a, N a) * (S.deg + e + 2).factorial, by have := Finset.prod_pos (s := .univ) fun a _ => hN a; positivity,
      (dvd_mul_right _ _).mul_right _, fun a => ((Finset.dvd_prod_of_mem N (Finset.mem_univ a)).mul_left _).mul_right _, dvd_mul_left _ _⟩
  refine ⟨hS, B * M, by positivity, fun p hp i j k => ?_⟩
  have p0 : (p : K) ≠ 0 := by simp [hp.ne_zero]
  by_cases bad : p ∣ B
  · obtain ⟨c, hc⟩ := bad.pow hp.ne_zero
    exact ⟨_, (int_nat c).mul ((h1 k).2.2 p i j), by rw [← Nat.cast_pow, mul_pow, hc]; push_cast; ring⟩
  refine ⟨B ^ p * (M ^ p * ((higher S.q S.A p i j).coeff k / p)), ((int_nat B).pow p).mul (int_iff.2 fun V => ?_),
    by push_cast; field_simp; ring⟩
  obtain ⟨l, hl, hV⟩ := exists_prime V
  by_cases hlp : ¬ l ∣ p
  · exact hV p hlp _ (by rw [mul_left_comm, mul_div_cancel₀ _ p0]; exact int_iff.1 ((h1 k).2.2 p i j) V)
  obtain rfl := ((Nat.prime_dvd_prime_iff_eq hl hp).1 (not_not.1 hlp)).symm
  refine mul_mem (pow_mem (natCast_mem V M) p) ?_
  have big : S.deg + e + 2 < p := not_le.1 fun h => bad ((Nat.dvd_factorial hp.pos h).trans dF)
  have hY (i j n) (hn : n ≤ p * S.deg + p) : PowerSeries.coeff n (S.fund i j) ∈ V := by
    have := int_iff.1 (h2 (i, j) (n + e)) V
    rw [PowerSeries.coeff_X_pow_mul] at this
    refine hV _ (hp.not_dvd_mul (fun h => bad ((hp.dvd_of_dvd_pow h).trans (dN _))) fun h => ?_) _ this
    have := hp.factorization_pos_of_dvd (thin_pos _).ne' h
    rw [factorization_thin hp, Nat.div_pos_iff] at this
    nlinarith [this.2, Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt big), Nat.le_mul_of_pos_left e hp.pos]
  have hq (m n) : PowerSeries.coeff n ((S.q : K⟦X⟧) ^ m) ∈ V := by
    induction m generalizing n with
    | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
    | succ m ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      exact sum_mem fun a _ => mul_mem (ih _) (hV M (fun h => bad (h.trans dM)) _ (by simpa using int_iff.1 (h1 a.2).1 V))
  let H : Matrix ι ι K⟦X⟧ := (p - 1).factorial • divided S p
  have hH (j k) : (higher S.q S.A p i j).coeff k / p = PowerSeries.coeff k (H i j) := by
    have : ((p - 1).factorial : K) ≠ 0 := by simp [Nat.factorial_ne_zero]
    simp only [H, Matrix.smul_apply, map_nsmul]
    simp [divided, ← Nat.mul_factorial_pred hp.ne_zero]; field_simp
  by_cases! hk : p * S.deg < k
  · simp [coeff_eq_zero_of_natDegree_lt ((Den.natDegree_le S p i j).trans_lt hk)]
  rw [hH]
  induction k using Nat.strong_induction_on generalizing j with | _ k ih =>
  have : H = (p - 1).factorial • (S.q : K⟦X⟧) ^ p • S.fund.map (hasse p) - H * (S.fund - 1) := by
    rw [← divided_mul, mul_sub, mul_one, Matrix.smul_mul, sub_sub_cancel]
  rw [this]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, map_sub, map_nsmul, smul_eq_mul, map_sum, PowerSeries.coeff_mul]
  refine sub_mem (nsmul_mem (sum_mem fun a ha => mul_mem (hq _ _) ?_) _) (sum_mem fun m _ => sum_mem fun a ha => ?_) <;>
    rw [Finset.mem_antidiagonal] at ha
  · simpa [hasse] using mul_mem (natCast_mem V ((a.2 + p).choose p)) (hY i j (a.2 + p) (by omega))
  by_cases h0 : a.2 = 0
  · have := congrFun₂ S.constantCoeff_fund m j
    rw [Matrix.map_apply] at this
    simp [h0, this, Matrix.one_apply, apply_ite PowerSeries.constantCoeff]
  refine mul_mem (ih _ (by omega) m (by omega)) (sub_mem (hY _ _ _ (by omega)) ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp [h0]

theorem flat_iff : S.Flat ↔ S.Arithmetic ∧ ∀ i j, AlmostIntegral (S.fund i j) := by
  refine ⟨fun h => ⟨h.1, fun i j => ?_⟩, fun h => flat_of_X_pow_mul h.1 0 (by simpa using h.2)⟩
  obtain ⟨M, hM, h⟩ := h.exists_fund
  exact ⟨M, hM, fun n => int_dvd (h n i j) ⟨M, by ring⟩⟩

theorem Flat.isG (h : S.Flat) : S.IsG := ⟨h.1, fun i j => ((flat_iff.1 h).2 i j).smallDenominators⟩

theorem Flat.within (h : S.Flat) (hT : T.Arithmetic) (hw : T.Within S) : T.Flat := by
  obtain ⟨d, ha, hd, h⟩ := Den.within h.1 hT hw (AlmostIntegral.subring K) (fun _ => AlmostIntegral.coe) (flat_iff.1 h).2
  obtain ⟨f, e, hf⟩ := d.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd 0
  generalize d.rootMultiplicity 0 = m at e
  simp only [map_zero, sub_zero, X_dvd_iff] at e hf
  subst e
  refine flat_of_X_pow_mul hT m fun i j => ?_
  convert (AlmostIntegral.coe (f := f) fun k => coeff_X_pow_mul f m k ▸ ha (k + m)).inv.mul (h i j) using 1
  have := PowerSeries.inv_mul_cancel (f : K⟦X⟧) (by simpa using hf)
  push_cast
  linear_combination -PowerSeries.X ^ m * T.fund i j * this

theorem Flat.sum (h : S.Flat) (hT : T.Flat) : (S.sum T).Flat := by
  rw [flat_iff] at *
  refine ⟨arith_sum h.1 hT.1, ?_⟩
  rw [fund_sum]
  rintro (i | i) (j | j)
  exacts [h.2 i j, zero_mem (AlmostIntegral.subring K), zero_mem (AlmostIntegral.subring K), hT.2 i j]

theorem Flat.dual (h : S.Flat) : S.dual.Flat := by
  rw [flat_iff] at *
  refine ⟨arith_dual h.1, fun i j => ?_⟩
  obtain ⟨hd, ha⟩ := det_adjugate_mem (B := AlmostIntegral.subring K) h.2
  have u := (isUnit_iff_isUnit_det _).1 S.isUnit_fund
  rw [fund_dual, Matrix.inv_def, (PowerSeries.eq_inv_iff_mul_eq_one (u.map _).ne_zero).2 (Ring.inverse_mul_cancel _ u)]
  exact (AlmostIntegral.inv hd).mul (ha j i)

theorem Flat.tensor (h : S.Flat) (hT : T.Flat) : (S.tensor T).Flat := by
  rw [flat_iff] at *
  exact ⟨arith_tensor h.1 hT.1, fun i j => by rw [fund_tensor]; exact (h.2 _ _).mul (hT.2 _ _)⟩

theorem Flat.shift (h : S.Flat) {a : K} (ha : IsAlgebraic ℤ a) (hq) : (S.shift a hq).Flat := by
  obtain ⟨N, hN, hi⟩ := exists_int ha
  obtain ⟨hS, M, hM, h⟩ := h
  refine ⟨arith_shift hS ha hq, N ^ S.deg * M, by positivity, fun p hp i j k => ?_⟩
  have p0 : (p : K) ≠ 0 := by simp [hp.ne_zero]
  refine ⟨_, int_taylor (c := (M : K) ^ p / p) (Den.natDegree_le S p i j) hi (fun k => ?_) k, ?_⟩
  · obtain ⟨c, hc, e⟩ := h p hp i j k
    rwa [div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ p0]
  · simp only [Sys.shift, higher_taylor, Matrix.map_apply]
    push_cast; field_simp; ring

theorem Flat.expand (h : S.Flat) (n hn) : (S.expand n hn).Flat := by
  rw [flat_iff] at *
  refine ⟨arith_expand h.1 n hn, fun i j => ?_⟩
  obtain ⟨M, hM, h⟩ := h.2 i j
  refine ⟨M, hM, fun k => ?_⟩
  rw [fund_expand, Matrix.map_apply, PowerSeries.coeff_expand]
  have := Nat.div_le_self k n
  split_ifs
  · exact int_dvd (h _) (mul_dvd_mul (pow_dvd_pow _ (by omega)) (thin_dvd_thin this))
  · simpa using isIntegral_zero

end Sys
end PCurvatureTheory
