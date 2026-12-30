import PCurvature.StepanovMethod.Defs
import PCurvature.StepanovMethod.DegreeBound
import PCurvature.Basic.FundamentalMatrix

noncomputable section
namespace PCurvatureTheory.Stepanov
open Polynomial Matrix
open scoped PowerSeries

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {S : Sys K ι} {c p : ℕ} [Fact p.Prime] (R : S.Reduction c p)

def red : Matrix ι ι (ZMod p)⟦X⟧ := R.Y.map (PowerSeries.map PadicInt.toZMod)

theorem map_Y : R.Y.map (PowerSeries.map PadicInt.Coe.ringHom) = S.fund.map (PowerSeries.map R.f) := by
  ext i j n
  exact R.coe_Y n i j

theorem isUnit_Y : IsUnit R.Y.det := by
  have : PowerSeries.constantCoeff.mapMatrix R.Y = 1 := by
    ext i j : 1
    have h := R.coe_Y 0 i j
    have h1 : PowerSeries.constantCoeff (S.fund i j) = _ := congrFun₂ S.constantCoeff_fund i j
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, h1] at h
    exact PadicInt.ext (h.trans (by simp only [one_apply]; split_ifs <;> simp))
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, this]
  simp

theorem exists_product (n : ℕ) : ∃ F : Fraction (red R * (R.φ ^ n).map PowerSeries.C *
      (red R)⁻¹.map (PowerSeries.expand (p ^ n) (NeZero.ne _))) (2 * c * p ^ n),
    ∀ α, aeval α R.d ≠ 0 → aeval α F.d ≠ 0 ∧ (aeval α F.d)⁻¹ • F.G.map (aeval α) = R.frobenius n α := by
  have unit : IsUnit (red R).det := by
    have := (isUnit_Y R).map (PowerSeries.map (PadicInt.toZMod (p := p)))
    rwa [RingHom.map_det] at this
  induction n with
  | zero =>
    refine ⟨⟨1, 1, one_ne_zero, by simp, fun i j => ?_, fun i j => ?_⟩, by simp [Sys.Reduction.frobenius]⟩
    · by_cases h : i = j <;> simp [one_apply, h]
    · by_cases h : i = j <;> simp [mul_nonsing_inv _ unit, one_apply, h]
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    let e := PowerSeries.expand (R := ZMod p) (p ^ n) (NeZero.ne _)
    let Z := red R * R.φ.map PowerSeries.C * (red R)⁻¹.map (PowerSeries.expand p (NeZero.ne _))
    have he (a : (ZMod p)[X]) : (expand _ (p ^ n) a : (ZMod p)[X]) = e a := by
      ext i
      simp [e, PowerSeries.coeff_expand, coeff_expand (NeZero.pos _)]
    have hZ (i j) : R.d * Z i j = R.G i j := by
      have : (R.d : (ZMod p)⟦X⟧) • Z = R.G.map fun a : (ZMod p)[X] => (a : (ZMod p)⟦X⟧) := by
        rw [← Matrix.smul_mul, red, R.eq, ← red, mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ unit]
        simp
      exact congrFun₂ this i j
    have step : red R * (R.φ ^ (n + 1)).map PowerSeries.C * (red R)⁻¹.map (PowerSeries.expand (p ^ (n + 1)) (NeZero.ne _)) =
        red R * (R.φ ^ n).map PowerSeries.C * (red R)⁻¹.map e * Z.map e := by
      have h1 : (R.φ.map PowerSeries.C).map e = R.φ.map PowerSeries.C := by ext1; exact PowerSeries.expand_C (p ^ n) (NeZero.ne _) _
      have h2 : ((red R)⁻¹.map (PowerSeries.expand p (NeZero.ne _))).map e =
          (red R)⁻¹.map (PowerSeries.expand (p ^ (n + 1)) (NeZero.ne _)) := by ext1; exact (PowerSeries.expand_mul (p ^ n) (NeZero.ne _) p (NeZero.ne _) _).symm
      rw [mul_assoc _ _ (Z.map e), ← Matrix.map_mul]
      simp only [Z, mul_assoc, nonsing_inv_mul_cancel_left _ _ unit]
      simp only [pow_succ R.φ, Matrix.map_mul, h1, h2, mul_assoc]
    have deg {a b : (ZMod p)[X]} (ha : a.natDegree ≤ 2 * c * p ^ n) (hb : b.natDegree ≤ c * p) :
        (a * expand _ (p ^ n) b).natDegree ≤ 2 * c * p ^ (n + 1) := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_expand, pow_succ]
      linarith [Nat.mul_le_mul_right (p ^ n) hb, Nat.mul_le_mul_right (c * p ^ n) (Fact.out : p.Prime).two_le]
    refine ⟨⟨F.d * expand _ (p ^ n) R.d, F.G * R.G.map (expand _ (p ^ n)), mul_ne_zero F.d_ne ((expand_ne_zero (NeZero.pos _)).2 R.d_ne),
      deg F.degree_d R.degree_d, fun i j => natDegree_sum_le_of_forall_le _ _ fun l _ => deg (F.degree_G i l) (R.degree_G l j),
      fun i j => ?_⟩, fun α hα => ?_⟩
    · rw [step, mul_apply, mul_apply (M := F.G), Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (map_sum coeToPowerSeries.ringHom _ _).symm
      simp only [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, map_apply, he, ← hZ, ← F.eq, map_mul]
      exact mul_mul_mul_comm ..
    · obtain ⟨h1, h2⟩ := hF α hα
      have h3 (n : ℕ) : aeval (α ^ p ^ n) R.d ≠ 0 := by
        induction n with
        | zero => simpa using hα
        | succ n ih => rw [pow_succ, pow_mul, ← expand_aeval, ZMod.expand_card, map_pow]; exact pow_ne_zero _ ih
      refine ⟨by simp [h1, h3], ?_⟩
      rw [Sys.Reduction.frobenius, List.prod_range_succ, ← Sys.Reduction.frobenius, ← h2]
      simp [Matrix.map_mul, Function.comp_def, smul_smul]

theorem kills {m : ℕ} (h : R.Torsion m) {u : ℤ[X]}
    (hu : ∀ (E : Type) [Field E] (s : Multiset E), s.card = Fintype.card ι → (∀ z ∈ s, z ^ m = 1) → aeval s.sum u = 0) :
    Kills (AlgebraicClosure (ZMod p)) u (red R) (2 * c) p := by
  classical
  obtain ⟨n₀, h0, h⟩ := h
  refine ⟨(Filter.eventually_cofinite.1 h).toFinset ∪ (R.d.aroots _).toFinset, Filter.frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n, hN, hn, hφ⟩ : ∃ n > N, n₀ ∣ n ∧ R.φ ^ n = 1 := by
    obtain ⟨k, hk, e⟩ := R.unit.isOfFinOrder.exists_pow_eq_one
    exact ⟨k * n₀ * (N + 1), Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, by simp [pow_mul, e]⟩
  have := exists_product R n
  rw [hφ, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨F, hF⟩ := this
  refine ⟨n, hN.le, F, fun α hs hα => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Multiset.mem_toFinset, not_or, not_not] at hs
  obtain ⟨h1, h2⟩ := hF α fun h => hs.2 (mem_aroots.2 ⟨R.d_ne, h⟩)
  rw [h2, trace_eq_sum_roots_charpoly]
  refine ⟨h1, ?_⟩
  exact hu _ _ (by rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim])
    fun z hz => hs.1 n (by omega) hn hα z (isRoot_of_mem_roots hz)

end PCurvatureTheory.Stepanov
