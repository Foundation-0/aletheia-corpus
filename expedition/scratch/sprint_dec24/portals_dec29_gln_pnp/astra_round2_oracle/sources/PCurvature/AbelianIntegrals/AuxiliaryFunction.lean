import PCurvature.AbelianIntegrals.ConvergentConjugates
import PCurvature.AbelianIntegrals.LowestTerms

noncomputable section
namespace PCurvatureTheory.Abel.Auxiliary
open MvPowerSeries NumberField NNReal
open Fintype (card)
variable {K σ ι : Type} [Field K] [Fintype ι] {r : ℝ≥0} {v : ι → MvPowerSeries σ K} {N : ℕ} {D : ℕ → ℕ}

open scoped Classical in
def aux (v : ι → MvPowerSeries σ K) (ξ : (ι → Fin N) → K) : MvPowerSeries σ K := ∑ e, ξ e • ∏ i, v i ^ (e i : ℕ)

theorem aux_ne_zero (h : AlgebraicIndependent K v) {ξ : (ι → Fin N) → K} (h0 : ξ ≠ 0) : aux v ξ ≠ 0 := fun e => by
  classical
  have := ((MvPolynomial.basisMonomials ι K).linearIndependent.map_injOn (MvPolynomial.aeval v).toLinearMap (Function.Injective.injOn h)).comp
    (fun e : ι → Fin N => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) ((Equiv.injective _).comp Fin.val_injective.comp_left)
  exact h0 (funext (Fintype.linearIndependent_iff.1 this ξ (by simpa [aux, MvPolynomial.aeval_monomial] using e)))

def Den (D : ℕ → ℕ) (f : MvPowerSeries σ K) : Prop := ∀ α, IsIntegral ℤ (D α.degree * coeff α f)

theorem den_monomial (β : σ →₀ ℕ) : Den D (monomial β (1 : K)) := fun α => by
  classical
  rw [coeff_monomial]
  split_ifs
  exacts [(isIntegral_natCast _).mul isIntegral_one, (isIntegral_natCast _).mul isIntegral_zero]

theorem den_prod (hmul : ∀ m n, D m * D n ∣ D (m + n)) (h : ∀ i, Den D (v i)) (e : ι → ℕ) : Den D (∏ i, v i ^ e i) := by
  classical
  let S : Submonoid (MvPowerSeries σ K) := ⟨⟨{f | Den D f}, fun {f g} hf hg α => by
    rw [coeff_mul, Finset.mul_sum]
    refine .sum _ fun p hp => ?_
    obtain ⟨k, hk⟩ := hmul p.1.degree p.2.degree
    rw [← Finset.mem_antidiagonal.1 hp, map_add, hk]
    convert ((hf p.1).mul (hg p.2)).mul (isIntegral_natCast k) using 1
    push_cast; ring⟩, den_monomial 0⟩
  exact S.prod_mem fun i _ => S.pow_mem (h i) _

theorem den_aux (h : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i)) {ξ : (ι → Fin N) → K} (hξ : ∀ e, IsIntegral ℤ (ξ e)) : Den D (aux v ξ) := fun α => by
  simp only [aux, map_sum, Finset.mul_sum, coeff_smul, mul_left_comm _ (ξ _)]
  exact .sum _ fun e _ => (hξ e).mul (h _ α)

theorem card_le (N n : ℕ) : (N : ℝ) ^ n ≤ (2 ^ n) ^ N := by
  rw [pow_right_comm]; gcongr; exact_mod_cast N.lt_two_pow_self.le

variable [NumberField K]

variable (K) in
theorem siegel : ∃ c : ℝ, 1 ≤ c ∧ ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] (a : α → β → K) (A : ℝ), 2 * card α ≤ card β → 1 ≤ A →
    (∀ k l, IsIntegral ℤ (a k l)) → (∀ k l, house (a k l) ≤ A) →
    ∃ ξ : β → K, ξ ≠ 0 ∧ (∀ l, IsIntegral ℤ (ξ l)) ∧ (∀ l, house (ξ l) ≤ c * card β * A) ∧ ∀ k, ∑ l, a k l * ξ l = 0 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), a ≠ 0 → card α < card β →
      (∀ k l, house (a k l : K) ≤ A) → ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
        ∀ l, house (ξ l).1 ≤ c * (c * card β * A) ^ ((card α : ℝ) / (card β - card α)) :=
    ⟨_, fun α β _ _ _ a A ha h hA => house.exists_ne_zero_int_vec_house_le K a ha Fintype.card_pos h rfl hA rfl⟩
  obtain ⟨b, b1, hb⟩ := exists_ge_ge 1 |c|
  refine ⟨b * b, by bound, fun α β _ _ _ a A h A1 hi hA => ?_⟩
  have p0 : 0 < card α := Fintype.card_pos
  have q1 : (1 : ℝ) ≤ card β := by norm_cast; omega
  have h1 : 1 ≤ b * card β * A := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b1 q1) A1
  rw [show b * b * card β * A = b * (b * card β * A) by ring]
  obtain rfl | ha := eq_or_ne a 0
  · have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
    exact ⟨1, one_ne_zero, fun _ => isIntegral_one, fun _ => by simpa [house] using one_le_mul_of_one_le_of_one_le b1 h1, by simp⟩
  obtain ⟨ξ, h0, e, hξ⟩ := hc α β (fun k l => ⟨a k l, hi k l⟩) A (fun e => ha (funext₂ fun k l => congr(($e k l).1))) (by omega) hA
  refine ⟨fun l => ξ l, by simpa [funext_iff] using h0, fun l => (ξ l).2, fun l => (hξ l).trans ((le_abs_self _).trans ?_), fun k => ?_⟩
  · have : (2 : ℝ) * card α ≤ card β := by exact_mod_cast h
    have : (0 : ℝ) < card β - card α := by linarith
    grw [abs_mul, Real.abs_rpow_le_abs_rpow, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (zero_le_one.trans A1), hb, hb]
    gcongr b * ?_
    exact Real.rpow_le_self_of_one_le h1 ((div_le_one this).2 (by linarith))
  · have := congr(algebraMap (𝓞 K) K ($e k))
    simp only [Matrix.mulVec, dotProduct, map_sum] at this
    exact this

theorem exists_normLe_prod {d : MvPowerSeries σ K} (hd : d ∈ conv r) (h : ∀ i, d * v i ∈ conv r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N (e : ι → Fin N), NormLe r (d ^ (N * card ι) * ∏ i, v i ^ (e i : ℕ)) (B ^ N) := by
  have ev {f : MvPowerSeries σ K} (hf : f ∈ conv r) : ∀ᶠ B in .atTop, NormLe r f B :=
    Filter.eventually_atTop.2 ((mem_conv_iff_normLe.1 hf).imp fun _ h _ => h.mono)
  obtain ⟨B, B1, hd, h⟩ := ((Filter.eventually_ge_atTop 1).and ((ev hd).and (Filter.eventually_all.2 fun i => ev (h i)))).exists
  refine ⟨B ^ card ι, one_le_pow₀ B1, fun N e => ?_⟩
  have key (i : ι) : NormLe r (d ^ N * v i ^ (e i : ℕ)) (B ^ N) := by
    simpa only [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (e i).2.le] using (hd.pow (N - e i)).mul ((h i).pow (e i))
  simpa [Finset.prod_mul_distrib, pow_mul, pow_right_comm B N] using NormLe.prod key .univ

variable [Fintype σ]

theorem exists_aux (hr : 0 < r) (hc : ∀ i, v i ∈ conv r) {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n) (hv : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N W, 0 < W → N ≤ W → 2 * W ^ card σ ≤ N ^ card ι →
      ∃ ξ : (ι → Fin N) → K, ξ ≠ 0 ∧ (∀ e, IsIntegral ℤ (ξ e)) ∧ (∀ e, house (ξ e) ≤ A ^ W) ∧ W ≤ (aux v ξ).order := by
  classical
  obtain ⟨c, c1, hs⟩ := siegel K
  obtain ⟨B, B1, hB⟩ := exists_normLe_prod (v := v) (one_mem (conv r)) (by simpa)
  obtain ⟨R, R1, hR⟩ := exists_ge_ge 1 (C * (r : ℝ)⁻¹)
  simp only [one_pow, one_mul] at hB
  have one {a b : ℝ} : 1 ≤ a → 1 ≤ b → 1 ≤ a * b := one_le_mul_of_one_le_of_one_le
  have h2 : (1 : ℝ) ≤ 2 ^ card ι := one_le_pow₀ one_le_two
  refine ⟨c * 2 ^ card ι * (B * R), one (one c1 h2) (one B1 R1), fun N W W0 hN hW => ?_⟩
  let E := {α : σ →₀ ℕ // α.degree < W}
  have inj : Function.Injective fun (α : E) i => (⟨α.1 i, (Finsupp.le_degree ..).trans_lt α.2⟩ : Fin W) :=
    fun α β e => Subtype.ext (Finsupp.ext fun i => congr(($e i).1))
  have := Fintype.ofInjective _ inj
  have : Nonempty E := ⟨0, W0⟩
  obtain ⟨ξ, h0, hi, hξ, e⟩ := hs E (ι → Fin N) (fun α e => D α.1.degree * coeff α.1 (∏ i, v i ^ (e i : ℕ))) ((B * R) ^ W)
    (by grw [Fintype.card_le_of_injective _ inj]; simpa) (one_le_pow₀ (one B1 R1)) (fun α e => hv _ _) fun ⟨α, hα⟩ e => by
      calc _ ≤ B ^ N * (C * (r : ℝ)⁻¹) ^ α.degree := by
            grw [house_nat_mul, (hB N e).house_le hr, (hD _).2]; exact le_of_eq (by push_cast; ring)
        _ ≤ _ := by grw [hR, mul_pow]; gcongr
  refine ⟨ξ, h0, hi, fun e => (hξ e).trans ?_, nat_le_order fun α hα => ?_⟩
  · grw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_le, mul_pow (c * _), mul_pow c]
    gcongr
    exact le_self_pow₀ c1 W0.ne'
  · simpa [aux, mul_assoc, ← Finset.mul_sum, (hD _).1.ne', mul_comm (ξ _)] using e ⟨α, hα⟩

theorem exists_upper (hr : 0 < r) {c : K} (c0 : c ≠ 0) {μ : σ → MvPowerSeries σ K} (hμ : ∀ i, 2 ≤ (μ i - c • X i).order)
    (h : ∀ i, subst μ (v i) ∈ mero r) : ∃ E : ℝ, 0 ≤ E ∧ ∀ N (ξ : (ι → Fin N) → K) (H : ℝ), 0 ≤ H → (∀ e, house (ξ e) ≤ H) → aux v ξ ≠ 0 →
      ∃ α, coeff α (aux v ξ) ≠ 0 ∧ house (c ^ α.degree * coeff α (aux v ξ)) ≤ E ^ N * H * (r : ℝ)⁻¹ ^ α.degree := by
  classical
  obtain ⟨d, hd, d0, h⟩ := exists_common_den h
  obtain ⟨B, B1, hB⟩ := exists_normLe_prod hd h
  obtain ⟨γ, γ0, hγ⟩ := Lowest.exists_coeff_pow_mul d0
  have := house_nonneg (coeff γ d)⁻¹
  refine ⟨(house (coeff γ d)⁻¹ * (r : ℝ)⁻¹ ^ γ.degree) ^ card ι * 2 ^ card ι * B, by positivity, fun N ξ H H0 hξ h0 => ?_⟩
  obtain ⟨β, β0, hβ⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.1 h0)
  obtain ⟨α, hα, α0, e⟩ := hγ (subst μ (aux v ξ)) β (by simp [Lowest.coeff_subst_of_le hμ hβ.le, c0, β0])
  rw [Lowest.coeff_subst_of_le hμ (hβ ▸ Nat.cast_le.2 hα)] at α0 e
  refine ⟨α, right_ne_zero_of_mul α0, ?_⟩
  have hn : NormLe r (d ^ (N * card ι) * subst μ (aux v ξ)) (N ^ card ι * (H * B ^ N)) := by
    have := NormLe.sum (fun e => (hB N e).smul (hξ e)) .univ
    simp only [← substAlgHom_apply (Lowest.hasSubst hμ), aux, map_sum, map_smul, map_prod, map_pow] at this ⊢
    simpa [Finset.mul_sum] using this
  rw [← inv_mul_cancel_left₀ (pow_ne_zero (N * card ι) γ0) (c ^ _ * _), ← e, ← inv_pow]
  grw [house_mul_le, house_pow, hn.house_le hr, card_le, map_add, map_nsmul, smul_eq_mul]
  exact le_of_eq (by ring)

theorem not_algebraicIndependent (hι : card ι = card σ + 1) (hr : 0 < r) (hc : ∀ i, v i ∈ conv r) {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n)
    (hv : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i))
    (h : ∀ m : ℕ, 0 < m → ∃ μ : σ → MvPowerSeries σ K, (∀ i, 2 ≤ (μ i + m • X i).order) ∧ ∀ i, subst μ (v i) ∈ mero r) :
    ¬AlgebraicIndependent K v := fun ind => by
  obtain ⟨A, A1, hA⟩ := exists_aux hr hc hD hv
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (C * A * (r : ℝ)⁻¹))
  have m0 : 0 < m := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hm)
  obtain ⟨μ, hμ, h⟩ := h m m0
  obtain ⟨E, E0, hE⟩ := exists_upper hr (c := -(m : K)) (by simp [m0.ne']) (by simpa only [neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul]) h
  obtain ⟨t, t2, ht⟩ := ((Filter.eventually_ge_atTop 2).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (E ^ 2))).exists
  obtain ⟨ξ, h0, hi, hξ, hW⟩ := hA (2 * t ^ card σ) (t * t ^ card σ) (by positivity) (by gcongr) (by
    rw [hι, ← pow_succ', mul_pow, pow_right_comm]; gcongr; exact le_self_pow₀ one_le_two (by simp))
  obtain ⟨α, α0, hα⟩ := hE _ ξ _ (by positivity) hξ (aux_ne_zero ind h0)
  replace hW : t * t ^ card σ ≤ α.degree := Nat.cast_le.1 (hW.trans (order_le α0))
  have low := one_le_house_of_isIntegral (den_aux hv hi α) (by simp [(hD _).1.ne', α0])
  generalize α.degree = w, coeff α (aux v ξ) = x at *
  have e : house ((-m) ^ w * x) = m ^ w * house x := by
    rw [← Nat.cast_pow, ← house_nat_mul, neg_pow]
    obtain e | e := neg_one_pow_eq_or K w <;> simp [e, house]
  refine (pow_lt_pow_left₀ ht (by positivity) (n := t ^ card σ) (by positivity)).not_ge
    (le_of_mul_le_mul_right (a := (m : ℝ) ^ w) ?_ (by positivity))
  rw [← pow_mul, ← pow_mul]
  calc _ ≤ 2 ^ w * m ^ w * house (D w * x) := by grw [← low, mul_one, pow_le_pow_right₀ one_le_two hW]
    _ = 2 ^ w * D w * house ((-m) ^ w * x) := by rw [e, house_nat_mul]; ring
    _ ≤ _ := by grw [hα, (hD w).2, pow_le_pow_right₀ A1 hW, ← hm]; exact le_of_eq (by push_cast; ring)

end PCurvatureTheory.Abel.Auxiliary
