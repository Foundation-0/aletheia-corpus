import ZilberPink.Siegel.HeightBound.PunctureStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Metric

namespace LowestOrderNonvanishing

variable {d : Type}

def rs (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem restrictSome_apply (m : Option d →₀ ℕ) (i : d) : rs m i = m (some i) := by
  simp [rs, Finsupp.comapDomain_apply]

theorem eval_intPolynomialToComplex_eq_sum [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (intPolynomialToComplex p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [intPolynomialToComplex, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem eval_intCast_intPolynomialToComplex [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (intPolynomialToComplex p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [eval_intPolynomialToComplex_eq_sum, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem bp1 [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : Size X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (intPolynomialToComplex h) ≠ 0 := by
  classical
  obtain ⟨hdeg, hsum⟩ := hS
  set S := h.support with hSdef
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set k0 := S.inf' hSn (fun m => m none) with hk0
  obtain ⟨m0, hm0S, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = k0) with hS0
  have hm0S0 : m0 ∈ S0 := Finset.mem_filter.2 ⟨hm0S, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (rs m) (h.coeff m) with hJ
  have rinj : ∀ m ∈ S0, ∀ m' ∈ S0, rs m = rs m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [restrictSome_apply, restrictSome_apply] at this
  have hJc : J.coeff (rs m0) = h.coeff m0 := by
    rw [hJ, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm hne
      rw [if_neg]
      intro e
      exact hne (rinj m hm m0 hm0S0 e)
    · intro hn
      exact absurd hm0S0 hn
  have hJ0 : J ≠ 0 := by
    intro e
    have k := hJc
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 hm0S) k.symm
  set N := ⌊X⌋₊ with hN
  have hdN : h.totalDegree ≤ N := Nat.le_floor hdeg
  have hmdeg : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have k2 : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact k2.trans ((le_of_eq_of_le (by rfl) k).trans hdN)
  have hJdeg : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have hs2 := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at hs2
    obtain ⟨m, hm, hsm⟩ := hs2
    have := MvPolynomial.support_monomial_subset hsm
    rw [Finset.mem_singleton] at this
    subst this
    rw [restrictSome_apply]
    have k := hmdeg m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, hJa⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hJ0 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ hJdeg hc)
  have haX : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set aC : d → ℂ := fun i => (a i : ℂ) with haC
  have hJa1 : 1 ≤ ‖MvPolynomial.eval aC (intPolynomialToComplex J)‖ := by
    rw [haC, eval_intCast_intPolynomialToComplex, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hJa
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (intPolynomialToComplex J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := aC)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, haX, fun y hy z hz0 hz => ?_⟩
  have hyδ : dist y aC < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y aC < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hJy : 1 / 2 ≤ ‖MvPolynomial.eval y (intPolynomialToComplex J)‖ := by
    have k := hδ' hyδ
    rw [dist_eq_norm] at k
    have k2 := norm_sub_norm_le (MvPolynomial.eval aC (intPolynomialToComplex J)) (MvPolynomial.eval y (intPolynomialToComplex J))
    rw [norm_sub_rev] at k2
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have k1 : ‖y i - aC i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - aC) i) (by rwa [← dist_eq_norm])
    have k2 : ‖aC i‖ ≤ X := by
      rw [haC]
      simp only [Complex.norm_intCast]
      exact haX i
    have k3 : ‖y i‖ ≤ ‖y i - aC i‖ + ‖aC i‖ := by
      have := norm_add_le (y i - aC i) (aC i)
      rwa [sub_add_cancel] at this
    have k4 := Real.add_one_le_exp X
    linarith
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have hE1 : MvPolynomial.eval (fun i => Option.elim i z y) (intPolynomialToComplex h) = ∑ m ∈ S, F m := by
    rw [eval_intPolynomialToComplex_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have hJe : MvPolynomial.eval y (intPolynomialToComplex J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [hJ, intPolynomialToComplex, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [restrictSome_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = k0) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = k0), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (intPolynomialToComplex h) = z ^ k0 * MvPolynomial.eval y (intPolynomialToComplex J) + T := by
    rw [hE1, hsplit, hJe, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (k0 + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = k0), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (k0 + 1) * B) := by
      intro m hm
      obtain ⟨hmS, hne⟩ := Finset.mem_filter.1 hm
      have hge : k0 ≤ m none := Finset.inf'_le _ hmS
      have hgt : k0 + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hz1 hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (hmdeg m hmS)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have k2 : ∑ m ∈ S.filter (fun m => ¬ m none = k0), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = k0), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (k0 + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (k0 + 1) * B) := mul_le_mul_of_nonneg_right k2 (by positivity)
      _ = ‖z‖ ^ (k0 + 1) * B * Real.exp X := by ring
  have hsmall : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have k1 : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have k2 : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz k1 (by positivity) (by positivity)) (by positivity)
    have k3 : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have k4 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have k1 : ‖z ^ k0 * MvPolynomial.eval y (intPolynomialToComplex J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at k1
  have hzp : 0 < ‖z‖ ^ k0 := pow_pos (norm_pos_iff.2 hz0) _
  have k2 : ‖z‖ ^ k0 * (1 / 2) ≤ ‖z‖ ^ k0 * ‖MvPolynomial.eval y (intPolynomialToComplex J)‖ :=
    mul_le_mul_of_nonneg_left hJy hzp.le
  have k3 : ‖z‖ ^ (k0 + 1) * B * Real.exp X = ‖z‖ ^ k0 * (‖z‖ * B * Real.exp X) := by ring
  have k4 : ‖z‖ ^ k0 * (‖z‖ * B * Real.exp X) < ‖z‖ ^ k0 * (1 / 2) := mul_lt_mul_of_pos_left hsmall hzp
  linarith


end LowestOrderNonvanishing

theorem nonvanishingNearHyperplane_holds : NonvanishingNearHyperplane := fun d _ h X hX hS h0 => LowestOrderNonvanishing.bp1 h X hX hS h0

end SiegelZilberPink.SiegelHeightBound
