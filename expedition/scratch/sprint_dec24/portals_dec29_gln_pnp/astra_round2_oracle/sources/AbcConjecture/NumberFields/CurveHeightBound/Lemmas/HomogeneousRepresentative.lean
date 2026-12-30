import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WittHomogenisation

noncomputable section
namespace AbcNumberFields.D
open Polynomial

theorem weight_b_add {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem weight_rep_one {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ WeightDegree p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (WeightDegree p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + WeightDegree p a N := by
  zify [hN, hD]
  simp only [WeightDegree]
  push_cast
  ring

theorem weight_rep_two {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ WeightDegree p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + WeightDegree p a N) :
    p * (a * (N - 1) * (N - 1)) + (WeightDegree p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + WeightDegree p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [WeightDegree]
  push_cast
  ring

theorem homogeneous_rep_of (h0 : WeightLaws)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (BinaryFormRing F)[X]}, Form a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (res G H).IsHomogeneous (N * w)) : HomogeneousRep := by
  intro p _ K _ _ _ a N Gw C0 b hL _ hA q qs qt R R' hRep hSm hq hqs hqt
  obtain ⟨α, β, lam, hDK⟩ := hL.data
  have hform := hDK.form
  have hhomC0 := hL.hom
  have hw1 := hL.w1
  obtain ⟨ha1, hN2, hmonic, hdeg, hwG, -, -, hdΔ, hwb, hbdiv, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, hadd, hmono, hdt, hder, hdiv, hCw, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have haN1 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have haNa : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have hF1 : (a + 1) * p ≤ WeightDegree p a N := by
    simp only [WeightDegree]
    nlinarith
  have hF1' : 2 * p ≤ WeightDegree p a N := by
    simp only [WeightDegree]
    nlinarith
  have hδN : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hF2 := weight_rep_one hN1 hF1
  have hF7 : 2 * p ≤ p * (a * N * (N - 1)) + WeightDegree p a N := by omega
  have hF3 := weight_rep_two hN1 haN1 hF1 hF7
  have hF4 := weight_b_add (a := a) hN1
  simp only [HomogenisedSum]
  unfold HasSmallNorm at hSm
  generalize hGt : Gw.map (MvPolynomial.map (wittReduction (p := p) (K := K))) = Gt at *
  generalize hG : dehomogenise₂ Gt = G at *
  generalize hc : dehomogeniseTernary C0 = c at *
  generalize hΔ : dehomogeniseForm (res Gt (derivative Gt)) = Δ at *
  generalize hD : WeightDegree p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize heb : a * (N - 1) * (N - 1) = eb at *
  generalize hk : k1 p N = k at *
  have hF6 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans hδN (Nat.le_mul_of_pos_left δ hp1)
    omega
  have wcast : ∀ {n m : ℤ} {u : K[X][X]}, n = m → HasWeightedDegreeLE a n u → HasWeightedDegreeLE a m u := fun h hu => h ▸ hu
  have wle : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → HasWeightedDegreeLE a n u → HasWeightedDegreeLE a m u := fun h hu => hmono _ _ _ h hu
  have wmul : ∀ {n m : ℕ} {u v : K[X][X]}, HasWeightedDegreeLE a n u → HasWeightedDegreeLE a m v → HasWeightedDegreeLE a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu hv => wcast (by push_cast; ring) (hmul _ _ _ _ hu hv)
  have wsub : ∀ {n : ℕ} {u v : K[X][X]}, HasWeightedDegreeLE a n u → HasWeightedDegreeLE a n v → HasWeightedDegreeLE a n (u - v) :=
    fun hu hv => (hadd _ _ _ hu hv).2
  have wone : HasWeightedDegreeLE a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have wpow : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using wone
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact wmul ih hu
  have hqsN : HasWeightedDegreeLE a ((D - (a + 1) * p : ℕ) : ℤ) qs := wcast (by push_cast [Nat.cast_sub hF1]; ring) hqs
  have hqtN : HasWeightedDegreeLE a ((D - 2 * p : ℕ) : ℤ) qt := wcast (by push_cast [Nat.cast_sub hF1']; ring) hqt
  have hbN : HasWeightedDegreeLE a (eb : ℕ) b := wcast (by rw [← heb]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have hcN : HasWeightedDegreeLE a ((p * (a * N) : ℕ) : ℤ) c := wcast (by push_cast; ring) hwc
  have hGN : HasWeightedDegreeLE a ((a * N : ℕ) : ℤ) G := wcast (by push_cast; ring) hwG
  have hgN : HasWeightedDegreeLE a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    wcast (by push_cast [Nat.cast_sub haNa]; ring) (hder _ _ hGN)
  have hGtN : HasWeightedDegreeLE a ((a * N - 1 : ℕ) : ℤ) (dt G) :=
    wcast (by push_cast [Nat.cast_sub haN1]; ring) (hdt _ _ hGN)
  have hΔne : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdΔ
    omega
  have hΔN : HasWeightedDegreeLE a (δ : ℕ) (C Δ) := by
    have h' := (hCw ((0 : ℕ) : ℤ) Δ 1 hΔne).2 wone
    rw [mul_one, hdΔ] at h'
    exact wcast (by simp) h'
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have hRN : HasWeightedDegreeLE a ((p * δ + D : ℕ) : ℤ) R := by
    refine wle ?_ hSm.1
    push_cast
    linarith
  have hR'N : HasWeightedDegreeLE a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine wle ?_ hSm.2
    push_cast [Nat.cast_sub hF7]
    linarith
  obtain ⟨hb1, hhb1⟩ := hbdiv
  have hb1W : HasWeightedDegreeLE a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : HasWeightedDegreeLE a (δ : ℕ) (C Δ - b * derivative G) := wsub hΔN (wcast (by rw [hF4]) (wmul hbN hgN))
    have h' := (hdiv N _ G _ hmonic hdeg hwG hnum).2
    rw [hhb1, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact wcast (by push_cast [Nat.cast_sub hδN]; ring) h'
  obtain ⟨h1, hh1⟩ := hRep.1
  have h1W : HasWeightedDegreeLE a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : HasWeightedDegreeLE a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact wmul (wpow p hΔN) hq
    have t2 : HasWeightedDegreeLE a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      wle (by rw [← hF2]; push_cast; linarith) (wmul (wmul (wpow p hbN) hcN) hqsN)
    have h' := (hdiv N _ G _ hmonic hdeg hwG (wsub (wsub t1 t2) hRN)).2
    rw [hh1, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact wcast (by push_cast [Nat.cast_sub (le_trans hF6 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, hh2⟩ := hRep.2
  have h2W : HasWeightedDegreeLE a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : HasWeightedDegreeLE a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * qt) := by
      rw [C_pow]
      exact wcast (by congr 1; omega) (wmul (wpow p hΔN) hqtN)
    have t2 : HasWeightedDegreeLE a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * dt G ^ p * qs) :=
      wcast (by rw [← hF3]; push_cast; ring) (wmul (wmul (wpow p hbN) (wpow p hGtN)) hqsN)
    have h' := (hdiv N _ G _ hmonic hdeg hwG (wsub (wsub t1 t2) hR'N)).2
    rw [hh2, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact wcast (by push_cast [Nat.cast_sub hF6]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : CoeffForms a (a * N) Gt := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hform.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact hform.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hform.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have hCFy := hCF.derivative
  have hCFz := hCF.dv
  have hresδ : (res Gt (derivative Gt)).IsHomogeneous δ := by
    have h' := hres hform hCFy.1 hCFy.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [haNa, hN1]; ring] at h'
  have hWhom := isWeightedHomogeneous_toRel3 hCF
  have hW1 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1 =
      ∑ j, lv0 K (MvPolynomial.pderiv j (toRel3 Gt) ^ p) * MvPolynomial.X (j, 1) + lv0 K C0 := by
    rw [hw1, toRel3_map, hGt]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (lv0 K (toRel3 Gt)) =
        ξ (0, 0) ^ (a * N) * at2 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (lv0 K (MvPolynomial.pderiv 1 (toRel3 Gt))) =
        ξ (0, 0) ^ (a * N - a) * at2 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (lv0 K (MvPolynomial.pderiv 2 (toRel3 Gt))) =
        ξ (0, 0) ^ (a * N - 1) * at2 (dt G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (lv0 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * at2 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] (res Gt (derivative Gt)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_levelZero_ternary_eq_pow_mul hCF ξ hx, hG]
    · rw [pderiv_toRel3_y, eval_levelZero_ternary_eq_pow_mul hCFy ξ hx, dehomogenise_derivative, hG]
    · rw [pderiv_toRel3_z, eval_levelZero_ternary_eq_pow_mul hCFz ξ hx, dehomogenise_coeffDerivative_eq_innerDerivative, hG]
    · rw [eval_levelZero_of_isWeightedHomogeneous hhomC0 ξ hx, hc]
    · rw [eval_levelZero_rename_xz hresδ ξ hx, hΔ]
  have hEq : lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] (res Gt (derivative Gt))) -
      homE a eb b * lv0 K (MvPolynomial.pderiv 1 (toRel3 Gt)) = lv0 K (toRel3 Gt) * homE a (δ - a * N) hb1 := by
    apply eq_of_eval_eq_of_ne_zero ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, ey, -, -, eΔ⟩ := ev ξ hx
    have isAffineOpen_coverInter := congrArg (fun u => at2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hhb1
    simp only [evalBivariate_sub, evalBivariate_mul, evalBivariate_C] at isAffineOpen_coverInter
    rw [map_sub, map_mul, map_mul, eΔ, ey, e0, eval_weightedHomogenise hbN ξ hx, eval_weightedHomogenise hb1W ξ hx]
    have k1 : ξ (0, 0) ^ eb * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, hF4]
    have k2 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' hδN]
    linear_combination ξ (0, 0) ^ δ * isAffineOpen_coverInter -
      (at2 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        at2 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1 -
      (at2 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        at2 hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k2
  have hB1 : lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] (res Gt (derivative Gt))) ^ p * homE a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * homE a eb b ^ p * homE a (D - (a + 1) * p) qs * lv0 K C0 -
      homE a (p * δ + D) R = lv0 K (toRel3 Gt) * homE a (p * δ + D - a * N) h1 := by
    apply eq_of_eval_eq_of_ne_zero ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, eC, eΔ⟩ := ev ξ hx
    have isAffineOpen_coverInter := congrArg (fun u => at2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hh1
    simp only [evalBivariate_sub, evalBivariate_mul, evalBivariate_pow, evalBivariate_C, Polynomial.eval_pow] at isAffineOpen_coverInter
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [eΔ, e0, eC, eval_weightedHomogenise hq ξ hx, eval_weightedHomogenise hbN ξ hx, eval_weightedHomogenise hqsN ξ hx, eval_weightedHomogenise hRN ξ hx,
      eval_weightedHomogenise h1W ξ hx]
    have k1 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have k2 : ξ (0, 0) ^ p * (ξ (0, 0) ^ eb) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← hF2]
      ring
    have k3 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * isAffineOpen_coverInter +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * at2 q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1 -
      (at2 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        at2 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        at2 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k2 -
      (at2 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        at2 h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k3
  have hB2 : lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] (res Gt (derivative Gt))) ^ p * homE a (D - 2 * p) qt -
      homE a eb b ^ p * homE a (D - (a + 1) * p) qs * lv0 K (MvPolynomial.pderiv 2 (toRel3 Gt)) ^ p -
      homE a (p * δ + D - 2 * p) R' = lv0 K (toRel3 Gt) * homE a (p * δ + D - 2 * p - a * N) h2 := by
    apply eq_of_eval_eq_of_ne_zero ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, ez, -, eΔ⟩ := ev ξ hx
    have isAffineOpen_coverInter := congrArg (fun u => at2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hh2
    simp only [evalBivariate_sub, evalBivariate_mul, evalBivariate_pow, evalBivariate_C, Polynomial.eval_pow] at isAffineOpen_coverInter
    simp only [map_sub, map_mul, map_pow]
    rw [eΔ, e0, ez, eval_weightedHomogenise hqtN ξ hx, eval_weightedHomogenise hbN ξ hx, eval_weightedHomogenise hqsN ξ hx, eval_weightedHomogenise hR'N ξ hx,
      eval_weightedHomogenise h2W ξ hx]
    have k1 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have k2 : (ξ (0, 0) ^ eb) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← hF3]
      ring
    have k3 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * isAffineOpen_coverInter +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * at2 qt (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1 -
      (at2 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        at2 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        at2 (dt G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * k2 -
      (at2 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        at2 h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k3
  have hFrob : lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] (res Gt (derivative Gt))) ^ p = homE a eb b ^ p * lv0 K (MvPolynomial.pderiv 1 (toRel3 Gt)) ^ p + lv0 K (toRel3 Gt) ^ p * homE a (δ - a * N) hb1 ^ p := by
    rw [show lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] (res Gt (derivative Gt))) = homE a eb b * lv0 K (MvPolynomial.pderiv 1 (toRel3 Gt)) + lv0 K (toRel3 Gt) * homE a (δ - a * N) hb1 by linear_combination hEq, add_pow_char, mul_pow, mul_pow]
  have hEul : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1 - lv0 K (MvPolynomial.pderiv 1 (toRel3 Gt)) ^ p * S1p p a - lv0 K (MvPolynomial.pderiv 2 (toRel3 Gt)) ^ p * T1 p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * lv0 K C0 =
      ((a * N : ℕ) : B3 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * lv0 K (toRel3 Gt) ^ p := by
    rw [hW1]
    exact euler_pow C0 hWhom
  have key : lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] (res Gt (derivative Gt))) ^ p * (homE a D q + homE a (D - (a + 1) * p) qs * S1p p a + homE a (D - 2 * p) qt * T1 p) =
      homE a (p * δ + D) R + homE a (p * δ + D - 2 * p) R' * T1 p + lv0 K (toRel3 Gt) * (homE a (p * δ + D - a * N) h1 + homE a (p * δ + D - 2 * p - a * N) h2 * T1 p) +
      lv0 K (toRel3 Gt) ^ p * (homE a (δ - a * N) hb1 ^ p * homE a (D - (a + 1) * p) qs * S1p p a - ((a * N : ℕ) : B3 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * homE a eb b ^ p * homE a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * homE a eb b ^ p * homE a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + T1 p * hB2 + (homE a (D - (a + 1) * p) qs * S1p p a) * hFrob - (homE a eb b ^ p * homE a (D - (a + 1) * p) qs) * hEul
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : B3 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (w6 a p) m →
        φ.IsWeightedHomogeneous (w6 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : B3 K) ^ n).IsWeightedHomogeneous (w6 a p) (n * w6 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (w6 a p) v).pow n
    have hCa : (MvPolynomial.C (a : K) : B3 K) = (a : B3 K) := map_natCast _ _
    have hS1 : (S1p p a : B3 K).IsWeightedHomogeneous (w6 a p) (p + p * a) := by
      rw [S1p, ← hCa, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : B3 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : B3 K)]
      exact (wt (by simp [w6, w3]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [w6, w3] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (w6 a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have hT1 : (T1 p : B3 K).IsWeightedHomogeneous (w6 a p) (2 * p) := by
      rw [T1, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : B3 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : B3 K)]
      exact (wt (by simp [w6, w3] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [w6, w3] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((isWeightedHomogeneous_weightedHomogenise p hqsN).mul hS1)
    have e3 := wt (n := D) (by omega) ((isWeightedHomogeneous_weightedHomogenise p hqtN).mul hT1)
    exact ((isWeightedHomogeneous_weightedHomogenise p hq).add e2).add e3
  ·
    obtain ⟨A1, hA1⟩ := X_pow_dvd_weightedHomogenise hSm.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := X_pow_dvd_weightedHomogenise hSm.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub hF7]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), lv0 K (toRel3 Gt), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have mW0 : lv0 K (toRel3 Gt) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), lv0 K (toRel3 Gt), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have mW1 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), lv0 K (toRel3 Gt), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 Gw)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ mW0))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ mW0 p hp0))) (Ideal.mul_mem_right _ _ mW1)
  ·
    intro ξ hW0ξ hW1ξ hx _ hRR hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, hW0ξ, hW1ξ, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [eval_weightedHomogenise hRN ξ hx, eval_weightedHomogenise hR'N ξ hx] at hk'
    apply hRR
    have hX0 : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have k4 : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [k4] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * at2 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        at2 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (T1 p)) = 0 := by
      linear_combination -hk'
    have h6 := (mul_eq_zero.mp h5).resolve_left hX0
    field_simp
    linear_combination h6

end AbcNumberFields.D
