/- Reading edition
Combines exponent identities and inequalities in an ordered group with zero to show
counterexample data is empty for large degree, yielding the bounded extension statement in
every dimension.
-/

import P.AdditionalResults.L.LocalExpansionValuationEstimate
import P.AdditionalResults.V.ValuedPowerSeriesJetDeterminants
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas
open SupplementaryConditions MvPolynomial Module IntermediateField Filter BoundContext ArithmeticBackground ENNReal
noncomputable section
variable {ν : ℕ}

theorem three_step_bound_combination {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {A Λ d D B P c w e J X Q : Γ} {m k a r r' p q j s t ν : ℕ}
    (w0 : w ≠ 0) (hBNe11 : B ≠ 0) (h0 : A ≤ w ^ (2 * r') * Λ)
    (h1 : Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) ≤ P)
    (h2 : D ^ (ν + 1) * B ^ (2 * (ν + 1) * a * r) = c * w ^ (k * r)) (hp : 34 * k * r = p + 2 * r' * m)
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r')
    (h3 : 1 ≤ w ^ (j * j) * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))) (h4 : B * X ^ s = Q)
    (ht : (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t) : (d * c ^ 34) ^ (j * j) * A ^ (m * (j * j)) ≤
      J ^ ((j + 2 * ν) * (j + ν) * p) * (P ^ (j * j) * Q ^ (q * (j * j)) * e ^ (2 * ν * j * p) * X ^ t) := by
  have a1 : d * c ^ 34 * A ^ m * w ^ p ≤ P * B ^ q := by
    calc _ ≤ d * c ^ 34 * (w ^ (2 * r') * Λ) ^ m * w ^ p := by gcongr
      _ = Λ ^ m * d * (c * w ^ (k * r)) ^ 34 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show k * r * 34 = p + 2 * r' * m by rw [← hp]; ring, pow_add]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) * B ^ q := by
        rw [← h2, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 2 * (ν + 1) * a * r * 34 = a * r' * (ν + 1 + (ν + 1)) + q by linarith, pow_add,
          show (ν + 1) * 34 = 17 * (ν + 1 + (ν + 1)) by ring]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  generalize (j + 2 * ν) * (j + ν) = n at h3 ht ⊢
  generalize j * j = i at h3 ht ⊢
  calc _ ≤ (d * c ^ 34) ^ i * A ^ (m * i) * (w ^ i * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ n) ^ p :=
        le_mul_of_one_le_right' (one_le_pow_of_one_le' h3 p)
    _ = (d * c ^ 34 * A ^ m * w ^ p) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by
        simp only [mul_pow, ← pow_mul, mul_comm p i]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (P * B ^ q) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by gcongr
    _ = _ := by rw [ht, ← h4]; simp only [mul_pow, ← pow_mul, pow_add, mul_assoc s]; simp only [mul_comm, mul_left_comm, mul_assoc]
theorem scaled_rank_exponent_le {ν a r r' : ℕ} (h : r' ≤ r) : 2 * (ν + 1) * a * r' ≤ 68 * (ν + 1) * a * r :=
  Nat.mul_le_mul (Nat.mul_le_mul_right a (by omega)) h
theorem scaled_degree_exponent_le {n b r r' : ℕ} (h : r' ≤ r) : 2 * r' * (4 * n) ≤ 34 * (8 * n + b) * r := by
  have := Nat.mul_le_mul_left (8 * n) h
  nlinarith [Nat.zero_le (b * r), Nat.zero_le (n * r)]
theorem exponent_identity_of_degree_split {ν p q s n a b r r' : ℕ} (hp : 34 * (8 * n + b) * r = p + 2 * r' * (4 * n))
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') (hInPolar : 4 * n = a * s) : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r := by
  zify at hp hq hInPolar ⊢
  linear_combination -(ν + 1 : ℤ) * hp + s * hq + (68 * (ν + 1) * r - 2 * (ν + 1) * r' : ℤ) * hInPolar
theorem shifted_degree_product_eq {ν p q s b r j t : ℕ} (h : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r)
    (ht : t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p) :
    (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t := by
  zify at h ht ⊢
  linear_combination (j * j : ℤ) * h - ht
theorem exponent_budget_le_of_choice {ν j p c' Y a r' : ℕ} (hY : Y = (ν + 1) * (3 * ν + 2 * ν * ν)) (hj : j = p * (2 * ν * c' + Y) + 1) (ha : 0 < a)
    (hr : 0 < r') : 2 * ν * j * p * c' + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p + 1 ≤ a * r' * (j * j) := by
  have hJPos : 0 < j := by omega
  have hJSq : j * j = j * (p * (2 * ν * c' + Y) + 1) := by rw [← hj]
  have hProdLe : (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ Y * j := by
    calc (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ (ν + 1) * (3 * ν * j + 2 * ν * ν * j) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hJPos) _)
      _ = Y * j := by rw [hY]; ring
  exact le_trans (by linarith [Nat.mul_le_mul_right p hProdLe]) (Nat.le_mul_of_pos_left (j * j) (Nat.mul_pos ha hr))
theorem total_exponent_le_constant_mul {ν a b q r r' C : ℕ} (hC : C = 100 * (ν + 1) * 2 ^ ν) (selectedCoordinates : 4 * b ≤ a) (hr : r ≤ 2 ^ ν * r')
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') :
    (ν + 1 + (ν + 1)) * (r' * (2 * a + b)) + q + 34 * (ν + 1) * b * r + a * r' ≤ C * (a * r') := by
  have e1 := Nat.mul_le_mul_left ((ν + 1) * a) hr
  have e2 := Nat.mul_le_mul_left ((ν + 1) * b) hr
  have hMulPowLe := Nat.mul_le_mul_right ((ν + 1) * 2 ^ ν * r') selectedCoordinates
  have hMulLe := Nat.mul_le_mul_right ((ν + 1) * r') selectedCoordinates
  have hMulPowGe := Nat.mul_le_mul_left ((ν + 1) * a * r') (Nat.one_le_two_pow (n := ν))
  have hMulGe : a * r' ≤ (ν + 1) * a * r' := by nlinarith [Nat.zero_le (a * r')]
  rw [hC]
  linarith [Nat.zero_le ((ν + 1) * a * r' * 2 ^ ν), Nat.zero_le ((ν + 1) * a * r'), Nat.zero_le ((ν + 1) * b * r'),
    Nat.zero_le ((ν + 1) * b * 2 ^ ν * r')]
theorem isEmpty_data_of_large_degree (hV : derivationHeightEstimate) (hν : 1 ≤ ν) (η : ℝ) (hη : 0 < η) : ∃ s₀, ∀ s ≥ s₀, IsEmpty (Data2 ν s η) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 100 * (ν + 1) * 2 ^ ν := ⟨_, rfl⟩
  refine ⟨⌈(C : ℝ) / η⌉₊ + 1, fun s hs => ⟨fun d => ?_⟩⟩
  have := charZero_of_injective_algebraMap (algebraMap Qbar d.σ.Q).injective
  have hCLe8 : (C : ℝ≥0∞) ≤ s * ENNReal.ofReal η := by
    rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_mul s.cast_nonneg]
    exact ofReal_le_ofReal ((div_le_iff₀ hη).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_of_succ_le hs))))
  have s0 : 0 < s := by omega
  obtain ⟨b₀, A, e, c, hA, hc, he, hg⟩ := d.null s0
  obtain ⟨c', hc'⟩ := ENNReal.exists_nat_gt hc
  obtain ⟨b, hb⟩ : ∃ b, b = (ν + 1) * b₀ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (b + 2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (b + 2) * s := ⟨_, rfl⟩
  have hTwoLe : b + 2 ≤ n := hn ▸ Nat.le_mul_of_pos_right _ s0
  have hInPolar : 4 * n = a * s := by rw [ha, hn]; ring
  obtain ⟨g, g1⟩ := exists_product_basis d.Φ d.hom A hA (2 * a) (8 * n + b) (by rw [← hb]; linarith)
  obtain ⟨g', g2⟩ := exists_product_basis d.Φ d.hom A hA a (4 * n + b) (by rw [← hb]; linarith)
  rw [← hb] at g1 g2
  obtain ⟨c₁, c0, hc₁⟩ := eval_det_pow_eq_const_mul_jet_det g
  let S := Finset.univ.biUnion fun a => (d.Φ a).coeffs
  have hS : ∀ x ∈ S, d.toNegligibleNumberFieldFamily.Support2 x := fun x hx => by
    obtain ⟨a, -, h⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 h
    exact d.coef a α
  have hκ : ∀ a α, (d.Φ a).coeff α ∈ Subfield.closure (S : Set d.σ.Q) := fun a α => (eq_or_ne ((d.Φ a).coeff α) 0).elim
      (fun e => by rw [e]; exact zero_mem _) fun h =>
    Subfield.subset_closure (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, coeff_mem_coeffs _ h⟩)
  obtain ⟨c₀, hc₀, hMeasureLt⟩ := d.toNegligibleNumberFieldFamily.power2 (ν := ν) hV S hS _ rfl
  obtain ⟨bound, hBoundGt⟩ := ENNReal.exists_nat_gt hc₀
  obtain ⟨z, E, hTraceBounds, hTopGram, hRatioBound⟩ := d.flattenFinEquiv _ (d.closure_countable_supported S.countable_toSet hS).1 (d.closure_countable_supported S.countable_toSet hS).2
  obtain ⟨N₀, ⟨ε⟩⟩ := Finite.exists_equiv_fin (BoundedMultiIndex ν (4 * n + b))
  have d0 := fun t => det_eval_basis_ne_zero2 ε g' E (fun i => z i t) (fun i a α => hTraceBounds i (coeff_mem_of_generatorProduct hκ (g2 _) α)) (fun i j h => hTopGram i j h t)
    fun i => ((hRatioBound i).1 t).2
  obtain ⟨τ, _, hTauSpec, a1, a2, a3⟩ := exists_product_vector_height_sum d.σ (fun i => matrixBlock (z (ε i))) (fun i e => (ofReal_pos.2 hη).not_ge
    ((hRatioBound (ε i)).2.trans_eq ((congrArg _ e).trans (d.σ.ultralimit_height_const 0)))) Finset.univ
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card (BoundedMultiIndex ν (8 * n + b)) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = Fintype.card (BoundedMultiIndex ν (4 * n + b)) := ⟨_, rfl⟩
  rw [← hr] at hc₁
  have hRadiusBounds : r' ≤ r ∧ r ≤ 2 ^ ν * r' ∧ 0 < r' := ⟨by rw [hr, hr']; exact card_monomials_mono (by omega), by rw [hr, hr']; exact card_monomials_double_le n b,
    by rw [hr']; exact Fintype.card_pos_iff.2 ⟨⟨0, by simp⟩⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, 34 * (8 * n + b) * r = p + 2 * r' * (4 * n) := Nat.exists_eq_add_of_le' (scaled_degree_exponent_le hRadiusBounds.1)
  obtain ⟨q, hq⟩ : ∃ q, 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r' :=
    Nat.exists_eq_add_of_le' (scaled_rank_exponent_le hRadiusBounds.1)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (ν + 1) * (3 * ν + 2 * ν * ν) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = p * (2 * ν * c' + Y) + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p := ⟨_, rfl⟩
  have ind := Data2.linear_independent_of_cover _ (fun i => z i (.inl 0)) E (fun i => ⟨hTraceBounds i, ((hRatioBound i).1 (.inl 0)).1.1⟩) (fun i j h => hTopGram i j h (.inl 0))
    fun i => ((hRatioBound i).1 (.inl 0)).2
  choose D U p1 p2 dyadic_theta_dependence_of_components using fun i => trivialAbelianVariety _ d.Φ d.hom hκ A hA (z i (.inl 0)) ((hRatioBound i).1 (.inl 0)).1.1
    ((ind (i + 1)).comp (Prod.mk (Fin.last i)) (Prod.mk_right_injective _)) ((4 * n + 2 * a) * (j + ν) + 8 * n + b) j
      (by omega) (by nlinarith)
  have hb' : ∀ i t, ResidueBox d.σ (fun O => maxValuation2 O (z i t)) 1 ∧ ResidueBox d.σ (fun O => maxValuation2 O fun c => eval (z i t) (d.Φ c)) 1 := fun i t =>
    have h := ((hRatioBound i).1 t).1
    have h0 : z i t ≠ 0 := fun e => one_ne_zero (h.1.symm.trans (congrFun e 0))
    ⟨⟨_, inferInstance, _, h0, fun _ => rfl, h.2.2.1⟩, _, inferInstance, _, fun e => h0 (d.hTrivialZero _ (congrFun e)), fun _ => rfl,
      h.2.2.2⟩
  have key := hMeasureLt ((j + 2 * ν) * (j + ν) * p * bound + 1) (fun i a => z i (.inl 0) a.succ) (fun i a => ((hRatioBound i).1 (.inl 0)).1.2.1 _)
    (ind _) (fun i => D i) (fun i => U i) (fun i => p1 i) (fun i => p2 i) τ hTauSpec (fun _ => _) (4 * n * (j * j))
    ((j + 2 * ν) * (j + ν) * p) _ _ a1
    (fun i => ⟨pow_ne_zero (j * j) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => d0 t) (pow_ne_zero 34 c0)),
      ((((ResidueBox.abelianProd fun t => ResidueBox.abelianProd fun i => (((hb' (ε i) t).2.pow (2 * a)).mul ((hb' (ε i) t).1.pow b))).pow (j * j)).mul
        ((hb' i (.inl 0)).2.pow (q * (j * j)))).mul (he.pow (2 * ν * j * p))).mul ((hb' i (.inl 0)).1.pow t)⟩) fun O hO i => by
      have hRatMem : ∀ q : ℚ, (q : d.σ.Q) ∈ O := fun q => map_ratCast (algebraMap Qbar d.σ.Q) q ▸ hO q
      obtain ⟨u, hu, u1, ξ, β, hDerivEval, hPredsDef, hScalarsFormula⟩ := dyadic_theta_dependence_of_components i O (e O) hRatMem (hg O).1 (hg O).2.1 (hg O).2.2
      refine ⟨u, hu, u1, ?_⟩
      have s2 := Finset.prod_le_prod' fun t (_ : t ∈ Finset.univ) => valuation_det_pow_le_prod_eval_bounds O g hν hRatMem hDerivEval g1 hTwoLe le_rfl (fun α => g' α)
        (fun α => ⟨g2 α, (g' α).2⟩) fun i => z (ε i) t
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← hr'] at s2
      rw [map_pow, map_mul, map_pow, map_prod]
      refine three_step_bound_combination ((map_ne_zero _).2 hDerivEval.ne) ((map_ne_zero _).2 hDerivEval.betaNeZero) ?_ s2 ?_ hp hq hScalarsFormula hPredsDef ?_
      · rw [a2, Finset.prod_comm, pow_mul, hr', ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod' fun i _ => maxValuation_matrixBlock_le O _ hDerivEval.ne _
      · rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hc₁ ξ hDerivEval.ne,
          show scaledEvaluationCoeffDet g (2 * a) ξ β = _ from Matrix.det_mul_column _ _, Finset.prod_const, Finset.card_univ, ← hr, mul_pow,
          mul_right_comm, ← pow_mul, ← pow_mul, show 2 * a * (r * (ν + 1)) = 2 * (ν + 1) * a * r by ring, ← mul_pow,
          inv_mul_cancel₀ hDerivEval.betaNeZero, one_pow, one_mul]
        rfl
      · exact shifted_degree_product_eq (exponent_identity_of_degree_split hp hq hInPolar) ht
  have lo : ((C * (a * r' * (j * j)) : ℕ) : ℝ≥0∞) ≤ (4 * n * (j * j) : ℕ) * d.σ.indicatorWeight hTauSpec := by
    rw [show 4 * n * (j * j) = a * s * (j * j) by rw [hInPolar], a3]
    refine le_trans ?_ (mul_le_mul_right (Finset.card_nsmul_le_sum _ _ _ fun i _ => (hRatioBound (ε i)).2) _)
    rw [Nat.cast_mul, Finset.card_univ, ← hr', nsmul_eq_mul]
    exact (mul_le_mul_left hCLe8 _).trans_eq (by push_cast; ring)
  replace key := ((mul_le_mul_right lo _).trans key).trans (add_le_add (mul_le_mul_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_right hc'.le _)) le_rfl) _) (mul_le_mul_right hBoundGt.le _))
  rw [← hr', Fintype.card_sum, Fintype.card_fin] at key
  norm_cast at key
  have selectedCoordinates : 4 * b ≤ a := by omega
  have f1 := exponent_budget_le_of_choice (c' := c') (a := a) hY hj (by omega) hRadiusBounds.2.2
  have f2 := total_exponent_le_constant_mul hC selectedCoordinates hRadiusBounds.2.1 hq
  have fin : ∀ N A B : ℕ, (N + 1) * A ≤ (N + 1) * B + N → A ≤ B := fun N A B h => by_contra fun l => by
    linarith [Nat.mul_le_mul_left (N + 1) (show B + 1 ≤ A by omega)]
  have hFin := fin _ _ _ key
  have hMulBound := Nat.mul_le_mul_right (j * j) f2
  clear * - hFin hMulBound f1 ht
  linarith
theorem boundedExtension_of_valuation_hypothesis (hV : derivationHeightEstimate) (N : ℕ) (hN : 1 ≤ N) : SupportingContext.boundedCommonFieldExtension N := boundedExtension_of_isEmpty_data (ν := N) (isEmpty_data_of_large_degree hV hN)
theorem boundedExtension_all_dimensions : SupportingContext.BoundedCommonFieldExtensionCriterion := fun hV N hN => boundedExtension_of_valuation_hypothesis hV N hN

end
end SupportingContext.HeightAndValuationLemmas
