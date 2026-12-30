module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private lemma coeff_aeval_scaled {σ : Type*} (w : σ → ℕ) (G : σ → ℂ) (p : MvPolynomial σ ℚ)
    (m : ℕ) :
    (aeval (fun i => Polynomial.C (G i) * Polynomial.X ^ w i) p).coeff m =
      aeval G (weightedHomogeneousComponent w m p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have hprod : (d.prod fun i k => (Polynomial.C (G i) * Polynomial.X ^ w i) ^ k) =
        Polynomial.C (d.prod fun i k => G i ^ k) * Polynomial.X ^ Finsupp.weight w d := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, map_prod,
        Polynomial.C_pow, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum,
        smul_eq_mul, mul_comm]
    rw [aeval_monomial, hprod, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [(isWeightedHomogeneous_monomial w d r h.symm).weightedHomogeneousComponent_same,
        aeval_monomial]
    · rw [(isWeightedHomogeneous_monomial w d r rfl).weightedHomogeneousComponent_ne m h, map_zero]
  | add p p' hp hp' => rw [map_add, Polynomial.coeff_add, hp, hp', map_add, map_add]

private lemma sum_component_eq_zero {σ : Type*} (w : σ → ℕ) (G : σ → ℂ) (e : ℕ) (V : ℂ)
    (q : Polynomial (MvPolynomial σ ℚ))
    (h : ∀ t : ℂ, t ≠ 0 →
      q.eval₂ (aeval (fun i => t ^ w i * G i)).toRingHom (t ^ e * V) = 0) :
    ∑ k ∈ Finset.range (q.natDegree + 1),
      aeval G (weightedHomogeneousComponent w (e * (q.natDegree - k)) (q.coeff k)) * V ^ k =
        0 := by
  have hroot : ∀ t : ℂ, t ≠ 0 → (q.eval₂
      (aeval (fun i => Polynomial.C (G i) * Polynomial.X ^ w i)).toRingHom
      (Polynomial.C V * Polynomial.X ^ e)).IsRoot t := by
    intro t ht
    rw [Polynomial.IsRoot.def, ← h t ht, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂]
    congr 1
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
          Polynomial.coe_evalRingHom, Polynomial.algebraMap_apply, Polynomial.eval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        rw [mul_comm]
    · rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
  have hzero := Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => hroot t ht)
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (e * q.natDegree)) hzero
  simp only [Polynomial.coeff_zero] at hcoeff
  rw [← hcoeff, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ q.natDegree := Finset.mem_range_succ_iff.mp hk
  rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, Polynomial.coeff_mul_X_pow']
  split_ifs with hle
  · rw [Polynomial.coeff_mul_C, ← Nat.mul_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coeff_aeval_scaled]
  · exact absurd (Nat.mul_le_mul_left e hkn) hle

private lemma exists_int_lift {σ : Type*} (N : ℕ) (p : MvPolynomial σ ℚ)
    (hp : ∀ d, (p.coeff d).den ∣ N) (a : ℕ) :
    ∃ r : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) r = C ((N : ℚ) ^ (a + 1)) * p := by
  have hmem : C ((N : ℚ) ^ (a + 1)) * p ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.mp hx
    obtain ⟨k, hk⟩ := hp d
    have hN : (N : ℚ) = (p.coeff d).den * k := by exact_mod_cast hk
    refine ⟨(N : ℤ) ^ a * k * (p.coeff d).num, ?_⟩
    rw [coeff_C_mul, eq_intCast]
    push_cast
    rw [← Rat.den_mul_eq_num, pow_succ, hN]
    ring
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, hr⟩

private lemma isWeightedHomogeneous_of_map {σ : Type*} {w : σ → ℕ} {m : ℕ}
    {r : MvPolynomial σ ℤ} (h : (map (algebraMap ℤ ℚ) r).IsWeightedHomogeneous w m) :
    r.IsWeightedHomogeneous w m := by
  intro d hd
  apply h
  rw [coeff_map, eq_intCast]
  exact_mod_cast hd

private lemma exists_universalBracketIntegral {g M : ℕ} (hF : FibreJacobianIntegral g M) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ UniversalBracketIntegral g M N₁ := by
  classical
  choose q hmonic hq using hF
  set N₁ : ℕ := ∏ I : Option (Fin g) → Characteristic g M,
    ∏ k ∈ Finset.range ((q I).natDegree + 1), ∏ d ∈ ((q I).coeff k).support,
      (((q I).coeff k).coeff d).den with hN₁
  have hpos : 0 < N₁ := Finset.prod_pos fun I _ => Finset.prod_pos fun k _ =>
    Finset.prod_pos fun d _ => Rat.den_pos _
  have hden : ∀ I k d, (((q I).coeff k).coeff d).den ∣ N₁ := by
    intro I k d
    by_cases hk : k ≤ (q I).natDegree
    · by_cases hd : d ∈ ((q I).coeff k).support
      · exact (Finset.dvd_prod_of_mem (fun d => (((q I).coeff k).coeff d).den) hd).trans
          ((Finset.dvd_prod_of_mem (fun k => ∏ d ∈ ((q I).coeff k).support,
            (((q I).coeff k).coeff d).den) (Finset.mem_range_succ_iff.mpr hk)).trans
          (Finset.dvd_prod_of_mem (fun I => ∏ k ∈ Finset.range ((q I).natDegree + 1),
            ∏ d ∈ ((q I).coeff k).support, (((q I).coeff k).coeff d).den) (Finset.mem_univ I)))
      · rw [notMem_support_iff.mp hd]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  refine ⟨N₁, hpos, fun I b => ?_⟩
  set n := (q I).natDegree with hn
  set w := biconeWeight g M with hw
  have hlift : ∀ j : Fin n, ∃ r : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℤ,
      map (algebraMap ℤ ℚ) r = C ((N₁ : ℚ) ^ ((j : ℕ) + 1)) *
        weightedHomogeneousComponent w (((j : ℕ) + 1) * (g + 1)) ((q I).coeff (n - 1 - j)) := by
    intro j
    refine exists_int_lift N₁ _ (fun d => ?_) _
    rw [coeff_weightedHomogeneousComponent]
    split_ifs
    · exact hden _ _ _
    · simp
  choose d hd using hlift
  refine ⟨n, d, fun j => isWeightedHomogeneous_of_map ?_, fun τ hτ hb z => ?_⟩
  · have hprod := (isWeightedHomogeneous_C w ((N₁ : ℚ) ^ ((j : ℕ) + 1))).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (((j : ℕ) + 1) * (g + 1))
        ((q I).coeff (n - 1 - j)))
    rw [zero_add] at hprod
    rw [hd j]
    exact hprod
  set G : Characteristic g M ⊕ Characteristic g M → ℂ :=
    Sum.elim (fun c => thetaConstant M τ c / thetaConstant M τ b)
      (fun c => thetaFunction M τ z c) with hG
  set V := normalizedBracket M τ z I b with hV
  have hB := sum_component_eq_zero w G (g + 1) V (q I) (fun t ht => by
    have h0 := hq I τ z (Units.mk0 (thetaConstant M τ b)⁻¹ (inv_ne_zero hb)) (Units.mk0 t ht) hτ
    have hfun : (fun i => t ^ w i * G i) = Sum.elim
        (fun c => ((Units.mk0 (thetaConstant M τ b)⁻¹ (inv_ne_zero hb) : ℂˣ) : ℂ) *
          thetaConstant M τ c)
        (fun c => ((Units.mk0 t ht : ℂˣ) : ℂ) * thetaFunction M τ z c) := by
      funext i
      cases i <;> simp [hw, biconeWeight, hG, div_eq_mul_inv, mul_comm]
    have hval : t ^ (g + 1) * V =
        ((Units.mk0 (thetaConstant M τ b)⁻¹ (inv_ne_zero hb) : ℂˣ) : ℂ) ^ 2 *
          ((Units.mk0 t ht : ℂˣ) : ℂ) ^ (g + 1) *
            (zJacobian M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
      simp only [Units.val_mk0, hV, normalizedBracket]
      ring
    rw [hfun, hval]
    exact h0)
  rw [← hn] at hB
  have hlead : (q I).coeff n = 1 := hmonic I
  have htop : aeval G (weightedHomogeneousComponent w ((g + 1) * (n - n)) ((q I).coeff n)) = 1 := by
    rw [hlead, Nat.sub_self, mul_zero,
      (isWeightedHomogeneous_one ℚ w).weightedHomogeneousComponent_same, map_one]
  have hterm : ∀ j : Fin n, aeval G (d j) = (N₁ : ℂ) ^ ((j : ℕ) + 1) *
      aeval G (weightedHomogeneousComponent w ((g + 1) * (n - (n - 1 - j))) ((q I).coeff
        (n - 1 - j))) := by
    intro j
    rw [← MvPolynomial.aeval_map_algebraMap ℚ, hd j, map_mul, aeval_C,
      show (g + 1) * (n - (n - 1 - (j : ℕ))) = ((j : ℕ) + 1) * (g + 1) by
        rw [show n - (n - 1 - (j : ℕ)) = (j : ℕ) + 1 by omega, mul_comm]]
    simp
  simp only [hterm]
  rw [Finset.sum_range_succ, htop, one_mul] at hB
  rw [Fin.sum_univ_eq_sum_range (fun j => (N₁ : ℂ) ^ (j + 1) *
      aeval G (weightedHomogeneousComponent w ((g + 1) * (n - (n - 1 - j))) ((q I).coeff
        (n - 1 - j))) * ((N₁ : ℂ) * V) ^ (n - 1 - j)) n]
  have hsum : ∑ j ∈ Finset.range n, (N₁ : ℂ) ^ (j + 1) *
      aeval G (weightedHomogeneousComponent w ((g + 1) * (n - (n - 1 - j))) ((q I).coeff
        (n - 1 - j))) * ((N₁ : ℂ) * V) ^ (n - 1 - j) =
      (N₁ : ℂ) ^ n * ∑ k ∈ Finset.range n,
        aeval G (weightedHomogeneousComponent w ((g + 1) * (n - k)) ((q I).coeff k)) * V ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    rw [show n - 1 - (n - 1 - j) = j by omega, mul_pow, show (N₁ : ℂ) ^ n =
      (N₁ : ℂ) ^ (n - 1 - j + 1) * (N₁ : ℂ) ^ j by rw [← pow_add]; congr 1; omega]
    ring
  rw [hsum, mul_pow, ← mul_add, add_comm (V ^ n), hB, mul_zero]

public theorem universalBracketIntegralOf_holds : UniversalBracketIntegralOf := by
  intro h g
  obtain ⟨M₀, hM₀, hlev⟩ := h g
  exact ⟨M₀, hM₀, fun M hM hdiv => exists_universalBracketIntegral (hlev M hM hdiv)⟩

end AbcNumberFields.ThetaHeights
