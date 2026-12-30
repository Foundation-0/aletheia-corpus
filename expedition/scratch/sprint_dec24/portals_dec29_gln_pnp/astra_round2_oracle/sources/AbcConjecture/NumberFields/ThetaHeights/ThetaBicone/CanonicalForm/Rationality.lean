module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Rationality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private def biconeSide : Characteristic g M ⊕ Characteristic g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def biconeComponent (a c : ℕ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ :=
  weightedHomogeneousComponent (nullDegreeWeight g M) a
    (weightedHomogeneousComponent (functionDegreeWeight g M) c P)

private def scaledSubstitution (y : Characteristic g M ⊕ Characteristic g M → ℂ) :
    MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (biconeSide i)

private lemma eval_scaledSubstitution (y : Characteristic g M ⊕ Characteristic g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    eval v (scaledSubstitution y P) = eval (fun i => y i * v (biconeSide i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [scaledSubstitution]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [scaledSubstitution] at hp ⊢; exact Or.inl hp

private lemma biconeScaled_eq (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    biconeScaled M τ z (v 0) (v 1) = fun i => biconeValue M τ z i * v (biconeSide i) := by
  funext i
  cases i <;> simp [biconeScaled, biconeValue, biconeSide, thetaVector, mul_comm]

private lemma scaledSubstitution_monomial (y : Characteristic g M ⊕ Characteristic g M → ℂ)
    (n : Characteristic g M ⊕ Characteristic g M →₀ ℕ) :
    scaledSubstitution y (monomial n 1) =
      monomial (n.mapDomain biconeSide) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [scaledSubstitution]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [scaledSubstitution, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma mapDomain_biconeSide (n : Characteristic g M ⊕ Characteristic g M →₀ ℕ) :
    n.mapDomain biconeSide 0 = Finsupp.weight (nullDegreeWeight g M) n ∧
      n.mapDomain biconeSide 1 = Finsupp.weight (functionDegreeWeight g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [biconeSide, nullDegreeWeight, functionDegreeWeight]

private lemma weightedHomogeneousComponent_monomial'
    (w : Characteristic g M ⊕ Characteristic g M → ℕ) (k : ℕ) (n : Characteristic g M ⊕ Characteristic g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma coeff_scaledSubstitution (y : Characteristic g M ⊕ Characteristic g M → ℂ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (scaledSubstitution y P).coeff m = eval y (biconeComponent (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain biconeSide = m ↔
        Finsupp.weight (nullDegreeWeight g M) n = m 0 ∧
          Finsupp.weight (functionDegreeWeight g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := mapDomain_biconeSide (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [biconeComponent, weightedHomogeneousComponent_monomial']
    conv_lhs => rw [e, map_mul, scaledSubstitution_monomial, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (functionDegreeWeight g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), weightedHomogeneousComponent_monomial']
      by_cases h1 : Finsupp.weight (nullDegreeWeight g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, biconeComponent]

private lemma biconeComponent_isBihomogeneous (a c : ℕ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    IsBihomogeneous (biconeComponent a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [biconeComponent, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma component_identity (y : Characteristic g M ⊕ Characteristic g M → ℂ)
    (Q A : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (biconeSide i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (biconeSide i)) A) (a c : ℕ) :
    eval y (biconeComponent a c Q) * W =
      κ * eval y (biconeComponent (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have hpoly : monomial e W * scaledSubstitution y Q = C κ * scaledSubstitution y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v hv => ?_
    have h0 : v 0 ≠ 0 := hv 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := hv 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, eval_scaledSubstitution, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) hpoly
  simp only [coeff_monomial_mul, coeff_C_mul, coeff_scaledSubstitution] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma biconeScaled_mem_zeroLocus {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    biconeScaled M τ z s t ∈ zeroLocus ℂ (thetaBiconeIdeal g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma eval_aeval_coord {d : ℕ} (𝒢 : GraphData (Characteristic g M ⊕ Characteristic g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : Characteristic g M ⊕ Characteristic g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coords x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, GraphData.coords]

private lemma exists_jacobian_theta_ne_zero (hAn : ThetaAnalytic) (hNZ : ThetaFunctionNotZero)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (I : Option (Fin g) → Characteristic g M) {z : Fin g → ℂ} (hz : zJacobian M τ z I ≠ 0) :
    ∃ z₀, zJacobian M τ z₀ I ≠ 0 ∧ thetaFunction M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => zJacobian M τ w I := by
    unfold zJacobian
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have hev : (fun w => thetaFunction M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have hzero := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) hev
  obtain ⟨w, hw⟩ := hNZ g M τ hM hτ (I none)
  exact hw (hzero (Set.mem_univ w))

private lemma eval_comp_map_rat (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (biconeScaled M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * thetaConstant M τ c)
        (fun c => t * thetaFunction M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [biconeScaled, thetaVector]

private lemma biconeWronskian_root (I : Option (Fin g) → Characteristic g M)
    (q : Polynomial (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * thetaConstant M τ c)
          (fun c => (t : ℂ) * thetaFunction M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (zJacobian M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : Characteristic g M ⊕ Characteristic g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (biconeWronskian M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold biconeWronskian
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have hring := eval_comp_map_rat (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at hring
    rw [hring]
    simpa using key
  · simp

private lemma biconeWronskian_scaled (I : Option (Fin g) → Characteristic g M)
    (hS : ∀ (I : Option (Fin g) → Characteristic g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
      biconeScaled M τ₁ z₁ s₁ t₁ = biconeScaled M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * zJacobian M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * zJacobian M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ) (s t : ℂ) :
    biconeWronskian M I (biconeScaled M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (zJacobian M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel p.1 ∧ biconeScaled M τ z s t = biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold biconeWronskian
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem canonicalFunctionRationalOf_holds : CanonicalFunctionRationalOf := by
  intro hFib hSV hCont hGP hCRR hDD hDegreeOnePlacePrimes hNZ hAn hExistsGaloisClosureFrobenius hChi g
  obtain ⟨M₁, hM₁, hF⟩ := hFib g
  obtain ⟨M₂, hM₂, hS⟩ := hSV g
  obtain ⟨M₃, hM₃, hC⟩ := hCont g
  obtain ⟨M₄, hM₄, hG⟩ := hGP g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos hM₃ hM₄)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have d4 : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have d5 : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, hWz₀, hθz₀⟩ := exists_jacobian_theta_ne_zero hAn hNZ hM hτ I hz
  obtain ⟨dd, 𝒢, h, hpres, hgood, hdisc⟩ := hG M hM d4 τ z₀ hτ ⟨I none, hθz₀⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := hDegreeOnePlacePrimes g M hM
  have hq'm : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have hroot : ∀ x ∈ zeroLocus ℂ (thetaBiconeIdeal g M), eval (𝒢.coords x) 𝒢.disc ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (biconeWronskian M I x) = 0 :=
    fun x _ _ => biconeWronskian_root I q hq x
  have hSG : {x | x ∈ zeroLocus ℂ (thetaBiconeIdeal g M) ∧ eval (𝒢.coords x) 𝒢.disc ≠ 0} ⊆
      biconeGoodSet g M := fun x hx => hgood x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (biconeWronskian M I) (biconeGoodSet g M) := hC M hM d3 I
  obtain ⟨A, B, hBP, hAB⟩ :=
    hCRR _ _ h dd 𝒢 hP hpres _ (biconeWronskian M I) hq'm hroot (hwc.mono hSG)
  obtain ⟨A', k, hA'⟩ :=
    hDD _ _ h dd 𝒢 hP hpres _ (biconeWronskian M I) A B hq'm hroot hBP hAB
  have hext : ∀ x ∈ biconeGoodSet g M,
      eval (𝒢.coords x) 𝒢.disc ^ k * biconeWronskian M I x = eval x A' := by
    intro x hx
    have hcoords : Continuous fun y : Characteristic g M ⊕ Characteristic g M → ℂ =>
        eval (𝒢.coords y) 𝒢.disc :=
      (continuous_eval 𝒢.disc).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.coords y) 𝒢.disc ^ k * biconeWronskian M I y -
        eval y A') (biconeGoodSet g M) :=
      ((hcoords.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have hSG' : {y | y ∈ zeroLocus ℂ (thetaBiconeIdeal g M) ∧ eval (𝒢.coords y) 𝒢.disc ≠ 0 ∧
        eval y B ≠ 0} ⊆ biconeGoodSet g M := fun y hy => hSG ⟨hy.1, hy.2.1⟩
    have hcl := hExistsGaloisClosureFrobenius _ _ h dd 𝒢 B hP hpres hBP hx.1
    have hmem := ((hFc x hx).mono hSG').mem_closure_image hcl
    have hsub : (fun y => eval (𝒢.coords y) 𝒢.disc ^ k * biconeWronskian M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (thetaBiconeIdeal g M) ∧ eval (𝒢.coords y) 𝒢.disc ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ := aeval 𝒢.coord 𝒢.disc ^ k
    with hQ
  have hevalQ : ∀ x, eval x Q = eval (𝒢.coords x) 𝒢.disc ^ k := fun x => by
    rw [hQ, map_pow, eval_aeval_coord]
  have hid : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ' → ∀ z' : Fin g → ℂ,
      thetaFunction M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => biconeValue M τ' z' i * v (biconeSide i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * zJacobian M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => biconeValue M τ' z' i * v (biconeSide i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← biconeScaled_eq]
    obtain ⟨T, hT, hχ⟩ := hChi g M hM d5 τ' hτ'
    have hxg : biconeScaled M τ' z' (v 0) (v 1) ∈ biconeGoodSet g M := by
      refine ⟨biconeScaled_mem_zeroLocus hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [chiProduct, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [biconeScaled, thetaVector, h0] using hχ c hc
      · simp [biconeScaled, h1, hθ]
    have he := hext _ hxg
    rw [biconeWronskian_scaled I (hS M hM d2) hτ'] at he
    rw [hevalQ, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have hQ0 : scaledSubstitution (biconeValue M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [eval_scaledSubstitution, map_zero] at this
    simp only [mul_one] at this
    rw [hevalQ] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hQ0
  rw [coeff_scaledSubstitution] at hm
  set a := m 0
  set c := m 1
  have hbh := biconeComponent_isBihomogeneous (g := g) (M := M) a c Q
  refine ⟨biconeComponent (a + 2) (c + (g + 1)) A',
    biconeComponent a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), biconeComponent_isBihomogeneous _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, hWz₀⟩
  · convert (hbh.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [nullDegreeWeight]
  · convert (hbh.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [functionDegreeWeight]
  · intro τ' hτ' z'
    by_cases hθ : thetaFunction M τ' z' (I none) = 0
    · simp [biconeValue, hθ]
    · have key := component_identity (biconeValue M τ' z') Q A' (zJacobian M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (hid τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, biconeValue, Sum.elim_inl, Sum.elim_inr]
      simp only [biconeValue] at key
      linear_combination (thetaConstant M τ' b ^ 2 * thetaFunction M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, biconeValue, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ hθz₀)

end AbcNumberFields.ThetaHeights
