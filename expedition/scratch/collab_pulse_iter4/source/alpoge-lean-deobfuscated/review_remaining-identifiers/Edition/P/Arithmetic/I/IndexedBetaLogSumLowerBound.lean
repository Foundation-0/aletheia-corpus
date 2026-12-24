/- Reading edition
Combines logarithm identities for absolute values of monomial quotients, linearity of
finite sums, vanishing logs outside the support, and denominator clearing to prove the
indexed lower bound on the β local logarithm sum.
-/

import P.Arithmetic.P.PairedTorsionEvaluationConditions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

namespace IndexedBetaLogSumLowerBound
variable {F : Type} [Field F]

theorem upper_factor_diagonal_ne_zero (hD : TriangularFactorization) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (reductionPair M τ).2 i i ≠ 0 := by
  unfold reductionPair
  split_ifs with h
  · obtain ⟨Y, B, hBSpec⟩ := hD F ι n M τ h
    have hF : PivotedFactorizationConditions M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => PivotedFactorizationConditions M τ p.1 p.2)
      ⟨(Y, B), hBSpec⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_abs_pow_product_div (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (hWitness : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos hWitness).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem hasSum_prod_four {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_outside_mul_support [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem div_add_le_div_of_mul_add_le {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem clear_denominators_in_difference {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end IndexedBetaLogSumLowerBound

open IndexedBetaLogSumLowerBound in
theorem indexed_beta_log_sum_lower_bound : IndexedBetaLogSumLowerBound := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hFirst, -, hSecond, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, hFinite⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := hFirst.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.stageFactorization ch f j).2 i i ≠ 0 := fun f i =>
    upper_factor_diagonal_ne_zero hD _ _ i
  have hDiagProdNe : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.stageFactorization ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have hCeilPos : (0 : ℕ) < d.scale_transfer_props := Nat.ceil_pos.2 (Real.exp_pos _)
  have hWitness : ∀ a, d.inverseScale2 a ≠ 0 := by
    intro a
    cases a
    · simp [HeightSetup.inverseScale2]
    · simp [HeightSetup.inverseScale2, hCeilPos.ne']
  have hLogEq : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.stageRepresentatives ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.stageFactorization ch f j).2 i i)) -
        ((ch.shape f).kindExponent d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.power2 j * Real.log (w (d.inverseScale2 (ch.shape f).real))) := by
    intro w f
    have h1 := log_abs_pow_product_div w hX (hDiagProdNe f) (hu (ch.shape f).real).1 (hWitness (ch.shape f).real) d.D
      (d.T - 2 * d.sectionMassDefect j - 1) ((ch.shape f).kindExponent d.D d.W) (d.power2 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.stageFactorization ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.stageFactorization ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have hShapeInf : ∀ v, ch.shape (d.infinitePlaceClass ch v) = d.integerShift v := fun v =>
    (hC.2.1 (d.integerShift v) (hinf v).1 _).1
  have hShapeFin : ∀ w, ch.shape (d.finitePlaceClass ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have hLogInf : ∀ v : InfinitePlace F,
      Real.log (v ((d.stageRepresentatives ch e).β (some j) (d.infinitePlaceClass ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.stageFactorization ch (d.infinitePlaceClass ch v) j).2 i i)) -
          ((d.integerShift v).kindExponent d.D d.W * Real.log (v (d.u true)) + d.power2 j * -d.logScale5) := by
    intro v
    have h1 := hLogEq v.1 (d.infinitePlaceClass ch v)
    have h2 : v.1 (d.inverseScale2 true) = ((d.scale_transfer_props : ℕ) : ℝ)⁻¹ := by
      simp only [HeightSetup.inverseScale2, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.scale_transfer_props)
    rw [hShapeInf v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have hLogFin : ∀ w : FinitePlace F,
      Real.log (w ((d.stageRepresentatives ch e).β (some j) (d.finitePlaceClass ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) -
          (d.κ₁ w).kindExponent d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := hLogEq w.1 (d.finitePlaceClass ch w)
    have h2 : w.1 (d.inverseScale2 false) = 1 := by simp [HeightSetup.inverseScale2]
    rw [hShapeFin w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have hSupportFinite : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.stageFactorization ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ hSupportFinite.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have hSupportSub : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hSupportFinite.mem_toFinset.2 hw)))
  have hSupportFin : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.stageFactorization ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have hZeroOutside : ∀ w ∉ S, (((d.κ₁ w).kindExponent d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [RectangleRepresentation.kindExponent, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_outside_mul_support (hSupportFin _ i) hw
  have hSumFin : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.stageRepresentatives ch e).β (some j) (d.finitePlaceClass ch w))) =
      ∑ w ∈ T, Real.log (w ((d.stageRepresentatives ch e).β (some j) (d.finitePlaceClass ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hNot2 => hw ?_
    beta_reduce
    rw [hLogFin w, log_eq_zero_outside_mul_support hSupportSub hNot2, hGf w hNot2,
      hZeroOutside w fun h => hNot2 (hST h)]
    ring
  have hSumDiag : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hNot2 => hw (hGf w hNot2)
  have hSumInf := hasSum_prod_four Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.stageRepresentatives ch e).β (some j) (d.infinitePlaceClass ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.stageFactorization ch (d.infinitePlaceClass ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.integerShift v).kindExponent d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) (d.power2 j * d.logScale5)
    (fun v _ => by rw [hLogInf v]; ring)
  have E2 := hasSum_prod_four T
    (fun w : FinitePlace F => Real.log (w ((d.stageRepresentatives ch e).β (some j) (d.finitePlaceClass ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).kindExponent d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [hLogFin w]; ring)
  have hSumT : ∑ w ∈ T, ((d.κ₁ w).kindExponent d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).kindExponent d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ hWNotMem => by rw [hZeroOutside w hWNotMem, zero_mul]).symm
  have hProductFormula : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ hSupportSub, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have hHeightEq : d.negLogDiagonalSum ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.stageFactorization ch (d.infinitePlaceClass ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i))) := by
    rw [HeightSetup.negLogDiagonalSum, hSumDiag]
  have hMultSum : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hDivNonneg : 0 ≤ finiteKindOneLogSum d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : finiteKindOneLogSum d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : finiteKindOneLogSum d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.integerShift d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left hSecond (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have hGBound := div_add_le_div_of_mul_add_le hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have hMBound := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (finiteKindOneLogSum d S / finrank ℚ F)
    (d.negLogDiagonalSum ch j / finrank ℚ F) hDivNonneg hR1 (by linarith [hGBound])
  have hMulLe := mul_le_mul_of_nonneg_left hMBound hd.le
  rw [clear_denominators_in_difference hd.ne'] at hMulLe
  have hScaled := congrArg (fun z : ℝ => (d.D : ℝ) * z) hProductFormula
  have hScaledEq := congrArg (fun z : ℝ => ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) * z) hHeightEq
  simp only [mul_add, mul_zero, mul_neg] at hScaled hScaledEq
  rw [negativeLocalLogSum, hSumFin, hSumInf, E2, hSumT, hMultSum]
  unfold finiteKindOneLogSum at hMulLe
  linarith

end ArithmeticCore.FixedDegree2
