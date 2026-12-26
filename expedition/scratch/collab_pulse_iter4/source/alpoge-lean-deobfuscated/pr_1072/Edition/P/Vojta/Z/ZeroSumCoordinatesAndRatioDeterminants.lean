/- Reading edition
Adjoins two coordinates to obtain a zero sum, computes logarithmic determinants of
coordinate ratios, and combines local estimates to bound height minus a finite place
contribution.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.L.LeadingSystemHeightEstimate
public import P.Vojta.G.GlobalComparisonOfPlaceLogSums
public import P.Vojta.O.OmittedCoordinateLogJacobian
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section PrimitiveSumRadicalBound

variable {R : Type} [CommRing R]

private def zeroSumExtension (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def extendedBasisVector (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem zero_sum_coords_first (x : Fin n → R) : zeroSumExtension x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem zero_sum_coords_middle (x : Fin n → R) (i : Fin n) :
    zeroSumExtension x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem zero_sum_coords_last (x : Fin n → R) : zeroSumExtension x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem coord_derivative_first (s : Fin n) : extendedBasisVector (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem coord_derivative_middle (s i : Fin n) :
    extendedBasisVector (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem coord_derivative_last (s : Fin n) : extendedBasisVector (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem middle_ne_last (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem first_ne_last : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem fin_first_middle_last_cases {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem map_zero_sum_coords {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (zeroSumExtension y j) = zeroSumExtension (f ∘ y) j := by
  induction j using fin_first_middle_last_cases <;> simp [map_sum]

end PrimitiveSumRadicalBound

private def extendedCoordinatePolynomials (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  zeroSumExtension fun i => X (.inl i)

private theorem aeval_zero_sum_polynomial {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (extendedCoordinatePolynomials n j) = zeroSumExtension x j := by
  rw [extendedCoordinatePolynomials, ← AlgHom.coe_toRingHom, map_zero_sum_coords]
  congr 1
  funext i
  simp

private theorem aeval_pderiv_zero_sum_polynomial {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (extendedCoordinatePolynomials n j)) =
      extendedBasisVector s j := by
  unfold extendedCoordinatePolynomials
  induction j using fin_first_middle_last_cases <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def ratioIndicesAvoiding (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def logDerivativeDifference (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  extendedBasisVector s k.1 / zeroSumExtension x k.1 - extendedBasisVector s k.2 / zeroSumExtension x k.2

private theorem log_derivative_det_mul_coord_prod (x : Fin n → F) (hx : ∀ j, zeroSumExtension x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => logDerivativeDifference x s (ratioIndicesAvoiding o c)).det * ∏ j, zeroSumExtension x j =
      (if o = Fin.last _ then 1 else -1) * zeroSumExtension x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, zeroSumExtension x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have hSumNe : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have hSumNeAlt : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using fin_first_middle_last_cases with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false first_ne_last)]
    have hM : (Matrix.of fun s c => logDerivativeDifference x s (ratioIndicesAvoiding 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [logDerivativeDifference, ratioIndicesAvoiding, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := PairHeightApplications.det_diagonal_add_outer_product n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, zero_sum_coords_first]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => logDerivativeDifference x s (ratioIndicesAvoiding i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [logDerivativeDifference, ratioIndicesAvoiding, Matrix.of_apply]
      by_cases hc : c = i
      · subst hc
        by_cases hs : s = c
        · subst hs
          simp
          field_simp
          ring
        · simp [hs]
          field_simp
          ring
      · by_cases hs : s = c
        · subst hs
          simp [hc]
        · simp [hc, hs, Ne.symm hs]
    have h := PairHeightApplications.det_diagonal_add_outer_product n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, zero_sum_coords_middle]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (middle_ne_last i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => logDerivativeDifference x s (ratioIndicesAvoiding (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [logDerivativeDifference, ratioIndicesAvoiding, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := PairHeightApplications.det_diagonal_add_outer_product n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, zero_sum_coords_last, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem bounded_mono110 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono110 h hb, hz⟩

private theorem bounded_x_of_one_le {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded2 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem bounded_one_add_sum_X {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : Bounded2 g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, UniformSelection.PolyNorms.coeffNatAbsSum5 (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      UniformSelection.PolyNorms.coeff_l1_norm_monomial _ _
    change UniformSelection.PolyNorms.coeffNatAbsSum5 _ ≤ _
    calc UniformSelection.PolyNorms.coeffNatAbsSum5 (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ UniformSelection.PolyNorms.coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) +
            ∑ i, UniformSelection.PolyNorms.coeffNatAbsSum5 (X (f i) : MvPolynomial σ ℤ) :=
          (UniformSelection.PolyNorms.coeff_l1_norm_add_le _ _).trans (Nat.add_le_add_left (UniformSelection.PolyNorms.coeff_l1_norm_sum_le _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, UniformSelection.PolyNorms.coeff_l1_norm_one]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem bounded_zero_sum_polynomial {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    Bounded2 g (extendedCoordinatePolynomials n j) := by
  unfold extendedCoordinatePolynomials
  induction j using fin_first_middle_last_cases with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using bounded_x_of_one_le (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := bounded_one_add_sum_X (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [zero_sum_coords_last]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change UniformSelection.PolyNorms.coeffNatAbsSum5 _ ≤ _
    rw [UniformSelection.PolyNorms.coeff_l1_norm_neg]
    exact hb.2

private theorem exceptional_of_zero_sum_coord_eq_zero {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : zeroSumExtension x j = 0) : Exceptional2 e x := by
  revert hj
  induction j using fin_first_middle_last_cases with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, bounded_x_of_one_le (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, bounded_one_add_sum_X id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [zero_sum_coords_last, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem self_lt_growth4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem add_two_sq_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem two_mul_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b ≤ G b := by
  have := add_two_sq_le_growth3 hG b
  nlinarith

private theorem shifted_square_add_le_growth_twice {G : ℕ → ℕ} (hG : Good G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := self_lt_growth4 hG (g + d)
  have h2 := add_two_sq_le_growth3 hG (G (g + d))
  nlinarith

private theorem iterate_le_lift_of_le_ninety_nine5 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (self_lt_growth4 hL.1 b).le) hk) b).trans (hL.2 b)

private theorem absorb_weighted_height_sum {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hS : S ≤ n * H) (h : H - B ≤ 1 / ((((g + 3) ^ 2 : ℕ) : ℝ) + 1) * S + C) :
    H ≤ (1 + 1 / (g + 1) : ℝ) * B + 2 * C := by
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at h
  have hq : (0 : ℝ) < (g + 3) ^ 2 + 1 := by positivity
  have he : 1 / (((g : ℝ) + 3) ^ 2 + 1) * S ≤ H / (g + 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq (by positivity)]
    have h1 : S * (g + 2) ≤ n * H * (g + 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (n : ℝ) * (g + 2) ≤ (g + 3) ^ 2 + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hH]
  have h3 : H / (g + 2) * (g + 2) = H := div_mul_cancel₀ H (by positivity)
  have h4 : H * (g + 1) ≤ (B + C) * (g + 2) := by nlinarith
  rw [show (1 + 1 / (g + 1) : ℝ) * B + 2 * C = ((g + 2) * B + 2 * C * (g + 1)) / (g + 1) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith

end Bounds

section Frames

variable {F : Type} [Field F]

private def extendedCoordinateRatio (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  zeroSumExtension x k.1 / zeroSumExtension x k.2

private def coordRatioDerivative (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (extendedBasisVector s k.1 - extendedBasisVector s k.2 * extendedCoordinateRatio x k) / zeroSumExtension x k.2

private theorem ratio_det_eq_log_derivative_det (x : Fin n → F) (hx : ∀ j, zeroSumExtension x j ≠ 0) (o : Fin (n + 2)) :
    tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding o) =
      (Matrix.of fun s c => logDerivativeDifference x s (ratioIndicesAvoiding o c)).det := by
  unfold tangentLogMinor
  congr 1
  ext s c
  have h1 := hx (ratioIndicesAvoiding o c).1
  have h2 := hx (ratioIndicesAvoiding o c).2
  simp only [Matrix.of_apply, coordRatioDerivative, extendedCoordinateRatio, logDerivativeDifference]
  field_simp

private theorem log_abs_ratio_det (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, zeroSumExtension x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding o))) =
      Real.log (abv (zeroSumExtension x o)) - ∑ j, Real.log (abv (zeroSumExtension x j)) := by
  have h := congrArg abv (log_derivative_det_mul_coord_prod x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (zeroSumExtension x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have hIndexJ : abv (tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding o)) =
      abv (zeroSumExtension x o) / ∏ j, abv (zeroSumExtension x j) := by
    rw [ratio_det_eq_log_derivative_det x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [hIndexJ, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def maxCoordIndex (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (zeroSumExtension x j)).choose

private theorem iSup_eq_at_max_coord_index (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (zeroSumExtension x j)) = f (zeroSumExtension x (maxCoordIndex x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (zeroSumExtension x j)).choose_spec)
    (le_ciSup (f := fun j => f (zeroSumExtension x j)) (Finite.bddAbove_range _) (maxCoordIndex x f))

end Frames

section NumberFieldCase

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_nonunit_cases (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (zeroSumExtension x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using fin_first_middle_last_cases with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [zero_sum_coords_last, map_neg_eq_map, h])

private theorem height_sub_prime_sum_le_ratio_bound (x : Fin n → F) (hx : ∀ j, zeroSumExtension x j ≠ 0) :
    logHeight (zeroSumExtension x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          importedCharts.logNorm2 w ≤
      placeLogSum (tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x)) (fun I s => extendedCoordinateRatio x (I s))
        (fun v => ratioIndicesAvoiding (maxCoordIndex x v)) (fun w => ratioIndicesAvoiding (maxCoordIndex x w)) := by
  classical
  obtain ⟨T, hT⟩ := CenteredGaussianCombinations.LeadingSystemHeights.exists_finset_unit_places_outside (zeroSumExtension x)
  have hunit : ∀ w ∉ T, ∀ j, w (zeroSumExtension x j) = 1 := fun w hw j => hT w hw j (hx j)
  have hLogInfMinor : ∀ (v : InfinitePlace F) o,
      Real.log (v (tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding o))) =
        Real.log (v (zeroSumExtension x o)) - ∑ j, Real.log (v (zeroSumExtension x j)) :=
    fun v o => log_abs_ratio_det v.1 x hx o
  have hLogFinMinor : ∀ (w : FinitePlace F) o,
      Real.log (w (tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding o))) =
        Real.log (w (zeroSumExtension x o)) - ∑ j, Real.log (w (zeroSumExtension x j)) :=
    fun w o => log_abs_ratio_det w.1 x hx o
  have hSumLog : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (zeroSumExtension x j)) +
      ∑ w ∈ T, Real.log (w (zeroSumExtension x j)) = 0 :=
    fun j => SmallHeight.log_product_formula_finset _ (hx j) T fun w hw => hunit w hw j
  have hExceptionalPlace : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra hwOutsideT
    rcases hw with h | ⟨i, h⟩
    · have := hunit w hwOutsideT (Fin.last _)
      rw [zero_sum_coords_last, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w hwOutsideT i.castSucc.succ)
  have hFinsum2 : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      importedCharts.logNorm2 w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then importedCharts.logNorm2 w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨hExceptionalPlace w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (zeroSumExtension x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding (maxCoordIndex x v)))) +
      ∑ w ∈ T, Real.log (w (tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding (maxCoordIndex x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (zeroSumExtension x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (zeroSumExtension x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (zeroSumExtension x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (zeroSumExtension x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (zeroSumExtension x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (zeroSumExtension x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => hSumLog j
    rw [CenteredGaussianCombinations.LeadingSystemHeights.log_height_eq_sum_over_places (zeroSumExtension x) 0 (zero_sum_coords_first x) T hT]
    simp only [hLogInfMinor, hLogFinMinor, mul_sub, Finset.sum_sub_distrib, iSup_eq_at_max_coord_index]
    linarith
  unfold placeLogSum
  rw [hFinsum2, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [extendedCoordinateRatio, map_div₀] at hs
        by_cases ha : w (zeroSumExtension x (ratioIndicesAvoiding (maxCoordIndex x w) s).1) = 1
        · refine absurd (finite_place_nonunit_cases x w (j := (ratioIndicesAvoiding (maxCoordIndex x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (finite_place_nonunit_cases x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra hwOutsideT
    apply hw
    have hnot : ¬∃ s, w (extendedCoordinateRatio x (ratioIndicesAvoiding (maxCoordIndex x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [extendedCoordinateRatio, map_div₀, hunit w hwOutsideT, div_one]
    simp only [hLogFinMinor, hunit w hwOutsideT, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end NumberFieldCase

theorem zero_sum_height_bound_of_ratios : TupleHeightOfQuotientJacobian := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := iterate_le_lift_of_le_ninety_nine5 hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, zeroSumExtension x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := self_lt_growth4 hL.1 g
    have h2 := self_lt_growth4 hL.1 (G g)
    have h3 := self_lt_growth4 hL.1 (G (G g))
    exact Or.inl (exceptional_of_zero_sum_coord_eq_zero (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have hBoundJ : ∀ j, Bounded2 ((g + 3) ^ 2)
      (extendedCoordinatePolynomials n j) :=
    bounded_zero_sum_polynomial (by nlinarith)
  have htan : IsTangentData (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (extendedCoordinatePolynomials n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (extendedCoordinatePolynomials n k.2) * extendedCoordinateRatio x k =
          aeval (Sum.elim x Empty.elim) (extendedCoordinatePolynomials n k.1) := by
    intro k
    rw [aeval_zero_sum_polynomial, aeval_zero_sum_polynomial]
    have := hz k.2
    exact ⟨this, by rw [extendedCoordinateRatio]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (extendedCoordinatePolynomials n k.2) *
          coordRatioDerivative x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (extendedCoordinatePolynomials n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (extendedCoordinatePolynomials n k.2)) * extendedCoordinateRatio x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, aeval_pderiv_zero_sum_polynomial, aeval_zero_sum_polynomial]
    have := hz k.2
    unfold coordRatioDerivative
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => extendedCoordinatePolynomials n k.1)
      (fun k => extendedCoordinatePolynomials n k.2) hcard
      (fun i => i.elim) (fun k => ⟨hBoundJ k.1, hBoundJ k.2⟩) F (Sum.elim x Empty.elim) _ (extendedCoordinateRatio x)
      (coordRatioDerivative x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using shifted_square_add_le_growth_twice hL.1 g 0
    exact Or.inl (exceptional_mono ((hL.1.1         h1).trans hg3) hE)
  right
  have hIndexJ : ∀ o, tangentLogMinor (extendedCoordinateRatio x) (coordRatioDerivative x) (ratioIndicesAvoiding o) ≠ 0 := fun o h => by
    have := log_derivative_det_mul_coord_prod x hz o
    rw [← ratio_det_eq_log_derivative_det x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => ratioIndicesAvoiding (maxCoordIndex x v)) (fun w => ratioIndicesAvoiding (maxCoordIndex x w)) (fun _ => hIndexJ _)
    (fun _ => hIndexJ _)
  have hLogHeightLe : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (zeroSumExtension x) := by
    have : zeroSumExtension x ∘ Fin.castSucc = Fin.cons 1 x := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => F) _ _ _
    rw [← this]
    exact logHeight_comp_le _ _
  have hS : ∑ l, logHeight₁ (Sum.elim x Empty.elim l) ≤
      n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc ∑ i, logHeight₁ (x i)
        ≤ ∑ _i : Fin n, logHeight (Fin.cons 1 x : Fin (n + 1) → F) :=
          Finset.sum_le_sum fun i _ => ?_
      _ = n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by simp
    rw [logHeight₁_eq_logHeight]
    have : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
      funext j
      fin_cases j <;> simp
    rw [this]
    exact logHeight_comp_le _ _
  have hFinsum2 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      importedCharts.logNorm2 w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := absorb_weighted_height_sum
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), importedCharts.logNorm2 w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [height_sub_prime_sum_le_ratio_bound x hz])
  have hGLe : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (shifted_square_add_le_growth_twice hL.1 g (finrank ℚ F))
    have h2 := two_mul_le_growth hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      iterate_le_lift_of_le_ninety_nine5 hL (k := 4) (by norm_num) _
    omega
  have hGLeReal : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast hGLe
  unfold growthValue
  nlinarith [mul_le_mul_of_nonneg_right hGLeReal hD]

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
