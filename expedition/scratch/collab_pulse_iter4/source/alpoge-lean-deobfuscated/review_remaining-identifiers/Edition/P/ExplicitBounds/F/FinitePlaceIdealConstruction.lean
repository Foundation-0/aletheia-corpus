/- Reading edition
Forms products of prime ideals with rounded exponents and combines rounding and height
estimates with an assumed construction to obtain finite place auxiliary data.
-/

import P.ExplicitBounds.F.FinitePlaceGroupingAndHeightBounds
import P.ExplicitBounds.A.ArithmeticAuxiliaryDataRequirements

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore

def roundedPlaceIdeal {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ) (T : Finset (FinitePlace F))
    (hSmulFixed5 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ) (g : Fin q × Fin N) :
             Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => hSmulFixed5 v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

theorem rounded_exponent_lower_bound {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
        (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
        (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

theorem log_house_prod_le_sum {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (x : ι → 𝓞 F) :
    HeightElimination.logHouse (∏ i ∈ s, x i) ≤ ∑ i ∈ s, HeightElimination.logHouse (x i) := by
  refine (logHouse_le_of_embedding_bound _ (∏ i ∈ s, max 1 (house (x i : F)))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        le_max_left _ _)
    fun φ => ?_).trans_eq (Real.log_prod fun _ _ => by positivity)
  simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_embedding_le_house _ φ).trans (le_max_right _ _)

theorem finite_place_height_budget_bounds (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * complementProductExponent N q t + 1 ≤ defaultVariableWeight N q d t ∧ 3 + 6 * N * substitutionPower N q t *
        d ≤ defaultVariableWeight N q d t := by
  have hr : 0 < substitutionPower N q t := by unfold substitutionPower; positivity
  have hl : 1 ≤ importedKappa9 N q t := by
    show 0 < _
    unfold importedKappa9
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold importedKappa8; omega))
        (by omega)
  have h4 : 2 ≤ typeCount N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : scalarExponent N q t = importedKappa9 N q t * N * substitutionPower N q t := rfl
  have hw : scalarExponent N q t * typeCount N q t * (8 * d * N + 8) + 4 * N + 4 ≤ defaultVariableWeight N q d t := by
    unfold defaultVariableWeight; omega
  constructor
  · have hG : 2 * complementProductExponent N q t ≤ scalarExponent N q t :=
      calc _ ≤ N * (substitutionPower N q t * importedKappa9 N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * complementProductExponent N q t ≤ scalarExponent N q t * typeCount N q t * (8 * d * N + 8) :=
      calc _ = 2 * complementProductExponent N q t * (3 * N * (d + 2)) := by ring
        _ ≤ scalarExponent N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * substitutionPower N q t * d ≤ N * substitutionPower N q t * (8 * d * N) := by
      have h0 : 6 * (N * substitutionPower N q t * d) ≤ (8 * N) * (N * substitutionPower N q t * d) :=
          Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * substitutionPower N q t * d = 6 * (N * substitutionPower N q t * d) := by ring
        _ ≤ (8 * N) * (N * substitutionPower N q t * d) := h0
        _ = N * substitutionPower N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * substitutionPower N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ importedKappa9 N q t * typeCount N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * substitutionPower N q t * d ≤ scalarExponent N q t * typeCount N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * substitutionPower N q t * d ≤ N * substitutionPower N q t * (8 * d * N) + N *
          substitutionPower N q t * 8 := by omega
        _ = N * substitutionPower N q t * (8 * d * N + 8) := by ring
        _ ≤ (importedKappa9 N q t * typeCount N q t) * (N * substitutionPower N q t * (8 * d * N + 8)) :=
            Nat.le_mul_of_pos_left _ hln
        _ = scalarExponent N q t * typeCount N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

theorem finite_place_data_of_ideal_spec (hSumBoundExists : BezoutWithHeightBounds) : FinitePlaceDataExistence importedKappa26 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T hSmulFixed5 y _hy a J hJ hY4 hValCondition hValEq hSubseq hSeqBound hBound hCLogT
  replace hCLogT := PLift.up hCLogT
  have hN1 : 1 ≤ N := by omega
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hTwoLeN : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = typeCount N q t := by simp [typeCount]
  obtain ⟨v₀⟩ := finitePlace_nonempty (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (hSmulFixed5 v₀).elim0)
  have hNormGtOne : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (hNormGtOne v).le
  have hNormEq : ∀ g, (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => hSmulFixed5 v = g.1), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ (a v g.2 / substitutionPower N q t) := by
    intro g
    simp only [roundedPlaceIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have hNormPos : ∀ g, (0 : ℝ) < Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) := by
    intro g
    rw [hNormEq]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [hNormGtOne v]) _
  have hOneLeNorm2 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) := by exact_mod_cast hNormPos g
    exact_mod_cast h
  have hIdealNeBot : ∀ g, roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g ≠ ⊥ := by
    intro g h
    have h1 := hNormPos g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have hLogNormEq : ∀ g, Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) =
      ∑ v ∈ T.filter (fun v => hSmulFixed5 v = g.1),
      ((a v g.2 / substitutionPower N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [hNormEq, Real.log_prod (fun v _ => (pow_pos (by linarith [hNormGtOne v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have hLogSumEq : ∑ g, Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) = ∑ v ∈ T,
      ((∑ i, a v i / substitutionPower N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [hLogNormEq, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T hSmulFixed5 fun v =>
      ((a v i / substitutionPower N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hLogSumLe : ∑ g, Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) ≤ 6 * (d : ℝ) * N * J :=
    hLogSumEq.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) hValEq)
  have hLogNormLe : ∀ g, Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (hOneLeNorm2 g')) (Finset.mem_univ g)).trans hLogSumLe
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hOneLeMax : 1 ≤ matrixFamilyHouse B := le_max_left _ _
  have hLogMaxNonneg : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg hOneLeMax
  have hH : matrixDiscriminantHeight B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixFamilyHouse B) := rfl
  have hOneLeH : 1 ≤ matrixDiscriminantHeight B := by rw [hH]; linarith
  have hS0 : 0 ≤ discLogBound F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSLe : discLogBound F d ≤ importedKappa3 d * matrixDiscriminantHeight B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have hJNonneg : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hBound
  have hArith : ∀ X Y : ℕ, X ≤ 2 + typeCount N q t * d + (d + 2) * scalarExponent N q t * typeCount N q t +
      scalarExponent N q t * typeCount N q t * d + typeCount N q t + substitutionPower N q t * typeCount N q t *
          d + substitutionPower N q t * d →
      Y ≤ N + 1 → importedKappa3 d * X + Y ≤ importedKappa26 N q d t u := by
    intro X Y hX hY
    unfold importedKappa26
    have := Nat.mul_le_mul_left (importedKappa3 d) hX
    omega
  have hKappaBound : ∀ X Y : ℕ, importedKappa3 d * X + Y ≤ importedKappa26 N q d t u →
      (X : ℝ) * discLogBound F d + Y * matrixDiscriminantHeight B ≤ (importedKappa26 N q d t u : ℝ) * matrixDiscriminantHeight B := by
    intro X Y h
    have h1 : ((importedKappa3 d * X + Y : ℕ) : ℝ) * matrixDiscriminantHeight B ≤ (importedKappa26 N q d t u :
        ℝ) * matrixDiscriminantHeight B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * discLogBound F d ≤ X * (importedKappa3 d * matrixDiscriminantHeight B) :=
        mul_le_mul_of_nonneg_left hSLe (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have hSLeJ : discLogBound F d ≤ J := by
    have h := hKappaBound 1 0 (hArith 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (discLogBound F d) * (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) :
          ℝ) ^ ((1 : ℝ) / d) :=
    fun g => exists_small_nonzero_ideal_element d F hd (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) (hIdealNeBot g)
  choose upperUnit hFormula2 hUpperUnitNeZero huLeft using hsg
  have hFactor : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {upperUnit g} = roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g * m :=
      fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)).mpr
        (hFormula2 g))
  choose m hm using hFactor
  have hMNeBot : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact hUpperUnitNeZero g h1
  have hNormMPos : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => hMNeBot g (Ideal.absNorm_eq_zero_iff.mp h)
  have hOneLeNormM : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast hNormMPos g
  obtain ⟨M, hMDef⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have hMPos : 0 < M := by
    rw [hMDef]
    exact Finset.prod_pos fun g _ => by exact_mod_cast hNormMPos g
  have hMDvdSpan : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
        (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (hMDvdSpan g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [hMDef]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (upperUnit g) : ℝ)| =
      (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (upperUnit g)).natAbs : ℝ) = |(Algebra.norm ℤ (upperUnit g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have hHeightLe : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ discLogBound F d + Real.log
      (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (discLogBound F d) * (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g) :
        ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0)
          (Real.one_le_rpow (hOneLeNorm2 g) (by positivity))
    refine (logHouse_le_of_embedding_bound (upperUnit g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact huLeft g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hNormPos g) _).ne', Real.log_exp,
        Real.log_rpow (hNormPos g)]
      ring
  have hHeightBound : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ discLogBound F d + 6 * N * J := by
    intro g
    have h1 := hHeightLe g
    have h2 : Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hLogNormLe g]
    linarith
  have hHeightSum : ∑ g, HeightElimination.logHouse (upperUnit g) ≤ typeCount N q t * discLogBound F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hLogSumLe]
    calc ∑ g, HeightElimination.logHouse (upperUnit g) ≤ ∑ g, (discLogBound F d + Real.log
          (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) / d) :=
          Finset.sum_le_sum fun g _ => hHeightLe g
      _ = typeCount N q t * discLogBound F d + (∑ g, Real.log
          (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have hLogNormMLe : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * discLogBound F d := by
    intro g
    have h1 := (norm_and_place_log_bounds d F hd (upperUnit g)).1
    have hpos : 0 < |(Algebra.norm ℤ (upperUnit g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (hNormPos g) (by linarith [hOneLeNormM g])
    have h2 : Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ (upperUnit g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (hNormPos g).ne' (by linarith [hOneLeNormM g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (hHeightLe g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (discLogBound F d + Real.log (Ideal.absNorm (roundedPlaceIdeal
        (substitutionPower N q t) T hSmulFixed5 a g)) / d) =
        d * discLogBound F d + Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) := by
      field_simp
    linarith
  have hLogMLe : Real.log (M : ℝ) ≤ typeCount N q t * d * discLogBound F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [hMDef, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (hNormMPos g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * discLogBound F d :=
          Finset.sum_le_sum fun g _ => hLogNormMLe g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have hLogHeightEq : ArithmeticCore.integerLogHeight M = Real.log M := by
    unfold ArithmeticCore.integerLogHeight
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ substitutionPower N q t * ∑ j, B g i j * y b j = upperUnit (g, i) ^ substitutionPower N q t * z := by
    intro g i b
    have hPowDvd : roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a (g, i) ^ substitutionPower N q t ∣ Ideal.span
        {∑ j, B g i j * y b j} := by
      unfold roundedPlaceIdeal
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ hNe
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          hNe ((FinitePlace.maximalIdeal_inj v v').mp
                  (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v hWitness
        obtain ⟨hVMem, hVProp⟩ := Finset.mem_filter.mp hWitness
        apply ideal_pow_dvd_span_of_place_le
        have hf : hSmulFixed5 v = g := hVProp
        have h1 := hSubseq v hVMem i b
        rw [hf] at h1
        have hEvalEq : blockMatrixRow B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [blockMatrixRow, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [hEvalEq] at h1
        have hDivMulLe : a v i / substitutionPower N q t * substitutionPower N q t ≤ a v i := Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [hNormGtOne v]) _)
            (pow_le_pow_right₀ (hNormGtOne v).le hDivMulLe))
    have hMPowDvd : m (g, i) ^ substitutionPower N q t ∣ Ideal.span {(M : 𝓞 F) ^ substitutionPower N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have hSpanDvd : Ideal.span {upperUnit (g, i) ^ substitutionPower N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ substitutionPower N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a (g, i) ^ _)]
      exact mul_dvd_mul hMPowDvd hPowDvd
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hSpanDvd
  choose localCoeff hRelation16 using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ scalarExponent N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, upperUnit (f', i) ^ complementProductExponent N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨hSmulFixed5 v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => upperUnit (f', i) ^ complementProductExponent N q t)]
    generalize hs : Finset.univ.erase (hSmulFixed5 v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g ^ complementProductExponent N q t) ≤ v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have hWitness := mem_of_ideal_prod_le_maximal v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
          (Finset.mem_filter.mp hWitness).2.symm
    obtain ⟨z, hZMem, hZNotMem⟩ := SetLike.not_le_iff_exists.mp hnot
    apply place_le_of_mul_mem_span v z _ _ hZNotMem
    have e1 : ∀ g, Ideal.span {upperUnit g ^ complementProductExponent N q t} =
        roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g ^ complementProductExponent N q t * m g ^ complementProductExponent N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have hSpanDvd : Ideal.span {∏ g ∈ s, upperUnit g ^ complementProductExponent N q t} ∣
        (∏ g ∈ s, roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g ^ complementProductExponent N q t) * Ideal.span
            {((M ^ scalarExponent N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ complementProductExponent N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ scalarExponent N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (hMDvdSpan g) _).trans (pow_dvd_pow _ (uProductExponent_le_scalarExponent q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ scalarExponent N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ scalarExponent N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, hMDef]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp hSpanDvd (Ideal.mul_mem_mul hZMem (Ideal.mem_span_singleton_self _))
  obtain ⟨A, hAProp, hABound⟩ := hSumBoundExists d F hd (Fin q) (fun f => ∏ i, upperUnit (f, i) ^ complementProductExponent N q t)
      (M ^ scalarExponent N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hUpperUnitNeZero _))
        (pow_ne_zero _ hMPos.ne') hW
  have hHeightNonneg : ∀ g, 0 ≤ HeightElimination.logHouse (upperUnit g) := fun g => logHouse_nonneg3 (upperUnit g)
  have hwb := finite_place_height_budget_bounds N q d t hN hq hdPos
  have hLogHeightLe : ArithmeticCore.integerLogHeight M ≤ (importedKappa26 N q d t u : ℝ) * matrixDiscriminantHeight B := by
    have h := hKappaBound (typeCount N q t * d) 0 (hArith _ 0 (by omega) (by omega))
    push_cast at h
    rw [hLogHeightEq]
    linarith
  have hHeightLeJ : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := hHeightBound g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
        (mul_nonneg (by positivity) hJNonneg) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) hJNonneg
    linarith
  have hAHeightLe : ∀ g, HeightElimination.logHouse (A g) ≤ defaultVariableWeight N q d t * J := by
    intro g
    have h1 := hABound g
    have hV : ∑ f, HeightElimination.logHouse (∏ i, upperUnit (f, i) ^ complementProductExponent N q t) ≤
        scalarExponent N q t * (typeCount N q t * discLogBound F d) + complementProductExponent N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (complementProductExponent N q t : ℝ) * HeightElimination.logHouse (upperUnit (f, i)) := Finset.sum_le_sum fun f _ =>
            (log_house_prod_le_sum _ _).trans (Finset.sum_le_sum fun i _ => logHouse_pow_le3 _ _)
        _ = complementProductExponent N q t * ∑ g', HeightElimination.logHouse (upperUnit g') := by rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ complementProductExponent N q t * (typeCount N q t * discLogBound F d) + complementProductExponent N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left hHeightSum (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (uProductExponent_le_scalarExponent q t hN1))
            (by positivity)) le_rfl
    have hQMulLe := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ typeCount N q t from Nat.le_mul_of_pos_right q hN1)) hS0
    have hx : ArithmeticCore.integerLogHeight (M ^ scalarExponent N q t) ≤ scalarExponent N q t * (typeCount N q t *
        d * discLogBound F d) := by
      have hOneLeMPow : (1 : ℝ) ≤ ((M ^ scalarExponent N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold ArithmeticCore.integerLogHeight
      rw [abs_of_pos (by linarith), max_eq_right hOneLeMPow]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hLogMLe (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := hKappaBound ((d + 2) * scalarExponent N q t * typeCount N q t + scalarExponent N q t * typeCount N q t * d + typeCount N q
        t + 1) 0
      (hArith _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * complementProductExponent N q t + 1 : ℕ) : ℝ) * J ≤ defaultVariableWeight N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) hJNonneg
    push_cast at h5
    linarith
  have hHeightBoundB : ∀ g i b, HeightElimination.logHouse (localCoeff g i b) ≤ defaultVariableWeight N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp
          (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (hSeqBound b' j))
    have hHouseBLe : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ matrixFamilyHouse B := fun j => by
      unfold matrixFamilyHouse
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have hHouseSumLe : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (hHouseBLe j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit (g, i)))) with hc0
    have hC0Pos : 0 < c0 := Real.exp_pos _
    have hNormSpec := (norm_and_place_log_bounds d F hd (upperUnit (g, i))).2 (hUpperUnitNeZero (g, i))
    set Q := (M : ℝ) ^ substitutionPower N q t * (N * (matrixFamilyHouse B * Real.exp
        ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (substitutionPower N q t * (((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit (g, i)))) with hE
    have hC0PowMul : c0 ^ substitutionPower N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have hOneLeQ : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          one_le_mul_of_one_le_of_one_le hOneLeMax e1
      have hOneLeProd : (1 : ℝ) ≤ N * (matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hOneLeProd
    have hOneLeE : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (hHeightNonneg (g, i))))
    have hEmbedNormLe : ∀ φ : F →+* ℂ, ‖φ ((localCoeff g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((upperUnit (g, i) : 𝓞 F) : F)‖ := by
        have h := hNormSpec (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((upperUnit (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
              ((RingOfIntegers.coe_ne_zero_iff).mpr (hUpperUnitNeZero (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((upperUnit (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have hScaledEq : ((M : ℤ) : F) ^ substitutionPower N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((upperUnit (g, i) : 𝓞 F) : F) ^ substitutionPower N q t * ((localCoeff g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (hRelation16 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) hScaledEq
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ substitutionPower N q t ≤ ‖φ ((upperUnit (g, i) : 𝓞 F) : F)‖ ^ substitutionPower N q t :=
        pow_le_pow_left₀ hC0Pos.le hw _
      have hAbsM : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [hAbsM] at hn
      have hNormNonneg := norm_nonneg (φ ((localCoeff g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((localCoeff g i b : 𝓞 F) : F)‖ * c0 ^ substitutionPower N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((localCoeff g i b : 𝓞 F) : F)‖ * c0 ^ substitutionPower N q t ≤
              ‖φ ((localCoeff g i b : 𝓞 F) : F)‖ * ‖φ ((upperUnit (g, i) : 𝓞 F) : F)‖ ^ substitutionPower N q t :=
              mul_le_mul_of_nonneg_left hce hNormNonneg
          _ = (M : ℝ) ^ substitutionPower N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hHouseSumLe) (pow_nonneg (by linarith) _)
      calc ‖φ ((localCoeff g i b : 𝓞 F) : F)‖ = ‖φ ((localCoeff g i b : 𝓞 F) : F)‖ * (c0 ^ substitutionPower N q t * E) := by
            rw [hC0PowMul, mul_one]
        _ = (‖φ ((localCoeff g i b : 𝓞 F) : F)‖ * c0 ^ substitutionPower N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have hHeightApply := logHouse_le_of_embedding_bound (localCoeff g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le hOneLeQ hOneLeE) hEmbedNormLe
    have hLogQEEq : Real.log (Q * E) = substitutionPower N q t * Real.log M + (Real.log N + (Real.log (matrixFamilyHouse B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + substitutionPower N q t * (((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ substitutionPower N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          mul_pos (by linarith) (Real.exp_pos _)
      have hProdPos : (0 : ℝ) < N * (matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
          mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr hProdPos).ne' (Real.exp_pos _).ne',
          Real.log_mul hMr.ne' hProdPos.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
            Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [hLogQEEq] at hHeightApply
    have hLogMulLe : (substitutionPower N q t : ℝ) * Real.log M ≤ substitutionPower N q t * (typeCount N q t * d * discLogBound F d) :=
      mul_le_mul_of_nonneg_left hLogMLe (Nat.cast_nonneg _)
    have hLogNLe : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hLogMaxLe : Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B := by rw [hH]; linarith
    have hInvLeOne : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hMulLe := mul_le_mul_of_nonneg_right hInvLeOne hJNonneg
    have hFactorLe : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have hHeightMulLe : ((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit (g, i)) ≤ d * (discLogBound F d + 6 * N * J) :=
      mul_le_mul (by linarith) (hHeightBound (g, i)) (hHeightNonneg (g, i)) (by positivity)
    have hMulBound := mul_le_mul_of_nonneg_left hHeightMulLe (Nat.cast_nonneg (substitutionPower N q t))
    have hNLeMul : (N : ℝ) ≤ N * matrixDiscriminantHeight B := le_mul_of_one_le_right (by positivity) hOneLeH
    have h4 := hKappaBound (substitutionPower N q t * typeCount N q t * d + substitutionPower N q t * d) (N + 1)
        (hArith _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * substitutionPower N q t * d : ℕ) : ℝ) * J ≤ defaultVariableWeight N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) hJNonneg
    push_cast at h5
    linarith

  have hMainBound : (importedKappa9 N q t : ℝ) * finiteExponentExcessSum T a - importedKappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * importedKappa8 N q * J ≤ ∑ g, (complementProductExponent N q t : ℝ) * Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ importedKappa9 N q t := Nat.cast_nonneg _
    have hT : Real.log (placesNormProduct T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (hNormGtOne v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * finiteExponentSum T a - N * substitutionPower N q t * Real.log (placesNormProduct T) ≤
        ((substitutionPower N q t - wittOrder N q t : ℕ) : ℝ) * ∑ g,
            Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) := by
      rw [hLogSumEq, hT, finiteExponentSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        rounded_exponent_lower_bound (c := 48 * N * (t + 1)) (a v i) (by positivity)
            (by unfold substitutionPower; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : finiteExponentExcessSum T a ≤ finiteExponentSum T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * finiteExponentSum T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left hValEq (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * substitutionPower N q t * Real.log (placesNormProduct T) ≤ d * J / (8 * (t + 1)) := by
      have h := hCLogT.down
      simp only [substitutionScale, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left hJNonneg hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (roundedPlaceIdeal (substitutionPower N q t) T hSmulFixed5 a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (hNormPos g) (le_mul_of_one_le_right (hNormPos g).le (hOneLeNormM g))
    calc _ ≤ importedKappa9 N q t * (finiteExponentExcessSum T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ importedKappa9 N q t * (((substitutionPower N q t - wittOrder N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, complementProductExponent, Nat.cast_mul]; ring
  refine ⟨upperUnit, fun x => localCoeff x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { hMNeZero := hMPos.ne'
      hMHeight2 := hLogHeightLe
      uNeZero := hUpperUnitNeZero
      hScaledEq3 := fun g i b => hRelation16 g i b
      sumProdEqPower := by
        have h := hAProp
        push_cast at h
        exact h
      huHeight := hHeightLeJ
      yPrimeHeightLe := fun x => hHeightBoundB x.1 x.2.1 x.2.2
      hAHeight := hAHeightLe
      auxiliary_structure_of_components := hMainBound }

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
