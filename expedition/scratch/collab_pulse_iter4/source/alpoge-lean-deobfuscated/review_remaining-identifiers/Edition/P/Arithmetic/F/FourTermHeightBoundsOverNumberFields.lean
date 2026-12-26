/- Reading edition
Proves logarithmic height inequalities over number fields for sums, integers, quadratic
roots and a quartic family, then bounds heights of four-term vanishing sums with
Ackermann-sized constants.
-/

import P.Arithmetic.E.ExplicitFourTermPowerSumBounds

noncomputable section
namespace ArithmeticCore.FourPointHypotheses
open NumberField IsDedekindDomain Height Module WithZero IntermediateField ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field GaussNorm
open ArithmeticCore.DiophantineExamples.Field.exceptional_quadruple_finiteness

section
variable {M : Type} [Field M] [NumberField M] {x y : M}

theorem logHeight_add_le_finrank (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem logHeight_natCast_le3 (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := logHeight_add_le_finrank (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith

theorem logHeight_ofNat_le (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := logHeight_natCast_le3 n

theorem logHeight_le_of_quadratic {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := logHeight_add_le_finrank (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]

theorem logHeight_le_sum_coords (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp

theorem logHeight_quartic_family_le (x y : M) (j : Fin 4) :
    logHeight₁ (exceptionalTuple x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := logHeight_ofNat_le (M := M) 2
  have a1 := logHeight_add_le_finrank x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have hMulLeftLe := logHeight₁_mul_le 2 (y ^ 2)
  have hHeightMul := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 hMulLeftLe hHeightMul
  fin_cases j <;> simp [exceptionalTuple, logHeight₁_pow, logHeight₁_neg] <;> linarith

theorem logHeight_pair_bounds (hx : x ≠ 0) (hy : y ≠ 0) (g : ExceptionalCurveEquation x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold ExceptionalCurveEquation at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := logHeight_ofNat_le (M := M) 2
  have a1 := logHeight_le_of_quadratic (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := logHeight_le_of_quadratic (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := logHeight_add_le_finrank (2 * x / (x + 1) ^ 2) (-2)
  have hAddInvBound := logHeight_add_le_finrank (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have hHeightMul := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have hLogMul := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := logHeight_add_le_finrank x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 hAddInvBound hLogMul a7
  rw [logHeight₁_inv] at hHeightMul
  rw [← div_eq_mul_inv] at hLogMul
  constructor <;> linarith [logHeight₁_mul_le 2 x]

theorem logHeight_sum_bounded_of_degenerate (hx : x ≠ 0) (hy : y ≠ 0) (g : ExceptionalCurveEquation x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := logHeight_ofNat_le (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := logHeight_pair_bounds hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [Lw, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := logHeight_le_of_quadratic (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [logHeight_le_of_quadratic (x := w) (a := 4) (b := 8) (by linear_combination h), logHeight_ofNat_le (M := M) 4, logHeight_ofNat_le (M := M) 8]
    · have := logHeight_le_of_quadratic (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (logHeight_pair_bounds hy hx (curve_swap x y g)).1]
end

variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS

theorem place_count_le_of_aux_bound {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : ExceptionalCurveEquation x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (hAvoidsOrderEight : AvoidsOrderEight S (exceptionalTuple x y)) : (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + primeLogNormSum (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := logHeight_add_le_finrank ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [logHeight_add_le_finrank (4 * x) 3, logHeight₁_mul_le 4 x, logHeight_ofNat_le (M := F) 3, logHeight_ofNat_le (M := F) 4, logHeight_ofNat_le (M := F) 7,
      logHeight_ofNat_le (M := F) 8]
  have f2 := finite_nonunit_valuations2 (2 : F) two_ne_zero
  have c1 := count_union_le2 (· ∈ S) _ hS f2
  have c2 := (mul_count_le_log_height (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := valuation_eq_exp_of_ne_zero v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (logHeight_ofNat_le 2)
  have hFinite : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      primeLogNormSum A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace hFinite : {v | A v}.Finite := hFinite.subset fun v hWitness => (hA v).1 hWitness
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v hWitness => by
    rw [hA, not_or, not_not] at hWitness; exact hWitness
  obtain ⟨Z, hZ⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨zeroSet, hBoundedSet⟩ : ∃ zeroSet : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, zeroSet v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have hZVal : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v hWitness
    obtain ⟨hPlaceLe3, hlt⟩ := (hZ v).1 hWitness
    obtain ⟨hOff6, h2⟩ := hoff v hPlaceLe3
    obtain ⟨m, hm, hxm, hValLe⟩ := (curve_valuation_parity_and_order v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at hValLe
      exact hAvoidsOrderEight v hOff6 hValLe
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v hWitness
    obtain ⟨hPlaceLe3, hlt⟩ := (hPl v).1 hWitness
    obtain ⟨hOff6, h2⟩ := hoff v hPlaceLe3
    obtain ⟨m, hm, hxm⟩ := (curve_valuation_parity_and_order v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have hBoundedVal : ∀ v, zeroSet v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v hWitness
    obtain ⟨hPlaceLe3, hlt⟩ := (hBoundedSet v).1 hWitness
    obtain ⟨hOff6, h2⟩ := hoff v hPlaceLe3
    obtain ⟨m, hm, hgm⟩ := (curve_valuation_parity_and_order v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have hZCount := mul_count_le_log_height x 4 Z hx hZVal
  have hPlCount := mul_count_le_log_height x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have hBoundedCount := mul_count_le_log_height _ 2 zeroSet hg hBoundedVal
  rw [logHeight₁_inv] at hPlCount
  have hxf := finite_nonunit_valuations2 x hx
  have hZFinite : {v | Z v}.Finite := hxf.subset fun v hWitness => ne_of_lt ((hZ v).1 hWitness).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v hWitness => ne_of_gt ((hPl v).1 hWitness).2
  have hGf : {v | zeroSet v}.Finite :=
    (finite_nonunit_valuations2 _ hg).subset fun v hWitness => ne_of_lt ((hBoundedSet v).1 hWitness).2
  have hPlFinite : {v | Pl v ∨ zeroSet v}.Finite := (hPf.union hGf).subset fun v hWitness => hWitness
  have hZPlFinite : {v | Z v ∨ (Pl v ∨ zeroSet v)}.Finite := (hZFinite.union hPlFinite).subset fun v hWitness => hWitness
  have hAllFinite : {v | A v ∨ (Z v ∨ (Pl v ∨ zeroSet v))}.Finite := (hFinite.union hZPlFinite).subset fun v hWitness => hWitness
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ zeroSet v)) := by
    intro v hWitness
    by_cases hPlaceLe3 : A v
    · exact Or.inl hPlaceLe3
    right
    rcases hWitness with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨hPlaceLe3, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((hZ v).2 ⟨hPlaceLe3, hx1⟩)
      · refine Or.inr (Or.inr ((hBoundedSet v).2 ⟨hPlaceLe3, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := count_mono_of_finite2 _ _ hAllFinite hcov
  have h2 := count_union_le2 A _ hFinite hZPlFinite
  have h3 := count_union_le2 Z _ hZFinite hPlFinite
  have h4 := count_union_le2 Pl zeroSet hPf hGf
  push_cast at hZCount hPlCount hBoundedCount
  linarith

theorem logHeight_le_of_avoiding_eighth_power {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : LinearDiscriminantPolynomialBound A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : OctavicParametrization fun j => algebraMap F (AlgebraicClosure F) (s j))
    (hMulLe33 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * primeLogNormSum (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hLogDiscNonneg : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ primeLogNormSum (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le hLogDiscNonneg
  push_cast
  obtain ⟨σ, X, Y, l, hX, hYSpec, hl, hG, hs⟩ := exists_exceptional_parametrization _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : Lw (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := logHeight_sum_bounded_of_degenerate (x := X) (y := Y) (by simpa using hX) (by simpa using hYSpec) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((exceptionalTuple X Y j : M) : AlgebraicClosure F) = exceptionalTuple (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := height_invariant_under_embedding F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (exceptionalTuple X Y 0)⁻¹ * exceptionalTuple X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((exceptionalTuple X Y 0 : M) : AlgebraicClosure F)⁻¹ * (exceptionalTuple X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (exceptionalTuple X Y 0)⁻¹ (exceptionalTuple X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [logHeight_quartic_family_le X Y 0, logHeight_quartic_family_le X Y j]
    have t := logHeight_le_sum_coords ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * exceptionalTuple X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := parameters_descend_or_eighth_roots _ X Y l hX hYSpec hl hG hF ((parameter_in_range_or_lw_zero _ X Y l hX hYSpec hl hG hF).resolve_right e.1)
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := descend_and_reindex_tuple _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map hYSpec) hl
    hG hs i
  have t := logHeight_le_sum_coords (exceptionalTuple x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • exceptionalTuple x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (primeLogNormSum (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := logHeight_le_of_quadratic (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [logHeight_ofNat_le (M := F) 2, logHeight_ofNat_le (M := F) 3]
    have h1 := place_count_le_of_aux_bound hS hx hy g q (avoids_order_eight_of_scaled_perm S s π c x y i hπ hc e' hMulLe33)
    have h2 := mul_le_mul_of_nonneg_right (hA _ curve_cubic_separable 3 _ 8 curve_cubic_coeff_bound F rfl x
      (by rw [curve_cubic_aeval]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int curveCubic,
      curve_cubic_nat_degree, curve_cubic_aeval, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [logHeight_quartic_family_le x y 0, logHeight_quartic_family_le x y 1, logHeight_quartic_family_le x y 2, logHeight_quartic_family_le x y 3, (logHeight_pair_bounds hx hy g).1]

open ArithmeticCore.V.Vojta ArithmeticResults EffectiveDiophantineBounds2.Closed2 DiophantineExamples.ExplicitInequalities2 in
theorem logHeight_le_ack_of_local_conditions {s : Fin 4 → F} (p : NondegenerateZeroSum s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * primeLogNormSum (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  have h7 : smallOrderCount s ≤ primeLogNormSum (· ∈ S) := count_mono_of_finite2 _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have hMulLe33 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v hWitness e => by
      obtain ⟨k, -, hSupEq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v hWitness k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq hSupEq).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← hSupEq]
  refine (height_bound_number_field F s p).elim (fun y => (logHeight_le_of_avoiding_eighth_power hS (linear_discriminant_bound_of_corollary (linear_disc_poly_bound_of_abc explicit_height_conductor_bound)) i p.2.1 y hMulLe33).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((add_mul_pow_le_ack_add_seven 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * composedConstUniform polynomialTransferDenominator polynomialTransferConstant E.explicitTotalBound 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (composedConstUniform polynomialTransferDenominator polynomialTransferConstant E.explicitTotalBound e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := graded_map_le_of_low_weight (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (polynomialTransferDenominator e e n) := .of_le_ack (a.le.trans (iterate_ack_le_ack_succ2 _ _ _)) (by omega) (by bound_by_arithmetic_rules)
      have b : Le 5 5 x (polynomialTransferConstant e e n) := .of_le_ack (b.le.trans (iterate_ack_le_ack_succ2 _ _ _)) (by omega) (by bound_by_arithmetic_rules)
      have c : Le 5 10 x (E.explicitTotalBound d (polynomialTransferDenominator e e n)) :=
        .of_le_ack ((E.height_constant_le_ninefold_tower _ _).trans (tower_le_ack_four 9 _)) (by omega) (by bound_by_arithmetic_rules)
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize composedConstUniform polynomialTransferDenominator polynomialTransferConstant E.explicitTotalBound 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by bound_by_arithmetic_rules
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (iterate_ack_le_ack_succ2 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (add_mul_pow_le_ack_add_seven (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)

theorem logHeight_powers_le_ack (c x : Fin 4 → F) (n : Fin 4 → ℕ) (h7 : ∀ i, 7 ≤ n i) (hMulLe33 : ∃ i, n i ≠ 8)
    (p : NondegenerateZeroSum fun i => c i * x i ^ n i)
    (h : ∀ v ∉ S, (∀ i, v.valuation F (c i) = 1 ∧ v.valuation F (x i) ≤ 1) ∧ ∃ i, v.valuation F (x i) = 1) :
    logHeight (fun i => c i * x i ^ n i) ≤
      ack 13 28 * primeLogNormSum (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨i, hi⟩ := hMulLe33
  refine logHeight_le_ack_of_local_conditions hS p i fun v hWitness k hk => ?_
  obtain ⟨h1, l, hl⟩ := h v hWitness
  have g := fun j => number_field_power_bound_reduction.discrete_power_gap_and_exp_neg_eight _ ((Valuation.ne_zero_iff _).2 (ne_zero_pow (by have := h7 j; omega)
    (right_ne_zero_of_mul (p.2.1 j)))) (h1 j).2 _ (h7 j)
  simp only [map_div₀, map_mul, map_pow, (h1 _).1, one_mul] at hk ⊢
  rw [le_antisymm (pow_le_one' (h1 k).2 _) (by simpa [hl] using hk l)]
  simp only [div_one]
  exact ⟨mt (g i).2 hi, fun j => (g j).1⟩

omit hS in
theorem exponent_mul_logHeight_le_ack (N : ℕ) (h7 : 7 ≤ N) (hMulLe33 : N ≠ 8) (c x : Fin 4 → F) (p : NondegenerateZeroSum fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (logHeight_le_ack_of_local_conditions (finite_setOf_valuation_ne_one c0) p 0 fun v hWitness k hk => ?_))
  have g := fun j => valuation_gap_and_exponent_eq_eight h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) hWitness
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 hMulLe33, fun j => (g j).1⟩

end ArithmeticCore.FourPointHypotheses
