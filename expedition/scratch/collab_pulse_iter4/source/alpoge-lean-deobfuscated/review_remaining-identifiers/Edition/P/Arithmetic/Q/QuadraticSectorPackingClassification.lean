/- Reading edition
Combines collision criteria and triangle lattice counts to identify the leading square
coefficient and deduce degree two and rational slope for low-degree sector packings.
-/

module
public import P.Arithmetic.S.SectorPackingReductionFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.sourceSectorPacking
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2

private theorem degree_first_le_one_of_square_second (a b e g : ℚ) :
    (C a * X 1 ^ 2 + C b * X 0 + C e * X 1 + C g : BinaryPolynomial2).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_X_pow_of_ne _ (by decide)]; omega
  · refine (degreeOf_C_mul_le _ _ _).trans ?_
    simp
  · refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_X_of_ne (by decide)]; omega
  · rw [degreeOf_C]; omega

private theorem line_family_of_degree_first_le_one {f : BinaryPolynomial2} {α : ℝ} (hα : 0 < α) (hf : f.degreeOf 0 ≤ 1) :
    HasLinearRayFamily f (slopeSector α) := by
  refine ⟨AlgEquiv.refl, 0, ?_, ?_, ?_⟩
  · simp [automorphismPointMap, ev]
  · simpa using hf
  · intro c hc
    obtain ⟨t₀, ht₀⟩ := exists_rat_gt ((c : ℝ) / α)
    refine ⟨t₀, fun t ht => ?_⟩
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have ht' : (t₀ : ℝ) < t := by exact_mod_cast ht
    rw [div_lt_iff₀ hα] at ht₀
    simp [automorphismPointMap, ev, slopeSector]
    constructor
    · exact hc.le
    · nlinarith

private theorem line_family_of_sign_change {α : ℝ} {c p q d e g : ℚ} (hα : 0 < α) (hp : 0 < p)
    (hq : (p : ℝ) + q * α < 0) :
    HasLinearRayFamily (C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g) (slopeSector α) := by
  have hp0 : p ≠ 0 := hp.ne'
  have h1 : C p⁻¹ * C p = (1 : BinaryPolynomial2) := by rw [← C_mul, inv_mul_cancel₀ hp0, C_1]
  let A : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 := aeval ![-(C q) * X 0 + X 1, C p * X 0]
  let B : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 := aeval ![C p⁻¹ * X 1, X 0 + C (q * p⁻¹) * X 1]
  have hAB : A.comp B = AlgHom.id ℚ BinaryPolynomial2 := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · simp only [A, B]; simp; linear_combination X 0 * h1
    · simp only [A, B]; simp; linear_combination C q * X 0 * h1
  have hBA : B.comp A = AlgHom.id ℚ BinaryPolynomial2 := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · simp only [A, B]; simp; ring
    · simp only [A, B]; simp; linear_combination X 1 * h1
  let σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 := AlgEquiv.ofAlgHom A B hAB hBA
  have hSigmaX0 : σ (X 0) = -(C q) * X 0 + X 1 := by simp [σ, A]
  have hσ1 : σ (X 1) = C p * X 0 := by simp [σ, A]
  have hSigmaC : ∀ r : ℚ, σ (C r) = C r := fun r => σ.commutes r
  refine ⟨σ, 0, ?_, ?_, ?_⟩
  · simp [automorphismPointMap, ev, hSigmaX0, hσ1]
  · have : σ (C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g) =
        C (c * p ^ 2) * X 1 ^ 2 + C (e * p - d * q) * X 0 + C d * X 1 + C g := by
      simp only [map_add, map_mul, map_pow, map_sub, hSigmaX0, hσ1, hSigmaC]
      ring
    rw [this]
    exact degree_first_le_one_of_square_second _ _ _ _
  · intro c' hc'
    refine ⟨0, fun t ht => ?_⟩
    have hcPos : (0 : ℝ) < c' := by exact_mod_cast hc'
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    simp only [automorphismPointMap, ev, hSigmaX0, hσ1, slopeSector]
    simp
    constructor
    · positivity
    · nlinarith [mul_pos ht' (neg_pos.2 hq), mul_pos hα hcPos]

private theorem nonpos_of_quadratic_le_affine {a b d R₀ : ℝ} (h : ∀ R, R₀ ≤ R → a * R ^ 2 ≤ b * R + d) :
    a ≤ 0 := by
  by_contra ha
  push Not at ha
  set R := max (max R₀ 1) ((|b| + |d| + 1) / a)
  have h1 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have h0 : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (|b| + |d| + 1) / a ≤ R := le_max_right _ _
  have h3 : |b| + |d| + 1 ≤ a * R := by
    rw [div_le_iff₀ ha] at h2; linarith
  have h4 := h R h0
  nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ R),
    mul_nonneg (sub_nonneg.2 (le_abs_self b)) (by linarith : (0 : ℝ) ≤ R),
    mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (abs_nonneg d), le_abs_self d]

private theorem square_coeff_eq_counting_constant {Z : Set (ℤ × ℤ)} {v l : ℤ × ℤ → ℝ} {c A K M : ℝ} (hA : 0 < A)
    (hWitness : ∀ n : ℕ, {z | z ∈ Z ∧ v z ≤ n}.Finite ∧ {z | z ∈ Z ∧ v z ≤ n}.ncard = n + 1)
    (hl : ∀ z ∈ Z, 0 ≤ l z ∧ |v z - c * l z ^ 2| ≤ K * (l z + 1))
    (hT : ∀ R : ℝ, 1 ≤ R → {z | z ∈ Z ∧ l z ≤ R}.Finite ∧
      |({z | z ∈ Z ∧ l z ≤ R}.ncard : ℝ) - A * R ^ 2| ≤ M * R) :
    c = A := by
  set K₀ := max K 0
  have hK0 : 0 ≤ K₀ := le_max_right _ _
  have hl' : ∀ z ∈ Z, 0 ≤ l z ∧ |v z - c * l z ^ 2| ≤ K₀ * (l z + 1) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hl z hz
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))⟩
  set B := 2 * K₀ + 1
  have up : A ≤ max c 0 := by
    have := nonpos_of_quadratic_le_affine (a := A - max c 0) (b := B + M) (d := 1) (R₀ := 1) (by
      intro R hR
      set x := max c 0 * R ^ 2 + B * R
      have hc0 : 0 ≤ max c 0 := le_max_right _ _
      have hx0 : 0 ≤ x := by positivity
      have hn : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
      have hn' : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
      have hsub : {z | z ∈ Z ∧ l z ≤ R} ⊆ {z | z ∈ Z ∧ v z ≤ (⌊x⌋₊ : ℕ)} := by
        rintro z ⟨hz, hzCond⟩
        refine ⟨hz, ?_⟩
        obtain ⟨h1, h2⟩ := hl' z hz
        have h3 := (abs_le.1 h2).2
        have h4 : c * l z ^ 2 ≤ max c 0 * R ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 hzCond 2) hc0)
        nlinarith [mul_le_mul_of_nonneg_left hzCond hK0, mul_le_mul_of_nonneg_left hR hK0]
      have hle := Set.ncard_le_ncard hsub (hWitness _).1
      rw [(hWitness _).2] at hle
      have hle' : (({z | z ∈ Z ∧ l z ≤ R}.ncard : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hle
      have := (abs_le.1 (hT R hR).2).1
      nlinarith)
    linarith
  have hc : 0 < c := by
    by_contra hc
    push Not at hc
    rw [max_eq_right hc] at up
    linarith
  rw [max_eq_left hc.le] at up
  have down : c ≤ A := by
    have := nonpos_of_quadratic_le_affine (a := c - A) (b := B + M) (d := 0)
      (R₀ := max 1 (max (K₀ / c) (B / c))) (by
      intro R hR
      have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
      have hRK : K₀ ≤ c * R := by
        have : K₀ / c ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
        rw [div_le_iff₀ hc] at this; linarith
      have hBLe : B ≤ c * R := by
        have : B / c ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
        rw [div_le_iff₀ hc] at this; linarith
      set x := c * R ^ 2 - B * R
      have hx0 : 0 ≤ x := by nlinarith
      have hn : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
      have hn' : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
      have hsub : {z | z ∈ Z ∧ v z ≤ (⌊x⌋₊ : ℕ)} ⊆ {z | z ∈ Z ∧ l z ≤ R} := by
        rintro z ⟨hz, hzCond2⟩
        refine ⟨hz, ?_⟩
        obtain ⟨h1, h2⟩ := hl' z hz
        have h3 := (abs_le.1 h2).1
        by_contra hlt
        push Not at hlt
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l z - R)
          (by nlinarith : (0 : ℝ) ≤ c * (l z + R) - K₀), mul_le_mul_of_nonneg_left hR1 hK0]
      have hle := Set.ncard_le_ncard hsub (hT R hR1).1
      rw [(hWitness _).2] at hle
      have hle' : (⌊x⌋₊ : ℝ) + 1 ≤ (({z | z ∈ Z ∧ l z ≤ R}.ncard : ℕ) : ℝ) := by exact_mod_cast hle
      have := (abs_le.1 (hT R hR1).2).2
      nlinarith)
    linarith
  exact le_antisymm down up

private theorem packing_sublevel_ncard {s : Set (ℤ × ℤ)} {v : ℤ × ℤ → ℚ}
    (h : Set.BijOn v s (Set.range (Nat.cast : ℕ → ℚ))) (n : ℕ) :
    {z | z ∈ s ∧ v z ≤ n}.Finite ∧ {z | z ∈ s ∧ v z ≤ n}.ncard = n + 1 := by
  have hsub : Set.InjOn v {z | z ∈ s ∧ v z ≤ n} := h.injOn.mono (fun z hz => hz.1)
  have hImageEq : v '' {z | z ∈ s ∧ v z ≤ n} =
      ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℚ) : Set ℚ) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨z, ⟨hz, hvLe⟩, rfl⟩
      obtain ⟨k, hk⟩ := h.mapsTo hz
      rw [← hk] at hvLe
      have : k ≤ n := by exact_mod_cast hvLe
      exact ⟨k, by omega, hk⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨z, hz, hvz⟩ := h.surjOn ⟨k, rfl⟩
      exact ⟨z, ⟨hz, by rw [hvz]; exact_mod_cast (by omega : k ≤ n)⟩, hvz⟩
  have hfin : {z | z ∈ s ∧ v z ≤ n}.Finite :=
    Set.Finite.of_finite_image (by rw [hImageEq]; exact Finset.finite_toSet _) hsub
  refine ⟨hfin, ?_⟩
  rw [← hsub.ncard_image, hImageEq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

private theorem affine_remainder_bound_on_sector {α p q d e g : ℝ} (hα : 0 < α) (hp : 0 < p) (hpos : 0 < p + q * α) :
    ∃ K : ℝ, ∀ x y : ℝ, 0 ≤ y → y ≤ α * x →
      0 ≤ p * x + q * y ∧ |d * x + e * y + g| ≤ K * (p * x + q * y + 1) := by
  set κ := min p (p + q * α) with hκ
  have hKappaPos : 0 < κ := lt_min hp hpos
  refine ⟨(|d| + |e| * α) / κ + |g|, fun x y hy hyx => ?_⟩
  have hx : 0 ≤ x := by
    by_contra hx
    push Not at hx
    nlinarith [mul_neg_of_pos_of_neg hα hx]
  have hl : κ * x ≤ p * x + q * y := by
    rcases le_or_gt 0 q with hq | hq
    · have : κ ≤ p := min_le_left _ _
      nlinarith [mul_nonneg hq hy]
    · have : κ ≤ p + q * α := min_le_right _ _
      nlinarith [mul_le_mul_of_nonpos_left hyx hq.le]
  have hLinNonneg : 0 ≤ p * x + q * y := le_trans (mul_nonneg hKappaPos.le hx) hl
  refine ⟨hLinNonneg, ?_⟩
  have h1 : |d * x + e * y + g| ≤ (|d| + |e| * α) * x + |g| := by
    calc |d * x + e * y + g| ≤ |d * x| + |e * y| + |g| := abs_add_three _ _ _
      _ = |d| * x + |e| * y + |g| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hyx (abs_nonneg e)]
  have h2 : (|d| + |e| * α) * x ≤ (|d| + |e| * α) / κ * (p * x + q * y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hKappaPos, mul_assoc, mul_comm x κ]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have h3 : 0 ≤ (|d| + |e| * α) / κ := by positivity
  nlinarith [abs_nonneg g, mul_nonneg (abs_nonneg g) hLinNonneg]

theorem low_degree_packing_classification : LowDegreeClassificationReduction := by
  intro hcol hconj hTriangle f α hStructure hDegLeTwo
  have hα : 0 < α := hStructure.1
  have hinj := hStructure.2.injOn
  have hx : ¬ f.degreeOf 0 ≤ 1 := fun h => hcol f _ (line_family_of_degree_first_le_one hα h) hinj
  refine ⟨le_antisymm hDegLeTwo (by have := degreeOf_le_totalDegree f 0; omega), ?_⟩
  obtain ⟨c, p, q, d, e, g, hf⟩ := hconj f α hStructure hDegLeTwo
  have hcp : c ≠ 0 ∧ p ≠ 0 := by
    rw [← not_or]
    rintro (rfl | rfl)
    · apply hx
      have : f = C 0 * X 1 ^ 2 + C d * X 0 + C e * X 1 + C g := by rw [hf]; simp
      rw [this]
      exact degree_first_le_one_of_square_second _ _ _ _
    · apply hx
      have : f = C (c * q ^ 2) * X 1 ^ 2 + C d * X 0 + C e * X 1 + C g := by
        rw [hf]; simp only [map_zero, zero_mul, zero_add, map_mul, map_pow]; ring
      rw [this]
      exact degree_first_le_one_of_square_second _ _ _ _
  obtain ⟨p, q, hp, hf⟩ : ∃ p q : ℚ, 0 < p ∧
      f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g := by
    rcases hcp.2.lt_or_gt with h | h
    · exact ⟨-p, -q, by linarith, by rw [hf]; simp only [map_neg]; ring⟩
    · exact ⟨p, q, h, hf⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rcases lt_trichotomy ((p : ℝ) + q * α) 0 with hneg | hZero62 | hpos
  · subst hf
    exact (hcol _ _ (line_family_of_sign_change (c := c) (d := d) (e := e) (g := g) hα hp hneg) hinj).elim
  · have hq : (q : ℝ) ≠ 0 := by
      rintro hq; rw [hq, zero_mul, add_zero] at hZero62; linarith
    intro h
    exact h ⟨-p / q, by push_cast; field_simp; linarith⟩
  · set Z : Set (ℤ × ℤ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1} with hZDef
    have hSectorEq : {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α} = Z := by
      ext z; simp [slopeSector, Z]
    have hValFormula : ∀ z : ℤ × ℤ, (val f z : ℝ) =
        c * (p * z.1 + q * z.2) ^ 2 + d * z.1 + e * z.2 + g := by
      intro z; simp [val, ev, hf]
    obtain ⟨K, hK⟩ := affine_remainder_bound_on_sector (d := d) (e := e) (g := g) hα hp' hpos
    obtain ⟨M, hM⟩ := hTriangle α p q hα hp' hpos
    have hA : 0 < α / (2 * p * (p + q * α)) := by positivity
    have key : (c : ℝ) = α / (2 * p * (p + q * α)) := by
      refine square_coeff_eq_counting_constant (Z := Z) (v := fun z => (val f z : ℝ))
        (l := fun z => p * z.1 + q * z.2) (K := K) (M := M) hA ?_ ?_ ?_
      · intro n
        have := packing_sublevel_ncard (hSectorEq ▸ hStructure.2) n
        have hSetEq20 : {z | z ∈ Z ∧ (val f z : ℝ) ≤ n} = {z | z ∈ Z ∧ val f z ≤ n} := by
          ext z; simp only [Set.mem_ofPred_eq]
          rw [show ((n : ℝ)) = ((n : ℚ) : ℝ) by push_cast; rfl, Rat.cast_le]
        rw [hSetEq20]; exact this
      · intro z hz
        obtain ⟨h1, h2⟩ := hK z.1 z.2 (by exact_mod_cast hz.1) hz.2
        refine ⟨h1, ?_⟩
        rw [hValFormula]
        convert h2 using 2
        ring
      · intro R hR
        obtain ⟨h1, h2⟩ := hM R hR
        have hSetEq20 : {z | z ∈ Z ∧ (p : ℝ) * z.1 + q * z.2 ≤ R} =
            {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R} := by
          ext z; simp [Z, and_assoc]
        refine ⟨hSetEq20 ▸ h1, ?_⟩
        rw [hSetEq20]
        convert h2 using 3
        ring
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hcp.1
    have hk : (c : ℝ) * (2 * p * (p + q * α)) = α := by
      rw [key]; exact div_mul_cancel₀ _ (by positivity)
    have hden : (1 : ℝ) - 2 * c * p * q ≠ 0 := by
      intro h0
      have : α * (1 - 2 * c * p * q) = 2 * c * p ^ 2 := by
        linear_combination -hk
      rw [h0, mul_zero] at this
      have : (2 : ℝ) * c * p ^ 2 ≠ 0 := by positivity
      exact this (by linarith)
    intro h
    refine h ⟨2 * c * p ^ 2 / (1 - 2 * c * p * q), ?_⟩
    push_cast
    rw [div_eq_iff hden]
    linear_combination hk

end ArithmeticCore.Deduction2.sourceSectorPacking
