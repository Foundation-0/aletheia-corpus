/- Reading edition
Combines a parametrization of exceptional quadruples, descent outside finitely many
parameter pairs, and polynomial height bounds to establish conditional finiteness under a
valuation restriction.
-/

import P.Arithmetic.M.MixedPowerAndExceptionalFiniteness

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open NumberField IsDedekindDomain GaussNorm
open Classical Height Module

namespace exceptional_quadruple_finiteness

def exceptionalTuple {R : Type} [CommRing R] (X Y : R) : Fin 4 → R :=
  ![2 * X ^ 4 * Y ^ 2, 2 * Y ^ 2, -(Y ^ 4 * (X + 1) ^ 4), -((X + 1) ^ 4)]

def ExceptionalCurveEquation {R : Type} [CommRing R] (X Y : R) : Prop := (X + 1) ^ 2 * (Y + 1) ^ 2 = 2 * X * Y

def Lw {R : Type} [CommRing R] (W : R) : R := (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1)

def AvoidsOrderEight {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (t : Fin 4 → F) : Prop :=
  ∀ v ∉ S, v.valuation F (t 0) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (t j)

theorem sum_sq_fourth_power {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) : (A ^ 2 + B ^ 2) ^ 4 = 2 * C ^ 4 * E ^ 4 := by
  linear_combination ((A ^ 2 + B ^ 2) ^ 3 + (A ^ 2 + B ^ 2) ^ 2 * (α * C * E)
    + (A ^ 2 + B ^ 2) * (α * C * E) ^ 2 + (α * C * E) ^ 3) * h1 + C ^ 4 * E ^ 4 * hα

theorem product_sum_sq_squared {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    (A ^ 2 + B ^ 2) ^ 2 * (C ^ 2 + E ^ 2) ^ 2 = 2 * A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2 := by
  linear_combination ((A ^ 2 + B ^ 2) * (C ^ 2 + E ^ 2) + α ^ 2 * A * B * C * E)
    * ((C ^ 2 + E ^ 2) * h1 + α * C * E * h2) + (A * B * C * E) ^ 2 * hα

theorem exists_exceptional_parametrization (K : Type) [Field K] [CharZero K] (u : Fin 4 → K) (hu : ∀ j, u j ≠ 0) (h : OctavicParametrization u) :
    ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), X ≠ 0 ∧ Y ≠ 0 ∧ lam ≠ 0 ∧ ExceptionalCurveEquation X Y ∧
      ∀ j, u (σ j) = lam * exceptionalTuple X Y j := by
  obtain ⟨σ, α, A, B, C, E, hα, hEighthPower, hRatioPowEight, hEightLeMax, hEBounds, h1, h2⟩ := h
  have hA : A ≠ 0 := by
    rintro rfl; exact hu (σ 0) (by linear_combination -hEighthPower)
  have hB : B ≠ 0 := by
    rintro rfl; exact hu (σ 1) (by linear_combination -hRatioPowEight)
  have hC : C ≠ 0 := by
    rintro rfl; exact hu (σ 2) (by linear_combination hEightLeMax)
  have hE : E ≠ 0 := by
    rintro rfl; exact hu (σ 3) (by linear_combination hEBounds)
  have h4 := sum_sq_fourth_power α A B C E hα h1
  have hg := product_sum_sq_squared α A B C E hα h1 h2
  refine ⟨σ, (A / B) ^ 2, (C / E) ^ 2, B ^ 8 / (2 * ((C / E) ^ 2) ^ 2),
    by positivity, by positivity,
    div_ne_zero (pow_ne_zero _ hB) (mul_ne_zero two_ne_zero (by positivity)), ?_, ?_⟩
  · unfold ExceptionalCurveEquation
    field_simp
    linear_combination hg
  · intro j
    fin_cases j
    · simp only [exceptionalTuple]
      simp
      rw [← hEighthPower]
      field_simp
    · simp only [exceptionalTuple]
      simp
      rw [← hRatioPowEight]
      field_simp
    · simp only [exceptionalTuple]
      simp
      rw [← neg_eq_iff_eq_neg.mpr hEightLeMax]
      field_simp
      linear_combination h4
    · simp only [exceptionalTuple]
      simp
      rw [← neg_eq_iff_eq_neg.mpr hEBounds]
      field_simp
      linear_combination h4

theorem x_add_one_ne_zero {K : Type} [Field K] [CharZero K] (X Y : K) (hY : Y ≠ 0) (hG : ExceptionalCurveEquation X Y) : X + 1 ≠ 0 := by
  intro h
  have hX : X = -1 := by linear_combination h
  unfold ExceptionalCurveEquation at hG
  rw [hX] at hG
  have : (2 : K) * Y = 0 := by linear_combination hG
  rcases mul_eq_zero.1 this with h2 | h2
  · exact two_ne_zero h2
  · exact hY h2

theorem tuple_product_ratio_eq_fourth_power {K : Type} [Field K] (X Y lam : K) (hY : Y ≠ 0) (hl : lam ≠ 0)
    (hX1 : X + 1 ≠ 0) :
    4 * (lam * exceptionalTuple X Y 0) * (lam * exceptionalTuple X Y 1) / ((lam * exceptionalTuple X Y 2) * (lam * exceptionalTuple X Y 3)) =
      (2 * X / (X + 1) ^ 2) ^ 4 := by
  simp only [exceptionalTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring

theorem tuple_sum_ratio_cubic_identity {K : Type} [Field K] [CharZero K] (X Y lam : K) (hY : Y ≠ 0)
    (hl : lam ≠ 0) (hX1 : X + 1 ≠ 0) :
    ((2 * X / (X + 1) ^ 2) ^ 4 + 4 - (lam * exceptionalTuple X Y 0 + lam * exceptionalTuple X Y 1) ^ 2 /
        ((lam * exceptionalTuple X Y 2) * (lam * exceptionalTuple X Y 3))) / 4 =
      2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
        4 * (2 * X / (X + 1) ^ 2) := by
  simp only [exceptionalTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring

theorem recover_parameter_from_powers {K : Type} [Field K] [CharZero K] (W c r : K) (hr : r = W ^ 4)
    (hc : c = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W) (hL : Lw W ≠ 0) :
    W = -(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64) := by
  have h4 : (2 * c ^ 2 - 40 * c + 34 * r + 64) = 4 * Lw W := by
    subst hr hc; unfold Lw; ring
  have hNonzero : (2 * c ^ 2 - 40 * c + 34 * r + 64) ≠ 0 := by
    rw [h4]; exact mul_ne_zero (by norm_num) hL
  rw [eq_div_iff hNonzero]
  subst hr hc
  ring

theorem parameter_in_range_or_lw_zero {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : ExceptionalCurveEquation X Y) (hF : ∀ j, lam * exceptionalTuple X Y j ∈ Set.range ι) :
    2 * X / (X + 1) ^ 2 ∈ Set.range ι ∨ Lw (2 * X / (X + 1) ^ 2) = 0 := by
  have hX1 := x_add_one_ne_zero X Y hY hG
  obtain ⟨s0, h0⟩ := hF 0
  obtain ⟨s1, h1⟩ := hF 1
  obtain ⟨s2, h2⟩ := hF 2
  obtain ⟨hFThreeLeft, h3⟩ := hF 3
  by_cases hL : Lw (2 * X / (X + 1) ^ 2) = 0
  · exact Or.inr hL
  left
  obtain ⟨r, hr⟩ : ∃ r : F, ι r = (2 * X / (X + 1) ^ 2) ^ 4 :=
    ⟨4 * s0 * s1 / (s2 * hFThreeLeft), by
      simp only [map_div₀, map_mul, map_ofNat, h0, h1, h2, h3]
      exact tuple_product_ratio_eq_fourth_power X Y lam hY hl hX1⟩
  obtain ⟨c, hc⟩ : ∃ c : F, ι c = 2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
      4 * (2 * X / (X + 1) ^ 2) :=
    ⟨(r + 4 - (s0 + s1) ^ 2 / (s2 * hFThreeLeft)) / 4, by
      simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat, h0, h1, h2, h3, hr]
      exact tuple_sum_ratio_cubic_identity X Y lam hY hl hX1⟩
  refine ⟨-(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64), ?_⟩
  simp only [map_div₀, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat, hr, hc]
  exact (recover_parameter_from_powers _ _ _ rfl rfl hL).symm

theorem mem_range_or_pow_eight_eq_one {F K : Type} [Field F] [Field K] (ι : F →+* K) (Z : K) (hDataZ : Z ≠ 0)
    (he : Z + Z⁻¹ ∈ Set.range ι) (h4 : Z ^ 4 ∈ Set.range ι) : Z ∈ Set.range ι ∨ Z ^ 8 = 1 := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := h4
  have h2 : Z ^ 2 = ι a * Z - 1 := by
    rw [ha]; field_simp; ring
  have hZFourthPow : Z ^ 4 = (ι a ^ 3 - 2 * ι a) * Z - ι a ^ 2 + 1 := by
    linear_combination (Z ^ 2 + ι a * Z + ι a ^ 2 - 1) * h2
  by_cases hc : ι a ^ 3 - 2 * ι a = 0
  · right
    linear_combination (Z ^ 4 + (ι a ^ 3 - 2 * ι a) * Z + (1 - ι a ^ 2)) * hZFourthPow +
      ((ι a ^ 3 - 2 * ι a) * Z ^ 2 + 2 * (1 - ι a ^ 2) * Z + ι a) * hc
  · left
    have hc' : ι a * ι a * ι a - (ι a + ι a) ≠ 0 := by
      intro h; apply hc; linear_combination h
    refine ⟨(b + a * a - 1) / (a * a * a - (a + a)), ?_⟩
    rw [map_div₀]
    simp only [map_sub, map_add, map_mul, map_one, hb]
    rw [div_eq_iff hc']
    linear_combination hZFourthPow

theorem parameters_descend_or_eighth_roots {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : ExceptionalCurveEquation X Y) (hF : ∀ j, lam * exceptionalTuple X Y j ∈ Set.range ι)
    (hW : 2 * X / (X + 1) ^ 2 ∈ Set.range ι) :
    (X ∈ Set.range ι ∨ X ^ 8 = 1) ∧ (Y ∈ Set.range ι ∨ Y ^ 8 = 1) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hX1 : X + 1 ≠ 0 := by
    intro h
    have hg := hG
    unfold ExceptionalCurveEquation at hg
    rw [h] at hg
    have h0 : 2 * X * Y = 0 := by rw [← hg]; ring
    simp [hX, hY] at h0
  obtain ⟨w, hw⟩ := hW
  obtain ⟨a0, h0⟩ := hF 0
  obtain ⟨a1, h1⟩ := hF 1
  obtain ⟨a2, h2'⟩ := hF 2
  obtain ⟨a3, h3⟩ := hF 3
  simp only [exceptionalTuple] at h0 h1 h2' h3
  simp at h0 h1 h2' h3
  constructor
  · apply mem_range_or_pow_eight_eq_one ι X hX
    · refine ⟨2 / w - 2, ?_⟩
      rw [map_sub, map_div₀, hw, map_ofNat]
      field_simp
      ring
    · refine ⟨a0 / a1, ?_⟩
      rw [map_div₀, h0, h1]
      field_simp
  · apply mem_range_or_pow_eight_eq_one ι Y hY
    · refine ⟨w - 2, ?_⟩
      rw [map_sub, hw, map_ofNat]
      field_simp
      unfold ExceptionalCurveEquation at hG
      linear_combination -hG
    · refine ⟨a2 / a3, ?_⟩
      rw [map_div₀, h2', h3]
      field_simp

theorem finite_roots_of_eval_zero_ne_zero {K : Type} [Field K] (q : Polynomial K) (h : q.eval 0 ≠ 0) :
    {x : K | q.eval x = 0}.Finite :=
  Polynomial.finite_setOfPred_isRoot (fun h0 => h (by rw [h0, Polynomial.eval_zero]))

theorem finite_quadratic_roots {K : Type} [Field K] (a b c : K) (hc : c ≠ 0) :
    {x : K | a * x ^ 2 + b * x + c = 0}.Finite := by
  refine (finite_roots_of_eval_zero_ne_zero (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c) (by simpa using hc)).subset ?_
  intro x hx
  simpa using hx

theorem finite_lw_roots (K : Type) [Field K] [CharZero K] : {w : K | Lw w = 0}.Finite := by
  refine (finite_roots_of_eval_zero_ne_zero ((Polynomial.X ^ 2 + Polynomial.C 2) *
    (Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 8) *
    (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 1))
    (by norm_num)).subset ?_
  intro w hw
  simpa [Lw] using hw

theorem finite_eighth_roots_of_unity (K : Type) [Field K] : {x : K | x ^ 8 = 1}.Finite := by
  refine (finite_roots_of_eval_zero_ne_zero (Polynomial.X ^ 8 - Polynomial.C 1) (by simp)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp [hx]

theorem finite_exceptional_parameter_pairs (K : Type) [Field K] [CharZero K] :
    {p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ExceptionalCurveEquation p.1 p.2 ∧
      (Lw (2 * p.1 / (p.1 + 1) ^ 2) = 0 ∨ p.1 ^ 8 = 1 ∨ p.2 ^ 8 = 1)}.Finite := by
  have hR := finite_lw_roots K
  have hU := finite_eighth_roots_of_unity K
  have hU' : {x : K | x ^ 8 = 1 ∧ x ≠ -1}.Finite := hU.subset (fun x hx => hx.1)
  have hRootsNeZero : ∀ w : K, w ∈ {w : K | Lw w = 0} → w ≠ 0 := by
    intro w hw h0
    rw [Set.mem_ofPred_eq, h0] at hw
    norm_num [Lw] at hw
  have hsq : ∀ y : K, y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1} → (y + 1) ^ 2 ≠ 0 := by
    intro y hy
    refine pow_ne_zero 2 (fun h => hy.2 ?_)
    linear_combination h
  have hA : ((⋃ w ∈ {w : K | Lw w = 0}, {x : K | w * x ^ 2 + (2 * w - 2) * x + w = 0}) ∪
      {x : K | x ^ 8 = 1} ∪ ⋃ y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {x : K | (y + 1) ^ 2 * x ^ 2 + (2 * (y + 1) ^ 2 - 2 * y) * x + (y + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w hw => finite_quadratic_roots _ _ _ (hRootsNeZero w hw)).union hU).union
      (hU'.biUnion fun y hy => finite_quadratic_roots _ _ _ (hsq y hy))
  have hB : ((⋃ w ∈ {w : K | Lw w = 0}, {y : K | 1 * y ^ 2 + (2 - w) * y + 1 = 0}) ∪
      {y : K | y ^ 8 = 1} ∪ ⋃ x ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {y : K | (x + 1) ^ 2 * y ^ 2 + (2 * (x + 1) ^ 2 - 2 * x) * y + (x + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w _ => finite_quadratic_roots _ _ _ one_ne_zero).union hU).union
      (hU'.biUnion fun x hx => finite_quadratic_roots _ _ _ (hsq x hx))
  refine (hA.prod hB).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hc⟩
  simp only at hx hy hG hc
  unfold ExceptionalCurveEquation at hG
  have hx1 : x + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hy1 : y + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hW : 2 * x / (x + 1) ^ 2 * (x + 1) ^ 2 = 2 * x := div_mul_cancel₀ _ (pow_ne_zero 2 hx1)
  rw [Set.mem_prod]
  rcases hc with hL | hMulLe33 | hMulLe33
  · refine ⟨Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion (x := 2 * x / (x + 1) ^ 2)
      hL ?_)), Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion
      (x := 2 * x / (x + 1) ^ 2) hL ?_))⟩
    · simp only [Set.mem_ofPred_eq]
      linear_combination hW
    · simp only [Set.mem_ofPred_eq]
      have h' : (x + 1) ^ 2 * (1 * y ^ 2 + (2 - 2 * x / (x + 1) ^ 2) * y + 1) = 0 := by
        linear_combination hG - y * hW
      exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hx1)
  · refine ⟨Set.mem_union_left _ (Set.mem_union_right _ hMulLe33), Set.mem_union_right _
      (Set.mem_biUnion (x := x) ⟨hMulLe33, fun h => hx1 (by rw [h]; ring)⟩ ?_)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG
  · refine ⟨Set.mem_union_right _
      (Set.mem_biUnion (x := y) ⟨hMulLe33, fun h => hy1 (by rw [h]; ring)⟩ ?_),
      Set.mem_union_left _ (Set.mem_union_right _ hMulLe33)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG

theorem compose_tuple_parametrizations {F : Type} [Field F] (s : Fin 4 → F) (π τ : Equiv.Perm (Fin 4))
    (c k x y x' y' : F) (hs : ∀ j, s (π j) = c * exceptionalTuple x y j)
    (hτ : ∀ j, exceptionalTuple x y (τ j) = k * exceptionalTuple x' y' j) :
    ∀ j, s ((π * τ) j) = (c * k) * exceptionalTuple x' y' j := by
  intro j
  rw [Equiv.Perm.mul_apply, hs, hτ, mul_assoc]

theorem tuple_swap_first_pair {F : Type} [Field F] (x y : F) (hx : x ≠ 0) :
    ∀ j, exceptionalTuple x y (Equiv.swap 0 1 j) = x ^ 4 * exceptionalTuple x⁻¹ y j := by
  intro j
  fin_cases j <;> simp [exceptionalTuple, Equiv.swap_apply_of_ne_of_ne] <;> field_simp <;> ring

theorem curve_inv_left {F : Type} [Field F] (x y : F) (hx : x ≠ 0) (hG : ExceptionalCurveEquation x y) :
    ExceptionalCurveEquation x⁻¹ y := by
  unfold ExceptionalCurveEquation at hG ⊢
  have h : x⁻¹ + 1 = (x + 1) * x⁻¹ := by field_simp; ring
  rw [h, mul_pow, mul_right_comm, hG]
  field_simp

theorem tuple_swap_coordinate_pairs {F : Type} [Field F] (x y : F) (h2 : (2 : F) ≠ 0) (hx : x ≠ 0)
    (hx1 : x + 1 ≠ 0) (hG : ExceptionalCurveEquation x y) :
    ∀ j, exceptionalTuple x y ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) j) =
      (-(x + 1) ^ 4 / (2 * x ^ 2)) * exceptionalTuple y x j := by
  unfold ExceptionalCurveEquation at hG
  intro j
  fin_cases j <;> simp [exceptionalTuple, Equiv.swap_apply_of_ne_of_ne, Equiv.Perm.mul_apply] <;> field_simp
  all_goals linear_combination (-((x + 1) ^ 2 * (y + 1) ^ 2 + 2 * x * y)) * hG

theorem curve_swap {F : Type} [Field F] (x y : F) (hG : ExceptionalCurveEquation x y) : ExceptionalCurveEquation y x := by
  unfold ExceptionalCurveEquation at hG ⊢
  linear_combination hG

theorem reparametrize_with_first_index {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (c x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) (hG : ExceptionalCurveEquation x y)
    (hs : ∀ j, s (σ j) = c * exceptionalTuple x y j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ ExceptionalCurveEquation x' y' ∧
      ∀ j, s (π j) = c * exceptionalTuple x' y' j := by
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold ExceptionalCurveEquation at hG
    rw [← hG, h]
    ring
  have hk : (-(x + 1) ^ 4 / (2 * x ^ 2)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hx1)) (mul_ne_zero h2 (pow_ne_zero _ hx))
  have hExcApplied := compose_tuple_parametrizations s σ _ c _ x y y x hs (tuple_swap_coordinate_pairs x y h2 hx hx1 hG)
  obtain ⟨k, rfl⟩ : ∃ k, σ k = i := ⟨σ.symm i, by simp⟩
  fin_cases k
  · exact ⟨σ, c, x, y, rfl, hc, hx, hy, hG, hs⟩
  · exact ⟨σ * Equiv.swap 0 1, c * x ^ 4, x⁻¹, y, by simp, mul_ne_zero hc (pow_ne_zero _ hx),
      inv_ne_zero hx, hy, curve_inv_left x y hx hG,
      compose_tuple_parametrizations s σ _ c _ x y x⁻¹ y hs (tuple_swap_first_pair x y hx)⟩
  · exact ⟨_, _, y, x, by simp [Equiv.swap_apply_of_ne_of_ne], mul_ne_zero hc hk, hy, hx,
      curve_swap x y hG, hExcApplied⟩
  · exact ⟨_, _, y⁻¹, x, by simp [Equiv.swap_apply_of_ne_of_ne],
      mul_ne_zero (mul_ne_zero hc hk) (pow_ne_zero _ hy), inv_ne_zero hy, hx,
      curve_inv_left y x hy (curve_swap x y hG),
      compose_tuple_parametrizations s _ _ _ _ y x y⁻¹ x hExcApplied (tuple_swap_first_pair y x hy)⟩

theorem descend_and_reindex_tuple {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (x y : F) (lam : K) (hx : x ≠ 0) (hy : y ≠ 0) (hl : lam ≠ 0)
    (hG : ExceptionalCurveEquation (ι x) (ι y)) (hs : ∀ j, ι (s (σ j)) = lam * exceptionalTuple (ι x) (ι y) j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ ExceptionalCurveEquation x' y' ∧
      ∀ j, s (π j) = c * exceptionalTuple x' y' j := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' := congrArg ι h
    rw [map_ofNat, map_zero] at h'
    exact two_ne_zero h'
  have hι : Function.Injective ι := ι.injective
  have hG' : ExceptionalCurveEquation x y := by
    unfold ExceptionalCurveEquation at hG ⊢
    apply hι
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
    exact hG
  have hIotaExcTuple : ∀ j, ι (exceptionalTuple x y j) = exceptionalTuple (ι x) (ι y) j := by
    intro j
    have hIotaTwo : ι 2 = 2 := map_ofNat ι 2
    fin_cases j <;> simp [exceptionalTuple, hIotaTwo]
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold ExceptionalCurveEquation at hG'
    rw [← hG', h]
    ring
  have h3 : exceptionalTuple x y 3 ≠ 0 := by
    simp [exceptionalTuple, hx1]
  have hLamEq : lam = ι (s (σ 3) / exceptionalTuple x y 3) := by
    rw [map_div₀, hs 3, hIotaExcTuple, mul_div_assoc, div_self, mul_one]
    rw [← hIotaExcTuple]
    exact (map_ne_zero ι).2 h3
  have hsF : ∀ j, s (σ j) = s (σ 3) / exceptionalTuple x y 3 * exceptionalTuple x y j := by
    intro j
    apply hι
    rw [map_mul, ← hLamEq, hIotaExcTuple, hs j]
  have hc : s (σ 3) / exceptionalTuple x y 3 ≠ 0 := by
    intro h
    apply hl
    rw [hLamEq, h, map_zero]
  exact reparametrize_with_first_index h2 s σ _ x y hx hy hc hG' hsF i

theorem avoids_order_eight_of_scaled_perm {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (s : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (c x y : F) (i : Fin 4) (hπ : π 0 = i) (hc : c ≠ 0)
    (hs : ∀ j, s (π j) = c * exceptionalTuple x y j)
    (h : ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    AvoidsOrderEight S (exceptionalTuple x y) := by
  intro v hWitness heq
  have key : (Finset.univ.sup fun j => v.valuation F (s j)) =
      v.valuation F c * Finset.univ.sup fun j => v.valuation F (exceptionalTuple x y j) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      have hj : s j = c * exceptionalTuple x y (π.symm j) := by
        rw [← hs, Equiv.apply_symm_apply]
      rw [hj, map_mul]
      exact mul_le_mul_right
        (Finset.le_sup (f := fun j => v.valuation F (exceptionalTuple x y j)) (Finset.mem_univ _)) _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j => v.valuation F (exceptionalTuple x y j))
      rw [hj, ← map_mul, ← hs]
      exact Finset.le_sup (f := fun j => v.valuation F (s j)) (Finset.mem_univ (π j))
  apply h v hWitness
  rw [← hπ, hs 0, map_mul, heq, key, mul_left_comm]

theorem neg_cubic_eq_square {F : Type} [Field F] [CharZero F] (x y : F) (hy : y ≠ 0)
    (hG : ExceptionalCurveEquation x y) :
    -x * (2 * x ^ 2 + 3 * x + 2) = ((x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y)) ^ 2 := by
  unfold ExceptionalCurveEquation at hG
  have hTwoYNe : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hTwoYNe)]
  linear_combination (-((x + 1) ^ 2 * (y - 1) ^ 2 + 2 * x * y)) * hG

theorem valuation_eq_exp_of_ne_zero {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {z : F} (hz : z ≠ 0) : ∃ k : ℤ, v.valuation F z = WithZero.exp k :=
  ⟨WithZero.log (v.valuation F z), (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hz)).symm⟩

theorem curve_valuation_parity_and_order {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hG : ExceptionalCurveEquation x y) (h2 : v.valuation F 2 = 1) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0) :
    (v.valuation F x < 1 → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (-(2 * m : ℤ)) ∧
      v.valuation F (exceptionalTuple x y 0) =
        WithZero.exp (-(8 * m : ℤ)) * Finset.univ.sup fun j => v.valuation F (exceptionalTuple x y j)) ∧
    (1 < v.valuation F x → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (2 * m : ℤ)) ∧
    (v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1 → ∃ m : ℕ, 0 < m ∧
      v.valuation F (2 * x ^ 2 + 3 * x + 2) = WithZero.exp (-(2 * m : ℤ))) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have hV3 : v.valuation F 3 ≤ 1 := by
    have h3 : (3 : F) = 1 + 2 := by norm_num
    rw [h3]
    exact Valuation.map_add_le _ (by rw [map_one]) h2.le
  have hsq := neg_cubic_eq_square x y hy hG
  have hs0 : (x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y) ≠ 0 := by
    intro h
    have h0 : -x * (2 * x ^ 2 + 3 * x + 2) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hx) hg
    rw [hsq, h] at h0
    exact h0 (by ring)
  obtain ⟨expX, hkx⟩ := valuation_eq_exp_of_ne_zero v hx
  obtain ⟨expG, hgValExp⟩ := valuation_eq_exp_of_ne_zero v hg
  obtain ⟨expS, hsValExp⟩ := valuation_eq_exp_of_ne_zero v hs0
  have hsum : expX + expG = 2 * expS := by
    have h := congrArg (v.valuation F) hsq
    rw [map_pow, Valuation.map_mul, Valuation.map_neg, hkx, hgValExp, hsValExp, ← WithZero.exp_add,
      ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    simpa [nsmul_eq_mul] using h
  have hThreeXValLe : v.valuation F (3 * x) ≤ WithZero.exp expX := by
    rw [Valuation.map_mul, hkx]
    exact mul_le_of_le_one_left' hV3
  have hx2 : v.valuation F (2 * x ^ 2) = WithZero.exp (2 * expX) := by
    rw [Valuation.map_mul, map_pow, h2, one_mul, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  have hA : expX < 0 → expG = 0 := by
    intro hk
    have hlt : v.valuation F (2 * x ^ 2 + 3 * x) < v.valuation F 2 := by
      rw [h2]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [hx2, e0, WithZero.exp_lt_exp]; omega
      · exact lt_of_le_of_lt hThreeXValLe (by rw [e0, WithZero.exp_lt_exp]; exact hk)
    have hValAddEq := Valuation.map_add_eq_of_lt_right _ hlt
    rw [h2, hgValExp, e0, WithZero.exp_inj] at hValAddEq
    exact hValAddEq
  have hB : 0 < expX → expG = 2 * expX := by
    intro hk
    have hlt : v.valuation F (3 * x + 2) < v.valuation F (2 * x ^ 2) := by
      rw [hx2]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact lt_of_le_of_lt hThreeXValLe (by rw [WithZero.exp_lt_exp]; omega)
      · rw [h2, e0, WithZero.exp_lt_exp]; omega
    have hValAddEq := Valuation.map_add_eq_of_lt_left _ hlt
    rw [← add_assoc, hgValExp, hx2, WithZero.exp_inj] at hValAddEq
    exact hValAddEq
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun hlt => ?_⟩
  · have hk : expX < 0 := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hA hk
    refine ⟨(-expS).toNat, by omega, ?_, ?_⟩
    · rw [hkx, WithZero.exp_inj]; omega
    have hx1 : v.valuation F     (x + 1) = 1 := by
      rw [Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]
    have hValCurveEq := congrArg (v.valuation F) (show (x + 1) ^ 2 * (y + 1) ^ 2 = 2 * x * y from hG)
    rw [Valuation.map_mul, map_pow, map_pow, hx1, one_pow, one_mul, Valuation.map_mul,
      Valuation.map_mul, h2,     one_mul] at hValCurveEq
    obtain ⟨expY, hyValExp⟩ := valuation_eq_exp_of_ne_zero v hy
    have hy1 : v.valuation F     y = 1 := by
      rcases lt_trichotomy expY 0 with h | h | h
      · have hy' : v.valuation   F y < v.valuation F 1 := by
          rw [hyValExp, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ hy', map_one, one_pow, hkx, hyValExp,
          ← WithZero.exp_add,    e0, WithZero.exp_inj] at hValCurveEq
        omega
      · rw [hyValExp, h]; rfl
      · have hy' : v.valuation   F 1 < v.valuation F y := by
          rw [hyValExp, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ hy', hkx, hyValExp, ← WithZero.exp_add,
          ← WithZero.exp_nsmul,  WithZero.exp_inj, nsmul_eq_mul] at hValCurveEq
        push_cast at hValCurveEq
        omega
    have hExcZeroVal : v.valuation F (exceptionalTuple x y 0) = WithZero.exp (4 * expX) := by
      simp only [exceptionalTuple, Matrix.cons_val_zero]
      rw [Valuation.map_mul,     Valuation.map_mul, map_pow, map_pow, h2, hy1, hkx, one_pow,
        one_mul, mul_one, ←      WithZero.exp_nsmul, nsmul_eq_mul]
      norm_num
    have hv1 : v.valuation F     (exceptionalTuple x y 1) = 1 := by
      simp [exceptionalTuple, h2, hy1]
    have hExcTwoVal : v.valuation F (exceptionalTuple x y 2) = 1 := by
      simp [exceptionalTuple, hy1, hx1]
    have hExcThreeVal : v.valuation F (exceptionalTuple x y 3) = 1 := by
      simp [exceptionalTuple, hx1]
    have hsup : (Finset.univ.sup fun j => v.valuation F (exceptionalTuple x y j)) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) (hv1.symm.le.trans
        (Finset.le_sup (f :=     fun j => v.valuation F (exceptionalTuple x y j)) (Finset.mem_univ 1)))
      fin_cases j
      · simp only [Fin.zero_eta, hExcZeroVal, e0, WithZero.exp_le_exp]; omega
      · exact (show v.valuation  F (exceptionalTuple x y 1) ≤ 1 from hv1.le)
      · exact (show v.valuation  F (exceptionalTuple x y 2) ≤ 1 from hExcTwoVal.le)
      · exact (show v.valuation  F (exceptionalTuple x y 3) ≤ 1 from hExcThreeVal.le)
    rw [hsup, mul_one, hExcZeroVal,  WithZero.exp_inj]
    omega
  · have hk : 0 < expX := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hB hk
    refine ⟨(expX / 2).toNat, by omega, ?_⟩
    rw [hkx, WithZero.exp_inj];  omega
  · have hk : expG < 0 := by rw [hgValExp, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hx0 : expX = 0 := by
      rcases lt_trichotomy expX 0 with h | h | h
      · have := hA h; omega
      · exact h
      · have := hB h; omega
    refine ⟨(-expS).toNat, by omega, ?_⟩
    rw [hgValExp, WithZero.exp_inj]; omega

theorem log_norm_le_pos_log_inv {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) (k : ℕ) (hx : x ≠ 0) (h : v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have hWitness : WithZero.exp (k : ℤ) ≤ v.valuation F x⁻¹ := by
    rw [map_inv₀]
    have h1 : WithZero.exp (k : ℤ) = (WithZero.exp (-(k : ℤ)))⁻¹ := by
      rw [WithZero.exp_neg, inv_inv]
    rw [h1]
    have hNonzero : WithZero.exp (-(k : ℤ)) ≠ 0 := WithZero.exp_ne_zero
    exact (inv_le_inv₀ (zero_lt_iff.mpr hNonzero) (zero_lt_iff.mpr h0)).mpr h
  have hN : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hPlaceInvEq : FinitePlace.mk v x⁻¹ =
      (WithZeroMulInt.toNNReal hN.ne_zero (v.valuation F x⁻¹) : ℝ) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone hWitness
  have hToNNRealExp : WithZeroMulInt.toNNReal hN.ne_zero (WithZero.exp (k : ℤ)) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ k := by
    rw [WithZeroMulInt.toNNReal_neg_apply hN.ne_zero (x := WithZero.exp (k : ℤ))
      (by exact WithZero.coe_ne_zero)]
    exact zpow_natCast _ k
  rw [hToNNRealExp] at hmono
  have hle : ((Ideal.absNorm v.asIdeal : ℝ)) ^ k ≤ FinitePlace.mk v x⁻¹ := by
    rw [hPlaceInvEq]; exact_mod_cast hmono
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    have : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hN
    linarith
  calc (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      = Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := by rw [Real.log_pow]
    _ ≤ Real.log (FinitePlace.mk v x⁻¹) := Real.log_le_log (pow_pos hpos k) hle
    _ ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
        rw [Real.posLog_apply]; exact le_max_right _ _

theorem mul_count_le_log_height {F : Type} [Field F] [NumberField F] (x : F) (k : ℕ)
    (P : HeightOneSpectrum (𝓞 F) → Prop) (hx : x ≠ 0)
    (hP : ∀ v, P v → v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * primeLogNormSum P ≤ logHeight₁ x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using zero_le_logHeight₁ x
  set g : FinitePlace F → ℝ := fun w => Real.posLog (w x⁻¹) with hgDef2
  set f : FinitePlace F → ℝ := fun w =>
    if P w.maximalIdeal then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hfDef
  have hfg : ∀ w, (k : ℝ) * f w ≤ g w := by
    intro w
    simp only [hfDef, hgDef2]
    split_ifs with hp
    · have := log_norm_le_pos_log_inv w.maximalIdeal x k hx (hP _ hp)
      rwa [FinitePlace.mk_maximalIdeal] at this
    · simp [Real.posLog_nonneg]
  have hfPos : ∀ w, f w ≠ 0 → 0 < f w := by
    intro w hw
    simp only [hfDef] at hw ⊢
    split_ifs at hw ⊢ with hp
    · apply Real.log_pos
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    · exact absurd rfl hw
  have hgs : (Function.support g).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    apply hw
    simp only [hgDef2]
    rw [h1, Real.posLog_one]
  have hSupportFinite : (Function.support fun w => (k : ℝ) * f w).Finite := by
    refine hgs.subset ?_
    intro w hw
    simp only [Function.mem_support] at hw ⊢
    have h1 : 0 < f w := hfPos w (right_ne_zero_of_mul hw)
    have h2 := hfg w
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h3 : 0 < (k : ℝ) * f w := mul_pos hk' h1
    intro h0
    linarith
  have hHeightEq : primeLogNormSum P = ∑ᶠ w, f w := by
    unfold primeLogNormSum
    simp_rw [finsum_eq_if]
    exact (finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))).symm
  have hInfSumNonneg : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  calc (k : ℝ) * primeLogNormSum P = ∑ᶠ w, (k : ℝ) * f w := by rw [hHeightEq, mul_finsum]
    _ ≤ ∑ᶠ w, g w := finsum_le_finsum hSupportFinite hgs hfg
    _ ≤ logHeight₁ x⁻¹ := by
        rw [NumberField.logHeight₁_eq]
        linarith
    _ = logHeight₁ x := logHeight₁_inv x

theorem quadratic_log_height_bound (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, ∀ x : F, logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + C := by
  refine ⟨2 * ((totalWeight F : ℝ) * Real.log 2) + 2 * logHeight₁ (2 : F) + logHeight₁ (3 : F),
    fun x => ?_⟩
  have e : (2 : F) * x ^ 2 + 3 * x + 2 = x * (2 * x + 3) + 2 := by ring
  rw [e]
  have h1 := logHeight₁_add_le (x * (2 * x + 3)) (2 : F)
  have h2 := logHeight₁_mul_le x (2 * x + 3)
  have h3 := logHeight₁_add_le (2 * x) (3 : F)
  have h4 := logHeight₁_mul_le (2 : F) x
  linarith

theorem count_mono_of_finite2 {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : {v | Q v}.Finite) (h : ∀ v, P v → Q v) :
    primeLogNormSum P ≤ primeLogNormSum Q := by
  have hP : {v | P v}.Finite := hQ.subset fun v hWitness => h v hWitness
  have hd : Disjoint {v | P v} ({v | Q v} \ {v | P v}) := Set.disjoint_sdiff_right
  have hu : {v | P v} ∪ ({v | Q v} \ {v | P v}) = {v | Q v} :=
    Set.union_sdiff_cancel fun v hWitness => h v hWitness
  have e := finsum_mem_union
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hd hP
    (hQ.subset Set.sdiff_subset)
  rw [hu] at e
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | Q v} \ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith

theorem count_union_le2 {F : Type} [Field F] [NumberField F] (P Q : HeightOneSpectrum (𝓞 F) → Prop)
    (hP : {v | P v}.Finite) (hQ : {v | Q v}.Finite) :
    primeLogNormSum (fun v => P v ∨ Q v) ≤ primeLogNormSum P + primeLogNormSum Q := by
  have e := finsum_mem_union_inter
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hP hQ
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | P v} ∩ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v} ∪ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith

theorem finite_nonunit_valuations2 {F : Type} [Field F] [NumberField F] (x : F) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v hWitness
  have h0 : 0 < v.valuation F x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rcases lt_or_gt_of_ne hWitness with h | h
  · right
    show 1 < v.valuation F x⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ h0).2 h
  · exact Or.inl h

theorem cubic_count_le_seven_fourths_height (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) :
    ∃ C : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → ExceptionalCurveEquation x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 → AvoidsOrderEight S (exceptionalTuple x y) →
      primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + C := by
  obtain ⟨C1, hC1Bound⟩ := quadratic_log_height_bound F
  obtain ⟨A, hA⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1) := ⟨_, fun v => Iff.rfl⟩
  have hAFinite : {v | A v}.Finite :=
    (hS.union (finite_nonunit_valuations2 (2 : F) two_ne_zero)).subset fun v hWitness => (hA v).1 hWitness
  refine ⟨primeLogNormSum A + C1 / 2, ?_⟩
  intro x y hx hy hG hg hMulLe33
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v hWitness => by
    rw [hA, not_or, not_not] at hWitness; exact hWitness
  obtain ⟨Z, hDataZ⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨zeroSet, hBoundedSet⟩ : ∃ zeroSet : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, zeroSet v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have hZVal : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v hWitness
    obtain ⟨hPlaceLe3, hlt⟩ := (hDataZ v).1 hWitness
    obtain ⟨hOff6, h2⟩ := hoff v hPlaceLe3
    obtain ⟨m, hm, hxm, hValLe⟩ := (curve_valuation_parity_and_order v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at hValLe
      exact hMulLe33 v hOff6 hValLe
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
  have hI := hC1Bound x
  have hxf := finite_nonunit_valuations2 x hx
  have hZFinite : {v | Z v}.Finite := hxf.subset fun v hWitness => ne_of_lt ((hDataZ v).1 hWitness).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v hWitness => ne_of_gt ((hPl v).1 hWitness).2
  have hGf : {v | zeroSet v}.Finite :=
    (finite_nonunit_valuations2 _ hg).subset fun v hWitness => ne_of_lt ((hBoundedSet v).1 hWitness).2
  have hPlFinite : {v | Pl v ∨ zeroSet v}.Finite := (hPf.union hGf).subset fun v hWitness => hWitness
  have hZPlFinite : {v | Z v ∨ (Pl v ∨ zeroSet v)}.Finite := (hZFinite.union hPlFinite).subset fun v hWitness => hWitness
  have hAllFinite : {v | A v ∨ (Z v ∨ (Pl v ∨ zeroSet v))}.Finite := (hAFinite.union hZPlFinite).subset fun v hWitness => hWitness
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
      · exact Or.inl ((hDataZ v).2 ⟨hPlaceLe3, hx1⟩)
      · refine Or.inr (Or.inr ((hBoundedSet v).2 ⟨hPlaceLe3, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := count_mono_of_finite2 _ _ hAllFinite hcov
  have h2 := count_union_le2 A _ hAFinite hZPlFinite
  have h3 := count_union_le2 Z _ hZFinite hPlFinite
  have h4 := count_union_le2 Pl zeroSet hPf hGf
  push_cast at hZCount hPlCount hBoundedCount
  linarith

def curveCubic : Polynomial ℤ :=
  Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
    + Polynomial.C 2 * Polynomial.X + Polynomial.C 0

theorem curve_cubic_map_rat : curveCubic.map (Int.castRingHom ℚ) =
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
      + Polynomial.C 2 * Polynomial.X + Polynomial.C 0 := by
  simp [curveCubic, Polynomial.C_ofNat]

theorem curve_cubic_nat_degree : (curveCubic.map (Int.castRingHom ℚ)).natDegree = 3 := by
  rw [curve_cubic_map_rat]
  exact Polynomial.natDegree_cubic (by norm_num)

theorem curve_cubic_separable : (curveCubic.map (Int.castRingHom ℚ)).Separable := by
  rw [curve_cubic_map_rat]
  refine ⟨Polynomial.C (-9 / 7) * Polynomial.X + Polynomial.C (-18 / 7),
    Polynomial.C (3 / 7) * Polynomial.X ^ 2 + Polynomial.C (15 / 14) * Polynomial.X
      + Polynomial.C (1 / 2), ?_⟩
  apply Polynomial.funext
  intro r
  simp
  ring

theorem curve_cubic_coeff_bound : ∀ i, |curveCubic.coeff i| ≤ ((3 : ℕ) : ℤ) := by
  intro i
  simp only [curveCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> (try omega) <;> norm_num

theorem curve_cubic_aeval {F : Type} [Field F] [CharZero F] (x : F) :
    Polynomial.aeval x (curveCubic.map (Int.castRingHom ℚ)) = x * (2 * x ^ 2 + 3 * x + 2) := by
  rw [curve_cubic_map_rat]
  simp
  ring

theorem parameter_height_bounded (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : LinearDiscriminantPolynomialBound A) (F : Type) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    ∃ B : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → ExceptionalCurveEquation x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 →
      AvoidsOrderEight S (exceptionalTuple x y) → logHeight₁ x ≤ B := by
  obtain ⟨C, hC⟩ := cubic_count_le_seven_fourths_height F S hS
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨36 / 5 * (C + (finrank ℚ F : ℝ) *
    ((A curveCubic.natDegree 3 (finrank ℚ F) 8 : ℝ) * (1 + Real.log |(discr F : ℝ)|))),
    fun x y hx hy hG hg hO => ?_⟩
  have h1 := hC x y hx hy hG hg hO
  have hNonzero : Polynomial.aeval x (curveCubic.map (Int.castRingHom ℚ)) ≠ 0 := by
    rw [curve_cubic_aeval]
    exact mul_ne_zero hx hg
  have h2 := hA curveCubic curve_cubic_separable 3 (finrank ℚ F) 8 curve_cubic_coeff_bound F rfl x hNonzero
  rw [curve_cubic_nat_degree, curve_cubic_aeval] at h2
  unfold ht at h2
  have key := mul_le_mul_of_nonneg_right h2 hFinrankPos.le
  rw [mul_assoc, div_mul_cancel₀ _ hFinrankPos.ne', add_mul, div_mul_cancel₀ _ hFinrankPos.ne'] at key
  have hc : ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 := by norm_num
  rw [hc] at key
  linarith

theorem finite_curve_fiber {K : Type} [Field K] [CharZero K] (x : K) :
    {y : K | ExceptionalCurveEquation x y}.Finite := by
  let q : Polynomial K := Polynomial.C ((x + 1) ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (x + 1) ^ 2 - 2 * x) * Polynomial.X + Polynomial.C ((x + 1) ^ 2)
  have hQEval13 : ∀ y, q.eval y = (x + 1) ^ 2 * (y + 1) ^ 2 - 2 * x * y := by
    intro y
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hq : q ≠ 0 := by
    intro h0
    have e0 := hQEval13 0
    have e1 := hQEval13 1
    rw [h0, Polynomial.eval_zero] at e0 e1
    have hx2 : (x + 1) ^ 2 = 0 := by linear_combination -e0
    have hx1 : x + 1 = 0 := by simpa using hx2
    have hx : x = -1 := by linear_combination hx1
    subst hx
    norm_num at e1
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq, ExceptionalCurveEquation] at hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, hQEval13]
  linear_combination hy

theorem finite_quadratic_factor_roots {K : Type} [Field K] [CharZero K] :
    {x : K | 2 * x ^ 2 + 3 * x + 2 = 0}.Finite := by
  let q : Polynomial K := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X
    + Polynomial.C 2
  have hQEval13 : ∀ x, q.eval x = 2 * x ^ 2 + 3 * x + 2 := by
    intro x
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  have hq : q ≠ 0 := by
    intro h0
    have e0 := hQEval13 0
    rw [h0, Polynomial.eval_zero] at e0
    norm_num at e0
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, hQEval13]
  exact hx


theorem finite_order_restricted_pairs (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : LinearDiscriminantPolynomialBound A) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {p : F × F | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ExceptionalCurveEquation p.1 p.2 ∧ AvoidsOrderEight S (exceptionalTuple p.1 p.2)}.Finite := by
  obtain ⟨B, hB⟩ := parameter_height_bounded A hA F S hS
  have hX : {x : F | logHeight₁ x ≤ B ∨ 2 * x ^ 2 + 3 * x + 2 = 0}.Finite :=
    ((NumberField.finite_setOfPred_logHeight₁_le F B).union finite_quadratic_factor_roots).subset
      fun x hx => hx
  refine (hX.biUnion fun x _ => (Set.finite_singleton x).prod (finite_curve_fiber x)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hO⟩
  refine Set.mem_biUnion (x := x) ?_ (Set.mk_mem_prod rfl hG)
  by_cases hg : 2 * x ^ 2 + 3 * x + 2 = 0
  · exact Or.inr hg
  · exact Or.inl (hB x y hx hy hG hg hO)

theorem finite_normalized_tuples_over_ext {F K : Type} [Field F] [Field K] (ι : F →+* K) (T : Set (K × K))
    (hT : T.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧
      ∀ j, ι (s (σ j)) = lam * exceptionalTuple X Y j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ T).Finite := Set.finite_univ.prod hT
  refine Set.Finite.of_finite_image (f := fun (s : Fin 4 → F) (k : Fin 4) => ι (s k))
    ((hfin.image (fun q : Equiv.Perm (Fin 4) × (K × K) => fun k =>
      (exceptionalTuple q.2.1 q.2.2 (q.1.symm 0))⁻¹ * exceptionalTuple q.2.1 q.2.2 (q.1.symm k))).subset ?_) ?_
  · rintro _ ⟨s, ⟨h0, σ, X, Y, lam, hXY, hs⟩, rfl⟩
    refine ⟨(σ, (X, Y)), ⟨Set.mem_univ _, hXY⟩, ?_⟩
    have hPermZero := hs (σ.symm 0)
    rw [Equiv.apply_symm_apply, h0, map_one] at hPermZero
    have hl : lam = (exceptionalTuple X Y (σ.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left hPermZero.symm
    funext k
    have hk := hs (σ.symm k)
    rw [Equiv.apply_symm_apply] at hk
    simp only [hk, hl]
  · intro a _ b _ hab
    funext k
    exact ι.injective (congrFun hab k)

theorem finite_normalized_tuples {F : Type} [Field F] (G : Set (F × F)) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧
      ∀ j, s (π j) = c * exceptionalTuple p.1 p.2 j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ G).Finite := Set.finite_univ.prod hG
  refine (hfin.image (fun q : Equiv.Perm (Fin 4) × (F × F) => fun k =>
      (exceptionalTuple q.2.1 q.2.2 (q.1.symm 0))⁻¹ * exceptionalTuple q.2.1 q.2.2 (q.1.symm k))).subset ?_
  rintro s ⟨h0, π, c, p, hp, hs⟩
  refine ⟨(π, p), ⟨Set.mem_univ _, hp⟩, ?_⟩
  have hPermZero := hs (π.symm 0)
  rw [Equiv.apply_symm_apply, h0] at hPermZero
  have hc : c = (exceptionalTuple p.1 p.2 (π.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left hPermZero.symm
  funext k
  have hk := hs (π.symm k)
  rw [Equiv.apply_symm_apply] at hk
  simp only [hk, hc]

theorem finite_normalized_tuples_of_cases {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (T : Set (K × K))
    (G : Set (F × F)) (hT : T.Finite) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ (∀ j, s j ≠ 0) ∧
      ((∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧ ∀ j, ι (s (σ j)) = lam * exceptionalTuple X Y j) ∨
        ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧ ∀ j, s (π j) = c * exceptionalTuple p.1 p.2 j)}.Finite := by
  refine ((finite_normalized_tuples_over_ext ι T hT).union (finite_normalized_tuples G hG)).subset ?_
  rintro s ⟨h0, -, h | h⟩
  · exact Or.inl ⟨h0, h⟩
  · exact Or.inr ⟨h0, h⟩

end exceptional_quadruple_finiteness

theorem exceptional_quadruple_finiteness : ExceptionalFinitenessOfDiscriminant := by
  intro A hA F _ _ S i hS
  refine (exceptional_quadruple_finiteness.finite_normalized_tuples_of_cases (algebraMap F (AlgebraicClosure F)) _ _
    (exceptional_quadruple_finiteness.finite_exceptional_parameter_pairs (AlgebraicClosure F))
    (exceptional_quadruple_finiteness.finite_order_restricted_pairs A hA F S hS)).subset ?_
  rintro s ⟨h0, hP, hY, hloc⟩
  have hNonzero : ∀ j, algebraMap F (AlgebraicClosure F) (s j) ≠ 0 := fun j =>
    (map_ne_zero _).2 (hP.2.1 j)
  obtain ⟨σ, X, Y, lam, hX, hY2, hl, hG, hs⟩ := exceptional_quadruple_finiteness.exists_exceptional_parametrization _ _ hNonzero hY
  refine ⟨h0, hP.2.1, ?_⟩
  have hF : ∀ j, lam * exceptional_quadruple_finiteness.exceptionalTuple X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)) :=
    fun j => ⟨s (σ j), hs j⟩
  rcases exceptional_quadruple_finiteness.parameter_in_range_or_lw_zero _ X Y lam hX hY2 hl hG hF with hW | hL
  · obtain ⟨hx, hy⟩ := exceptional_quadruple_finiteness.parameters_descend_or_eighth_roots _ X Y lam hX hY2 hl hG hF hW
    by_cases hE : X ^ 8 = 1 ∨ Y ^ 8 = 1
    · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, hY2, hG, Or.inr hE⟩, hs⟩
    · rw [not_or] at hE
      obtain ⟨x, rfl⟩ := hx.resolve_right hE.1
      obtain ⟨y, rfl⟩ := hy.resolve_right hE.2
      obtain ⟨π, c, x', y', hπ, hc, hx', hy', hg, hs'⟩ := exceptional_quadruple_finiteness.descend_and_reindex_tuple _ s σ x y lam
        (by rintro rfl; exact hX (map_zero _)) (by rintro rfl; exact hY2 (map_zero _)) hl hG hs i
      exact Or.inr ⟨π, c, (x', y'),
        ⟨hx', hy', hg, exceptional_quadruple_finiteness.avoids_order_eight_of_scaled_perm S s π c x' y' i hπ hc hs' hloc⟩, hs'⟩
  · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, hY2, hG, Or.inl hL⟩, hs⟩

end ArithmeticCore.DiophantineExamples.Field
