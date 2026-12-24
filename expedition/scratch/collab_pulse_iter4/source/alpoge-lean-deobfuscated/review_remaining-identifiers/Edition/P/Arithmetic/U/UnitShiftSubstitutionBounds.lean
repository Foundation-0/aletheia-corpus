/- Reading edition
Defines normalized Witt products and their homogenized substitutions, proves coefficient
and weight bounds, and combines evaluation identities to derive the unit shift reduction.
-/

import P.Arithmetic.W.WittReductionFramework
import P.Arithmetic.C.ChartUpperTailsAndWittSubstitution

section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3.UnitShift
open MvPolynomial WittAuxiliary ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.AuxVar.WittPowerSubstitution

variable (p : ℕ) [Fact p.Prime]

abbrev UnitShiftVar (s m : ℕ) := Option (Fin s) × Fin m

def unitShiftWeight {s m : ℕ} (v : UnitShiftVar s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def homogenizingWeight {s m : ℕ} (v : UnitShiftVar s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def normalizedWittProduct {A : Type} [CommRing A] {s m : ℕ} (y : UnitShiftVar s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  wittVectorOfFiniteTail p 1 (fun j => y (none, j)) ^ n * wittVectorOfFiniteTail p 1 (fun j => y (some i, j))

def normalizedPowerSubstitution (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (UnitShiftVar s m) R :=
  (normalizedWittProduct p (X : UnitShiftVar s m → MvPolynomial (UnitShiftVar s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def unitShiftHomogenizingFactor (R : Type) [CommRing R] {s m : ℕ} : UnitShiftVar s m → MvPolynomial (WittReductionVar s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def scaledWittCoordinates {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : UnitShiftVar s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def unitShiftPolynomial (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : ChartPolynomial R s m) :
    MvPolynomial (WittReductionVar s m) R :=
  ∑ b ∈ (aeval (normalizedPowerSubstitution p R e) q).support, C ((aeval (normalizedPowerSubstitution p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (homogenizingWeight p) b) * ∏ v ∈ b.support,
        unitShiftHomogenizingFactor p R v ^ b v

theorem witt_of_coords_coeff_zero {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (wittVectorOfFiniteTail p x₀ y).coeff 0 = x₀ := by
  simp [wittVectorOfFiniteTail]

theorem witt_of_coords_coeff_succ {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (wittVectorOfFiniteTail p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [wittVectorOfFiniteTail, h]

theorem witt_pow_coeff_zero3 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem map_normalized_witt_product {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : UnitShiftVar s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (normalizedWittProduct p y n i) =
        normalizedWittProduct p (fun v => g (y v)) n i := by
  simp [normalizedWittProduct, map_wittOfCoords]

theorem unit_witt_variables_filtered {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    WittFilteredShifted (weightFiltration5 (R := R) (unitShiftWeight p (s := s) (m := m))) 0 m
      (wittVectorOfFiniteTail p (A := MvPolynomial (UnitShiftVar s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [wittVectorOfFiniteTail] using (weightFiltration5 (R := R) (unitShiftWeight p (s := s) (m := m))).one
  · simp only [wittVectorOfFiniteTail, WittVector.coeff_mk]
    split_ifs with h
    · refine weighted_filtration_monotone _ (le_of_eq ?_)
          (variable_mem_weight_bound (R := R) (unitShiftWeight p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [unitShiftWeight]
      push_cast
      ring
    · exact zero_mem _

theorem normalized_power_substitution_mem {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (UnitShiftVar s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : normalizedPowerSubstitution p R e v ∈ admissible2 (unitShiftWeight p) (chartVariableWeight p v : ℤ) := by
  have hm := weighted_filtration_monotone (R := R) (unitShiftWeight p (s := s) (m := m))
  have h : WittFilteredShifted (weightFiltration5 (R := R) (unitShiftWeight p (s := s) (m := m))) 0 m
      (normalizedWittProduct p (X : UnitShiftVar s m → MvPolynomial (UnitShiftVar s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold normalizedWittProduct
    simpa only [add_zero] using
      WittFilteredShifted.mul hm (WittFilteredShifted.pow hm (unit_witt_variables_filtered p none) _) (unit_witt_variables_filtered p (some v.1))
  have hIndexLt := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [chartVariableWeight]
  push_cast
  ring

theorem normalized_substitution_weight_bound (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : ChartPolynomial R s m) (hq : WeightedDegreeAtMost (chartVariableWeight p) W q) :
        WeightedDegreeAtMost (unitShiftWeight p) W (aeval (normalizedPowerSubstitution p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (UnitShiftVar s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (UnitShiftVar s m) R)).injective p
    rw [← mem_iff_weighted_degree_le] at hq ⊢
    exact aeval_mem_weight_bound _ _ _ (fun v => normalized_power_substitution_mem p e v) hq

theorem homogenizing_weight_le_shift_weight {s m : ℕ} (b : UnitShiftVar s m →₀ ℕ) :
    Finsupp.weight (homogenizingWeight p) b ≤ Finsupp.weight (unitShiftWeight p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, homogenizingWeight, unitShiftWeight]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem coeff_mul_mem_of_mem_map_range {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem normalized_substitution_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : ChartPolynomial R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : UnitShiftVar s m →₀ ℕ) :
    (aeval (normalizedPowerSubstitution p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      normalizedPowerSubstitution p R e v ∈ (MvPolynomial.map (σ := UnitShiftVar s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨normalizedPowerSubstitution p K e v, by
      unfold normalizedPowerSubstitution
      rw [← WittVector.map_coeff, map_normalized_witt_product]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hProdMemMapRange : (c.prod fun v k => normalizedPowerSubstitution p R e v ^ k) ∈
      (MvPolynomial.map (σ := UnitShiftVar s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, normalizedPowerSubstitution p R e v ^ c v) ∈ _)
  exact coeff_mul_mem_of_mem_map_range V (hq c) hProdMemMapRange b

theorem homogenizing_factor_weight_bound {R : Type} [CommRing R] {s m : ℕ} (v : UnitShiftVar s m) :
    unitShiftHomogenizingFactor p R v ∈ admissible2 (wittReductionWeight p) ((2 * homogenizingWeight p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine weighted_filtration_monotone _ (Nat.cast_le.2 ?_)
        (variable_mem_weight_bound (R := R) (wittReductionWeight p) (Sum.inl (none, j.succ)))
    simp only [wittReductionWeight, homogenizingWeight, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (weightFiltration5 (R := R) (wittReductionWeight p (s := s) (m := m))).mul
      (pow_mem_filtration2 (weightFiltration5 (R := R) (wittReductionWeight p (s := s) (m := m)))
        (variable_mem_weight_bound (R := R) (wittReductionWeight p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (variable_mem_weight_bound (R := R) (wittReductionWeight p) (Sum.inl (some i, j.succ)))
    refine weighted_filtration_monotone _ (le_of_eq ?_) h
    simp only [wittReductionWeight, homogenizingWeight, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem unit_shift_polynomial_weight_bound (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : ChartPolynomial R s m) (hq : WeightedDegreeAtMost (chartVariableWeight p) W q) :
        WeightedDegreeAtMost (wittReductionWeight p) (2 * W) (unitShiftPolynomial p R W e q) := by
  classical
  have hq'' := normalized_substitution_weight_bound p K e q hq
  rw [← mem_iff_weighted_degree_le]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (homogenizingWeight p) b ≤ W := (homogenizing_weight_le_shift_weight p b).trans (hq'' b hb)
  have hG := prod_pow_mem_weight_bound (fun v => 2 * homogenizingWeight p v) (wittReductionWeight p) (unitShiftHomogenizingFactor p R)
      (homogenizing_factor_weight_bound p) b
  rw [Finsupp.prod] at hG
  have h := (weightFiltration5 (wittReductionWeight p)).mul ((weightFiltration5 (wittReductionWeight p)).mul
    (constant_mem_weight_bound_zero (wittReductionWeight p) ((aeval (normalizedPowerSubstitution p R e) q).coeff b))
    (pow_mem_filtration2 (weightFiltration5 (wittReductionWeight p))
        (variable_mem_weight_bound (R := R) (wittReductionWeight p) (Sum.inl (none, 0) : WittReductionVar s m))
      (W - Finsupp.weight (homogenizingWeight p) b))) hG
  refine weighted_filtration_monotone (wittReductionWeight p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * homogenizingWeight p v) b = 2 * Finsupp.weight (homogenizingWeight p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : wittReductionWeight p (Sum.inl (none, 0) : WittReductionVar s m) = 1 := by simp [wittReductionWeight]
  have hWeightCastLe : (Finsupp.weight (homogenizingWeight p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem unit_shift_polynomial_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : ChartPolynomial R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : WittReductionVar s m →₀ ℕ) :
    (unitShiftPolynomial p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : WittReductionVar s m,
      (X v : MvPolynomial (WittReductionVar s m) R) ∈
          (MvPolynomial.map (σ := WittReductionVar s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : UnitShiftVar s m,
      unitShiftHomogenizingFactor p R v ∈ (MvPolynomial.map (σ := WittReductionVar s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [unitShiftHomogenizingFactor]
      exact hX _
    · simp only [unitShiftHomogenizingFactor]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [unitShiftPolynomial, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact coeff_mul_mem_of_mem_map_range V (normalized_substitution_coeff_mem p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem eval_normalized_power_substitution {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : ChartPolynomial R s m)
    (f : R →+* A) (y : UnitShiftVar s m → A) :
    eval₂ f y (aeval (normalizedPowerSubstitution p R e) q) =
      eval₂ f (fun v => (normalizedWittProduct p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (UnitShiftVar s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (normalizedPowerSubstitution p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, normalizedPowerSubstitution]
  rw [← WittVector.map_coeff, map_normalized_witt_product]
  simp

theorem normalizing_factor_eq_shift_mul_inv {A : Type} [CommRing A] {x₀ x' u₀ uPrime a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * uPrime = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * uPrime) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem normalized_product_coeff_eq {A : Type} [CommRing A] [CharP A p] (hPrime31 : TruncatedWittNormalization p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (normalizedWittProduct p (scaledWittCoordinates p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (wittVectorOfFiniteTail p 1 fun j =>
      scaledWittCoordinates p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WittAuxiliary.truncate_eq_iff_coeff]
    intro j hj
    rw [WittAuxiliary.teichmuller_mul_coeff2]
    rcases j with _ | j
    · rw [witt_of_coords_coeff_zero, pow_zero, pow_one]
      linear_combination -ha
    · rw [witt_of_coords_coeff_succ p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (wittVectorOfFiniteTail p 1 fun j => scaledWittCoordinates p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WittAuxiliary.truncate_eq_iff_coeff]
    intro j hj
    rw [WittAuxiliary.teichmuller_mul_coeff2]
    rcases j with _ | j
    · rw [witt_of_coords_coeff_zero, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [witt_of_coords_coeff_succ p _ _ (by omega : j < m)]
      rfl
  have hTruncateEq : WittVector.truncate (m + 1)
      (normalizedWittProduct p (scaledWittCoordinates p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [normalizedWittProduct, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, witt_pow_coeff_zero3, witt_pow_coeff_zero3] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      normalizing_factor_eq_shift_mul_inv (hx i) ha (ht i) h0
  rw [WittAuxiliary.truncate_eq_iff_coeff.1 hTruncateEq n hn, ← hc,
      ← hPrime31 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WittAuxiliary.teichmuller_mul_coeff2]

theorem eval_homogenizing_factor {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : UnitShiftVar s m) :
    wittVarEval p (m := m) u u' t (Sum.inl (none, 0)) ^ homogenizingWeight p v * scaledWittCoordinates p u u' a
        (fun i => t i * a) v =
      eval₂ f (wittVarEval p u u' t) (unitShiftHomogenizingFactor p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [unitShiftHomogenizingFactor, scaledWittCoordinates, homogenizingWeight, eval₂_X, wittVarEval, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [unitShiftHomogenizingFactor, scaledWittCoordinates, homogenizingWeight, eval₂_mul, eval₂_pow, eval₂_X, wittVarEval, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end ArithmeticCore.UniformSelection.Approximation3.UnitShift

open MvPolynomial ArithmeticCore.UniformSelection.Approximation3.UnitShift in
theorem ArithmeticCore.UniformSelection.Approximation3.prime_characteristic_approximation_property : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticCore.UniformSelection.Approximation3.ShiftReductionOfNormalization p K := by
  intro p _ K _ _ hPrime31 hNormInput R _ _ s m W V q hV hW e
  unfold ArithmeticCore.UniformSelection.Approximation3.HasWittReduction
  refine ⟨unitShiftPolynomial p R W e q, unit_shift_polynomial_coeff_mem p e q V hV, unit_shift_polynomial_weight_bound p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : ArithmeticCore.UniformSelection.Approximation3.wittVarEval p u u' t (Sum.inl (none, 0) : ArithmeticCore.UniformSelection.Approximation3.WittReductionVar s m) =
      u.coeff 0 := by
    simp [ArithmeticCore.UniformSelection.Approximation3.wittVarEval]
  have key := hNormInput R A (UnitShiftVar s m) (ArithmeticCore.UniformSelection.Approximation3.WittReductionVar s m) f.toRingHom (homogenizingWeight p) W
    (aeval (normalizedPowerSubstitution p R e) q) (scaledWittCoordinates p u u' a fun i => t i * a) (unitShiftHomogenizingFactor p R)
        (ArithmeticCore.UniformSelection.Approximation3.wittVarEval p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (homogenizing_weight_le_shift_weight p b).trans (normalized_substitution_weight_bound p K e q hW b hb))
    (eval_homogenizing_factor p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [unitShiftPolynomial]
  refine Eq.trans ?_ key
  rw [eval_normalized_power_substitution]
  congr 2
  funext v
  rw [normalized_product_coeff_eq p hPrime31 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
