import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.DerivationValuationBound

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def O : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (O v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def red (x : K) : O v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem red_of {x : K} (h : 0 ≤ v x) : red v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem int_add {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem int_mul {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem int_neg {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem red_add {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    red v (x + y) = red v x + red v y := by
  rw [red_of hx, red_of hy, red_of (int_add hx hy), ← map_add]; rfl

theorem red_mul {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    red v (x * y) = red v x * red v y := by
  rw [red_of hx, red_of hy, red_of (int_mul hx hy), ← map_mul]; rfl

theorem red_neg {x : K} (hx : 0 ≤ v x) : red v (-x) = -red v x := by
  rw [red_of hx, red_of (int_neg hx), ← map_neg]; rfl

theorem red_one : red v (1 : K) = 1 := by
  rw [red_of (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem red_eq_zero_iff {x : K} (hx : 0 ≤ v x) : red v x = 0 ↔ 1 ≤ v x := by
  rw [red_of hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem red_zero_of {x : K} (hx : 1 ≤ v x) : red v x = 0 :=
  (red_eq_zero_iff (le_trans zero_le_one hx)).2 hx

theorem red_eq_of {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    red v x = red v y := by
  have : red v (x - y) = 0 := red_zero_of h
  rw [sub_eq_add_neg, red_add hx (int_neg hy), red_neg hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def IsIntegralMatrix₈ (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem matrixReduction_mul {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) (hB : IsIntegralMatrix₈ (v := v) B) :
    (A * B).map (red v) = A.map (red v) * B.map (red v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := int_mul (hA i 0) (hB 0 j)
  have h1 := int_mul (hA i 1) (hB 1 j)
  have h2 := int_mul (hA i 2) (hB 2 j)
  rw [red_add (int_add h0 h1) h2, red_add h0 h1, red_mul (hA i 0) (hB 0 j),
    red_mul (hA i 1) (hB 1 j), red_mul (hA i 2) (hB 2 j)]

theorem isIntegralMatrix_mul₄ {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) (hB : IsIntegralMatrix₈ (v := v) B) :
    IsIntegralMatrix₈ (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact int_add (int_add (int_mul (hA i 0) (hB 0 j)) (int_mul (hA i 1) (hB 1 j)))
    (int_mul (hA i 2) (hB 2 j))

end Val

theorem mat_zero_of_cube {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
    (c : R) (hc : IsUnit c) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0)
    (h : c • Z = A * Z - Z * B) : Z = 0 := by
  obtain ⟨u, rfl⟩ := hc
  open Polynomial in
  set p : R[X] := X + C (u : R)
  set q : R[X] := C (↑u⁻¹ : R) - C (↑u⁻¹ : R) ^ 2 * X + C (↑u⁻¹ : R) ^ 3 * X ^ 2
  have hp : aeval B p = B + (u : R) • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have h1 : A * Z = Z * aeval B p := by
    rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h]; abel
  have h3 : A ^ 3 * Z = Z * aeval B (p ^ 3) := by
    rw [map_pow, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc, ← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc]
  have huv : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpq : p * q = 1 + C (↑u⁻¹ : R) ^ 3 * X ^ 3 := by
    simp only [p, q]
    linear_combination (1 - X * C (↑u⁻¹ : R) + X ^ 2 * C (↑u⁻¹ : R) ^ 2) * huv
  have hone : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [hone, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end IsogenyEstimate.M.DerivationValuationBound

namespace IsogenyEstimate.M.DerivationValuationBound

open Matrix

section Der

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem matrixReduction_add {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) (hB : IsIntegralMatrix₈ (v := v) B) :
    (A + B).map (red v) = A.map (red v) + B.map (red v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact red_add (hA i j) (hB i j)

theorem matrixReduction_sub {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) (hB : IsIntegralMatrix₈ (v := v) B) :
    (A - B).map (red v) = A.map (red v) - B.map (red v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, red_add (hA i j) (int_neg (hB i j)), red_neg (hB i j), ← sub_eq_add_neg]

theorem matrixReduction_smul {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) :
    (c • A).map (red v) = red v c • A.map (red v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact red_mul hc (hA i j)

theorem isIntegralMatrix_add₂ {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) (hB : IsIntegralMatrix₈ (v := v) B) :
    IsIntegralMatrix₈ (v := v) (A + B) := fun i j => int_add (hA i j) (hB i j)

theorem isIntegralMatrix_sub₂ {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) (hB : IsIntegralMatrix₈ (v := v) B) :
    IsIntegralMatrix₈ (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact int_add (hA i j) (int_neg (hB i j))

theorem isIntegralMatrix_smul {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix₈ (v := v) A) :
    IsIntegralMatrix₈ (v := v) (c • A) := fun i j => int_mul hc (hA i j)

variable (θ : Derivation R K K)

theorem map_mul_der (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem pi_ne_zero (hπv : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at hπv

theorem local_logarithmic_derivative (hπ : θ π = π) (hπv : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have hπ0 := pi_ne_zero hπv
  have key : ∀ m : ℕ, ∀ y : K, v y = ((m : ℤ) : WithTop ℤ) → 0 ≤ v (θ y / y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [AddValuation.map_div, hy]
      simp only [Nat.cast_zero, WithTop.coe_zero, sub_zero]
      exact le_trans zero_le_one (hO y (by rw [hy]; simp))
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
      have h1 : v (y / π) = ((m : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_div, hy, hπv, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact int_add h2 (by simp)
  have hne : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem isIntegralMatrix_of_eq (hπ : θ π = π) (hπv : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : IsIntegralMatrix₈ (v := v) A) (hB : IsIntegralMatrix₈ (v := v) B)
    (hA3 : (A.map (red v)) ^ 3 = 0) (hB3 : (B.map (red v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : IsIntegralMatrix₈ (v := v) Y := by
  have hπ0 := pi_ne_zero hπv
  have hvpow : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, hπv]; simp
  have step : ∀ k : ℕ, IsIntegralMatrix₈ (v := v) (π ^ (k + 1) • Y) → IsIntegralMatrix₈ (v := v) (π ^ k • Y) := by
    intro k hZ
    set Z := π ^ (k + 1) • Y with hZdef
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have hAZ : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, hZdef, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hZθ : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [hAZ]
      ext i j
      simp only [hZdef, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have hred : ((Z.map θ).map (red v)) = 0 := by
      ext i j; exact red_zero_of (hO _ (hZ i j))
    rw [hZθ, matrixReduction_add (isIntegralMatrix_smul hc0 hZ) (isIntegralMatrix_sub₂ (isIntegralMatrix_mul₄ hA hZ) (isIntegralMatrix_mul₄ hZ hB)),
      matrixReduction_sub (isIntegralMatrix_mul₄ hA hZ) (isIntegralMatrix_mul₄ hZ hB), matrixReduction_mul hA hZ, matrixReduction_mul hZ hB,
      matrixReduction_smul hc0 hZ] at hred
    have hu : IsUnit (red v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (red v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← red_mul hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        red_one]
    have h0 := mat_zero_of_cube (A.map (red v)) (B.map (red v)) (Z.map (red v))
      (-red v ((k + 1 : ℕ) : K)) hu.neg hA3 hB3 (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left hred).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (red_eq_zero_iff (hZ i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [hZdef, pow_succ]; ring
    rw [h2, AddValuation.map_mul, hπv] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, IsIntegralMatrix₈ (v := v) (π ^ (k + j) • Y) → IsIntegralMatrix₈ (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have ent : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, hvpow, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, IsIntegralMatrix₈ (v := v) (π ^ k • Y) := by
    simp only [IsIntegralMatrix₈]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact ent i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end Der

end IsogenyEstimate.M.DerivationValuationBound

namespace IsogenyEstimate.M.DerivationValuationBound

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def gam (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def GaugeConjugatedMatrix (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (gam v x) * BracketMatrixAtPoint x * diagonal (fun i => (gam v x i)⁻¹)) +
    diagonal (fun i => θ (gam v x i) / gam v x i)

variable {v}

theorem gam_ne {x : K} (hx : x ≠ 0) (i : Fin 3) : gam v x i ≠ 0 := by
  unfold gam; split_ifs <;> fin_cases i <;> simp [hx]

theorem conj_eq (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (Ψ B' B : Matrix (Fin 3) (Fin 3) K) (c' c : K)
    (hΨ : Ψ.map θ = c' • (B' * Ψ) - c • (Ψ * B)) :
    (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)).map θ =
      (c' • (diagonal g' * B' * diagonal (fun i => (g' i)⁻¹)) +
          diagonal (fun i => θ (g' i) / g' i)) * (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) -
        (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) *
          (c • (diagonal g * B * diagonal (fun i => (g i)⁻¹)) +
            diagonal (fun i => θ (g i) / g i)) := by
  have e : ∀ i j, θ (Ψ i j) = c' * ∑ k, B' i k * Ψ k j - c * ∑ k, Ψ i k * B k j := by
    intro i j
    have := congrFun (congrFun hΨ i) j
    simpa [Matrix.mul_apply] using this
  have hg'0 := hg' 0
  have hg'1 := hg' 1
  have hg'2 := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end IsogenyEstimate.M.DerivationValuationBound

namespace IsogenyEstimate.M.DerivationValuationBound

open Matrix

section NP

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem red_zero : red v (0 : K) = 0 := red_zero_of (by simp)

theorem red_two : red v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, red_add (by simp) (by simp), red_one]; norm_num

theorem intM_of_local_derivation (hπ : θ π = π) (hπv : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    IsIntegralMatrix₈ (v := v) (GaugeConjugatedMatrix v θ x) ∧ ((GaugeConjugatedMatrix v θ x).map (red v)) ^ 3 = 0 := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have h20 : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have hi2 : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := local_logarithmic_derivative θ hπ hπv hO hx0
  have lx1 := local_logarithmic_derivative θ hπ hπv hO hx1'
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with hmu
    have hN : GaugeConjugatedMatrix v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [GaugeConjugatedMatrix, gam, hx, BracketMatrixAtPoint, BracketMatrix, IsogenyEstimate.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, hmu] <;> field_simp <;> ring
    have hlm0 : 0 ≤ v lm := lx
    have hmu0 : 0 ≤ v mu := by rw [hmu, ← hsub]; exact lx1
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, hmu]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add hlm0 hinv
    set h := red v (lm * 2⁻¹) with hh
    have hl : red v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, red_mul h2' (int_mul hlm0 hi2), red_two]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have hlmu : red v lm = red v mu := red_eq_of hlm0 hmu0 hdiff
    have hm : red v mu = 2 * h := hlmu ▸ hl
    have hmh : red v (mu * 2⁻¹) = h := by
      rw [red_mul hmu0 hi2, hh, red_mul hlm0 hi2, hlmu]
    have e1 : red v (-(lm * 2⁻¹)) = -h := red_neg (int_mul hlm0 hi2)
    have e2 : red v (-lm) = -(2 * h) := by rw [red_neg hlm0, hl]
    have hR : (GaugeConjugatedMatrix v θ x).map (red v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, hmh, e1, e2, red_zero]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact hlm0 | exact hmu0 | exact int_neg (int_mul hlm0 hi2) | exact int_mul hmu0 hi2 | exact int_neg hlm0 | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * IsogenyEstimate.a x with hnu
    have hN : GaugeConjugatedMatrix v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [GaugeConjugatedMatrix, gam, hx, BracketMatrixAtPoint, BracketMatrix, Matrix.mul_apply, Fin.sum_univ_three, hnu] <;>
        first | ring1 | simp [h20]
    have hθx : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have hθx0 : 0 ≤ v (θ x) := le_trans zero_le_one hθx
    have hnu0 : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, hnu]; unfold IsogenyEstimate.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact int_mul hi2 (int_add lx1 (int_neg lx))
    have e1 : red v (-(θ x * 2⁻¹)) = 0 := by
      refine red_zero_of ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add hθx hi2
    have e2 : red v (-θ x) = 0 := red_zero_of (by rwa [AddValuation.map_neg])
    have e3 : red v (2 * nu) = 2 * red v nu := by rw [red_mul h2' hnu0, red_two]
    have hR : (GaugeConjugatedMatrix v θ x).map (red v) = !![0, 2 * red v nu, 0; 0, 0, red v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, red_zero]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact hnu0 | exact int_mul h2' hnu0 | exact int_neg hθx0 | exact int_neg (int_mul hθx0 hi2) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end NP

end IsogenyEstimate.M.DerivationValuationBound

namespace IsogenyEstimate.M.DerivationValuationBound

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem local_main (hπ : θ π = π) (hπv : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (hl'0 : l' ≠ 0) (hl'1 : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (BracketMatrixAtPoint l' * Ψ) - θ l • (Ψ * BracketMatrixAtPoint l)) :
    0 ≤ v (gam v l' 0 * Ψ 0 2 * (gam v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, hA3⟩ := intM_of_local_derivation θ hπ hπv hO h2 hl'0 hl'1
  obtain ⟨hB, hB3⟩ := intM_of_local_derivation θ hπ hπv hO h2 hl0 hl1
  have heq := conj_eq θ (gam v l') (gam v l) (gam_ne hl'0) (gam_ne hl0) Ψ (BracketMatrixAtPoint l') (BracketMatrixAtPoint l)
    (θ l') (θ l) hΨ
  have hY := isIntegralMatrix_of_eq θ hπ hπv hO hn _ _ _ hA hB hA3 hB3
    (show _ = GaugeConjugatedMatrix v θ l' * _ - _ * GaugeConjugatedMatrix v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end IsogenyEstimate.M.DerivationValuationBound
