import Ising.PaperII.MagneticField.NormalForms.Definitions

/-!
# Stage ExAM: the ordinary rational Green arrays

Proofs of the statements on the ordinary Green matrix `Ĝ = 𝓑̂⁻¹` and the onsite matrix `a(v)` of
subsection `field:app-dense` (tex l.4062-4083) of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

* The slice map `R[Y₁, …, Y_n]⟦v⟧ → R⟦v, Y₁, …, Y_n⟧` is a ring homomorphism (`exAM_slice`)
  sending the series variable to the variable `0` and a polynomial `f(Y)` to `f(X₁, …, X_n)`.
* `a₀ + q a₀ E_{ss} a₀` is the inverse of `A₀ - q E_{ss}` (`exAM_N0_mul_M0`), because the
  diagonal of the skew matrix `a₀ = A₀⁻¹` vanishes.
* `𝓑̂` is the image under the slice map of `M₀ + v M₁`; hence `Ĝ` is a two-sided inverse of `𝓑̂`
  (`exAM_Ghat_inv`) and its coefficient of `v^ν` is the polynomial matrix `(-N₀ M₁)^ν N₀`
  (`exAM_Ghat_coeff`, geometric expansion).
* The determinants of `𝓑̂` and of `𝓑(v, 0, 1)` have constant term one
  (`exAM_constantCoeff_den`), so the labelled series are ordinary rational power series
  (`exAM_series_eq`, `exAM_ghat_ratArray`), with the degree bounds `exAM_degreeOf_den` and
  `exAM_degreeOf_num`.
* The image of `𝓑̂` in the Laurent ring is the symbol `𝓑(v X₁X₂X₃, q, X)` (`exAM_Bhat_symbol`).
* The coefficients of `a(v)` over `(ℤ/2^p)⟦v, q⟧` are the reductions of the onsite array
  (`exAM_ap_coeff`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The slice map -/

/-- The coefficients of the slice map. -/
theorem exAM_sliceFun_coeff (n : ℕ) (R : Type*) [CommRing R]
    (F : PowerSeries (MvPolynomial (Fin n) R)) (m : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff m (exAM_sliceFun n R F) =
      (PowerSeries.coeff (m 0) F).coeff (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ m j.succ) :=
  rfl

/-- The coefficients of the slice map, with the tail of the exponent. -/
theorem exAM_ht_sliceFun_coeff_tail (n : ℕ) (R : Type*) [CommRing R]
    (F : PowerSeries (MvPolynomial (Fin n) R)) (m : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff m (exAM_sliceFun n R F) =
      (PowerSeries.coeff (m 0) F).coeff (Finsupp.tail m) :=
  rfl

/-- An exponent is `cons k s` exactly when its first entry is `k` and its tail is `s`. -/
theorem exAM_ht_eq_cons_iff {n : ℕ} (m : Fin (n + 1) →₀ ℕ) (k : ℕ) (s : Fin n →₀ ℕ) :
    m = Finsupp.cons k s ↔ m 0 = k ∧ Finsupp.tail m = s := by
  constructor
  · rintro rfl
    exact ⟨Finsupp.cons_zero _ _, Finsupp.tail_cons _ _⟩
  · rintro ⟨rfl, rfl⟩
    exact (Finsupp.cons_tail m).symm

/-- The slice map sends the monomial `r Y^s v^k` to the monomial of exponent `(k, s)`. -/
theorem exAM_ht_sliceFun_monomial (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) (s : Fin n →₀ ℕ)
    (r : R) :
    exAM_sliceFun n R (PowerSeries.monomial k (MvPolynomial.monomial s r)) =
      MvPowerSeries.monomial (Finsupp.cons k s) r := by
  classical
  refine MvPowerSeries.ext fun m ↦ ?_
  rw [exAM_ht_sliceFun_coeff_tail, PowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  by_cases h0 : m 0 = k
  · rw [ite_eq_left h0, MvPolynomial.coeff_monomial]
    by_cases h1 : Finsupp.tail m = s
    · rw [ite_eq_left h1.symm, ite_eq_left ((exAM_ht_eq_cons_iff m k s).2 ⟨h0, h1⟩)]
    · rw [ite_eq_right fun h ↦ h1 h.symm,
        ite_eq_right fun h ↦ h1 ((exAM_ht_eq_cons_iff m k s).1 h).2]
  · rw [ite_eq_right h0, ite_eq_right fun h ↦ h0 ((exAM_ht_eq_cons_iff m k s).1 h).1]
    simp

/-- The slice map sends `1` to `1`. -/
theorem exAM_sliceFun_one (n : ℕ) (R : Type*) [CommRing R] : exAM_sliceFun n R 1 = 1 := by
  have h := exAM_ht_sliceFun_monomial n R 0 0 1
  rwa [Finsupp.cons_zero_zero, MvPowerSeries.monomial_zero_one,
    PowerSeries.monomial_zero_eq_C_apply, ← MvPolynomial.C_apply, map_one, map_one] at h

/-- The slice map sends `0` to `0`. -/
theorem exAM_sliceFun_zero (n : ℕ) (R : Type*) [CommRing R] : exAM_sliceFun n R 0 = 0 := by
  refine MvPowerSeries.ext fun m ↦ ?_
  rw [exAM_sliceFun_coeff]
  simp

/-- The slice map is additive. -/
theorem exAM_sliceFun_add (n : ℕ) (R : Type*) [CommRing R]
    (F G : PowerSeries (MvPolynomial (Fin n) R)) :
    exAM_sliceFun n R (F + G) = exAM_sliceFun n R F + exAM_sliceFun n R G := by
  refine MvPowerSeries.ext fun m ↦ ?_
  rw [map_add, exAM_sliceFun_coeff, exAM_sliceFun_coeff, exAM_sliceFun_coeff, map_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- The slice map is multiplicative. -/
theorem exAM_sliceFun_mul (n : ℕ) (R : Type*) [CommRing R]
    (F G : PowerSeries (MvPolynomial (Fin n) R)) :
    exAM_sliceFun n R (F * G) = exAM_sliceFun n R F * exAM_sliceFun n R G := by
  classical
  refine MvPowerSeries.ext fun m ↦ ?_
  rw [exAM_ht_sliceFun_coeff_tail, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij'
    (fun x ↦ ((x.1 0, x.2 0), (Finsupp.tail x.1, Finsupp.tail x.2)))
    (fun p ↦ (Finsupp.cons p.1.1 p.2.1, Finsupp.cons p.1.2 p.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    subst hx
    refine ⟨rfl, ?_⟩
    ext j
    simp [Finsupp.tail_apply]
  · intro p hp
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa using hp.1
    · have h := congrArg (fun s ↦ s i) hp.2
      simpa [Finsupp.tail_apply] using h
  · intro x _
    simp
  · intro p _
    simp
  · intro x _
    rfl

/-- The slice map as a ring homomorphism `R[Y₁, …, Y_n]⟦v⟧ →+* R⟦v, Y₁, …, Y_n⟧`. -/
noncomputable def exAM_slice (n : ℕ) (R : Type*) [CommRing R] :
    PowerSeries (MvPolynomial (Fin n) R) →+* MvPowerSeries (Fin (n + 1)) R where
  toFun := exAM_sliceFun n R
  map_one' := exAM_sliceFun_one n R
  map_mul' := exAM_sliceFun_mul n R
  map_zero' := exAM_sliceFun_zero n R
  map_add' := exAM_sliceFun_add n R

/-- The slice homomorphism evaluates to the slice map. -/
theorem exAM_ht_slice_apply (n : ℕ) (R : Type*) [CommRing R]
    (F : PowerSeries (MvPolynomial (Fin n) R)) : exAM_slice n R F = exAM_sliceFun n R F := rfl

/-- The slice homomorphism sends the series variable to the variable `0`. -/
theorem exAM_slice_X (n : ℕ) (R : Type*) [CommRing R] :
    exAM_slice n R PowerSeries.X = MvPowerSeries.X 0 := by
  have h := exAM_ht_sliceFun_monomial n R 1 0 1
  rwa [Finsupp.cons_zero_eq_single_zero, ← MvPowerSeries.X_def, ← MvPolynomial.C_apply, map_one,
    ← PowerSeries.X_eq] at h

/-- The slice homomorphism sends a constant polynomial `f(Y)` to `f(X₁, …, X_n)`. -/
theorem exAM_slice_C (n : ℕ) (R : Type*) [CommRing R] (f : MvPolynomial (Fin n) R) :
    exAM_slice n R (PowerSeries.C f) =
      (MvPolynomial.rename Fin.succ f : MvPolynomial (Fin (n + 1)) R) := by
  have h : (exAM_slice n R).comp PowerSeries.C =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp
        (MvPolynomial.rename Fin.succ : MvPolynomial (Fin n) R →ₐ[R] _).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · have h := exAM_ht_sliceFun_monomial n R 0 0 r
      rw [Finsupp.cons_zero_zero, PowerSeries.monomial_zero_eq_C_apply, ← MvPolynomial.C_apply]
        at h
      simp only [RingHom.comp_apply, exAM_ht_slice_apply, h, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_C, MvPowerSeries.monomial_zero_eq_C_apply]
    · have h := exAM_ht_sliceFun_monomial n R 0 (Finsupp.single i 1) 1
      rw [Finsupp.cons_zero_single_eq_single_succ, PowerSeries.monomial_zero_eq_C_apply,
        ← MvPowerSeries.X_def] at h
      simp only [RingHom.comp_apply, exAM_ht_slice_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X]
      exact h
  exact congrArg (fun φ ↦ φ f) h

/-! ### The inverse of `A₀ - q E_{ss}` -/

/-- The integer inverse `a₀ = A₀⁻¹` of the skew matrix `A₀` is skew, so its diagonal
vanishes. -/
theorem exAM_ht_A0_inv_diag (α : Fin 22) : (exAL_A0 ℤ)⁻¹ α α = 0 := by
  have hT : (exAL_A0 ℤ).transpose = -exAL_A0 ℤ := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    exact (exAL_A0_isAlt ℤ).1 i j
  have h : ((exAL_A0 ℤ)⁻¹).transpose = -(exAL_A0 ℤ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hT]
    apply Matrix.inv_eq_right_inv
    rw [neg_mul_neg]
    exact exAL_A0_inv.2.1
  have h2 := congrArg (fun M ↦ M α α) h
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h2
  omega

/-- The image of the integer matrix `a₀ = A₀⁻¹` is a left inverse of `A₀` over every
commutative ring. -/
theorem exAM_ht_a0_mul_A0 (R : Type*) [CommRing R] :
    ((exAL_A0 ℤ)⁻¹).map (Int.castRingHom R) * exAL_A0 R = 1 := by
  rw [← exAL_A0_map (Int.castRingHom R), ← Matrix.map_mul, exAL_A0_inv.2.2.1,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- `a₀ + q a₀ E_{ss} a₀` is the inverse of `A₀ - q E_{ss}` (tex l.4076). -/
theorem exAM_N0_mul_M0 : exAM_N0 * exAM_M0 = 1 ∧ exAM_M0 * exAM_N0 = 1 := by
  have hl : exAM_N0 * exAM_M0 = 1 := by
    unfold exAM_N0 exAM_M0
    have haA := exAM_ht_a0_mul_A0 (MvPolynomial (Fin 4) ℤ)
    set a := ((exAL_A0 ℤ)⁻¹).map (Int.castRingHom (MvPolynomial (Fin 4) ℤ)) with ha
    set A := exAL_A0 (MvPolynomial (Fin 4) ℤ) with hA
    set E : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 4) ℤ) := Matrix.single 13 13 1 with hE
    have hEaE : E * a * E = 0 := by
      rw [hE, Matrix.single_mul_mul_single, ha, Matrix.map_apply, exAM_ht_A0_inv_diag]
      simp
    have hq : Matrix.single 13 13 (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) • E := by
      rw [hE, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hq, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, haA, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc (a * E) a A, haA,
      Matrix.mul_one, Matrix.mul_assoc (a * E) a E, Matrix.mul_assoc a E (a * E),
      ← Matrix.mul_assoc E a E, hEaE, Matrix.mul_zero, smul_zero, smul_zero, sub_zero,
      sub_add_cancel]
  exact ⟨hl, mul_eq_one_comm.1 hl⟩

/-! ### The Green matrix `Ĝ` -/

/-- The polynomial matrix `𝓑̂` is `M₀ + v M₁`, the variables `(q, X₁, X₂, X₃)` of `M₀, M₁`
being renamed to the variables `1, 2, 3, 4`. -/
theorem exAM_ht_Bhat_eq :
    exAM_Bhat = exAM_M0.map (MvPolynomial.rename Fin.succ) +
      (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℤ) •
        exAM_M1.map (MvPolynomial.rename Fin.succ) := by
  refine Matrix.ext fun α β ↦ ?_
  have h := congrArg (fun M ↦ M α β) (exAL_A0_map
    ((MvPolynomial.rename Fin.succ : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 5) ℤ) :
      MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 5) ℤ))
  simp only [Matrix.map_apply, RingHom.coe_coe] at h
  simp only [exAM_Bhat, exAM_M0, exAM_M1, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, map_sub, map_sum,
    Finset.mul_sum, mul_sub, apply_ite (MvPolynomial.rename Fin.succ), map_zero, mul_ite,
    mul_zero, map_mul, map_prod, MvPolynomial.rename_X, h, mul_assoc, Fin.succ_zero_eq_one]
  ring

/-- The matrix `M₀ + v M₁` over `ℤ[q, X₁, X₂, X₃]⟦v⟧`. -/
noncomputable def exAM_ht_P :
    Matrix (Fin 22) (Fin 22) (PowerSeries (MvPolynomial (Fin 4) ℤ)) :=
  exAM_M0.map PowerSeries.C +
    (PowerSeries.X : PowerSeries (MvPolynomial (Fin 4) ℤ)) • exAM_M1.map PowerSeries.C

/-- The image of `M₀ + v M₁` under the slice homomorphism is `𝓑̂`. -/
theorem exAM_ht_P_slice :
    exAM_ht_P.map (exAM_slice 4 ℤ) = exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom := by
  rw [exAM_ht_Bhat_eq]
  refine Matrix.ext fun α β ↦ ?_
  simp only [exAM_ht_P, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, exAM_slice_X, exAM_slice_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X]

/-- The determinant of `M₀ + v M₁` is a unit of `ℤ[q, X₁, X₂, X₃]⟦v⟧`: its constant term is
`det M₀`, a unit. -/
theorem exAM_ht_P_isUnit_det : IsUnit exAM_ht_P.det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply]
  have h : exAM_ht_P.map PowerSeries.constantCoeff = exAM_M0 := by
    refine Matrix.ext fun α β ↦ ?_
    simp [exAM_ht_P]
  rw [h]
  exact Matrix.isUnit_det_of_left_inverse exAM_N0_mul_M0.1

/-- `M₀ + v M₁` times its inverse over `ℤ[q, X₁, X₂, X₃]⟦v⟧` is one. -/
theorem exAM_ht_P_mul_inv : exAM_ht_P * exAM_ht_P⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ exAM_ht_P_isUnit_det

/-- The coefficient of `v^k` in `(M₀ + v M₁)⁻¹` is `(-N₀ M₁)^k N₀` (geometric expansion). -/
theorem exAM_ht_P_inv_coeff (k : ℕ) :
    (exAM_ht_P⁻¹).map (PowerSeries.coeff k) = exAM_Mhat k :=
  cubAK_coeff_inv_geom exAM_M0 exAM_M1 exAM_N0 exAM_N0_mul_M0.1 _ exAM_ht_P_mul_inv k

/-- `𝓑̂` times the slice of `(M₀ + v M₁)⁻¹` is one. -/
theorem exAM_ht_Bhat_mul_slice :
    exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom *
      (exAM_ht_P⁻¹).map (exAM_slice 4 ℤ) = 1 := by
  rw [← exAM_ht_P_slice, ← Matrix.map_mul, exAM_ht_P_mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- `Ĝ` is the slice of the inverse of `M₀ + v M₁`. -/
theorem exAM_ht_Ghat_eq : exAM_Ghat = (exAM_ht_P⁻¹).map (exAM_slice 4 ℤ) :=
  Matrix.inv_eq_right_inv exAM_ht_Bhat_mul_slice

/-- The coefficients of the ordinary Green matrix: the coefficient of `v^{m₀}` in `Ĝ` is the
polynomial matrix `(-N₀ M₁)^{m₀} N₀` in `(q, X₁, X₂, X₃)` (geometric expansion). -/
theorem exAM_Ghat_coeff (α β : Fin 22) (m : Fin 5 →₀ ℕ) :
    MvPowerSeries.coeff m (exAM_Ghat α β) =
      (exAM_Mhat (m 0) α β).coeff (Finsupp.equivFunOnFinite.symm fun j : Fin 4 ↦ m j.succ) := by
  rw [exAM_ht_Ghat_eq, Matrix.map_apply, exAM_ht_slice_apply, exAM_sliceFun_coeff,
    ← exAM_ht_P_inv_coeff (m 0), Matrix.map_apply]

/-- `Ĝ` is the two-sided inverse of `𝓑̂` over `ℤ⟦v, q, X₁, X₂, X₃⟧`. -/
theorem exAM_Ghat_inv :
    exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom * exAM_Ghat = 1 ∧
      exAM_Ghat * exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom = 1 := by
  have hl : exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom * exAM_Ghat = 1 := by
    rw [exAM_ht_Ghat_eq]
    exact exAM_ht_Bhat_mul_slice
  exact ⟨hl, mul_eq_one_comm.1 hl⟩

/-! ### The onsite matrix and the rational forms -/

/-- The matrix `∑_i (E_{a_i b_i} - E_{b_i a_i})` is compatible with ring homomorphisms. -/
theorem exAM_ht_hop_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (exAM_hop R).map f = exAM_hop S := by
  refine Matrix.ext fun α β ↦ ?_
  simp only [exAM_hop, Matrix.map_apply, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.single_apply, map_sum, map_sub, apply_ite f, map_one, map_zero]

/-- `𝓑(v, 0, 1)` is compatible with ring homomorphisms. -/
theorem exAM_ht_B1_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : R) :
    (exAM_B1 R v).map f = exAM_B1 S (f v) := by
  rw [exAM_B1, exAM_B1, ← exAL_A0_map f, ← exAM_ht_hop_map f]
  refine Matrix.ext fun α β ↦ ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    map_mul]

/-- `𝓑(0, 0, 1) = A₀`. -/
theorem exAM_ht_B1_zero (R : Type*) [CommRing R] : exAM_B1 R 0 = exAL_A0 R := by
  rw [exAM_B1, zero_smul, add_zero]

/-- If a ring homomorphism `f` kills `v`, then `f (det 𝓑(v, 0, 1)) = det A₀ = 1`. -/
theorem exAM_ht_det_B1_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : R)
    (hv : f v = 0) : f (exAM_B1 R v).det = 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, exAM_ht_B1_map, hv, exAM_ht_B1_zero,
    exAL_det_A0]

/-- The determinant of `𝓑̂` has constant term one. -/
theorem exAM_ht_constantCoeff_det_Bhat : MvPolynomial.constantCoeff exAM_Bhat.det = 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have h : exAM_Bhat.map MvPolynomial.constantCoeff = exAL_A0 ℤ := by
    rw [← exAL_A0_map (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin 5))]
    refine Matrix.ext fun α β ↦ ?_
    simp only [exAM_Bhat, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.single_apply, map_add, map_sum, map_sub,
      apply_ite MvPolynomial.constantCoeff, map_mul, MvPolynomial.constantCoeff_X, zero_mul,
      map_zero, ite_self, sub_self, Finset.sum_const_zero, add_zero, sub_zero]
  rw [h, exAL_det_A0]

/-- The determinant of `𝓑(v, 0, 1)` has constant term one. -/
theorem exAM_ht_constantCoeff_det_B1hat : MvPolynomial.constantCoeff exAM_B1hat.det = 1 := by
  rw [exAM_B1hat]
  exact exAM_ht_det_B1_map _ _ (MvPolynomial.constantCoeff_X ℤ _)

/-- The denominators have constant term one (tex l.4075: the determinant has constant term
one). -/
theorem exAM_constantCoeff_den (lab : exAM_Lab) :
    MvPolynomial.constantCoeff (exAM_den lab) = 1 := by
  rcases lab with q | q
  · exact exAM_ht_constantCoeff_det_Bhat
  · exact exAM_ht_constantCoeff_det_B1hat

/-- For a polynomial matrix `B` whose determinant has constant term one, the matrix
`adj(B) / det B` (with the power-series inverse of `det B`) is a left inverse of `B` over
`ℤ⟦v, q, X₁, X₂, X₃⟧`. -/
theorem exAM_ht_adj_mul (B : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ))
    (hB : MvPolynomial.constantCoeff B.det = 1) :
    (MvPowerSeries.invOfUnit (B.det : MvPowerSeries (Fin 5) ℤ) 1 •
        (B.map MvPolynomial.coeToMvPowerSeries.ringHom).adjugate) *
      B.map MvPolynomial.coeToMvPowerSeries.ringHom = 1 := by
  have hdet : (B.map MvPolynomial.coeToMvPowerSeries.ringHom).det =
      (B.det : MvPowerSeries (Fin 5) ℤ) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, RingHom.map_det,
      RingHom.mapMatrix_apply]
  have hc : MvPowerSeries.constantCoeff (B.det : MvPowerSeries (Fin 5) ℤ) = ((1 : ℤˣ) : ℤ) := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hB, Units.val_one]
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet, mul_comm,
    MvPowerSeries.mul_invOfUnit _ _ hc, one_smul]

/-- For a polynomial matrix `B` whose determinant has constant term one, the inverse of `B`
over `ℤ⟦v, q, X₁, X₂, X₃⟧` is two-sided. -/
theorem exAM_ht_mul_inv (B : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ))
    (hB : MvPolynomial.constantCoeff B.det = 1) :
    B.map MvPolynomial.coeToMvPowerSeries.ringHom *
        (B.map MvPolynomial.coeToMvPowerSeries.ringHom)⁻¹ = 1 ∧
      (B.map MvPolynomial.coeToMvPowerSeries.ringHom)⁻¹ *
        B.map MvPolynomial.coeToMvPowerSeries.ringHom = 1 := by
  have h := Matrix.isUnit_det_of_left_inverse (exAM_ht_adj_mul B hB)
  exact ⟨Matrix.mul_nonsing_inv _ h, Matrix.nonsing_inv_mul _ h⟩

/-- For a polynomial matrix `B` whose determinant has constant term one, the entries of the
inverse of `B` over `ℤ⟦v, q, X₁, X₂, X₃⟧` are `adj(B)_{αβ} / det B`. -/
theorem exAM_ht_inv_eq (B : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ))
    (hB : MvPolynomial.constantCoeff B.det = 1) (α β : Fin 22) :
    (B.map MvPolynomial.coeToMvPowerSeries.ringHom)⁻¹ α β =
      (B.adjugate α β : MvPowerSeries (Fin 5) ℤ) *
        MvPowerSeries.invOfUnit (B.det : MvPowerSeries (Fin 5) ℤ) 1 := by
  have hadj : (B.map MvPolynomial.coeToMvPowerSeries.ringHom).adjugate =
      B.adjugate.map MvPolynomial.coeToMvPowerSeries.ringHom := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  rw [Matrix.inv_eq_left_inv (exAM_ht_adj_mul B hB), Matrix.smul_apply, hadj, Matrix.map_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, smul_eq_mul, mul_comm]

/-- `a(v)` is the two-sided inverse of `𝓑(v, 0, 1)` over `ℤ⟦v, q, X₁, X₂, X₃⟧`. -/
theorem exAM_ahat_inv :
    exAM_B1hat.map MvPolynomial.coeToMvPowerSeries.ringHom * exAM_ahat = 1 ∧
      exAM_ahat * exAM_B1hat.map MvPolynomial.coeToMvPowerSeries.ringHom = 1 :=
  exAM_ht_mul_inv exAM_B1hat exAM_ht_constantCoeff_det_B1hat

/-- The series of a label is an ordinary rational power series: numerator (an adjugate entry)
times the power-series inverse of the denominator (tex l.4075, l.4081). -/
theorem exAM_series_eq (lab : exAM_Lab) :
    exAM_series lab =
      (exAM_num lab : MvPowerSeries (Fin 5) ℤ) *
        MvPowerSeries.invOfUnit (exAM_den lab : MvPowerSeries (Fin 5) ℤ) 1 := by
  rcases lab with q | q
  · exact exAM_ht_inv_eq exAM_Bhat exAM_ht_constantCoeff_det_Bhat q.1 q.2
  · exact exAM_ht_inv_eq exAM_B1hat exAM_ht_constantCoeff_det_B1hat q.1 q.2

/-- On `ℕ⁵` the zero-extended array of a label is the coefficient array of the rational series
`num / den` of stage AL, reduced modulo `2^p`. -/
theorem exAM_ghat_ratArray (lab : exAM_Lab) (p : ℕ) (y : Fin 5 → ℕ) :
    ((exAM_ghat lab fun j ↦ (y j : ℤ) : ℤ) : ZMod (2 ^ p)) =
      cubAL_ratArray (exAM_num lab) (exAM_den lab) p y := by
  have hpos : ∀ j, (0 : ℤ) ≤ (y j : ℤ) := fun j ↦ Int.natCast_nonneg _
  simp only [exAM_ghat, hpos, implies_true, ↓reduceIte, Int.toNat_natCast, cubAL_ratArray,
    cubAL_coeffArray, cubAL_ratSeries]
  rw [exAM_series_eq]

/-! ### Degree bounds -/

/-- **Row bound for determinants.** If every entry of row `a` of a square matrix `M` over
`ℤ[v, q, X₁, X₂, X₃]` has degree at most `d a` in the variable `v`, then `det M` has degree at
most `∑_a d a` in `v` (Leibniz expansion). -/
theorem exAM_ht_degreeOf_det_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 5) ℤ)) (v : Fin 5) (d : n → ℕ)
    (h : ∀ a b, MvPolynomial.degreeOf v (M a b) ≤ d a) :
    MvPolynomial.degreeOf v M.det ≤ ∑ a, d a := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hp : MvPolynomial.degreeOf v (∏ i, M (σ i) i) ≤ ∑ a, d a := by
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    calc ∑ i, MvPolynomial.degreeOf v (M (σ i) i) ≤ ∑ i, d (σ i) :=
          Finset.sum_le_sum fun i _ ↦ h _ _
      _ = ∑ a, d a := Equiv.sum_comp σ d
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    exact hp
  · rw [hs, Units.neg_smul, one_smul, MvPolynomial.degreeOf_neg]
    exact hp

/-- If every entry of a `22 × 22` matrix `B` has degree at most `e` in `v`, then every entry
of `adj(B)` has degree at most `21 e` in `v` (the adjugate entry is the determinant of `B` with
one row replaced by a constant row). -/
theorem exAM_ht_degreeOf_adjugate_le (B : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ))
    (v : Fin 5) (e : ℕ) (he : ∀ a b, MvPolynomial.degreeOf v (B a b) ≤ e) (α β : Fin 22) :
    MvPolynomial.degreeOf v (B.adjugate α β) ≤ 21 * e := by
  rw [Matrix.adjugate_apply]
  have h := exAM_ht_degreeOf_det_le (B.updateRow β (Pi.single α 1)) v
    (fun a ↦ if a = β then 0 else e) fun a b ↦ by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · rw [MvPolynomial.degreeOf_one]
        · rw [MvPolynomial.degreeOf_zero]
      · exact he a b
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ β), Finset.card_univ,
    Fintype.card_fin]

/-- The monomial `v X₁X₂X₃ X_i` has degree at most `1` in `v` and at most `2` in every other
variable. -/
theorem exAM_ht_degreeOf_out (v : Fin 5) (i : Fin 3) :
    MvPolynomial.degreeOf v (MvPolynomial.X 0 * (∏ j : Fin 3, MvPolynomial.X j.succ.succ) *
      MvPolynomial.X i.succ.succ : MvPolynomial (Fin 5) ℤ) ≤ if v = 0 then 1 else 2 := by
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  refine (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add le_rfl (MvPolynomial.degreeOf_prod_le _ _ _))) le_rfl).trans ?_
  simp only [MvPolynomial.degreeOf_X]
  revert v i
  decide

/-- The monomial `v X₁X₂X₃ / X_i` has degree at most `1` in `v` and at most `2` in every other
variable. -/
theorem exAM_ht_degreeOf_in (v : Fin 5) (i : Fin 3) :
    MvPolynomial.degreeOf v (MvPolynomial.X 0 * ∏ j ∈ univ.erase i, MvPolynomial.X j.succ.succ :
      MvPolynomial (Fin 5) ℤ) ≤ if v = 0 then 1 else 2 := by
  refine ((MvPolynomial.degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add le_rfl (MvPolynomial.degreeOf_prod_le _ _ _))).trans ?_
  simp only [MvPolynomial.degreeOf_X]
  revert v i
  decide

/-- The entries of `A₀` over `ℤ[v, q, X₁, X₂, X₃]` are constants. -/
theorem exAM_ht_degreeOf_A0 (v : Fin 5) (a b : Fin 22) :
    MvPolynomial.degreeOf v (exAL_A0 (MvPolynomial (Fin 5) ℤ) a b) = 0 := by
  have h := congrArg (fun M ↦ M a b) (exAL_A0_map (MvPolynomial.C (R := ℤ) (σ := Fin 5)))
  simp only [Matrix.map_apply] at h
  rw [← h, MvPolynomial.degreeOf_C]

/-- The degree of `[c] f` is at most the degree of `f`. -/
theorem exAM_ht_degreeOf_ite (v : Fin 5) (c : Prop) [Decidable c] (f : MvPolynomial (Fin 5) ℤ)
    (d : ℕ) (h : MvPolynomial.degreeOf v f ≤ d) :
    MvPolynomial.degreeOf v (if c then f else 0) ≤ d := by
  split_ifs
  · exact h
  · rw [MvPolynomial.degreeOf_zero]
    exact Nat.zero_le _

/-- Every entry of `𝓑̂` has degree at most `1` in `v` and at most `2` in every other variable. -/
theorem exAM_ht_degreeOf_Bhat (v : Fin 5) (a b : Fin 22) :
    MvPolynomial.degreeOf v (exAM_Bhat a b) ≤ if v = 0 then 1 else 2 := by
  rw [exAM_Bhat, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply]
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le
    ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) ?_)
  · rw [exAM_ht_degreeOf_A0]
    exact Nat.zero_le _
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
    exact (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le
      (exAM_ht_degreeOf_ite v _ _ _ (exAM_ht_degreeOf_out v i))
      (exAM_ht_degreeOf_ite v _ _ _ (exAM_ht_degreeOf_in v i)))
  · rw [Matrix.single_apply]
    refine exAM_ht_degreeOf_ite v _ _ _ ?_
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> simp

/-- Every entry of `𝓑(v, 0, 1)` has degree at most `1` in `v` and at most `2` in every other
variable. -/
theorem exAM_ht_degreeOf_B1hat (v : Fin 5) (a b : Fin 22) :
    MvPolynomial.degreeOf v (exAM_B1hat a b) ≤ if v = 0 then 1 else 2 := by
  rw [exAM_B1hat, exAM_B1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · rw [exAM_ht_degreeOf_A0]
    exact Nat.zero_le _
  · have h := congrArg (fun M ↦ M a b)
      (exAM_ht_hop_map (MvPolynomial.C (R := ℤ) (σ := Fin 5)))
    simp only [Matrix.map_apply] at h
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [← h, MvPolynomial.degreeOf_C, add_zero, MvPolynomial.degreeOf_X]
    split_ifs <;> simp

/-- A `22 × 22` matrix with entries of degree at most `1` in `v` and at most `2` in every
other variable has a determinant of degree at most `22` in `v` and `44` in every other
variable. -/
theorem exAM_ht_degreeOf_det (B : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ))
    (hB : ∀ v a b, MvPolynomial.degreeOf v (B a b) ≤ if v = 0 then 1 else 2) :
    MvPolynomial.degreeOf 0 B.det ≤ 22 ∧
      ∀ i : Fin 5, i ≠ 0 → MvPolynomial.degreeOf i B.det ≤ 44 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have h := exAM_ht_degreeOf_det_le B 0 (fun _ ↦ 1) fun a b ↦ by simpa using hB 0 a b
    simpa using h
  · have h := exAM_ht_degreeOf_det_le B i (fun _ ↦ 2) fun a b ↦ by simpa [hi] using hB i a b
    simpa using h

/-- A `22 × 22` matrix with entries of degree at most `1` in `v` and at most `2` in every
other variable has adjugate entries of degree at most `21` in `v` and `42` in every other
variable. -/
theorem exAM_ht_degreeOf_adjugate (B : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ))
    (hB : ∀ v a b, MvPolynomial.degreeOf v (B a b) ≤ if v = 0 then 1 else 2) (α β : Fin 22) :
    MvPolynomial.degreeOf 0 (B.adjugate α β) ≤ 21 ∧
      ∀ i : Fin 5, i ≠ 0 → MvPolynomial.degreeOf i (B.adjugate α β) ≤ 42 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simpa using exAM_ht_degreeOf_adjugate_le B 0 1 (fun a b ↦ by simpa using hB 0 a b) α β
  · simpa using exAM_ht_degreeOf_adjugate_le B i 2 (fun a b ↦ by simpa [hi] using hB i a b) α β

/-- Degree bounds of the denominators: at most `22` in `v` and at most `44` in every other
variable. -/
theorem exAM_degreeOf_den (lab : exAM_Lab) :
    MvPolynomial.degreeOf 0 (exAM_den lab) ≤ 22 ∧
      ∀ i : Fin 5, i ≠ 0 → MvPolynomial.degreeOf i (exAM_den lab) ≤ 44 := by
  rcases lab with q | q
  · exact exAM_ht_degreeOf_det exAM_Bhat exAM_ht_degreeOf_Bhat
  · exact exAM_ht_degreeOf_det exAM_B1hat exAM_ht_degreeOf_B1hat

/-- Degree bounds of the numerators: at most `21` in `v` and at most `42` in every other
variable. -/
theorem exAM_degreeOf_num (lab : exAM_Lab) :
    MvPolynomial.degreeOf 0 (exAM_num lab) ≤ 21 ∧
      ∀ i : Fin 5, i ≠ 0 → MvPolynomial.degreeOf i (exAM_num lab) ≤ 42 := by
  rcases lab with q | q
  · exact exAM_ht_degreeOf_adjugate exAM_Bhat exAM_ht_degreeOf_Bhat q.1 q.2
  · exact exAM_ht_degreeOf_adjugate exAM_B1hat exAM_ht_degreeOf_B1hat q.1 q.2

/-! ### The symbol -/

/-- The homomorphism to the Laurent ring sends the variable `0 = v` to `v`. -/
theorem exAM_ht_hatHom_X0 :
    exAM_hatHom (MvPolynomial.X 0) = AddMonoidAlgebra.single 0 (MvPolynomial.X 0) := by
  rw [exAM_hatHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  rfl

/-- The homomorphism to the Laurent ring sends the variable `1 = q` to `q`. -/
theorem exAM_ht_hatHom_X1 :
    exAM_hatHom (MvPolynomial.X 1) = AddMonoidAlgebra.single 0 (MvPolynomial.X 1) := by
  rw [exAM_hatHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  rfl

/-- The homomorphism to the Laurent ring sends the variable `i + 2` to the monomial `X_i`. -/
theorem exAM_ht_hatHom_Xsucc (i : Fin 3) :
    exAM_hatHom (MvPolynomial.X i.succ.succ) = AddMonoidAlgebra.single (cubAK_unit i) 1 := by
  rw [exAM_hatHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  rfl

/-- The product of the three Laurent variables is the monomial `X₁X₂X₃`. -/
theorem exAM_ht_prod_unit :
    ∏ j : Fin 3, (AddMonoidAlgebra.single (cubAK_unit j) 1 :
      exAM_Lau (MvPolynomial (Fin 2) ℤ)) = AddMonoidAlgebra.single (fun _ ↦ 1) 1 := by
  rw [Fin.prod_univ_three]
  simp only [AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext k
  fin_cases k <;> simp [cubAK_unit]

/-- The image of `v X₁X₂X₃ X_i` in the Laurent ring is `(v X₁X₂X₃) · X_i`. -/
theorem exAM_ht_hatHom_out (i : Fin 3) :
    exAM_hatHom (MvPolynomial.X 0 * (∏ j : Fin 3, MvPolynomial.X j.succ.succ) *
        MvPolynomial.X i.succ.succ) =
      (AddMonoidAlgebra.single (fun _ ↦ 1) (MvPolynomial.X 0) :
        exAM_Lau (MvPolynomial (Fin 2) ℤ)) * exAM_mono _ (cubAK_unit i) := by
  rw [map_mul, map_mul, map_prod, exAM_ht_hatHom_X0, exAM_ht_hatHom_Xsucc,
    Finset.prod_congr rfl fun j _ ↦ exAM_ht_hatHom_Xsucc j]
  rw [exAM_ht_prod_unit, AddMonoidAlgebra.single_mul_single, zero_add, mul_one, exAM_mono]

/-- The image of `v X₁X₂X₃ / X_i` in the Laurent ring is `(v X₁X₂X₃) · X_i⁻¹`. -/
theorem exAM_ht_hatHom_in (i : Fin 3) :
    exAM_hatHom (MvPolynomial.X 0 * ∏ j ∈ univ.erase i, MvPolynomial.X j.succ.succ) =
      (AddMonoidAlgebra.single (fun _ ↦ 1) (MvPolynomial.X 0) :
        exAM_Lau (MvPolynomial (Fin 2) ℤ)) * exAM_mono _ (-cubAK_unit i) := by
  have h1 : exAM_hatHom (∏ j ∈ univ.erase i, MvPolynomial.X j.succ.succ) *
      AddMonoidAlgebra.single (cubAK_unit i) 1 = AddMonoidAlgebra.single (fun _ ↦ 1) 1 := by
    rw [← exAM_ht_hatHom_Xsucc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      map_prod, Finset.prod_congr rfl fun j _ ↦ exAM_ht_hatHom_Xsucc j]
    exact exAM_ht_prod_unit
  have h2 : exAM_hatHom (∏ j ∈ univ.erase i, MvPolynomial.X j.succ.succ) =
      AddMonoidAlgebra.single (fun _ ↦ 1) 1 * AddMonoidAlgebra.single (-cubAK_unit i) 1 := by
    rw [← h1, mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      ← AddMonoidAlgebra.one_def, mul_one]
  rw [map_mul, exAM_ht_hatHom_X0, h2, ← mul_assoc, AddMonoidAlgebra.single_mul_single, zero_add,
    mul_one, exAM_mono]

/-- Multiplication of the thermal variable by `X₁X₂X₃` makes the symbol polynomial
(tex l.4081): the image of `𝓑̂` in the Laurent ring over `ℤ[v, q]` is the symbol
`𝓑(v X₁X₂X₃, q, X)`. -/
theorem exAM_Bhat_symbol :
    exAM_Bhat.map exAM_hatHom =
      exAM_symbol (MvPolynomial (Fin 2) ℤ)
        (AddMonoidAlgebra.single (fun _ ↦ 1) (MvPolynomial.X 0))
        (AddMonoidAlgebra.single 0 (MvPolynomial.X 1)) := by
  refine Matrix.ext fun α β ↦ ?_
  have h := congrArg (fun M ↦ M α β) (exAL_A0_map exAM_hatHom)
  simp only [Matrix.map_apply] at h
  simp only [exAM_Bhat, exAM_symbol, exAM_Ess, Matrix.map_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    map_add, map_sub, map_sum, apply_ite exAM_hatHom, map_zero, h, Finset.mul_sum, mul_sub,
    mul_ite, mul_zero, mul_one, exAM_ht_hatHom_X1]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [exAM_ht_hatHom_out, exAM_ht_hatHom_in]

/-! ### The onsite matrix over `(ℤ/2^p)⟦v, q⟧` -/

/-- The embedding `R⟦v⟧ → R⟦v, Y₁, …, Y_n⟧` of the series in the variable `0`. -/
noncomputable def exAM_ht_emb (n : ℕ) (R : Type*) [CommRing R] :
    PowerSeries R →+* MvPowerSeries (Fin (n + 1)) R :=
  (exAM_slice n R).comp (PowerSeries.map MvPolynomial.C)

/-- The embedding sends the series variable to the variable `0`. -/
theorem exAM_ht_emb_X (n : ℕ) (R : Type*) [CommRing R] :
    exAM_ht_emb n R PowerSeries.X = MvPowerSeries.X 0 := by
  rw [exAM_ht_emb, RingHom.comp_apply, PowerSeries.map_X, exAM_slice_X]

/-- The coefficients of the embedding: `[v^{m₀} Y^{m'}] F(v) = [m' = 0] [v^{m₀}] F`. -/
theorem exAM_ht_emb_coeff (n : ℕ) (R : Type*) [CommRing R] (F : PowerSeries R)
    (m : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff m (exAM_ht_emb n R F) =
      if Finsupp.tail m = 0 then PowerSeries.coeff (m 0) F else 0 := by
  classical
  rw [exAM_ht_emb, RingHom.comp_apply, exAM_ht_slice_apply, exAM_ht_sliceFun_coeff_tail,
    PowerSeries.coeff_map, MvPolynomial.coeff_C]
  simp only [eq_comm]

/-- `𝓑(v, 0, 1)` times its inverse over `ℤ⟦v⟧` is one (the determinant has constant term
`det A₀ = 1`). -/
theorem exAM_ht_B1_mul_inv :
    exAM_B1 (PowerSeries ℤ) PowerSeries.X * (exAM_B1 (PowerSeries ℤ) PowerSeries.X)⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ ?_
  rw [PowerSeries.isUnit_iff_constantCoeff,
    exAM_ht_det_B1_map (PowerSeries.constantCoeff (R := ℤ)) PowerSeries.X
      PowerSeries.constantCoeff_X]
  exact isUnit_one

/-- Inversion of `𝓑(v, 0, 1)` commutes with every ring homomorphism from `ℤ⟦v⟧`. -/
theorem exAM_ht_B1_inv_map {S : Type*} [CommRing S] (φ : PowerSeries ℤ →+* S) :
    (exAM_B1 S (φ PowerSeries.X))⁻¹ = ((exAM_B1 (PowerSeries ℤ) PowerSeries.X)⁻¹).map φ := by
  apply Matrix.inv_eq_right_inv
  rw [← exAM_ht_B1_map, ← Matrix.map_mul, exAM_ht_B1_mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The onsite matrix over `ℤ⟦v, q, X₁, X₂, X₃⟧` is the image of the onsite matrix over
`ℤ⟦v⟧`. -/
theorem exAM_ht_ahat_eq :
    exAM_ahat = ((exAM_B1 (PowerSeries ℤ) PowerSeries.X)⁻¹).map (exAM_ht_emb 4 ℤ) := by
  rw [exAM_ahat, exAM_B1hat, exAM_ht_B1_map, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, ← exAM_ht_emb_X 4 ℤ, exAM_ht_B1_inv_map]

/-- The onsite matrix over `(ℤ/2^p)⟦v, q⟧` is the image of the onsite matrix over `ℤ⟦v⟧`. -/
theorem exAM_ht_ap_eq (p : ℕ) :
    exAM_ap p = ((exAM_B1 (PowerSeries ℤ) PowerSeries.X)⁻¹).map
      ((MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))).comp (exAM_ht_emb 1 ℤ)) := by
  have hX : ((MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))).comp (exAM_ht_emb 1 ℤ))
      PowerSeries.X = MvPowerSeries.X 0 := by
    rw [RingHom.comp_apply, exAM_ht_emb_X, MvPowerSeries.map_X]
  rw [exAM_ap, exAM_a, ← hX, exAM_ht_B1_inv_map]

/-- The coefficients of the onsite matrix `a(v)` over `R_p⟦v, q⟧` are the reductions of the
onsite array. -/
theorem exAM_ap_coeff (p : ℕ) (α β : Fin 22) (ν κ : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ]) (exAM_ap p α β) =
      ((exAM_ghat (.inr (α, β)) (Fin.cons (ν : ℤ) (Fin.cons (κ : ℤ) fun _ ↦ 0)) : ℤ) :
        ZMod (2 ^ p)) := by
  rw [exAM_ghat]
  split_ifs with hpos
  · rw [show exAM_series (.inr (α, β)) = exAM_ahat α β from rfl, exAM_ht_ahat_eq, exAM_ht_ap_eq,
      Matrix.map_apply, Matrix.map_apply, RingHom.comp_apply, MvPowerSeries.coeff_map,
      exAM_ht_emb_coeff, exAM_ht_emb_coeff, eq_intCast]
    have h1 : (Finsupp.equivFunOnFinite.symm ![ν, κ]).tail = 0 ↔ κ = 0 := by
      constructor
      · intro h
        have h' := DFunLike.congr_fun h 0
        simpa [Finsupp.tail_apply] using h'
      · rintro rfl
        refine Finsupp.ext fun j ↦ ?_
        fin_cases j
        simp [Finsupp.tail_apply]
    have h2 : (Finsupp.equivFunOnFinite.symm fun j : Fin 5 ↦
        ((Fin.cons (ν : ℤ) (Fin.cons (κ : ℤ) fun _ ↦ 0) : Fin 5 → ℤ) j).toNat).tail = 0 ↔
          κ = 0 := by
      constructor
      · intro h
        have h' := DFunLike.congr_fun h 0
        simpa [Finsupp.tail_apply] using h'
      · rintro rfl
        refine Finsupp.ext fun j ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [Finsupp.tail_apply]
    simp only [h1, h2, Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Fin.cons_zero,
      Int.toNat_natCast]
  · exfalso
    apply hpos
    intro j
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j <;> simp

end Ising3D
