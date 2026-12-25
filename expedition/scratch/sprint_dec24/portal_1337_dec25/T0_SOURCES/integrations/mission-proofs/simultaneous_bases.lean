-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeHanSphericalHarmonics.Proof_simultaneous_bases.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeHanSphericalHarmonics

open Prove2MeHanSphericalHarmonics

open scoped BigOperators

namespace Prove2MeHanSphericalHarmonics.Proof_simultaneous_bases

open MeasureTheory in
lemma surface_prob (n : ℕ) : IsProbabilityMeasure (surface n) := by
  constructor
  have h1 : (volume : Measure (Ambient n)).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (volume : Measure (Ambient n)).toSphere_ne_zero
  have h2 : (volume : Measure (Ambient n)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  simp only [surface, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h1 h2

noncomputable def rotS {n : ℕ} (e : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x : Sphere n) : Sphere n :=
  ⟨e x.1, by simp⟩

lemma rotS_cont {n : ℕ} (e : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Continuous (rotS e) :=
  Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _

open MeasureTheory Pointwise in
lemma rotS_mp {n : ℕ} (e : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    MeasurePreserving (rotS e) (surface n) (surface n) := by
  refine ⟨(rotS_cont e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (rotS_cont e).measurable hs]
  simp only [surface, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ ((rotS_cont e).measurable hs)]
  congr 1
  have : (Set.Ioo (0:ℝ) 1 • (Subtype.val '' (rotS e ⁻¹' s)) : Set (Ambient n)) = e ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hx, rfl⟩, by simp [rotS]⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨rotS e.symm x, ?_, rfl⟩, ?_⟩
      · have : rotS e (rotS e.symm x) = x := by ext1; simp [rotS]
        rw [this]; exact hx
      · apply e.injective; simp [rotS, h]
  rw [this]
  exact (e.measurePreserving).measure_preimage_equiv (f := e.toMeasurableEquiv) _

noncomputable def rotL {n : ℕ} (a b : Fin (n+1)) (t : ℝ) : Ambient n →ₗ[ℝ] Ambient n where
  toFun x := WithLp.toLp 2 (fun i => x i + (if i = a then (Real.cos t - 1) * x a - Real.sin t * x b else 0)
    + (if i = b then Real.sin t * x a + (Real.cos t - 1) * x b else 0))
  map_add' x y := by
    ext i; simp; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp; split_ifs <;> ring

lemma rotL_norm {n : ℕ} {a b : Fin (n+1)} (hab : a ≠ b) (t : ℝ) (x : Ambient n) : ‖rotL a b t x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  have : ∀ i, (rotL a b t x) i ^ 2 = x i ^2 + (if i = a then (Real.cos t * x a - Real.sin t * x b)^2 - x a^2 else 0)
     + (if i = b then (Real.sin t * x a + Real.cos t * x b)^2 - x b^2 else 0) := by
    intro i
    simp only [rotL, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i = a
    · subst h1; simp [hab]; ring
    · by_cases h2 : i = b
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linear_combination (x a^2 + x b^2) * Real.sin_sq_add_cos_sq t

noncomputable def rotE {n : ℕ} {a b : Fin (n+1)} (hab : a ≠ b) (t : ℝ) : Ambient n ≃ₗᵢ[ℝ] Ambient n :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotL a b t, rotL_norm hab t⟩ rfl

lemma rotE_apply {n : ℕ} {a b : Fin (n+1)} (hab : a ≠ b) (t : ℝ) (x : Ambient n) (i : Fin (n+1)) :
    rotE hab t x i = x i + (if i = a then (Real.cos t - 1) * x a - Real.sin t * x b else 0)
    + (if i = b then Real.sin t * x a + (Real.cos t - 1) * x b else 0) := rfl

lemma rotE_deriv {n : ℕ} {a b : Fin (n+1)} (hab : a ≠ b) (t : ℝ) (x : Ambient n) (i : Fin (n+1)) :
    HasDerivAt (fun t => rotE hab t x i) ((if i = a then - rotE hab t x b else 0) + (if i = b then rotE hab t x a else 0)) t := by
  simp only [rotE_apply]
  by_cases h1 : i = a
  · subst h1
    simp only [hab, hab.symm, if_true, if_false, add_zero]
    have := ((((Real.hasDerivAt_cos t).sub_const 1).mul_const (x i)).sub ((Real.hasDerivAt_sin t).mul_const (x b))).const_add (x i)
    exact this.congr_deriv (by ring)
  · by_cases h2 : i = b
    · subst h2
      simp only [hab, hab.symm, if_true, if_false, add_zero, zero_add]
      have := ((((Real.hasDerivAt_sin t).mul_const (x a)).add (((Real.hasDerivAt_cos t).sub_const 1).mul_const (x i)))).const_add (x i)
      exact this.congr_deriv (by ring)
    · simp only [h1, h2, if_false, add_zero]
      exact hasDerivAt_const _ _

open MeasureTheory in
lemma cont_int {Ω E : Type*} [NormedAddCommGroup E] [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopologyEither Ω E]
    (μ : Measure Ω) [IsFiniteMeasure μ] {H : Ω → E} (hH : Continuous H) : Integrable H μ :=
  hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

open MeasureTheory in
lemma flow_int {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ → Ω → Ω) (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hTc : ∀ t, Continuous (T t))
    (G G' : Ω → ℂ) (hG : Continuous G) (hG' : Continuous G')
    (h : ∀ ω t, HasDerivAt (fun t => G (T t ω)) (G' (T t ω)) t) : ∫ ω, G' ω ∂μ = 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG'.continuousOn
  have ic : ∀ H : Ω → ℂ, Continuous H → Integrable H μ := fun H hH => cont_int μ hH
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (F := fun t ω => G (T t ω))
    (F' := fun t ω => G' (T t ω)) (x₀ := 0) (s := Set.univ) (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (ic _ (hG.comp (hTc t))).aestronglyMeasurable)
    (ic _ (hG.comp (hTc 0))) (ic _ (hG'.comp (hTc 0))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω t _ => hC _ (Set.mem_univ _)) (integrable_const _)
    (Filter.Eventually.of_forall fun ω t _ => h ω t)).2
  have mpi : ∀ H : Ω → ℂ, Continuous H → ∀ t, ∫ ω, H (T t ω) ∂μ = ∫ ω, H ω ∂μ := by
    intro H hH t
    have := integral_map (μ := μ) (hT t).measurable.aemeasurable (f := H) (by rw [(hT t).map_eq]; exact (ic _ hH).aestronglyMeasurable)
    rw [(hT t).map_eq] at this; exact this.symm
  have e1 : (fun t => ∫ ω, G (T t ω) ∂μ) = fun _ => ∫ ω, G ω ∂μ := funext (mpi G hG)
  rw [e1, mpi G' hG'] at key
  exact key.unique (hasDerivAt_const _ _)

lemma eval_deriv {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) (c : ℝ → ι → ℂ) (c' : ι → ℂ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun t => c t i) (c' i) t) :
    HasDerivAt (fun t => MvPolynomial.eval (c t) p) (∑ i, c' i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i p)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.mul (h i)).congr_deriv ?_
    have : ∀ j, c' j * MvPolynomial.eval (c t) (MvPolynomial.pderiv j (p * MvPolynomial.X i)) =
       c' j * MvPolynomial.eval (c t) (MvPolynomial.pderiv j p) * c t i + (if j = i then MvPolynomial.eval (c t) p * c' i else 0) := by
      intro j
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases hj : j = i
      · subst hj; simp; ring
      · simp [Pi.single_apply, hj, Ne.symm hj]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_mul]
    simp

abbrev CPoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

noncomputable def cv {n : ℕ} (p : CPoly n) (x : Sphere n) : ℂ :=
  MvPolynomial.eval (fun i => ((x.1 i : ℝ) : ℂ)) p

noncomputable def cint {n : ℕ} (p : CPoly n) : ℂ := ∫ x : Sphere n, cv p x ∂(surface n)

lemma cv_cont {n : ℕ} (p : CPoly n) : Continuous (cv p) := by
  unfold cv
  refine (MvPolynomial.continuous_eval p).comp ?_
  exact continuous_pi fun i => Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

lemma cint_add {n : ℕ} (p q : CPoly n) : cint (p+q) = cint p + cint q := by
  haveI := surface_prob n
  simp only [cint, cv, map_add]
  exact MeasureTheory.integral_add (cont_int _ (cv_cont p)) (cont_int _ (cv_cont q))

lemma cint_smul {n : ℕ} (c : ℂ) (q : CPoly n) : cint (c • q) = c * cint q := by
  simp only [cint, cv, MvPolynomial.smul_eval]
  exact MeasureTheory.integral_const_mul _ _

noncomputable def cintL (n : ℕ) : CPoly n →ₗ[ℂ] ℂ where
  toFun := cint
  map_add' := cint_add
  map_smul' := cint_smul

noncomputable def rho (n : ℕ) : CPoly n := ∑ i, MvPolynomial.X i ^ 2

lemma sphere_sq {n : ℕ} (x : Sphere n) : ∑ i, (x.1 i)^2 = 1 := by
  have := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
  simpa using this

lemma cv_rho {n : ℕ} (x : Sphere n) : cv (rho n) x = 1 := by
  simp only [cv, rho, map_sum, map_pow, MvPolynomial.eval_X]
  exact_mod_cast congrArg (fun r : ℝ => (r:ℂ)) (sphere_sq x)

lemma cint_rho {n : ℕ} (p : CPoly n) : cint (rho n * p) = cint p := by
  unfold cint
  congr 1; ext x
  have := cv_rho x
  unfold cv at *
  rw [map_mul, this, one_mul]

lemma cint_rot {n : ℕ} (a b : Fin (n+1)) (q : CPoly n) :
    cint (MvPolynomial.X a * MvPolynomial.pderiv b q - MvPolynomial.X b * MvPolynomial.pderiv a q) = 0 := by
  haveI := surface_prob n
  by_cases hab : a = b
  · subst hab; simp [cint, cv]
  refine flow_int (surface n) (fun t => rotS (rotE hab t)) (fun t => rotS_mp _) (fun t => rotS_cont _)
    (cv q) _ (cv_cont q) (cv_cont _) ?_
  intro x t
  have := eval_deriv q (fun t i => ((rotE hab t x.1 i : ℝ) : ℂ)) _ t (fun i => (rotE_deriv hab t x.1 i).ofReal_comp)
  refine this.congr_deriv ?_
  simp only [cv, rotS, map_sub, map_mul, MvPolynomial.eval_X]
  simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast; ring

/-- divergence theorem on the sphere -/
lemma cint_div {n g : ℕ} (a : Fin (n+1)) (p : CPoly n) (hp : p.IsHomogeneous g) :
    ((n:ℂ)+g) * cint (MvPolynomial.X a * p) = cint (MvPolynomial.pderiv a p) := by
  classical
  have h : ∑ b, cintL n (MvPolynomial.X a * MvPolynomial.pderiv b (MvPolynomial.X b * p) - MvPolynomial.X b * MvPolynomial.pderiv a (MvPolynomial.X b * p)) = 0 :=
    Finset.sum_eq_zero fun b _ => cint_rot a b _
  rw [← map_sum] at h
  have e : ∑ b, (MvPolynomial.X a * MvPolynomial.pderiv b (MvPolynomial.X b * p) - MvPolynomial.X b * MvPolynomial.pderiv a (MvPolynomial.X b * p))
     = ((n:ℂ)+g) • (MvPolynomial.X a * p) - rho n * MvPolynomial.pderiv a p := by
    have h1 : ∀ b : Fin (n+1), (MvPolynomial.X a * MvPolynomial.pderiv b (MvPolynomial.X b * p) - MvPolynomial.X b * MvPolynomial.pderiv a (MvPolynomial.X b * p))
      = MvPolynomial.X a * p + MvPolynomial.X a * (MvPolynomial.X b * MvPolynomial.pderiv b p) - MvPolynomial.X b^2 * MvPolynomial.pderiv a p
        - (if b = a then MvPolynomial.X a * p else 0) := by
      intro b
      rw [Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      by_cases hj : b = a
      · subst hj; simp; ring
      · simp [Pi.single_apply, hj]; ring
    rw [Finset.sum_congr rfl fun b _ => h1 b]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.sum_X_mul_pderiv]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rho]
    simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul]
    simp only [map_add, map_natCast]
    push_cast; ring
  rw [e, map_sub, map_smul] at h
  change ((n:ℂ)+g) * cint _ - cint _ = 0 at h
  rw [cint_rho] at h
  exact sub_eq_zero.1 h

open PowerSeries in
lemma ode_uniq {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R] (D A W : PowerSeries R)
    (hD : coeff 0 D = 1) (h : D * derivative R W = A * W) (h0 : coeff 0 W = 0) : W = 0 := by
  have key : ∀ j, ∀ i ≤ j, coeff i W = 0 := by
    intro j
    induction j with
    | zero => intro i hi; obtain rfl : i = 0 := by omega
              exact h0
    | succ j ih =>
      intro i hi
      by_cases hij : i ≤ j
      · exact ih i hij
      obtain rfl : i = j+1 := by omega
      have h2 := congrArg (coeff j) h
      rw [coeff_mul, coeff_mul, Finset.sum_eq_zero (s := Finset.HasAntidiagonal.antidiagonal j) (f := fun p : ℕ × ℕ => coeff p.1 A * coeff p.2 W)
        (fun p hp => by rw [ih p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega), mul_zero]),
        Finset.sum_eq_single (0, j)] at h2
      · simp only [hD, one_mul, coeff_derivative] at h2
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact h3
        · exact absurd h3 (by exact_mod_cast Nat.succ_ne_zero j)
      · rintro ⟨p, q⟩ hp hne
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        simp only at hp'
        have : q + 1 ≤ j := by
          by_contra hc
          apply hne; ext <;> simp <;> omega
        simp only [coeff_derivative]
        rw [ih _ this]; simp
      · intro hh; simp at hh
  ext i; simpa using key i i le_rfl

noncomputable def lin {n : ℕ} (x : Fin (n+1) → ℂ) : CPoly n := ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i

noncomputable def geg {n : ℕ} (x : Fin (n+1) → ℂ) : ℕ → CPoly n
  | 0 => 1
  | 1 => MvPolynomial.C ((n:ℂ)+1) * lin x
  | (j+2) => MvPolynomial.C (((j:ℂ)+2)⁻¹) * (MvPolynomial.C (2*((j:ℂ)+1)+(n+1)) * lin x * geg x (j+1)
      - MvPolynomial.C ((j:ℂ)+n+1) * rho n * geg x j)

lemma geg_rec {n : ℕ} (x : Fin (n+1) → ℂ) (j : ℕ) : ((j:CPoly n)+2) * geg x (j+2) =
    (2*((j:CPoly n)+1)+(n+1)) * lin x * geg x (j+1) - ((j:CPoly n)+n+1) * rho n * geg x j := by
  have h : ((j:ℂ)+2) ≠ 0 := by exact_mod_cast (by omega : j + 2 ≠ 0)
  have h2 : ((j:CPoly n)+2) = MvPolynomial.C ((j:ℂ)+2) := by simp only [map_add, map_natCast, map_ofNat]
  rw [geg, h2, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ h, MvPolynomial.C_1, one_mul]
  simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]

noncomputable def pd {n : ℕ} (a : Fin (n+1)) (F : PowerSeries (CPoly n)) : PowerSeries (CPoly n) :=
  PowerSeries.mk fun j => MvPolynomial.pderiv a (PowerSeries.coeff j F)


open PowerSeries in
lemma pd_mul {n : ℕ} (a : Fin (n+1)) (F G : PowerSeries (CPoly n)) : pd a (F*G) = pd a F * G + F * pd a G := by
  ext1 j
  simp only [pd, map_add, coeff_mul, coeff_mk, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

open PowerSeries in
lemma pd_add {n : ℕ} (a : Fin (n+1)) (F G : PowerSeries (CPoly n)) : pd a (F+G) = pd a F + pd a G := by
  ext1 j; simp [pd]

open PowerSeries in
lemma pd_sub {n : ℕ} (a : Fin (n+1)) (F G : PowerSeries (CPoly n)) : pd a (F-G) = pd a F - pd a G := by
  ext1 j; simp [pd]

open PowerSeries in
lemma pd_C {n : ℕ} (a : Fin (n+1)) (r : CPoly n) : pd a (C r) = C (MvPolynomial.pderiv a r) := by
  ext1 j; simp only [pd, coeff_mk, coeff_C]; split_ifs <;> simp

open PowerSeries in
lemma pd_X {n : ℕ} (a : Fin (n+1)) : pd a (X : PowerSeries (CPoly n)) = 0 := by
  ext1 j; simp only [pd, coeff_mk, coeff_X]; split_ifs <;> simp

open PowerSeries in
lemma pd_nat {n : ℕ} (a : Fin (n+1)) (k : ℕ) : pd a (k : PowerSeries (CPoly n)) = 0 := by
  have : (k : PowerSeries (CPoly n)) = C (k : CPoly n) := by simp
  rw [this, pd_C]; simp

open PowerSeries in
lemma pd_deriv {n : ℕ} (a : Fin (n+1)) (F : PowerSeries (CPoly n)) :
    pd a (derivative (CPoly n) F) = derivative (CPoly n) (pd a F) := by
  ext1 j
  simp only [pd, coeff_mk, coeff_derivative, Derivation.leibniz, smul_eq_mul]
  have : MvPolynomial.pderiv a ((j:CPoly n)+1) = 0 := by
    rw [map_add]; simp
  rw [this]; ring

lemma pderiv_lin {n : ℕ} (x : Fin (n+1) → ℂ) (a : Fin (n+1)) : MvPolynomial.pderiv a (lin x) = MvPolynomial.C (x a) := by
  classical
  simp only [lin, map_sum, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb, hb]
  · simp

lemma pderiv_rho {n : ℕ} (a : Fin (n+1)) : MvPolynomial.pderiv a (rho n) = 2 * MvPolynomial.X a := by
  classical
  simp only [rho, map_sum, Derivation.leibniz_pow, MvPolynomial.pderiv_X, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb, hb]
  · simp

noncomputable def GS {n : ℕ} (x : Fin (n+1) → ℂ) : PowerSeries (CPoly n) := PowerSeries.mk (geg x)
noncomputable def GD {n : ℕ} (x : Fin (n+1) → ℂ) : PowerSeries (CPoly n) :=
  1 - 2 * PowerSeries.X * PowerSeries.C (lin x) + PowerSeries.X^2 * PowerSeries.C (rho n)

open PowerSeries in
lemma GS_ode {n : ℕ} (x : Fin (n+1) → ℂ) : GD x * derivative (CPoly n) (GS x) =
    ((n:PowerSeries (CPoly n))+1) * (C (lin x) - X * C (rho n)) * GS x := by
  have e1 : GD x * derivative (CPoly n) (GS x) = derivative (CPoly n) (GS x)
      - X * (C (2 * lin x) * derivative (CPoly n) (GS x)) + X * (X * (C (rho n) * derivative (CPoly n) (GS x))) := by
    simp only [GD, map_mul, map_ofNat]; ring
  have e2 : ((n:PowerSeries (CPoly n))+1) * (C (lin x) - X * C (rho n)) * GS x =
      C (((n:CPoly n)+1)*lin x) * GS x - X * (C (((n:CPoly n)+1) * rho n) * GS x) := by
    simp only [map_mul, map_add, map_natCast, map_one]; ring
  rw [e1, e2]
  ext1 j
  match j with
  | 0 =>
    simp only [map_add, map_sub, coeff_zero_X_mul, coeff_C_mul, coeff_derivative, GS, coeff_mk]
    simp [geg]
  | 1 =>
    have := geg_rec x 0
    simp only [map_add, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_derivative, coeff_zero_X_mul, GS, coeff_mk]
    simp only [Nat.cast_zero, zero_add] at this
    push_cast
    simp only [geg] at this ⊢
    linear_combination this
  | (j+2) =>
    have := geg_rec x (j+1)
    simp only [map_add, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_derivative, coeff_zero_X_mul, GS, coeff_mk]
    push_cast at this ⊢
    linear_combination this

open PowerSeries in
lemma GD_coeff {n : ℕ} (x : Fin (n+1) → ℂ) : coeff 0 (GD x) = 1 := by
  simp [GD]

open PowerSeries in
lemma GS_grad {n : ℕ} (x : Fin (n+1) → ℂ) (a : Fin (n+1)) :
    GD x * pd a (GS x) = ((n:PowerSeries (CPoly n))+1) * X * (C (MvPolynomial.C (x a)) - X * C (MvPolynomial.X a)) * GS x := by
  have o := GS_ode x
  have pD : pd a (GD x) = - 2 * X * (C (MvPolynomial.C (x a)) - X * C (MvPolynomial.X a)) := by
    have t2 : pd a (2 : PowerSeries (CPoly n)) = 0 := by exact_mod_cast pd_nat a 2
    have t1 : pd a (1 : PowerSeries (CPoly n)) = 0 := by exact_mod_cast pd_nat a 1
    simp only [GD, pow_two, pd_add, pd_sub, pd_mul, pd_C, pd_X, t1, t2, pderiv_lin, pderiv_rho, map_mul, map_ofNat]; ring
  have t1 : pd a (1 : PowerSeries (CPoly n)) = 0 := by exact_mod_cast pd_nat a 1
  have o1 := congrArg (pd a) o
  simp only [pd_mul, pd_add, pd_sub, pd_deriv, pD, pd_C, pd_X, pd_nat, t1, pderiv_lin, pderiv_rho, map_mul, map_ofNat] at o1
  rw [← sub_eq_zero]
  apply ode_uniq (GD x) (((n:PowerSeries (CPoly n))-1) * (C (lin x) - X * C (rho n))) _ (GD_coeff x)
  · have dD : derivative (CPoly n) (GD x) = -2 * (C (lin x) - X * C (rho n)) := by
      have t2 : derivative (CPoly n) (2 : PowerSeries (CPoly n)) = 0 := by
        have := (derivative (CPoly n)).map_natCast 2; exact_mod_cast this
      simp only [GD, pow_two, map_add, map_sub, Derivation.leibniz, derivative_X, derivative_C, smul_eq_mul, Derivation.map_one_eq_zero, t2]; ring
    have tn : derivative (CPoly n) (n : PowerSeries (CPoly n)) = 0 := (derivative (CPoly n)).map_natCast n
    simp only [map_sub, map_add, Derivation.leibniz, derivative_X, derivative_C, smul_eq_mul, Derivation.map_one_eq_zero, dD, tn]
    linear_combination (GD x) * o1 + (1 - (n:PowerSeries (CPoly n))) * X * (C (MvPolynomial.C (x a)) - X * C (MvPolynomial.X a)) * o
  · simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, constantCoeff_X, mul_zero, zero_mul, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
    simp [pd, GS, geg]

noncomputable def GT {n : ℕ} (x : Fin (n+1) → ℂ) : PowerSeries (CPoly n) := (1 - PowerSeries.X^2 * PowerSeries.C (rho n)) * GS x

noncomputable def zon {n : ℕ} (x : Fin (n+1) → ℂ) (j : ℕ) : CPoly n := PowerSeries.coeff j (GT x)

open PowerSeries in
lemma GT_lap {n : ℕ} (x : Fin (n+1) → ℂ) (hx : ∑ i, x i ^ 2 = 1) : ∑ a, pd a (pd a (GT x)) = 0 := by
  have t1 : ∀ a, pd a (1 : PowerSeries (CPoly n)) = 0 := fun a => by exact_mod_cast pd_nat a 1
  have t2 : ∀ a, pd a (2 : PowerSeries (CPoly n)) = 0 := fun a => by exact_mod_cast pd_nat a 2
  have hD0 : GD x ≠ 0 := fun h => by have := GD_coeff x; rw [h] at this; simp at this
  set S := GS x
  set D := GD x
  let l : Fin (n+1) → PowerSeries (CPoly n) := fun a => C (MvPolynomial.C (x a)) - X * C (MvPolynomial.X a)
  have pD : ∀ a, pd a D = - 2 * X * l a := by
    intro a
    simp only [D, l, GD, pow_two, pd_add, pd_sub, pd_mul, pd_C, pd_X, t1, t2, pderiv_lin, pderiv_rho, map_mul, map_ofNat]; ring
  have hl : ∀ a, pd a (l a) = - X := by
    intro a
    simp only [l, pd_sub, pd_mul, pd_C, pd_X, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self, map_zero, map_one]; ring
  have g1 : ∀ a, D * pd a S = ((n:PowerSeries (CPoly n))+1) * X * l a * S := fun a => GS_grad x a
  have sl : ∑ a, l a ^ 2 = D := by
    have : ∀ a, l a ^2 = C (MvPolynomial.C (x a ^2)) - 2 * X * C (MvPolynomial.C (x a) * MvPolynomial.X a) + X^2 * C (MvPolynomial.X a ^2) := by
      intro a; simp only [l, map_pow, map_mul]; ring
    rw [Finset.sum_congr rfl fun a _ => this a]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, hx]
    simp [D, GD, lin, rho]
  have sy : ∑ a, C (MvPolynomial.X a) * l a = C (lin x) - X * C (rho n) := by
    have : ∀ a, C (MvPolynomial.X a) * l a = C (MvPolynomial.C (x a) * MvPolynomial.X a) - X * C (MvPolynomial.X a ^2) := by
      intro a; simp only [l, map_pow, map_mul]; ring
    rw [Finset.sum_congr rfl fun a _ => this a]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum]
    simp [lin, rho]
  have g2 : ∀ a, D^2 * pd a (pd a S) = -((n:PowerSeries (CPoly n))+1)*X^2*D*S + ((n:PowerSeries (CPoly n))+1)*((n:PowerSeries (CPoly n))+3)*X^2*S*l a^2 := by
    intro a
    have := congrArg (pd a) (g1 a)
    simp only [pd_mul, pd_add, pd_X, pd_nat, t1, hl, pD] at this
    linear_combination D * this + ((n:PowerSeries (CPoly n))+3) * X * l a * g1 a
  have g3 : D * ∑ a, pd a (pd a S) = 2*((n:PowerSeries (CPoly n))+1)*X^2*S := by
    apply mul_left_cancel₀ hD0
    rw [← mul_assoc, ← pow_two, Finset.mul_sum, Finset.sum_congr rfl fun a _ => g2 a, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have g4 : D * ∑ a, C (MvPolynomial.X a) * pd a S = ((n:PowerSeries (CPoly n))+1) * X * S * (C (lin x) - X * C (rho n)) := by
    rw [← sy, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination C (MvPolynomial.X a) * g1 a
  have g5 : ∀ a, pd a (pd a (GT x)) = -2*X^2*S - 4*X^2*(C (MvPolynomial.X a) * pd a S) + (1-X^2*C (rho n)) * pd a (pd a S) := by
    intro a
    have t3 : pd a (-2 : PowerSeries (CPoly n)) = 0 := by
      have := pd_sub a 0 (2:PowerSeries (CPoly n)); rw [t2] at this
      have h0 : pd a (0:PowerSeries (CPoly n)) = 0 := by exact_mod_cast pd_nat a 0
      simpa [h0] using this
    have : pd a (GT x) = (-2) * X * X * C (MvPolynomial.X a) * S + (1 - X * X * C (rho n)) * pd a S := by
      simp only [GT, pow_two, pd_sub, pd_mul, pd_C, pd_X, t1, pderiv_rho, map_mul, map_ofNat]; ring
    rw [this]
    simp only [pd_add, pd_sub, pd_mul, pd_C, pd_X, t1, t3, pderiv_rho, MvPolynomial.pderiv_X_self, map_mul, map_ofNat, map_one]; ring
  apply mul_left_cancel₀ hD0
  rw [Finset.sum_congr rfl fun a _ => g5 a, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDdef : D = 1 - 2 * X * C (lin x) + X^2 * C (rho n) := rfl
  push_cast
  linear_combination (1-X^2*C (rho n)) * g3 - 4*X^2*g4 - 2*((n:PowerSeries (CPoly n))+1)*X^2*S*hDdef

lemma zon_lap {n : ℕ} (x : Fin (n+1) → ℂ) (hx : ∑ i, x i ^ 2 = 1) (j : ℕ) :
    ∑ a, MvPolynomial.pderiv a (MvPolynomial.pderiv a (zon x j)) = 0 := by
  have := congrArg (PowerSeries.coeff j) (GT_lap x hx)
  simpa [pd, map_sum, zon] using this

lemma zon_succ {n : ℕ} (x : Fin (n+1) → ℂ) (j : ℕ) : zon x (j+2) = geg x (j+2) - rho n * geg x j := by
  have : GT x = GS x - PowerSeries.X * (PowerSeries.X * (PowerSeries.C (rho n) * GS x)) := by unfold GT; ring
  rw [zon, this, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
  simp [GS]

lemma zon_zero {n : ℕ} (x : Fin (n+1) → ℂ) : zon x 0 = geg x 0 := by
  have : GT x = GS x - PowerSeries.X * (PowerSeries.X * (PowerSeries.C (rho n) * GS x)) := by unfold GT; ring
  rw [zon, this, map_sub, PowerSeries.coeff_zero_X_mul]; simp [GS]

lemma zon_one {n : ℕ} (x : Fin (n+1) → ℂ) : zon x 1 = geg x 1 := by
  have : GT x = GS x - PowerSeries.X * (PowerSeries.X * (PowerSeries.C (rho n) * GS x)) := by unfold GT; ring
  rw [zon, this, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]; simp [GS]

lemma lin_hom {n : ℕ} (x : Fin (n+1) → ℂ) : (lin x).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (MvPolynomial.isHomogeneous_C _ (x i)).mul (MvPolynomial.isHomogeneous_X ℂ i)

lemma rho_hom {n : ℕ} : (rho n).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow 2

lemma C_mul_hom {n j : ℕ} (c : ℂ) {p : CPoly n} (hp : p.IsHomogeneous j) : (MvPolynomial.C c * p).IsHomogeneous j := by
  simpa using (MvPolynomial.isHomogeneous_C _ c).mul hp

lemma geg_hom {n : ℕ} (x : Fin (n+1) → ℂ) (j : ℕ) : (geg x j).IsHomogeneous j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  match j with
  | 0 => simpa [geg] using MvPolynomial.isHomogeneous_one (Fin (n+1)) ℂ
  | 1 => exact C_mul_hom _ (lin_hom x)
  | (j+2) =>
    refine C_mul_hom _ (MvPolynomial.IsHomogeneous.sub ?_ ?_)
    · have := (C_mul_hom (2*((j:ℂ)+1)+(n+1)) (lin_hom x)).mul (ih (j+1) (by omega))
      exact (show 1+(j+1) = j+2 by omega) ▸ this
    · have := (C_mul_hom ((j:ℂ)+n+1) (rho_hom (n := n))).mul (ih j (by omega))
      exact (show 2+j = j+2 by omega) ▸ this

lemma zon_hom {n : ℕ} (x : Fin (n+1) → ℂ) (j : ℕ) : (zon x j).IsHomogeneous j := by
  match j with
  | 0 => rw [zon_zero]; exact geg_hom x 0
  | 1 => rw [zon_one]; exact geg_hom x 1
  | (j+2) =>
    rw [zon_succ]
    refine (geg_hom x _).sub ?_
    have := (rho_hom (n := n)).mul (geg_hom x j)
    exact (show 2+j = j+2 by omega) ▸ this

def HarmC {n : ℕ} (k : ℕ) (p : CPoly n) : Prop :=
  p.IsHomogeneous k ∧ (∑ i : Fin (n+1), MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0

lemma pderiv_comm' {n : ℕ} (i a : Fin (n+1)) (p : CPoly n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv a p) = MvPolynomial.pderiv a (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    have h0 : ∀ u v w : Fin (n+1), MvPolynomial.pderiv u ((Pi.single v (1:CPoly n) : Fin (n+1) → CPoly n) w) = 0 := by
      intro u v w; rw [Pi.single_apply]; split_ifs <;> simp
    simp only [Derivation.leibniz, map_add, smul_eq_mul, MvPolynomial.pderiv_X, hp, h0]
    ring

lemma HarmC.pderiv {n k : ℕ} {p : CPoly n} (h : HarmC k p) (a : Fin (n+1)) : HarmC (k-1) (MvPolynomial.pderiv a p) := by
  refine ⟨h.1.pderiv, ?_⟩
  have := congrArg (MvPolynomial.pderiv a) h.2
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_comm' i a, pderiv_comm' i a]

lemma cint_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → CPoly n) : cint (∑ i ∈ s, f i) = ∑ i ∈ s, cint (f i) :=
  map_sum (cintL n) f s

lemma cint_C_mul {n : ℕ} (c : ℂ) (q : CPoly n) : cint (MvPolynomial.C c * q) = c * cint q := by
  rw [← MvPolynomial.smul_eq_C_mul, cint_smul]

lemma cint_nsmul {n : ℕ} (c : ℕ) (q : CPoly n) : cint (c • q) = c * cint q := by
  have : cint (c • q) = c • cint q := map_nsmul (cintL n) c q
  rw [this, nsmul_eq_mul]

lemma orth {n : ℕ} (hn : 1 ≤ n) (g : ℕ) : ∀ (j : ℕ) (u q : CPoly n), g < j → HarmC j u → q.IsHomogeneous g → cint (q*u) = 0 := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro j u q hgj hu hq
  match g, ih, hgj, hq with
  | 0, _, hgj, hq =>
    obtain ⟨c, rfl⟩ : ∃ c, q = MvPolynomial.C c := ⟨_, (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hq.totalDegree_le))⟩
    rw [cint_C_mul]
    have h1 := congrArg cint hu.1.sum_X_mul_pderiv
    rw [cint_sum, cint_nsmul] at h1
    have h2 : ((n:ℂ)+((j-1:ℕ):ℂ)) * ∑ a, cint (MvPolynomial.X a * MvPolynomial.pderiv a u) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => cint_div a _ hu.1.pderiv, ← cint_sum, hu.2]
      exact map_zero (cintL n)
    rw [h1] at h2
    have h3 : ((n:ℂ)+((j-1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (by omega : n + (j-1) ≠ 0)
    have h4 : (j:ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have := (mul_eq_zero.1 h2).resolve_left h3
    rw [(mul_eq_zero.1 this).resolve_left h4, mul_zero]
  | g+1, ih, hgj, hq =>
    have h1 := congrArg (fun r => cint (r * u)) hq.sum_X_mul_pderiv
    simp only [Finset.sum_mul, cint_sum, smul_mul_assoc, cint_nsmul] at h1
    have h2 : ∀ a, cint (MvPolynomial.X a * MvPolynomial.pderiv a q * u) = 0 := by
      intro a
      have hh : (MvPolynomial.pderiv a q * u).IsHomogeneous (g + j) := hq.pderiv.mul hu.1
      have := cint_div a _ hh
      rw [Derivation.leibniz, cint_add, smul_eq_mul, smul_eq_mul, mul_comm u,
        ih g (by omega) (j-1) _ _ (by omega) (hu.pderiv a) hq.pderiv,
        ih (g-1) (by omega) j _ _ (by omega) hu (hq.pderiv (i := a)).pderiv, add_zero] at this
      rw [mul_assoc]
      refine (mul_eq_zero.1 this).resolve_left ?_
      exact_mod_cast (by omega : n + (g+j) ≠ 0)
    rw [Finset.sum_eq_zero fun a _ => h2 a] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero g)

noncomputable def cR (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | (j+1) => cR n j * ((j+1)/(2*j+n+1))

lemma cR_pos (n j : ℕ) : 0 < cR n j := by
  induction j with
  | zero => simp [cR]
  | succ j ih => rw [cR]; positivity

lemma cint_one {n : ℕ} : cint (1 : CPoly n) = 1 := by
  haveI := surface_prob n
  simp [cint, cv]

lemma funk {n : ℕ} (hn : 1 ≤ n) (x : Fin (n+1) → ℂ) (j : ℕ) : ∀ u : CPoly n, HarmC j u →
    cint (lin x ^ j * u) = cR n j * MvPolynomial.eval x u := by
  induction j with
  | zero =>
    intro u hu
    obtain ⟨c, rfl⟩ : ∃ c, u = MvPolynomial.C c := ⟨_, (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hu.1.totalDegree_le))⟩
    have := cint_C_mul (n := n) c 1
    rw [cint_one, mul_one, mul_one] at this
    simp [cR, this]
  | succ j ih =>
    intro u hu
    have e : lin x ^ (j+1) * u = ∑ a, MvPolynomial.C (x a) * (MvPolynomial.X a * (lin x ^ j * u)) := by
      rw [pow_succ', lin, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hN : ((n:ℂ) + ((j + (j+1) : ℕ):ℂ)) ≠ 0 := by exact_mod_cast (by omega : n + (j+(j+1)) ≠ 0)
    have h2 : ∀ a, ((n:ℂ) + ((j + (j+1) : ℕ):ℂ)) * cint (MvPolynomial.X a * (lin x ^ j * u)) = cR n j * MvPolynomial.eval x (MvPolynomial.pderiv a u) := by
      intro a
      have hh : (lin x ^ j * u).IsHomogeneous (j + (j+1)) := by
        have := ((lin_hom x).pow j).mul hu.1
        simpa using this
      rw [cint_div a _ hh, Derivation.leibniz, cint_add, smul_eq_mul, smul_eq_mul, ih _ (hu.pderiv a)]
      have : cint (u * MvPolynomial.pderiv a (lin x ^ j)) = 0 := by
        rw [Derivation.leibniz_pow, pderiv_lin, smul_eq_mul, mul_smul_comm, cint_nsmul,
          show u * (lin x ^ (j-1) * MvPolynomial.C (x a)) = MvPolynomial.C (x a) * (lin x^(j-1) * u) by ring, cint_C_mul,
          orth hn (j-1) (j+1) u _ (by omega) hu (by simpa using (lin_hom x).pow (j-1))]
        simp
      rw [this, add_zero]
    have h3 := congrArg (MvPolynomial.eval x) hu.1.sum_X_mul_pderiv
    simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h3
    rw [e, cint_sum]
    simp only [cint_C_mul]
    apply mul_left_cancel₀ hN
    rw [Finset.mul_sum]
    have : ∀ a, ((n:ℂ) + ((j + (j+1) : ℕ):ℂ)) * (x a * cint (MvPolynomial.X a * (lin x ^ j * u))) = cR n j * (x a * MvPolynomial.eval x (MvPolynomial.pderiv a u)) := by
      intro a; linear_combination x a * h2 a
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, h3, cR]
    have hN' : (2*(j:ℂ)+n+1) ≠ 0 := by intro h; apply hN; push_cast; linear_combination h
    have hq : ((n:ℂ) + ((j + (j+1) : ℕ):ℂ)) = 2*(j:ℂ)+n+1 := by push_cast; ring
    rw [hq]
    push_cast
    field_simp
    rw [eq_div_iff (by intro h; apply hN'; linear_combination h)]

lemma geg_lead {n : ℕ} (x : Fin (n+1) → ℂ) (j : ℕ) : ∃ r : CPoly n, r.IsHomogeneous (j-2) ∧ (j < 2 → r = 0) ∧
    geg x j = MvPolynomial.C (((cR n j)⁻¹ : ℝ) : ℂ) * lin x ^ j + rho n * r := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  match j with
  | 0 => exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun _ => rfl, by simp [geg, cR]⟩
  | 1 => exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun _ => rfl, by simp [geg, cR]⟩
  | (j+2) =>
    obtain ⟨r, hr, hr0, h⟩ := ih (j+1) (by omega)
    refine ⟨MvPolynomial.C (((j:ℂ)+2)⁻¹) * (MvPolynomial.C (2*((j:ℂ)+1)+(n+1)) * (lin x * r) - MvPolynomial.C ((j:ℂ)+n+1) * geg x j), ?_, fun h => by omega, ?_⟩
    · refine C_mul_hom _ ((C_mul_hom _ ?_).sub (C_mul_hom _ (geg_hom x j)))
      by_cases hj : j = 0
      · rw [hr0 (by omega), mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      · have := (lin_hom x).mul hr
        exact (show 1+(j+1-2) = j+2-2 by omega) ▸ this
    · rw [geg, h]
      have : ((cR n (j+2))⁻¹ : ℝ) = ((j:ℝ)+2)⁻¹ * (2*((j:ℝ)+1)+(n+1)) * (cR n (j+1))⁻¹ := by
        have := (cR_pos n (j+1)).ne'
        rw [show cR n (j+2) = cR n (j+1) * ((((j+1:ℕ):ℝ)+1)/(2*((j+1:ℕ):ℝ)+n+1)) from rfl]
        have h2 : (2*((j:ℝ)+1)+(n+1)) ≠ 0 := by positivity
        have h3 : (2*((j:ℝ)+1)+n+1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      rw [this]
      push_cast
      simp only [map_mul]
      ring

/-- reproducing property -/
lemma zon_repr {n : ℕ} (hn : 1 ≤ n) (x : Fin (n+1) → ℂ) (j : ℕ) (u : CPoly n) (hu : HarmC j u) :
    cint (zon x j * u) = MvPolynomial.eval x u := by
  have h1 : cint (geg x j * u) = MvPolynomial.eval x u := by
    obtain ⟨r, hr, hr0, h⟩ := geg_lead x j
    have hc : ((cR n j : ℝ):ℂ) ≠ 0 := by exact_mod_cast (cR_pos n j).ne'
    have h0 : cint (r * u) = 0 := by
      by_cases hj : j < 2
      · rw [hr0 hj, zero_mul]; exact map_zero (cintL n)
      · exact orth hn (j-2) j u r (by omega) hu hr
    rw [h, add_mul, cint_add, mul_assoc, mul_assoc, cint_rho, h0, add_zero, cint_C_mul, funk hn x j u hu]
    push_cast; field_simp
  match j with
  | 0 => rw [zon_zero, h1]
  | 1 => rw [zon_one, h1]
  | (j+2) =>
    rw [zon_succ, sub_mul, sub_eq_add_neg, cint_add, h1, mul_assoc]
    have : cint (-(rho n * (geg x j * u))) = - cint (rho n * (geg x j * u)) := map_neg (cintL n) _
    rw [this, cint_rho, orth hn j (j+2) u _ (by omega) hu (geg_hom x j)]; simp

/-- coefficients of (1-X)^(-z) -/
noncomputable def bc (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | (j+1) => bc z j * ((z + j)/(j+1))

lemma bc_zero (j : ℕ) : bc 0 (j+1) = 0 := by
  induction j with
  | zero => simp [bc]
  | succ j ih => rw [bc, ih, zero_mul]

lemma bc_diff (j : ℕ) : Differentiable ℂ (fun z => bc z j) := by
  induction j with
  | zero => exact differentiable_const _
  | succ j ih =>
    exact ih.mul ((differentiable_id.add_const _).div_const _)

lemma bc_line (γ : ℝ) (j : ℕ) : ‖bc (1 + γ * Complex.I) j‖ ≤ Real.exp (γ^2) := by
  have h1 : ∀ j : ℕ, ‖(1 + (γ:ℂ) * Complex.I + j)/((j:ℂ)+1)‖^2 ≤ Real.exp (γ^2/((j:ℝ)+1)^2) := by
    intro j
    have : ‖(1 + (γ:ℂ) * Complex.I + j)/((j:ℂ)+1)‖^2 = 1 + γ^2/((j:ℝ)+1)^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply]
      have : ((j:ℝ)+1) ≠ 0 := by positivity
      simp
      field_simp
      ring
    rw [this]
    have := Real.add_one_le_exp (γ^2/((j:ℝ)+1)^2); linarith
  have key : ∀ j : ℕ, ‖bc (1 + γ * Complex.I) (j+1)‖^2 ≤ Real.exp (γ^2 * (2 - 1/((j:ℝ)+1))) := by
    intro j
    induction j with
    | zero =>
      rw [bc, norm_mul, mul_pow]
      refine le_trans (by simpa [bc] using h1 0) (Real.exp_le_exp.2 (by norm_num))
    | succ j ih =>
      rw [bc, norm_mul, mul_pow]
      refine (mul_le_mul ih (h1 (j+1)) (by positivity) (by positivity)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : 1/(((j+1:ℕ):ℝ)+1)^2 ≤ 1/((j:ℝ)+1) - 1/(((j+1:ℕ):ℝ)+1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h3 := mul_le_mul_of_nonneg_left this (sq_nonneg γ)
      rw [div_eq_mul_one_div (γ^2)]
      linarith
  match j with
  | 0 => simp only [bc, norm_one]; exact Real.one_le_exp (sq_nonneg _)
  | (j+1) =>
    have h2 : ‖bc (1 + γ * Complex.I) (j+1)‖^2 ≤ (Real.exp (γ^2))^2 := by
      refine (key j).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : 0 ≤ 1/((j:ℝ)+1) := by positivity
      push_cast
      nlinarith [mul_nonneg (sq_nonneg γ) this]
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- absolutely convergent power series on the unit disc -/
def PS (f : ℂ → ℂ) (c : PowerSeries ℂ) : Prop :=
  ∀ r : ℂ, ‖r‖ < 1 → Summable (fun j => ‖PowerSeries.coeff j c * r^j‖) ∧ HasSum (fun j => PowerSeries.coeff j c * r^j) (f r)

lemma PS.mul {f g : ℂ → ℂ} {c d : PowerSeries ℂ} (hf : PS f c) (hg : PS g d) : PS (fun r => f r * g r) (c*d) := by
  intro r hr
  have e : ∀ j, PowerSeries.coeff j (c*d) * r^j = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal j,
      (PowerSeries.coeff kl.1 c * r^kl.1) * (PowerSeries.coeff kl.2 d * r^kl.2) := by
    intro j
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm (hf r hr).1 (hg r hr).1
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf r hr).1 (hg r hr).1
  simp only [e]
  refine ⟨h1, ?_⟩
  rw [(hf r hr).2.tsum_eq, (hg r hr).2.tsum_eq] at h2
  rw [h2]
  exact h1.of_norm.hasSum

lemma bc_eq_choose (z : ℂ) (j : ℕ) : bc z j = Ring.choose (z + j - 1) j := by
  have h : ∀ j : ℕ, (j.factorial : ℂ) * bc z j = (ascPochhammer ℂ j).eval z := by
    intro j
    induction j with
    | zero => simp [bc]
    | succ j ih =>
      rw [ascPochhammer_succ_eval, ← ih, bc, Nat.factorial_succ]
      have : ((j:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      push_cast; field_simp
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (z + j - 1) j
  rw [nsmul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer] at h2
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  apply mul_left_cancel₀ hf
  rw [h, ← h2]
  rw [show z + (j:ℂ) - 1 - j + 1 = z by ring, Polynomial.ascPochhammer_smeval_eq_eval]

lemma PS_bin (z w : ℂ) (hw : ‖w‖ ≤ 1) : PS (fun r => (1 - w*r)^(-z)) (PowerSeries.mk fun j => bc z j * w^j) := by
  intro r hr
  have hb := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero z
  have hwr : ‖w * r‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg r, norm_nonneg w]
  have hm : w * r ∈ Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm]
    simpa using ENNReal.ofReal_lt_one.2 hwr
  have h1 := hb.hasSum hm
  have h2 := hb.r_le
  have e : ∀ j, PowerSeries.coeff j (PowerSeries.mk fun j => bc z j * w^j) * r^j =
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (z + ↑n - 1) n) j (fun _ => w*r) := by
    intro j
    simp [FormalMultilinearSeries.ofScalars, ← bc_eq_choose, mul_pow]; ring
  simp only [e]
  constructor
  · exact FormalMultilinearSeries.summable_norm_apply _ (Metric.eball_subset_eball h2 hm)
  · have h3 : (1 - w*r)^(-z) = 1/(1-(0+w*r))^z := by rw [zero_add, Complex.cpow_neg, one_div]
    rw [h3]; exact h1

lemma PS_even {f : ℂ → ℂ} (c : ℕ → ℂ) (h : PS f (PowerSeries.mk c)) :
    PS (fun r => f (r^2)) (PowerSeries.mk fun j => if Even j then c (j/2) else 0) := by
  intro r hr
  have hr2 : ‖r^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  obtain ⟨h1, h2⟩ := h _ hr2
  have inj : Function.Injective (fun i : ℕ => 2*i) := fun a b h => by simpa using h
  have hz : ∀ x ∉ Set.range (fun i : ℕ => 2*i), PowerSeries.coeff x (PowerSeries.mk fun j => if Even j then c (j/2) else 0) * r^x = 0 := by
    intro x hx
    have : ¬ Even x := fun ⟨y, hy⟩ => hx ⟨y, by simp only; omega⟩
    simp [this]
  have ec : ∀ i, PowerSeries.coeff (2*i) (PowerSeries.mk fun j => if Even j then c (j/2) else 0) * r^(2*i) = PowerSeries.coeff i (PowerSeries.mk c) * (r^2)^i := by
    intro i; simp [pow_mul]
  constructor
  · rw [← inj.summable_iff (fun x hx => by rw [hz x hx, norm_zero])]
    simpa only [Function.comp_def, ec] using h1
  · rw [← inj.hasSum_iff hz]
    simpa only [Function.comp_def, ec] using h2

/-- Cauchy estimate with the mean value on a circle. -/
lemma PS_coeff_le {f : ℂ → ℂ} {c : PowerSeries ℂ} (h : PS f c) (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (k : ℕ) :
    ‖PowerSeries.coeff k c‖ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2 * Real.pi, ‖f (circleMap 0 R θ)‖) * R⁻¹ ^ k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun j => PowerSeries.coeff j c
  have hp : HasFPowerSeriesOnBall f p 0 1 := by
    refine ⟨?_, by norm_num, ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
      have hr' : ‖((r:ℝ):ℂ)‖ < 1 := by simpa using hr
      refine p.le_radius_of_summable_norm ?_
      refine ((h _ hr').1).congr fun j => ?_
      simp [p, FormalMultilinearSeries.ofScalars_norm]
    · intro y hy
      have hy' : ‖y‖ < 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm] at hy
        exact ENNReal.ofReal_lt_one.1 hy
      rw [zero_add]
      refine ((h _ hy').2).congr_fun ?_
      intro j
      simp [p, FormalMultilinearSeries.ofScalars]
  have hd : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    have := hp.differentiableOn
    refine this.mono ?_
    intro y hy
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_lt_one.2 (by simpa using hy)
  have hdc : DiffContOnCl ℂ f (Metric.ball 0 ((⟨R, hR.le⟩ : NNReal) : ℝ)) := by
    apply DifferentiableOn.diffContOnCl
    refine hd.mono ?_
    refine Metric.closure_ball_subset_closedBall.trans ?_
    exact Metric.closedBall_subset_ball hR1
  have h3 := hdc.hasFPowerSeriesOnBall (by exact_mod_cast hR)
  have h4 := h3.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  have h5 := norm_cauchyPowerSeries_le f 0 R k
  rw [abs_of_pos hR] at h5
  refine le_trans (le_of_eq ?_) h5
  change _ = ‖cauchyPowerSeries f 0 R k‖
  rw [show cauchyPowerSeries f 0 R = p from h4]
  simp [p, FormalMultilinearSeries.ofScalars_norm]

noncomputable def ec (z : ℂ) (p : ℕ) : ℂ := if Even p then bc z (p/2) else 0

lemma ec_zero (p : ℕ) : ec 0 p = if p = 0 then 1 else 0 := by
  unfold ec
  by_cases h : p = 0
  · subst h; simp [bc]
  · by_cases he : Even p
    · obtain ⟨q, hq⟩ : ∃ q, p/2 = q+1 := ⟨p/2-1, by obtain ⟨y, hy⟩ := he; omega⟩
      simp [he, h, hq, bc_zero]
    · simp [h, he]

noncomputable def cx {n : ℕ} (x : Sphere n) : Fin (n+1) → ℂ := fun i => ((x.1 i : ℝ) : ℂ)

lemma cx_sq {n : ℕ} (x : Sphere n) : ∑ i, cx x i ^ 2 = 1 := by
  have := cv_rho x
  simpa [cv, rho, cx] using this

lemma cv_lin_real {n : ℕ} (x y : Sphere n) : ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ cv (lin (cx x)) y = t := by
  refine ⟨∑ i, x.1 i * y.1 i, ?_, ?_, by simp [cv, lin, cx]⟩
  · have h : 0 ≤ ∑ i, (x.1 i + y.1 i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : ∑ i, (x.1 i + y.1 i)^2 = ∑ i, x.1 i^2 + 2 * ∑ i, x.1 i * y.1 i + ∑ i, y.1 i^2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, sphere_sq, sphere_sq] at h; linarith
  · have h : 0 ≤ ∑ i, (x.1 i - y.1 i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : ∑ i, (x.1 i - y.1 i)^2 = ∑ i, x.1 i^2 - 2 * ∑ i, x.1 i * y.1 i + ∑ i, y.1 i^2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, sphere_sq, sphere_sq] at h; linarith

open PowerSeries in
lemma bin_ode (a w : ℂ) : (1 - X * C w) * derivative ℂ (mk fun j => bc a j * w^j) = C (a*w) * (mk fun j => bc a j * w^j) := by
  have : (1 - X * C w) * derivative ℂ (mk fun j => bc a j * w^j) = derivative ℂ (mk fun j => bc a j * w^j)
     - X * (C w * derivative ℂ (mk fun j => bc a j * w^j)) := by ring
  rw [this]
  ext1 j
  match j with
  | 0 => simp only [map_sub, coeff_zero_X_mul, coeff_C_mul, coeff_derivative, coeff_mk]; simp [bc]
  | (j+1) =>
    simp only [map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_derivative, coeff_mk, bc]
    have h1 : ((j:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h2 : ((j:ℂ)+1+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j+1)
    push_cast
    field_simp
    ring

/-- factorization of the evaluated generating series -/
lemma GS_factor {n : ℕ} (x y : Sphere n) (w w' : ℂ) (h1 : w * w' = 1) (h2 : w + w' = 2 * cv (lin (cx x)) y) :
    (PowerSeries.mk fun j => bc (((n:ℂ)+1)/2) j * w^j) * (PowerSeries.mk fun j => bc (((n:ℂ)+1)/2) j * w'^j)
      = PowerSeries.mk fun j => cv (geg (cx x) j) y := by
  let ev : CPoly n →+* ℂ := MvPolynomial.eval (fun i => ((y.1 i : ℝ) : ℂ))
  set t := cv (lin (cx x)) y with ht
  have hrho : ev (rho n) = 1 := cv_rho y
  have hlin : ev (lin (cx x)) = t := rfl
  have e1 : (PowerSeries.mk fun j => cv (geg (cx x) j) y) = PowerSeries.map ev (GS (cx x)) := by
    ext j; simp [GS, cv, ev]
  have e2 : ∀ F : PowerSeries (CPoly n), PowerSeries.map ev (PowerSeries.derivative (CPoly n) F) = PowerSeries.derivative ℂ (PowerSeries.map ev F) := by
    intro F; ext j; simp [PowerSeries.coeff_derivative]
  have o := congrArg (PowerSeries.map ev) (GS_ode (cx x))
  rw [map_mul, e2, ← e1] at o
  simp only [GD, map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C, hrho, hlin, map_natCast, map_ofNat] at o
  rw [← e1] at o
  have b1 := bin_ode (((n:ℂ)+1)/2) w
  have b2 := bin_ode (((n:ℂ)+1)/2) w'
  have c1 : PowerSeries.C w * PowerSeries.C w' = 1 := by rw [← map_mul, h1, map_one]
  have c2 : PowerSeries.C w + PowerSeries.C w' = 2 * PowerSeries.C t := by
    rw [← map_add, h2, map_mul, map_ofNat]
  have c3 : 2 * PowerSeries.C (((n:ℂ)+1)/2) = (n:PowerSeries ℂ) + 1 := by
    have : (n:PowerSeries ℂ) + 1 = PowerSeries.C ((n:ℂ)+1) := by simp
    rw [this, ← map_ofNat (PowerSeries.C) 2, ← map_mul]; congr 1; ring
  rw [map_mul] at b1 b2
  have g1 : PowerSeries.coeff 0 (PowerSeries.mk fun j => bc (((n:ℂ)+1)/2) j * w^j) = 1 := by simp [bc]
  have g2 : PowerSeries.coeff 0 (PowerSeries.mk fun j => bc (((n:ℂ)+1)/2) j * w'^j) = 1 := by simp [bc]
  have g3 : PowerSeries.coeff 0 (PowerSeries.mk fun j => cv (geg (cx x) j) y) = 1 := by simp [cv, geg]
  generalize (PowerSeries.mk fun j => bc (((n:ℂ)+1)/2) j * w^j) = B at *
  generalize (PowerSeries.mk fun j => bc (((n:ℂ)+1)/2) j * w'^j) = B' at *
  generalize (PowerSeries.mk fun j => cv (geg (cx x) j) y) = S at *
  rw [← sub_eq_zero]
  apply ode_uniq (1 - 2 * PowerSeries.X * PowerSeries.C t + PowerSeries.X^2) (((n:PowerSeries ℂ)+1) * (PowerSeries.C t - PowerSeries.X)) _ (by simp)
  · rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hD : (1 - 2 * PowerSeries.X * PowerSeries.C t + PowerSeries.X^2 : PowerSeries ℂ) = (1 - PowerSeries.X * PowerSeries.C w) * (1 - PowerSeries.X * PowerSeries.C w') := by
      linear_combination PowerSeries.X * c2 - PowerSeries.X^2 * c1
    have o' : (1 - 2 * PowerSeries.X * PowerSeries.C t + PowerSeries.X^2 : PowerSeries ℂ) * PowerSeries.derivative ℂ S = ((n:PowerSeries ℂ)+1) * (PowerSeries.C t - PowerSeries.X) * S := by
      linear_combination o
    rw [mul_sub, o', hD]
    linear_combination (1 - PowerSeries.X * PowerSeries.C w') * B' * b1 + (1 - PowerSeries.X * PowerSeries.C w) * B * b2
      + PowerSeries.C (((n:ℂ)+1)/2) * B * B' * (c2 - 2 * PowerSeries.X * c1) + (PowerSeries.C t - PowerSeries.X) * B * B' * c3
  · rw [map_sub, PowerSeries.coeff_mul]; simp only [Finset.HasAntidiagonal.antidiagonal]
    simp [g3]
    simp at g1 g2
    simp [g1, g2]

lemma PS.congr {f g : ℂ → ℂ} {c : PowerSeries ℂ} (hf : PS f c) (h : ∀ r, f r = g r) : PS g c := by
  have : f = g := funext h
  rwa [← this]

lemma PS_one_sub_sq : PS (fun r => 1 - r^2) (1 - PowerSeries.X^2) := by
  intro r hr
  have hs : ∀ j ∉ Finset.range 3, PowerSeries.coeff j (1 - PowerSeries.X^2 : PowerSeries ℂ) * r^j = 0 := by
    intro j hj
    have h1 : j ≠ 0 := fun h => hj (by simp [h])
    have h2 : j ≠ 2 := fun h => hj (by simp [h])
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, h1, h2]
  constructor
  · exact summable_of_ne_finset_zero (s := Finset.range 3) fun j hj => by rw [hs j hj, norm_zero]
  · have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hs
    have e : ∑ j ∈ Finset.range 3, PowerSeries.coeff j (1 - PowerSeries.X^2 : PowerSeries ℂ) * r^j = 1 - r^2 := by
      simp [Finset.sum_range_succ, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]; ring
    rw [e] at h; exact h

lemma arc_bound (R φ : ℝ) (hR : 1/2 ≤ R) (hR1 : R < 1) (hφ : |φ| ≤ Real.pi) :
    ((1-R) + |φ|)/Real.pi ≤ ‖(1:ℂ) - circleMap 0 R φ‖ := by
  have hpi := Real.pi_gt_three
  have h1 : ‖(1:ℂ) - circleMap 0 R φ‖^2 = (1-R)^2 + 2*R*(1-Real.cos φ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [circleMap, Complex.exp_re, Complex.exp_im]
    linear_combination R^2 * Real.sin_sq_add_cos_sq φ
  have h2 : Real.cos φ ≤ 1 - 2/Real.pi^2*φ^2 := by
    have q1 := Real.mul_abs_le_abs_sin (x := φ/2) (by rw [abs_div, abs_two]; linarith)
    have q2 : Real.cos φ = 1 - 2 * Real.sin (φ/2)^2 := by
      have := Real.cos_sq_add_sin_sq (φ/2)
      have h := Real.cos_two_mul (φ/2)
      rw [show 2*(φ/2) = φ by ring] at h
      rw [h]; linarith
    have q3 : (2/Real.pi*|φ/2|)^2 ≤ |Real.sin (φ/2)|^2 := by gcongr
    rw [sq_abs, mul_pow, sq_abs] at q3
    have q4 : (2/Real.pi)^2*(φ/2)^2 = 1/Real.pi^2*φ^2 := by ring
    rw [q4] at q3
    have q5 : 2/Real.pi^2*φ^2 = 2*(1/Real.pi^2*φ^2) := by ring
    rw [q2, q5]; linarith
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [h1, div_pow, div_le_iff₀ (by positivity)]
  have h3 : 2/Real.pi^2*φ^2 ≤ 1 - Real.cos φ := by linarith
  have h4 : 2/Real.pi^2*φ^2 ≤ 2*R*(1 - Real.cos φ) := by
    have : 0 ≤ 2/Real.pi^2*φ^2 := by positivity
    nlinarith
  have h5 : ((1-R)^2 + 2/Real.pi^2*φ^2) * Real.pi^2 ≤ ((1-R)^2 + 2*R*(1 - Real.cos φ)) * Real.pi^2 := by gcongr
  have h6 : ((1-R)^2 + 2/Real.pi^2*φ^2) * Real.pi^2 = (1-R)^2 * Real.pi^2 + 2*φ^2 := by field_simp
  have h7 : |φ|^2 = φ^2 := sq_abs φ
  nlinarith [sq_nonneg ((1-R) - |φ|), mul_nonneg (sq_nonneg (1-R)) (by nlinarith : 0 ≤ Real.pi^2-2)]

lemma half_int (a h : ℝ) (ha : 1 < a) (hh : 0 < h) : ∫ φ in (0:ℝ)..Real.pi, (h + φ)^(-a) ≤ h^(1-a)/(a-1) := by
  have hpi := Real.pi_pos
  rw [intervalIntegral.integral_comp_add_left (fun x => x^(-a)) h, integral_rpow]
  · rw [show -a+1 = -(a-1) by ring, show 1-a = -(a-1) by ring, div_neg, ← neg_div]
    have : 0 ≤ (h+Real.pi)^(-(a-1)) := by positivity
    rw [add_zero]
    gcongr
    all_goals linarith
  · right
    refine ⟨by linarith, ?_⟩
    rw [Set.uIcc_of_le (by linarith)]
    intro h0; have := h0.1; linarith

lemma circ_ne (R φ : ℝ) (hR : 0 ≤ R) (hR1 : R < 1) (w : ℂ) (hw : ‖w‖ = 1) : (1:ℂ) - w * circleMap 0 R φ ≠ 0 := by
  intro h
  have : w * circleMap 0 R φ = 1 := (sub_eq_zero.1 h).symm
  have h2 := congrArg norm this
  rw [norm_mul, hw] at h2
  simp [abs_of_nonneg hR] at h2
  linarith

lemma circ_cont (a R : ℝ) (hR : 0 ≤ R) (hR1 : R < 1) (w : ℂ) (hw : ‖w‖ = 1) :
    Continuous fun φ => ‖(1:ℂ) - w * circleMap 0 R φ‖^(-a) := by
  refine Continuous.rpow_const ?_ (fun φ => Or.inl (norm_ne_zero_iff.2 (circ_ne R φ hR hR1 w hw)))
  exact (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 R))).norm

lemma circ_int (a R : ℝ) (ha : 1 < a) (hR : 1/2 ≤ R) (hR1 : R < 1) (ψ : ℝ) :
    ∫ φ in (0:ℝ)..2*Real.pi, ‖(1:ℂ) - Complex.exp (ψ * Complex.I) * circleMap 0 R φ‖^(-a) ≤ 2 * Real.pi^a * ((1-R)^(1-a)/(a-1)) := by
  have hpi := Real.pi_pos
  have h0 : ∀ φ, Complex.exp (ψ * Complex.I) * circleMap 0 R φ = circleMap 0 R (φ + ψ) := by
    intro φ; simp only [circleMap, zero_add]; push_cast; rw [add_mul, Complex.exp_add]; ring
  simp only [h0]
  have hper : Function.Periodic (fun φ => ‖(1:ℂ) - circleMap 0 R φ‖^(-a)) (2*Real.pi) := by
    intro φ; simp only [periodic_circleMap 0 R φ]
  rw [intervalIntegral.integral_comp_add_right (fun φ => ‖(1:ℂ) - circleMap 0 R φ‖^(-a)) ψ, zero_add,
    show 2*Real.pi+ψ = ψ + 2*Real.pi by ring, hper.intervalIntegral_add_eq ψ (-Real.pi), show -Real.pi+2*Real.pi = Real.pi by ring]
  have hc : Continuous fun φ => ‖(1:ℂ) - circleMap 0 R φ‖^(-a) := by simpa using circ_cont a R (by linarith) hR1 1 (by simp)
  have hii : ∀ u v, IntervalIntegrable (fun φ => ‖(1:ℂ) - circleMap 0 R φ‖^(-a)) MeasureTheory.volume u v := fun u v => hc.intervalIntegrable u v
  have hpt : ∀ φ, |φ| ≤ Real.pi → ‖(1:ℂ) - circleMap 0 R φ‖^(-a) ≤ Real.pi^a * ((1-R)+|φ|)^(-a) := by
    intro φ hφ
    have h1 := arc_bound R φ hR hR1 hφ
    have h2 : 0 < (1-R)+|φ| := by have := abs_nonneg φ; linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow h2.le hpi.le, Real.rpow_neg hpi.le, div_inv_eq_mul, mul_comm]
  have hcont2 : ContinuousOn (fun φ : ℝ => Real.pi^a * ((1-R)+φ)^(-a)) (Set.uIcc 0 Real.pi) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun φ hφ => Or.inl ?_)
    rw [Set.uIcc_of_le hpi.le] at hφ
    have := hφ.1; linarith
  have hhalf : ∫ φ in (0:ℝ)..Real.pi, Real.pi^a * ((1-R)+φ)^(-a) ≤ Real.pi^a * ((1-R)^(1-a)/(a-1)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (half_int a (1-R) ha (by linarith)) (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ 0) (hii 0 _)]
  have p1 : ∫ φ in (0:ℝ)..Real.pi, ‖(1:ℂ) - circleMap 0 R φ‖^(-a) ≤ Real.pi^a * ((1-R)^(1-a)/(a-1)) := by
    refine le_trans (intervalIntegral.integral_mono_on hpi.le (hii _ _) hcont2.intervalIntegrable ?_) hhalf
    intro φ hφ
    have := hpt φ (by rw [abs_of_nonneg hφ.1]; exact hφ.2)
    rwa [abs_of_nonneg hφ.1] at this
  have p2 : ∫ φ in (-Real.pi)..0, ‖(1:ℂ) - circleMap 0 R φ‖^(-a) ≤ Real.pi^a * ((1-R)^(1-a)/(a-1)) := by
    have e := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (fun φ => ‖(1:ℂ) - circleMap 0 R φ‖^(-a))
    rw [neg_zero] at e
    rw [← e]
    refine le_trans (intervalIntegral.integral_mono_on hpi.le ((hc.comp continuous_neg).intervalIntegrable _ _) hcont2.intervalIntegrable ?_) hhalf
    intro φ hφ
    have := hpt (-φ) (by rw [abs_neg, abs_of_nonneg hφ.1]; exact hφ.2)
    rwa [abs_neg, abs_of_nonneg hφ.1] at this
  linarith

lemma F_bound (a γ : ℝ) (ha : 1 < a) (w w' r : ℂ) (hw : w * w' = 1) (h1 : ‖w‖ = 1) (hr : ‖r‖ < 1)
    (hu : 1 - w*r ≠ 0) (hv : 1 - w'*r ≠ 0) :
    ‖(1 - r^2)^(-(1 - (a:ℂ) + γ * Complex.I)) * ((1 - r^2) * ((1 - w*r)^(-(a:ℂ)) * (1 - w'*r)^(-(a:ℂ))))‖
      ≤ Real.exp (Real.pi * |γ|) * 2^a * (‖1 - w*r‖^(-a) + ‖1 - w'*r‖^(-a)) := by
  have hq : (1 - r^2) ≠ 0 := by
    intro h
    have : r^2 = 1 := (sub_eq_zero.1 h).symm
    have h2 := congrArg norm this
    rw [norm_pow, norm_one] at h2
    nlinarith [norm_nonneg r]
  have b1 : ‖(1 - r^2)^(-(1 - (a:ℂ) + γ * Complex.I))‖ ≤ ‖1 - r^2‖^(a-1) * Real.exp (Real.pi * |γ|) := by
    refine (Complex.norm_cpow_le _ _).trans ?_
    have e1 : (-(1 - (a:ℂ) + γ * Complex.I)).re = a - 1 := by simp
    have e2 : (-(1 - (a:ℂ) + γ * Complex.I)).im = -γ := by simp
    rw [e1, e2, div_eq_mul_inv, ← Real.exp_neg]
    gcongr
    have := Complex.abs_arg_le_pi (1 - r^2)
    calc -(Complex.arg (1-r^2) * -γ) ≤ |Complex.arg (1-r^2) * γ| := by rw [mul_neg, neg_neg]; exact le_abs_self _
      _ ≤ Real.pi * |γ| := by rw [abs_mul]; gcongr
  have b2 : ‖(1 - w*r)^(-(a:ℂ))‖ = ‖1 - w*r‖^(-a) := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
  have b3 : ‖(1 - w'*r)^(-(a:ℂ))‖ = ‖1 - w'*r‖^(-a) := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
  have pu : 0 < ‖1 - w*r‖ := norm_pos_iff.2 hu
  have pv : 0 < ‖1 - w'*r‖ := norm_pos_iff.2 hv
  have pq : 0 < ‖1 - r^2‖ := norm_pos_iff.2 hq
  have tri : ‖1 - r^2‖ ≤ ‖1 - w*r‖ + ‖1 - w'*r‖ := by
    have : 1 - r^2 = (1 - w*r) + (w*r)*(1 - w'*r) := by linear_combination r^2 * hw
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, h1, one_mul]
    nlinarith
  rw [norm_mul, norm_mul, norm_mul, b2, b3]
  generalize ‖1 - w*r‖ = u at *
  generalize ‖1 - w'*r‖ = v at *
  generalize ‖1 - r^2‖ = q at *
  have h3 : q^a ≤ 2^a * (u^a + v^a) := by
    rcases le_total u v with h | h
    · calc q^a ≤ (2*v)^a := Real.rpow_le_rpow pq.le (by linarith) (by linarith)
        _ = 2^a * v^a := Real.mul_rpow (by norm_num) pv.le
        _ ≤ _ := by have : 0 ≤ u^a := by positivity
                    gcongr; linarith
    · calc q^a ≤ (2*u)^a := Real.rpow_le_rpow pq.le (by linarith) (by linarith)
        _ = 2^a * u^a := Real.mul_rpow (by norm_num) pu.le
        _ ≤ _ := by have : 0 ≤ v^a := by positivity
                    gcongr; linarith
  have h4 : q^(a-1) * q = q^a := by rw [← Real.rpow_add_one pq.ne']; ring_nf
  have h5 : u^a * u^(-a) = 1 := by rw [← Real.rpow_add pu]; simp
  have h6 : v^a * v^(-a) = 1 := by rw [← Real.rpow_add pv]; simp
  calc _ ≤ (q^(a-1) * Real.exp (Real.pi * |γ|)) * (q * (u^(-a) * v^(-a))) := by gcongr
    _ = Real.exp (Real.pi * |γ|) * (q^a * (u^(-a) * v^(-a))) := by rw [← h4]; ring
    _ ≤ Real.exp (Real.pi * |γ|) * ((2^a * (u^a + v^a)) * (u^(-a) * v^(-a))) := by gcongr
    _ = _ := by linear_combination Real.exp (Real.pi * |γ|) * 2^a * (v^(-a) * h5 + u^(-a) * h6)

lemma kern_bound (n : ℕ) (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ (γ : ℝ) (x y : Sphere n),
    ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ec (1 - ((((n:ℝ)+1)/2 : ℝ) : ℂ) + γ * Complex.I) p.1 * cv (zon (cx x) p.2) y‖
      ≤ C * Real.exp (Real.pi * |γ|) * (k:ℝ)^(((n:ℝ)+1)/2 - 1) := by
  set a : ℝ := ((n:ℝ)+1)/2 with ha
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : 1 < a := by rw [ha]; linarith
  have hpi := Real.pi_pos
  refine ⟨(2*Real.pi)⁻¹ * (2^a * (2 * (2 * Real.pi^a * (3^(a-1)/(a-1))))) * Real.exp 1, by
    have : 0 < a - 1 := by linarith
    positivity, ?_⟩
  intro k hk γ x y
  set z : ℂ := 1 - (a:ℂ) + γ * Complex.I with hz
  obtain ⟨t, ht1, ht2, ht⟩ := cv_lin_real x y
  set θ := Real.arccos t
  set w := Complex.exp ((θ:ℝ) * Complex.I) with hw
  set w' := Complex.exp (((-θ : ℝ):ℂ) * Complex.I) with hw'
  have hww : w * w' = 1 := by
    rw [hw, hw', ← Complex.exp_add]; push_cast; rw [neg_mul, add_neg_cancel, Complex.exp_zero]
  have hsum : w + w' = 2 * cv (lin (cx x)) y := by
    rw [ht, hw, hw', Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, Real.cos_arccos ht1 ht2]; ring
  have nw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have nw' : ‖w'‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hfac := GS_factor x y w w' hww hsum
  have hac : ((n:ℂ)+1)/2 = (a:ℂ) := by rw [ha]; push_cast; ring
  rw [hac] at hfac
  have P1 : PS (fun r => (1 - r)^(-z)) (PowerSeries.mk (bc z)) := by
    have := PS_bin z 1 (by simp)
    simpa using this
  have P2 := PS_even _ P1
  have P3 := P2.mul (PS_one_sub_sq.mul ((PS_bin (a:ℂ) w nw.le).mul (PS_bin (a:ℂ) w' nw'.le)))
  rw [hfac] at P3
  let ev : CPoly n →+* ℂ := MvPolynomial.eval (fun i => ((y.1 i : ℝ) : ℂ))
  have hGT : (1 - PowerSeries.X^2 : PowerSeries ℂ) * (PowerSeries.mk fun j => cv (geg (cx x) j) y) = PowerSeries.mk fun j => cv (zon (cx x) j) y := by
    have hrho : ev (rho n) = 1 := cv_rho y
    have e1 : (PowerSeries.mk fun j => cv (geg (cx x) j) y) = PowerSeries.map ev (GS (cx x)) := by
      ext j; simp [GS, cv, ev]
    have e2 : (PowerSeries.mk fun j => cv (zon (cx x) j) y) = PowerSeries.map ev (GT (cx x)) := by
      ext j; simp [zon, cv, ev]
    rw [e1, e2, GT]
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C, hrho, mul_one]
  rw [hGT] at P3
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set R : ℝ := 1 - 1/((k:ℝ)+2) with hRdef
  have hR2 : 1/2 ≤ R := by
    have : 1/((k:ℝ)+2) ≤ 1/2 := by apply one_div_le_one_div_of_le <;> linarith
    rw [hRdef]; linarith
  have hR1 : R < 1 := by have : 0 < 1/((k:ℝ)+2) := by positivity
                         rw [hRdef]; linarith
  have key := PS_coeff_le P3 R (by linarith) hR1 k
  rw [PowerSeries.coeff_mul] at key
  simp only [PowerSeries.coeff_mk] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · rfl
  have c1 := circ_cont a R (by linarith) hR1 w nw
  have c2 := circ_cont a R (by linarith) hR1 w' nw'
  have i1 := circ_int a R ha1 hR2 hR1 θ
  have i2 := circ_int a R ha1 hR2 hR1 (-θ)
  have hint : ∫ φ in (0:ℝ)..2*Real.pi, ‖(fun r : ℂ => (1 - r^2)^(-z) * ((1 - r^2) * ((1 - w*r)^(-(a:ℂ)) * (1 - w'*r)^(-(a:ℂ))))) (circleMap 0 R φ)‖
      ≤ Real.exp (Real.pi * |γ|) * 2^a * (2 * (2 * Real.pi^a * ((1-R)^(1-a)/(a-1)))) := by
    have : ∫ φ in (0:ℝ)..2*Real.pi, Real.exp (Real.pi * |γ|) * 2^a * (‖1 - w * circleMap 0 R φ‖^(-a) + ‖1 - w' * circleMap 0 R φ‖^(-a))
        ≤ Real.exp (Real.pi * |γ|) * 2^a * (2 * (2 * Real.pi^a * ((1-R)^(1-a)/(a-1)))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
      gcongr
      linarith
    refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) ?_ ((continuous_const.mul (c1.add c2)).intervalIntegrable _ _) ?_) this
    · apply Continuous.intervalIntegrable
      have hcm := continuous_circleMap 0 R
      have nr : ∀ φ, ‖circleMap 0 R φ‖ < 1 := by intro φ; simp [abs_of_nonneg (by linarith : 0 ≤ R)]; exact hR1
      have sl : ∀ u : ℂ, ‖u‖ < 1 → 1 - u ∈ Complex.slitPlane := by
        intro u hu
        left
        have := Complex.re_le_norm u
        simp; linarith
      refine Continuous.norm (Continuous.mul (Continuous.cpow (by fun_prop) continuous_const ?_) (Continuous.mul (by fun_prop) (Continuous.mul (Continuous.cpow (by fun_prop) continuous_const ?_) (Continuous.cpow (by fun_prop) continuous_const ?_))))
      · intro φ; apply sl; rw [norm_pow]; have := nr φ; nlinarith [norm_nonneg (circleMap 0 R φ)]
      · intro φ; apply sl; rw [norm_mul, nw, one_mul]; exact nr φ
      · intro φ; apply sl; rw [norm_mul, nw', one_mul]; exact nr φ
    · intro φ _
      exact F_bound a γ ha1 w w' _ hww nw (by simp [abs_of_nonneg (by linarith : 0 ≤ R)]; exact hR1)
        (circ_ne R φ (by linarith) hR1 w nw) (circ_ne R φ (by linarith) hR1 w' nw')
  have hRk : R⁻¹^k ≤ Real.exp 1 := by
    have e : R⁻¹ = 1 + 1/((k:ℝ)+1) := by
      rw [hRdef]; field_simp; ring_nf
      field_simp
      ring
    have h1 : R⁻¹ ≤ Real.exp (1/((k:ℝ)+1)) := by
      rw [e]; have := Real.add_one_le_exp (1/((k:ℝ)+1)); linarith
    calc R⁻¹^k ≤ (Real.exp (1/((k:ℝ)+1)))^k := by gcongr
      _ = Real.exp (k * (1/((k:ℝ)+1))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.2
        rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hRa : (1-R)^(1-a) ≤ 3^(a-1) * (k:ℝ)^(a-1) := by
    have : 1 - R = ((k:ℝ)+2)⁻¹ := by rw [hRdef]; ring
    rw [this, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), show -1*(1-a) = a-1 by ring, ← Real.mul_rpow (by norm_num) hk0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have ha2 : 0 < a - 1 := by linarith
  calc _ ≤ ((2*Real.pi)⁻¹ * (Real.exp (Real.pi * |γ|) * 2^a * (2 * (2 * Real.pi^a * ((3^(a-1) * (k:ℝ)^(a-1))/(a-1)))))) * Real.exp 1 := by
        gcongr
        refine hint.trans ?_
        gcongr
    _ = _ := by ring

noncomputable def toC {n : ℕ} (p : Poly n) : CPoly n := MvPolynomial.map Complex.ofRealHom p

lemma eval_toC {n : ℕ} (p : Poly n) (x : Fin (n+1) → ℝ) : MvPolynomial.eval (fun i => ((x i : ℝ):ℂ)) (toC p) = ((MvPolynomial.eval x p : ℝ) : ℂ) := by
  have := MvPolynomial.map_eval Complex.ofRealHom x p
  rw [toC]
  exact this.symm

lemma cv_toC {n : ℕ} (p : Poly n) (x : Sphere n) : cv (toC p) x = (value p x : ℂ) := eval_toC p _

lemma value_cont {n : ℕ} (p : Poly n) : Continuous (value p) := by
  have : value p = fun x => (cv (toC p) x).re := by ext x; rw [cv_toC]; simp
  rw [this]; exact Complex.continuous_re.comp (cv_cont _)

lemma toC_inj {n : ℕ} : Function.Injective (toC : Poly n → CPoly n) := MvPolynomial.map_injective _ Complex.ofReal_injective

lemma harm_toC {n k : ℕ} {p : Poly n} : Harmonic k p → HarmC k (toC p) := by
  rintro ⟨h1, h2⟩
  refine ⟨h1.map _, ?_⟩
  have := congrArg (toC : Poly n → CPoly n) h2
  simpa [toC, map_sum, MvPolynomial.pderiv_map] using this

lemma harm_of_toC {n k : ℕ} {p : Poly n} (h : HarmC k (toC p)) : Harmonic k p := by
  refine ⟨?_, ?_⟩
  · intro d hd
    apply h.1
    rw [toC, MvPolynomial.coeff_map]
    simpa using hd
  · apply toC_inj
    have := h.2
    simpa [toC, map_sum, MvPolynomial.pderiv_map] using this

lemma scalar_eq {n : ℕ} (p q : Poly n) : ((scalar p q : ℝ) : ℂ) = cint (toC p * toC q) := by
  rw [scalar, cint, ← integral_complex_ofReal]
  congr 1; ext x
  have h1 := cv_toC p x
  have h2 := cv_toC q x
  simp only [cv, map_mul] at *
  rw [h1, h2]; push_cast; rfl

lemma zon_real {n : ℕ} (x : Sphere n) (j : ℕ) : ∃ p : Poly n, toC p = zon (cx x) j := by
  have g : ∀ j, ∃ p : Poly n, toC p = geg (cx x) j := by
    intro j
    have hl : ∃ p : Poly n, toC p = lin (cx x) := ⟨∑ i, MvPolynomial.C (x.1 i) * MvPolynomial.X i, by simp [toC, lin, cx, map_sum]⟩
    have hr : ∃ p : Poly n, toC p = rho n := ⟨∑ i, MvPolynomial.X i^2, by simp [toC, rho, map_sum]⟩
    obtain ⟨l, hl⟩ := hl
    obtain ⟨r, hr⟩ := hr
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    match j with
    | 0 => exact ⟨1, by simp [toC, geg]⟩
    | 1 => exact ⟨MvPolynomial.C ((n:ℝ)+1) * l, by rw [geg, ← hl]; simp [toC]⟩
    | (j+2) =>
      obtain ⟨p, hp⟩ := ih (j+1) (by omega)
      obtain ⟨q, hq⟩ := ih j (by omega)
      refine ⟨MvPolynomial.C (((j:ℝ)+2)⁻¹) * (MvPolynomial.C (2*((j:ℝ)+1)+(n+1)) * l * p - MvPolynomial.C ((j:ℝ)+n+1) * r * q), ?_⟩
      rw [geg, ← hl, ← hr, ← hp, ← hq]
      simp only [toC, map_mul, map_sub, MvPolynomial.map_C]
      simp
  have hr : ∃ p : Poly n, toC p = rho n := ⟨∑ i, MvPolynomial.X i^2, by simp [toC, rho, map_sum]⟩
  match j with
  | 0 => rw [zon_zero]; exact g 0
  | 1 => rw [zon_one]; exact g 1
  | (j+2) =>
    obtain ⟨p, hp⟩ := g (j+2)
    obtain ⟨q, hq⟩ := g j
    obtain ⟨r, hr⟩ := hr
    exact ⟨p - r*q, by rw [zon_succ, ← hp, ← hq, ← hr]; simp [toC]⟩

noncomputable def zR {n : ℕ} (x : Sphere n) (j : ℕ) : Poly n := (zon_real x j).choose

lemma toC_zR {n : ℕ} (x : Sphere n) (j : ℕ) : toC (zR x j) = zon (cx x) j := (zon_real x j).choose_spec

lemma zR_harm {n : ℕ} (x : Sphere n) (j : ℕ) : Harmonic j (zR x j) :=
  harm_of_toC (by rw [toC_zR]; exact ⟨zon_hom _ _, zon_lap _ (cx_sq x) _⟩)

lemma zR_repr {n : ℕ} (hn : 1 ≤ n) (x : Sphere n) (j : ℕ) (u : Poly n) (hu : Harmonic j u) : scalar (zR x j) u = value u x := by
  have h := scalar_eq (zR x j) u
  rw [toC_zR, zon_repr hn _ _ _ (harm_toC hu)] at h
  have h2 := cv_toC u x
  exact_mod_cast h.trans h2

lemma scalar_comm {n : ℕ} (p q : Poly n) : scalar p q = scalar q p := by
  unfold scalar; congr 1; ext x; ring

lemma scalar_orth {n : ℕ} (hn : 1 ≤ n) {j l : ℕ} (h : j ≠ l) (p q : Poly n) (hp : Harmonic j p) (hq : Harmonic l q) : scalar p q = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · have := scalar_eq p q
    rw [orth hn j l _ _ h (harm_toC hq) (harm_toC hp).1] at this; exact_mod_cast this
  · rw [scalar_comm]
    have := scalar_eq q p
    rw [orth hn l j _ _ h (harm_toC hp) (harm_toC hq).1] at this; exact_mod_cast this

lemma scalar_add {n : ℕ} (p q r : Poly n) : scalar (p+q) r = scalar p r + scalar q r := by
  haveI := surface_prob n
  simp only [scalar, value, map_add, add_mul]
  exact MeasureTheory.integral_add (cont_int _ ((value_cont p).mul (value_cont r))) (cont_int _ ((value_cont q).mul (value_cont r)))

lemma scalar_smul {n : ℕ} (c : ℝ) (p r : Poly n) : scalar (c • p) r = c * scalar p r := by
  simp only [scalar, value, MvPolynomial.smul_eval, mul_assoc]
  exact MeasureTheory.integral_const_mul _ _

lemma scalar_nonneg {n : ℕ} (p : Poly n) : 0 ≤ scalar p p := MeasureTheory.integral_nonneg fun x => mul_self_nonneg _

lemma scalar_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly n) (r : Poly n) : scalar (∑ i ∈ s, f i) r = ∑ i ∈ s, scalar (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalar, value]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, scalar_add, ih]

lemma eval_homog {n k : ℕ} {p : Poly n} (hp : p.IsHomogeneous k) (c : ℝ) (y : Fin (n+1) → ℝ) :
    MvPolynomial.eval (fun i => c * y i) p = c^k * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := hp (MvPolynomial.mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, h1]; ring

lemma harm_zero_of_sphere {n k : ℕ} {p : Poly n} (hp : Harmonic k p) (h : ∀ x, value p x = 0) : p = 0 := by
  have hev : ∀ y : Fin (n+1) → ℝ, y ≠ 0 → MvPolynomial.eval y p = 0 := by
    intro y hy
    let v : Ambient n := WithLp.toLp 2 y
    have hv0 : v ≠ 0 := fun h => hy (by have := congrArg (WithLp.ofLp) h; simpa [v] using this)
    have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Ambient n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    have h1 := h ⟨_, hs⟩
    have h2 : y = fun i => ‖v‖ * (‖v‖⁻¹ * y i) := by
      ext i; rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_mul]
    rw [h2, eval_homog hp.1]
    have h3 : MvPolynomial.eval (fun i => ‖v‖⁻¹ * y i) p = 0 := h1
    rw [h3, mul_zero]
  have h0 : MvPolynomial.X 0 * p = 0 := by
    apply MvPolynomial.funext
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · simp [hev y hy]
  exact (mul_eq_zero.1 h0).resolve_left (MvPolynomial.X_ne_zero 0)

lemma scalar_def0 {n k : ℕ} (hn : 1 ≤ n) {p : Poly n} (hp : Harmonic k p) (h : scalar p p = 0) : p = 0 := by
  refine harm_zero_of_sphere hp fun x => ?_
  rw [← zR_repr hn x k p hp]
  set A := scalar (zR x k) (zR x k)
  set B := scalar (zR x k) p
  have key : ∀ s : ℝ, 0 ≤ A * s^2 + 2*B*s := by
    intro s
    have := scalar_nonneg (s • zR x k + p)
    rw [scalar_add, scalar_smul, scalar_comm (zR x k), scalar_comm p, scalar_add, scalar_add, scalar_smul, scalar_smul, h, scalar_comm p] at this
    simp only [A, B]; nlinarith
  have hA : 0 ≤ A := scalar_nonneg _
  have h1 := key (-B/(A+1))
  have h2 : A * (-B/(A+1))^2 + 2*B*(-B/(A+1)) = -(B^2 * (A+2)/(A+1)^2) := by field_simp; ring
  rw [h2] at h1
  have h3 : B^2 * (A+2)/(A+1)^2 ≤ 0 := by linarith
  have h4 : 0 < (A+2)/(A+1)^2 := by positivity
  rw [mul_div_assoc] at h3
  have h5 : B^2 ≤ 0 := by nlinarith [sq_nonneg B]
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg B))

lemma basis_expand {n k m : ℕ} {b : Fin m → Poly n} (hb : BasisOf k b) {u : Poly n} (hu : Harmonic k u) :
    u = ∑ i, scalar u (b i) • b i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hb.2.2 u hu)
  have : ∀ j, scalar u (b j) = c j := by
    intro j
    rw [← hc, scalar_sum]
    simp only [scalar_smul]
    rw [Finset.sum_eq_single j]
    · rw [hb.1.1 j, mul_one]
    · intro i _ hij; rw [hb.1.2 i j hij, mul_zero]
    · simp
  simp only [this, hc]

lemma addition {n k m : ℕ} (hn : 1 ≤ n) {b : Fin m → Poly n} (hb : BasisOf k b) (x y : Sphere n) :
    value (zR x k) y = ∑ i, value (b i) x * value (b i) y := by
  have h := basis_expand hb (zR_harm x k)
  have h2 := congrArg (fun p => value p y) h
  simp only [value, map_sum, MvPolynomial.smul_eval] at h2
  have h3 : ∀ i, scalar (zR x k) (b i) = value (b i) x := fun i => zR_repr hn x k _ (hb.2.1 i)
  simp only [h3] at h2
  exact h2

lemma rot_key (δ a b : ℝ) (hδ : 0 < δ) (ha : δ ≤ |a|) :
     ((|b| < δ/10 → ¬ (|4/5*a+3/5*b|<δ/10 ∨ |-(3/5)*a+4/5*b|<δ/10) ∧ ¬ (|3/5*a+4/5*b|<δ/10 ∨ |-(4/5)*a+3/5*b|<δ/10)) ∧
      ((|4/5*a+3/5*b|<δ/10 ∨ |-(3/5)*a+4/5*b|<δ/10) → ¬ (|3/5*a+4/5*b|<δ/10 ∨ |-(4/5)*a+3/5*b|<δ/10))) := by
  simp only [abs_lt]
  rcases le_abs.1 ha with h | h
  · refine ⟨fun h1 => ⟨?_, ?_⟩, ?_⟩
    · rintro (h2|h2) <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · rintro (h2|h2) <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · rintro (h1|h1) (h2|h2) <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · refine ⟨fun h1 => ⟨?_, ?_⟩, ?_⟩
    · rintro (h2|h2) <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · rintro (h2|h2) <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · rintro (h1|h1) (h2|h2) <;> linarith [h1.1,h1.2,h2.1,h2.2]

lemma rot_choice (δ a b a' b' : ℝ) (hδ : 0 < δ) (ha : δ ≤ |a|) (ha' : δ ≤ |a'|) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ δ/10 ≤ |c*a+s*b| ∧ δ/10 ≤ |-s*a+c*b| ∧ δ/10 ≤ |c*a'+s*b'| ∧ δ/10 ≤ |-s*a'+c*b'| := by
  have k1 := rot_key δ a b hδ ha
  have k2 := rot_key δ a' b' hδ ha'
  by_cases d1 : |b| < δ/10 ∨ |b'| < δ/10
  · by_cases d2 : (|4/5*a+3/5*b|<δ/10 ∨ |-(3/5)*a+4/5*b|<δ/10) ∨ (|4/5*a'+3/5*b'|<δ/10 ∨ |-(3/5)*a'+4/5*b'|<δ/10)
    · by_cases d3 : (|3/5*a+4/5*b|<δ/10 ∨ |-(4/5)*a+3/5*b|<δ/10) ∨ (|3/5*a'+4/5*b'|<δ/10 ∨ |-(4/5)*a'+3/5*b'|<δ/10)
      · exfalso
        rcases d1 with d1 | d1
        · have := k1.1 d1
          rcases d2 with d2 | d2
          · exact this.1 d2
          · rcases d3 with d3 | d3
            · exact this.2 d3
            · exact k2.2 d2 d3
        · have := k2.1 d1
          rcases d2 with d2 | d2
          · rcases d3 with d3 | d3
            · exact k1.2 d2 d3
            · exact this.2 d3
          · exact this.1 d2
      · push Not at d3
        exact ⟨3/5, 4/5, by norm_num, d3.1.1, d3.1.2, d3.2.1, d3.2.2⟩
    · push Not at d2
      exact ⟨4/5, 3/5, by norm_num, d2.1.1, d2.1.2, d2.2.1, d2.2.2⟩
  · push Not at d1
    exact ⟨1, 0, by norm_num, by simpa using by linarith, by simpa using d1.1, by simpa using by linarith, by simpa using d1.2⟩

/-- one step: unit vector in U correlated with both families -/
lemma sel_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (δ : ℝ) (hδ : 0 < δ) (W1 W2 : Set E) (U : Submodule ℝ E)
    (h1 : ∃ w ∈ W1, δ ≤ ‖U.starProjection w‖) (h2 : ∃ w ∈ W2, δ ≤ ‖U.starProjection w‖) :
    ∃ e ∈ U, ‖e‖ = 1 ∧ (∃ w ∈ W1, δ/2 ≤ |inner ℝ e w|) ∧ (∃ w ∈ W2, δ/2 ≤ |inner ℝ e w|) := by
  obtain ⟨w1, hw1, hd1⟩ := h1
  obtain ⟨w2, hw2, hd2⟩ := h2
  have ipp : ∀ w, ∀ e ∈ U, inner ℝ e w = inner ℝ e (U.starProjection w) := by
    intro w e he
    have := U.starProjection_inner_eq_zero w e he
    rw [real_inner_comm, inner_sub_right] at this
    linarith
  have ip := ipp w1
  have iq := ipp w2
  have hpU := U.starProjection_apply_mem w1
  have hqU := U.starProjection_apply_mem w2
  generalize U.starProjection w1 = p at *
  generalize U.starProjection w2 = q at *
  have hp : 0 < ‖p‖ := lt_of_lt_of_le hδ hd1
  have hq : 0 < ‖q‖ := lt_of_lt_of_le hδ hd2
  obtain ⟨a, haU, ha, hpa⟩ : ∃ a ∈ U, ‖a‖ = 1 ∧ p = ‖p‖ • a :=
    ⟨‖p‖⁻¹ • p, U.smul_mem _ hpU, by simp [norm_smul, hp.ne'], by simp [smul_smul, hp.ne']⟩
  obtain ⟨b0, hb0U, hb0, hqb0⟩ : ∃ a ∈ U, ‖a‖ = 1 ∧ q = ‖q‖ • a :=
    ⟨‖q‖⁻¹ • q, U.smul_mem _ hqU, by simp [norm_smul, hq.ne'], by simp [smul_smul, hq.ne']⟩
  obtain ⟨b, σ, hbU, hb, hσ, hqb, hpos⟩ : ∃ (b : E) (σ : ℝ), b ∈ U ∧ ‖b‖ = 1 ∧ |σ| = 1 ∧ q = (σ * ‖q‖) • b ∧ 0 ≤ inner ℝ a b := by
    rcases le_total 0 (inner ℝ a b0) with h | h
    · exact ⟨b0, 1, hb0U, hb0, by simp, by simpa using hqb0, h⟩
    · exact ⟨-b0, -1, U.neg_mem hb0U, by simpa using hb0, by simp, by simpa using hqb0, by simpa [inner_neg_right] using h⟩
  have hs : ‖a+b‖^2 = 2 + 2 * inner ℝ a b := by rw [norm_add_sq_real, ha, hb]; ring
  have hab2 : ‖a+b‖ ≤ 2 := by have := norm_add_le a b; rw [ha,hb] at this; linarith
  have hab : 0 < ‖a+b‖ := by
    by_contra h
    have : ‖a+b‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this] at hs; nlinarith
  have hge : ‖a+b‖/2 ≤ 1 + inner ℝ a b := by nlinarith
  have h3 : 1/2 ≤ ‖a+b‖⁻¹ * (1 + inner ℝ a b) := by
    rw [inv_mul_eq_div, le_div_iff₀ hab]; linarith
  refine ⟨‖a+b‖⁻¹ • (a+b), U.smul_mem _ (U.add_mem haU hbU), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hab.ne'], ⟨w1, hw1, ?_⟩, ⟨w2, hw2, ?_⟩⟩
  · rw [ip _ (U.smul_mem _ (U.add_mem haU hbU)), hpa, inner_smul_left, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm a b]
    simp only [conj_trivial]
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  · rw [iq _ (U.smul_mem _ (U.add_mem haU hbU)), hqb, inner_smul_left, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq, hb]
    simp only [conj_trivial]
    rw [show ‖a+b‖⁻¹ * (σ * ‖q‖ * (inner ℝ a b + 1^2)) = σ * (‖q‖ * (‖a+b‖⁻¹ * (1 + inner ℝ a b))) by ring, abs_mul, hσ, one_mul]
    refine le_trans ?_ (le_abs_self _)
    nlinarith

lemma sel_greedy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (δ : ℝ) (hδ : 0 < δ) (W1 W2 : Set E)
    (h1 : ∀ U : Submodule ℝ E, Module.finrank ℝ E ≤ 2 * Module.finrank ℝ U → U ≠ ⊥ → ∃ w ∈ W1, δ ≤ ‖U.starProjection w‖)
    (h2 : ∀ U : Submodule ℝ E, Module.finrank ℝ E ≤ 2 * Module.finrank ℝ U → U ≠ ⊥ → ∃ w ∈ W2, δ ≤ ‖U.starProjection w‖)
    (j : ℕ) (hj : 2 * j ≤ Module.finrank ℝ E + 1) :
    ∃ v : Fin j → E, _root_.Orthonormal ℝ v ∧ ∀ i, (∃ w ∈ W1, δ/2 ≤ |inner ℝ (v i) w|) ∧ (∃ w ∈ W2, δ/2 ≤ |inner ℝ (v i) w|) := by
  induction j with
  | zero => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ j ih =>
    obtain ⟨v, hv, hw⟩ := ih (by omega)
    set V := Submodule.span ℝ (Set.range v)
    have hVd : Module.finrank ℝ V = j := by
      rw [finrank_span_eq_card hv.linearIndependent]; simp
    have hsum := V.finrank_add_finrank_orthogonal
    have hne : Vᗮ ≠ ⊥ := by
      intro h; rw [h] at hsum; simp at hsum; omega
    obtain ⟨e, heU, he, hw1, hw2⟩ := sel_step δ hδ W1 W2 Vᗮ (h1 _ (by omega) hne) (h2 _ (by omega) hne)
    refine ⟨Fin.snoc v e, ?_, ?_⟩
    · have he0 : ∀ i, inner ℝ (v i) e = 0 := fun i => (Submodule.mem_orthogonal _ _).1 heU _ (Submodule.subset_span ⟨i, rfl⟩)
      constructor
      · intro i; refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using he
        · simpa using hv.1 i
      · intro i k
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun k => ?_) k
        · simp
        · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [real_inner_comm]; exact he0 k
        · intro _; simp [he0]
        · intro h; simpa using hv.2 (by simpa using h)
    · intro i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using ⟨hw1, hw2⟩
      · simpa using hw i

lemma selection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (δ : ℝ) (hδ : 0 < δ) (W1 W2 : Set E)
    (h1 : ∀ U : Submodule ℝ E, Module.finrank ℝ E ≤ 2 * Module.finrank ℝ U → U ≠ ⊥ → ∃ w ∈ W1, δ ≤ ‖U.starProjection w‖)
    (h2 : ∀ U : Submodule ℝ E, Module.finrank ℝ E ≤ 2 * Module.finrank ℝ U → U ≠ ⊥ → ∃ w ∈ W2, δ ≤ ‖U.starProjection w‖) :
    ∃ v : Fin (Module.finrank ℝ E) → E, _root_.Orthonormal ℝ v ∧
      ∀ i, (∃ w ∈ W1, δ/20 ≤ |inner ℝ (v i) w|) ∧ (∃ w ∈ W2, δ/20 ≤ |inner ℝ (v i) w|) := by
  set m := Module.finrank ℝ E with hm
  obtain ⟨j, hj⟩ : ∃ j, j = (m+1)/2 := ⟨_, rfl⟩
  obtain ⟨v, hv, hw⟩ := sel_greedy δ hδ W1 W2 h1 h2 j (by omega)
  set V := Submodule.span ℝ (Set.range v) with hV
  have hVd : Module.finrank ℝ V = j := by
    rw [finrank_span_eq_card hv.linearIndependent]; simp
  have hsum := V.finrank_add_finrank_orthogonal
  have hr : Module.finrank ℝ Vᗮ = m - j := by omega
  set g0 := (stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hr) with hg0
  have hg : ∀ i k : Fin (m-j), inner ℝ ((g0 i : Vᗮ) : E) (g0 k : E) = if i = k then (1:ℝ) else 0 := by
    intro i k
    have := (orthonormal_iff_ite.1 g0.orthonormal) i k
    simpa using this
  have hvg : ∀ i k, inner ℝ (v i) ((g0 k : Vᗮ) : E) = (0:ℝ) := fun i k =>
    (Submodule.mem_orthogonal _ _).1 (g0 k).2 _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvv : ∀ i k, inner ℝ (v i) (v k) = if i = k then (1:ℝ) else 0 := orthonormal_iff_ite.1 hv
  -- rotations
  have hc : ∀ i : Fin (m-j), ∃ c s : ℝ, c^2+s^2=1 ∧
      (∃ w ∈ W1, δ/20 ≤ |inner ℝ (c • v (Fin.castLE (by omega) i) + s • (g0 i : E)) w| ∧ δ/20 ≤ |inner ℝ (-s • v (Fin.castLE (by omega) i) + c • (g0 i : E)) w|) ∧
      (∃ w ∈ W2, δ/20 ≤ |inner ℝ (c • v (Fin.castLE (by omega) i) + s • (g0 i : E)) w| ∧ δ/20 ≤ |inner ℝ (-s • v (Fin.castLE (by omega) i) + c • (g0 i : E)) w|) := by
    intro i
    obtain ⟨⟨w1, hw1, h1⟩, ⟨w2, hw2, h2⟩⟩ := hw (Fin.castLE (by omega) i)
    obtain ⟨c, s, hcs, a1, a2, a3, a4⟩ := rot_choice (δ/2) _ (inner ℝ (g0 i : E) w1) _ (inner ℝ (g0 i : E) w2) (by linarith) h1 h2
    refine ⟨c, s, hcs, ⟨w1, hw1, ?_, ?_⟩, ⟨w2, hw2, ?_, ?_⟩⟩ <;>
      rw [inner_add_left, inner_smul_left, inner_smul_left] <;> simp only [conj_trivial]
    · linarith
    · linarith
    · linarith
    · linarith
  choose c s hcs hW1 hW2 using hc
  let f : Fin j ⊕ Fin (m-j) → E := Sum.elim
    (fun i => if h : i.1 < m - j then c ⟨i, h⟩ • v i + s ⟨i, h⟩ • (g0 ⟨i, h⟩ : E) else v i)
    (fun i => -s i • v (Fin.castLE (by omega) i) + c i • (g0 i : E))
  have hgv : ∀ i k, inner ℝ ((g0 k : Vᗮ) : E) (v i) = (0:ℝ) := fun i k => by rw [real_inner_comm]; exact hvg i k
  have hf : _root_.Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (k | k)
    · simp only [f, Sum.elim_inl, Sum.inl.injEq]
      split_ifs with a b e e b e e <;>
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hvv, hvg, hgv, hg, conj_trivial, Fin.mk.injEq]
      · subst e; simp; linarith [hcs ⟨i, a⟩]
      · have : i.1 ≠ k.1 := fun h => e (Fin.ext h)
        simp [e, this]
      · subst e; exact absurd a b
      · simp [e]
      · subst e; exact absurd b a
      · simp [e]
      · simp [e]
      · simp [e]
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      split_ifs with a <;>
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hvv, hvg, hgv, hg, conj_trivial]
      · by_cases e : i.1 = k.1
        · have e1 : i = Fin.castLE (by omega) k := Fin.ext e
          have e2 : (⟨i, a⟩ : Fin (m-j)) = k := Fin.ext e
          rw [e2]; simp [e1]; ring
        · have e1 : i ≠ Fin.castLE (by omega) k := fun h => e (by rw [h]; rfl)
          have e2 : (⟨i, a⟩ : Fin (m-j)) ≠ k := fun h => e (by rw [← h])
          simp [e1, e2]
      · have e1 : i ≠ Fin.castLE (by omega) k := fun h => a (by rw [h]; exact k.2)
        simp [e1]
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      split_ifs with a <;>
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hvv, hvg, hgv, hg, conj_trivial]
      · by_cases e : k.1 = i.1
        · have e1 : Fin.castLE (by omega) i = k := Fin.ext e.symm
          have e2 : i = (⟨k, a⟩ : Fin (m-j)) := Fin.ext e.symm
          rw [← e2]; simp [e1]; ring
        · have e1 : Fin.castLE (by omega) i ≠ k := fun h => e (by rw [← h]; rfl)
          have e2 : i ≠ (⟨k, a⟩ : Fin (m-j)) := fun h => e (by rw [h])
          simp [e1, e2]
      · have e1 : Fin.castLE (by omega) i ≠ k := fun h => a (by rw [← h]; exact i.2)
        simp [e1]
    · simp only [f, Sum.elim_inr, Sum.inr.injEq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hvv, hvg, hgv, hg, conj_trivial]
      by_cases e : i = k
      · subst e; simp; linarith [hcs i]
      · have e1 : Fin.castLE (n := m-j) (m := j) (by omega) i ≠ Fin.castLE (by omega) k := fun h => e (Fin.castLE_injective _ h)
        simp [e, e1]
  have hW : ∀ i, (∃ w ∈ W1, δ/20 ≤ |inner ℝ (f i) w|) ∧ (∃ w ∈ W2, δ/20 ≤ |inner ℝ (f i) w|) := by
    rintro (i | i)
    · simp only [f, Sum.elim_inl]
      split_ifs with a
      · obtain ⟨w1, k1, k2, _⟩ := hW1 ⟨i, a⟩
        obtain ⟨w2, l1, l2, _⟩ := hW2 ⟨i, a⟩
        exact ⟨⟨w1, k1, k2⟩, ⟨w2, l1, l2⟩⟩
      · obtain ⟨⟨w1, hw1, h1⟩, ⟨w2, hw2, h2⟩⟩ := hw i
        exact ⟨⟨w1, hw1, by linarith⟩, ⟨w2, hw2, by linarith⟩⟩
    · simp only [f, Sum.elim_inr]
      obtain ⟨w1, k1, _, k2⟩ := hW1 i
      obtain ⟨w2, l1, _, l2⟩ := hW2 i
      exact ⟨⟨w1, k1, k2⟩, ⟨w2, l1, l2⟩⟩
  have hcard : j + (m - j) = m := by omega
  let e : Fin m ≃ Fin j ⊕ Fin (m-j) := (finCongr hcard.symm).trans finSumFinEquiv.symm
  exact ⟨f ∘ e, hf.comp e e.injective, fun i => hW (e i)⟩

noncomputable def harmSub (n k : ℕ) : Submodule ℝ (Poly n) where
  carrier := {p | Harmonic k p}
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
  add_mem' := by
    rintro p q ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨h1.add h3, by simp only [map_add, Finset.sum_add_distrib, h2, h4, add_zero]⟩
  smul_mem' := by
    rintro c p ⟨h1, h2⟩
    refine ⟨(MvPolynomial.homogeneousSubmodule _ _ k).smul_mem c h1, ?_⟩
    simp only [Derivation.map_smul, ← Finset.smul_sum, h2, smul_zero]

lemma harmSub_fin (n k : ℕ) : FiniteDimensional ℝ (harmSub n k) := by
  have h : harmSub n k ≤ MvPolynomial.restrictTotalDegree (Fin (n+1)) ℝ k := by
    intro p hp
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact hp.1.totalDegree_le
  exact Submodule.finiteDimensional_of_le h

noncomputable def harmCore (n k : ℕ) (hn : 1 ≤ n) : InnerProductSpace.Core ℝ (harmSub n k) where
  inner p q := scalar p.1 q.1
  conj_inner_symm p q := by simp [scalar_comm]
  re_inner_nonneg p := by simpa using scalar_nonneg p.1
  add_left p q r := scalar_add _ _ _
  smul_left p q c := by simpa using scalar_smul c p.1 q.1
  definite p h := Subtype.ext (scalar_def0 hn p.2 h)

lemma good_basis {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (W1 W2 : Set (Poly n))
    (hW1 : ∀ w ∈ W1, Harmonic k w) (hW2 : ∀ w ∈ W2, Harmonic k w)
    (h1 : ∀ r (e : Fin r → Poly n), Prove2MeHanSphericalHarmonics.Orthonormal e → (∀ i, Harmonic k (e i)) → 0 < r → Module.finrank ℝ (harmSub n k) ≤ 2 * r →
      ∃ w ∈ W1, δ^2 ≤ ∑ i, scalar (e i) w ^2)
    (h2 : ∀ r (e : Fin r → Poly n), Prove2MeHanSphericalHarmonics.Orthonormal e → (∀ i, Harmonic k (e i)) → 0 < r → Module.finrank ℝ (harmSub n k) ≤ 2 * r →
      ∃ w ∈ W2, δ^2 ≤ ∑ i, scalar (e i) w ^2) :
    ∃ b : Fin (Module.finrank ℝ (harmSub n k)) → Poly n, BasisOf k b ∧
      ∀ i, (∃ w ∈ W1, δ/20 ≤ |scalar (b i) w|) ∧ (∃ w ∈ W2, δ/20 ≤ |scalar (b i) w|) := by
  haveI := harmSub_fin n k
  letI : NormedAddCommGroup (harmSub n k) := (harmCore n k hn).toNormedAddCommGroup
  letI : InnerProductSpace ℝ (harmSub n k) := InnerProductSpace.ofCore (harmCore n k hn).toCore
  have hinner : ∀ p q : harmSub n k, inner ℝ p q = scalar p.1 q.1 := fun p q => rfl
  have key : ∀ W : Set (Poly n), (∀ w ∈ W, Harmonic k w) →
      (∀ r (e : Fin r → Poly n), Prove2MeHanSphericalHarmonics.Orthonormal e → (∀ i, Harmonic k (e i)) → 0 < r → Module.finrank ℝ (harmSub n k) ≤ 2 * r →
      ∃ w ∈ W, δ^2 ≤ ∑ i, scalar (e i) w ^2) →
      ∀ U : Submodule ℝ (harmSub n k), Module.finrank ℝ (harmSub n k) ≤ 2 * Module.finrank ℝ U → U ≠ ⊥ →
        ∃ w ∈ (Subtype.val ⁻¹' W : Set (harmSub n k)), δ ≤ ‖U.starProjection w‖ := by
    intro W hW h U hU hne
    let g := stdOrthonormalBasis ℝ U
    have hg := orthonormal_iff_ite.1 g.orthonormal
    obtain ⟨w, hw, hd⟩ := h (Module.finrank ℝ U) (fun i => ((g i : U) : harmSub n k).1)
      ⟨fun i => by have := hg i i; rw [if_pos rfl] at this; exact this, fun i j hij => by have := hg i j; rw [if_neg hij] at this; exact this⟩
      (fun i => ((g i : U) : harmSub n k).2) (by
        rcases Nat.eq_zero_or_pos (Module.finrank ℝ U) with h0 | h0
        · exact absurd (Submodule.finrank_eq_zero.1 h0) hne
        · exact h0) hU
    refine ⟨⟨w, hW w hw⟩, hw, ?_⟩
    set w' : harmSub n k := ⟨w, hW w hw⟩
    have e1 : ∑ i, scalar (((g i : U) : harmSub n k).1) w ^2 = ‖U.starProjection w'‖^2 := by
      have h3 : ∑ i, ‖inner ℝ (g i) (U.orthogonalProjectionOnto w')‖^2 = ‖((U.orthogonalProjectionOnto w' : U) : harmSub n k)‖^2 :=
        g.sum_sq_norm_inner_right (U.orthogonalProjectionOnto w')
      rw [Submodule.starProjection_apply, ← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      change _ = (inner ℝ ((g i : U) : harmSub n k) ((U.orthogonalProjectionOnto w' : U) : harmSub n k))^2
      congr 1
      have h4 := U.starProjection_inner_eq_zero w' (g i) (g i).2
      rw [real_inner_comm, inner_sub_right, Submodule.starProjection_apply] at h4
      have h5 : scalar (((g i : U) : harmSub n k).1) w = inner ℝ ((g i : U) : harmSub n k) w' := rfl
      rw [h5]; linarith
    rw [e1] at hd
    exact abs_le_of_sq_le_sq' hd (norm_nonneg _) |>.2
  obtain ⟨v, hv, hw⟩ := selection δ hδ _ _ (key W1 hW1 h1) (key W2 hW2 h2)
  refine ⟨fun i => (v i).1, ⟨?_, fun i => (v i).2, ?_⟩, ?_⟩
  · have hg := orthonormal_iff_ite.1 hv
    exact ⟨fun i => by have := hg i i; rw [if_pos rfl] at this; exact this, fun i j hij => by have := hg i j; rw [if_neg hij] at this; exact this⟩
  · intro p hp
    have ht := hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
    have h3 : (⟨p, hp⟩ : harmSub n k) ∈ Submodule.span ℝ (Set.range v) := by rw [ht]; trivial
    have h4 := Submodule.mem_map_of_mem (f := (harmSub n k).subtype) h3
    rw [Submodule.map_span, ← Set.range_comp] at h4
    exact h4
  · intro i
    obtain ⟨⟨w1, a1, a2⟩, ⟨w2, b1, b2⟩⟩ := hw i
    exact ⟨⟨w1.1, a1, a2⟩, ⟨w2.1, b1, b2⟩⟩

lemma basis_exists {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : ∃ b : Fin (Module.finrank ℝ (harmSub n k)) → Poly n, BasisOf k b := by
  have h : ∀ r (e : Fin r → Poly n), Prove2MeHanSphericalHarmonics.Orthonormal e → (∀ i, Harmonic k (e i)) → 0 < r → Module.finrank ℝ (harmSub n k) ≤ 2 * r →
      ∃ w ∈ {w : Poly n | Harmonic k w}, (1:ℝ)^2 ≤ ∑ i, scalar (e i) w ^2 := by
    intro r e he hh hr _
    refine ⟨e ⟨0, hr⟩, hh _, ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => scalar (e i) (e ⟨0, hr⟩)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ ⟨0, hr⟩))
    simp [he.1]
  obtain ⟨b, hb, _⟩ := good_basis hn k 1 one_pos _ _ (fun w hw => hw) (fun w hw => hw) h h
  exact ⟨b, hb⟩

noncomputable def ci {n : ℕ} (b : Poly n) (f : Sphere n → ℂ) : ℂ := ∫ x, ((value b x : ℝ) : ℂ) * f x ∂(surface n)

open MeasureTheory in
lemma bessel {n : ℕ} {ι : Type*} (b : ι → Poly n) (hb : Prove2MeHanSphericalHarmonics.Orthonormal b) (s : Finset ι)
    (f : Sphere n → ℂ) (hf : Continuous f) : ∑ i ∈ s, ‖ci (b i) f‖^2 ≤ ∫ x, ‖f x‖^2 ∂(surface n) := by
  haveI := surface_prob n
  have cb : ∀ i, Continuous fun x : Sphere n => ((value (b i) x : ℝ) : ℂ) := fun i => Complex.continuous_ofReal.comp (value_cont _)
  let B : ι → C(Sphere n, ℂ) := fun i => ⟨_, cb i⟩
  let F : C(Sphere n, ℂ) := ⟨f, hf⟩
  have hin : ∀ i, inner ℂ (ContinuousMap.toLp 2 (surface n) ℂ (B i)) (ContinuousMap.toLp 2 (surface n) ℂ F) = ci (b i) f := by
    intro i
    rw [ContinuousMap.inner_toLp]
    unfold ci
    congr 1; ext x
    simp [B, F, mul_comm]
  have hBB : _root_.Orthonormal ℂ fun i => ContinuousMap.toLp 2 (surface n) ℂ (B i) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    rw [ContinuousMap.inner_toLp]
    have : ∫ x : Sphere n, B j x * (starRingEnd ℂ) (B i x) ∂(surface n) = ((scalar (b i) (b j) : ℝ):ℂ) := by
      rw [scalar, ← integral_complex_ofReal]
      congr 1; ext x
      simp [B, mul_comm]
    rw [this]
    split_ifs with h
    · subst h; rw [hb.1 i]; simp
    · rw [hb.2 i j h]; simp
  have h := hBB.sum_inner_products_le (s := s) (ContinuousMap.toLp 2 (surface n) ℂ F)
  simp only [hin] at h
  refine h.trans (le_of_eq ?_)
  have h2 : ((‖ContinuousMap.toLp 2 (surface n) ℂ F‖^2 : ℝ) : ℂ) = ((∫ x, ‖f x‖^2 ∂(surface n) : ℝ) : ℂ) := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ContinuousMap.toLp 2 (surface n) ℂ F)
    rw [ContinuousMap.inner_toLp] at this
    push_cast
    refine Eq.trans this.symm ?_
    rw [← integral_complex_ofReal]
    congr 1; ext x
    simp only [F, ContinuousMap.coe_mk]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h2

lemma bc_norm (z : ℂ) (j : ℕ) : ‖bc z j‖ ≤ Real.exp (j * ‖z‖) := by
  induction j with
  | zero => simp [bc]
  | succ j ih =>
    rw [bc, norm_mul]
    have h1 : ‖(z + j)/((j:ℂ)+1)‖ ≤ Real.exp ‖z‖ := by
      rw [norm_div]
      have : ‖((j:ℂ)+1)‖ = (j:ℝ)+1 := by
        have := Complex.norm_natCast (j+1); push_cast at this; exact this
      rw [this, div_le_iff₀ (by positivity)]
      have h2 : ‖z + j‖ ≤ ‖z‖ + j := by simpa using norm_add_le z (j:ℂ)
      have h3 := Real.add_one_le_exp ‖z‖
      nlinarith [norm_nonneg z, Nat.cast_nonneg (α := ℝ) j, mul_nonneg (norm_nonneg z) (Nat.cast_nonneg (α := ℝ) j)]
    calc _ ≤ Real.exp (j * ‖z‖) * Real.exp ‖z‖ := by gcongr
      _ = _ := by rw [← Real.exp_add]; push_cast; ring_nf

open MeasureTheory in
lemma param_diff {n : ℕ} (g : Sphere n → ℂ) (L : Sphere n → ℝ) (hg : Continuous g) (hL : Continuous L) (α β : ℂ) :
    Differentiable ℂ fun ζ : ℂ => ∫ x, g x * Complex.exp ((α*ζ+β) * L x) ∂(surface n) := by
  haveI := surface_prob n
  intro ζ0
  have cL : Continuous fun x => ((L x : ℝ):ℂ) := Complex.continuous_ofReal.comp hL
  let G' : ℂ → Sphere n → ℂ := fun ζ x => g x * (Complex.exp ((α*ζ+β) * L x) * (α * L x))
  have hc : Continuous fun p : ℂ × Sphere n => G' p.1 p.2 := by
    have h1 := hg.comp (continuous_snd (X := ℂ))
    have h2 := cL.comp (continuous_snd (X := ℂ))
    simp only [Function.comp_def] at h1 h2
    simp only [G']
    exact h1.mul ((Complex.continuous_exp.comp (((continuous_const.mul continuous_fst).add continuous_const).mul h2)).mul (continuous_const.mul h2))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall ζ0 1).prod (isCompact_univ (X := Sphere n))).exists_bound_of_continuousOn hc.continuousOn
  have cF : ∀ ζ : ℂ, Continuous fun x => g x * Complex.exp ((α*ζ+β) * L x) := fun ζ => hg.mul (Complex.continuous_exp.comp (continuous_const.mul cL))
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := surface n) (𝕜 := ℂ) (F := fun ζ x => g x * Complex.exp ((α*ζ+β) * L x))
    (F' := G') (x₀ := ζ0) (s := Metric.closedBall ζ0 1) (bound := fun _ => C) (Metric.closedBall_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun ζ => (cont_int _ (cF ζ)).aestronglyMeasurable)
    (cont_int _ (cF ζ0)) (cont_int _ (hc.comp (Continuous.prodMk_right ζ0))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ζ hζ => hC (ζ, x) ⟨hζ, Set.mem_univ _⟩) (integrable_const _)
    (Filter.Eventually.of_forall fun x ζ _ => by
      have h1 : HasDerivAt (fun ζ : ℂ => (α*ζ+β) * L x) (α * L x) ζ := by
        simpa using (((hasDerivAt_id ζ).const_mul α).add_const β).mul_const ((L x : ℝ):ℂ)
      exact (h1.cexp).const_mul (g x))).2
  exact key.differentiableAt

open MeasureTheory in
/-- quadratic form of the kernel -/
lemma quad_kernel {n k : ℕ} (hn : 1 ≤ n) (c : ℕ → ℂ) (m : ℕ → ℕ) (b : ∀ j, Fin (m j) → Poly n) (hb : ∀ j, BasisOf j (b j))
    (B : ℝ) (hB : ∀ x y : Sphere n, ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * cv (zon (cx x) p.2) y‖ ≤ B)
    (f : Sphere n → ℂ) (hf : Continuous f) :
    ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * ∑ i, (ci (b p.2 i) f)^2‖ ≤ B * (∫ x, ‖f x‖ ∂(surface n))^2 := by
  haveI := surface_prob n
  have cb : ∀ j i, Continuous fun x : Sphere n => ((value (b j i) x : ℝ) : ℂ) := fun j i => Complex.continuous_ofReal.comp (value_cont _)
  have hz : ∀ j (x y : Sphere n), cv (zon (cx x) j) y = ∑ i, ((value (b j i) x : ℝ):ℂ) * ((value (b j i) y : ℝ):ℂ) := by
    intro j x y
    rw [← toC_zR, cv_toC, addition hn (hb j)]; push_cast; rfl
  have in1 : ∀ x, ∫ y, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * cv (zon (cx x) p.2) y) * f y ∂(surface n)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * ∑ i, ((value (b p.2 i) x : ℝ):ℂ) * ci (b p.2 i) f := by
    intro x
    simp only [hz, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finset_sum]
    swap
    · intro p _
      refine cont_int _ (continuous_finset_sum _ fun i _ => ?_)
      exact (continuous_const.mul (continuous_const.mul (cb _ i))).mul hf
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finset_sum]
    swap
    · intro i _
      exact cont_int _ ((continuous_const.mul (continuous_const.mul (cb _ i))).mul hf)
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ci
    rw [← mul_assoc, ← integral_const_mul]
    congr 1; ext y; ring
  have in2 : ∫ x, f x * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * ∑ i, ((value (b p.2 i) x : ℝ):ℂ) * ci (b p.2 i) f) ∂(surface n)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * ∑ i, (ci (b p.2 i) f)^2 := by
    simp only [Finset.mul_sum]
    rw [integral_finset_sum]
    swap
    · intro p _
      refine cont_int _ (continuous_finset_sum _ fun i _ => ?_)
      exact hf.mul (continuous_const.mul ((cb _ i).mul continuous_const))
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finset_sum]
    swap
    · intro i _
      exact cont_int _ (hf.mul (continuous_const.mul ((cb _ i).mul continuous_const)))
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ x : Sphere n, f x * (c p.1 * (((value (b p.2 i) x : ℝ):ℂ) * ci (b p.2 i) f)) = (c p.1 * ci (b p.2 i) f) * (((value (b p.2 i) x : ℝ):ℂ) * f x) := fun x => by ring
    simp only [this]
    rw [integral_const_mul, pow_two]
    change _ * ci (b p.2 i) f = _
    ring
  rw [← in2]
  have in3 : ∀ x : Sphere n, ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * ∑ i, ((value (b p.2 i) x : ℝ):ℂ) * ci (b p.2 i) f‖ ≤ B * ∫ y, ‖f y‖ ∂(surface n) := by
    intro x
    rw [← in1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (cont_int _ (continuous_const.mul hf.norm)) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x y) (norm_nonneg _)
  have : B * (∫ x, ‖f x‖ ∂(surface n))^2 = ∫ x, ‖f x‖ * (B * ∫ y, ‖f y‖ ∂(surface n)) ∂(surface n) := by
    rw [integral_mul_const]; ring
  rw [this]
  refine norm_integral_le_of_norm_le (cont_int _ (hf.norm.mul continuous_const)) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (in3 x) (norm_nonneg _)

open MeasureTheory in
/-- L² bound of the quadratic form -/
lemma quad_l2 {n k : ℕ} (hn : 1 ≤ n) (c : ℕ → ℂ) (m : ℕ → ℕ) (b : ∀ j, Fin (m j) → Poly n) (hb : ∀ j, BasisOf j (b j))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ j ≤ k, ‖c j‖ ≤ B) (f : Sphere n → ℂ) (hf : Continuous f) :
    ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * ∑ i, (ci (b p.2 i) f)^2‖ ≤ B * ∫ x, ‖f x‖^2 ∂(surface n) := by
  classical
  let b' : (Σ j, Fin (m j)) → Poly n := fun s => b s.1 s.2
  have hb' : Prove2MeHanSphericalHarmonics.Orthonormal b' := by
    refine ⟨fun s => (hb s.1).1.1 s.2, ?_⟩
    rintro ⟨j, i⟩ ⟨l, i'⟩ h
    by_cases hjl : j = l
    · subst hjl
      exact (hb j).1.2 i i' (fun h2 => h (by rw [h2]))
    · exact scalar_orth hn hjl _ _ ((hb j).2.1 i) ((hb l).2.1 i')
  have h1 := bessel b' hb' ((Finset.range (k+1)).sigma fun _ => Finset.univ) f hf
  rw [Finset.sum_sigma] at h1
  calc _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, B * ∑ i, ‖ci (b p.2 i) f‖^2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [norm_mul]
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        refine mul_le_mul (hB _ (by omega)) ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _) hB0
        exact Finset.sum_congr rfl fun i _ => norm_pow _ _
    _ = B * ∑ j ∈ Finset.range (k+1), ∑ i, ‖ci (b j i) f‖^2 := by
        rw [← Finset.mul_sum, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => ∑ i, ‖ci (b p.1 i) f‖^2) k]
        congr 1
        exact Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => ∑ i, ‖ci (b p.1 i) f‖^2)
    _ ≤ _ := by gcongr

open MeasureTheory in
lemma stein {n : ℕ} (hn : 2 ≤ n) (C0 : ℝ) (hC0 : 0 < C0) (k : ℕ) (hk : 1 ≤ k) (a p : ℝ) (ha : a = ((n:ℝ)+1)/2) (hp : p = 2*a/(a-1))
    (hker : ∀ (γ : ℝ) (x y : Sphere n),
    ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ec (1 - (a : ℂ) + γ * Complex.I) p.1 * cv (zon (cx x) p.2) y‖
      ≤ C0 * Real.exp (Real.pi * |γ|) * (k:ℝ)^(a - 1))
    (u : Poly n) (hu : Harmonic k u) (hu1 : scalar u u = 1) :
    (∫ x, (value u x)^2 * ((value u x)^2+1)^(p/2-1) ∂(surface n))^2 ≤
      (Real.exp 2 * ∫ x, (value u x)^2 * ((value u x)^2+1)^(p/2-1) ∂(surface n))^(1-1/a) *
      (C0 * Real.exp (2*(1-a)^2+2) * (k:ℝ)^(a-1) * (∫ x, ((value u x)^2+1)^(p/2) ∂(surface n))^2)^(1/a) := by
  haveI := surface_prob n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : 1 < a := by rw [ha]; linarith
  have ha0 : 0 < a - 1 := by linarith
  have hp2 : 2 < p := by rw [hp, lt_div_iff₀ ha0]; linarith
  choose b hb using fun j => basis_exists (n := n) (by omega) j
  let U : Sphere n → ℝ := value u
  have hU : Continuous U := value_cont u
  let L : Sphere n → ℝ := fun x => Real.log (U x^2+1)
  have hpos : ∀ x, 0 < U x^2+1 := fun x => by positivity
  have hL : Continuous L := Continuous.log (by fun_prop) fun x => (hpos x).ne'
  have hL0 : ∀ x, 0 ≤ L x := fun x => Real.log_nonneg (by nlinarith [sq_nonneg (U x)])
  let α : ℂ := ((p/4 : ℝ) : ℂ)
  let β : ℂ := ((p/4 - 1/2 : ℝ) : ℂ)
  let f : ℂ → Sphere n → ℂ := fun ζ x => (U x : ℂ) * Complex.exp ((α*ζ+β) * L x)
  have cU : Continuous fun x => ((U x:ℝ):ℂ) := Complex.continuous_ofReal.comp hU
  have hf : ∀ ζ, Continuous (f ζ) := fun ζ => cU.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hL)))
  have nf : ∀ ζ x, ‖f ζ x‖ = |U x| * Real.exp ((p/4*ζ.re + (p/4-1/2)) * L x) := by
    intro ζ x
    simp only [f, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
    congr 2
    simp [α, β]
  have hexp : ∀ (s : ℝ) x, Real.exp (s * L x) = (U x^2+1)^s := by
    intro s x; rw [Real.rpow_def_of_pos (hpos x), mul_comm]
  let z : ℂ → ℂ := fun ζ => 1 - a * ζ
  let Q : ℂ → ℂ := fun ζ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ec (z ζ) p.1 * ∑ i, (ci (b p.2 i) (f ζ))^2
  let F : ℂ → ℂ := fun ζ => Complex.exp (2 * (z ζ)^2) * Q ζ
  have dz : Differentiable ℂ z := (differentiable_const _).sub ((differentiable_const _).mul differentiable_id)
  have dec : ∀ j, Differentiable ℂ fun ζ => ec (z ζ) j := by
    intro j
    unfold ec
    split_ifs
    · exact (bc_diff _).comp dz
    · exact differentiable_const _
  have dci : ∀ v : Poly n, Differentiable ℂ fun ζ => ci v (f ζ) := by
    intro v
    have := param_diff (fun x => ((value v x:ℝ):ℂ) * (U x : ℂ)) L ((Complex.continuous_ofReal.comp (value_cont v)).mul cU) hL α β
    simpa only [ci, f, mul_assoc] using this
  have dF : Differentiable ℂ F := by
    refine Differentiable.mul (((dz.pow 2).const_mul 2).cexp) ?_
    refine Differentiable.fun_sum fun p _ => (dec p.1).mul ?_
    exact Differentiable.fun_sum fun i _ => (dci _).pow 2
  have nE : ∀ ζ : ℂ, ‖Complex.exp (2 * (z ζ)^2)‖ = Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2)) := by
    intro ζ
    rw [Complex.norm_exp]; congr 1
    simp [z, pow_two]
  -- boundary at 0
  have b0 : ∀ ζ ∈ Complex.re ⁻¹' {(0:ℝ)}, ‖F ζ‖ ≤ Real.exp 2 * ∫ x, U x^2 * (U x^2+1)^(p/2-1) ∂(surface n) := by
    intro ζ hζ
    have hζ : ζ.re = 0 := hζ
    have hz : z ζ = 1 + ((-(a*ζ.im) : ℝ):ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z, hζ]
    have h1 := quad_l2 (n := n) (k := k) (by omega) (fun j => ec (z ζ) j) _ b hb (Real.exp ((a*ζ.im)^2)) (Real.exp_pos _).le
      (fun j _ => by
        unfold ec
        split_ifs
        · rw [hz]; refine (bc_line _ _).trans (le_of_eq ?_); congr 1; ring
        · rw [norm_zero]; positivity) (f ζ) (hf ζ)
    have h2 : ∫ x, ‖f ζ x‖^2 ∂(surface n) = ∫ x, U x^2 * (U x^2+1)^(p/2-1) ∂(surface n) := by
      congr 1; ext x
      rw [nf, hζ, mul_pow, sq_abs, ← Real.exp_nat_mul, ← hexp]
      congr 2; push_cast; ring
    rw [h2] at h1
    have h3 : 0 ≤ ∫ x, U x^2 * (U x^2+1)^(p/2-1) ∂(surface n) := integral_nonneg fun x => by positivity
    calc ‖F ζ‖ = ‖Complex.exp (2 * (z ζ)^2)‖ * ‖Q ζ‖ := norm_mul _ _
      _ ≤ Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2)) * (Real.exp ((a*ζ.im)^2) * ∫ x, U x^2 * (U x^2+1)^(p/2-1) ∂(surface n)) := by
          rw [nE]; gcongr
      _ ≤ _ := by
          rw [← mul_assoc, ← Real.exp_add]
          gcongr
          rw [hζ]; nlinarith [sq_nonneg (a*ζ.im)]
  have b1 : ∀ ζ ∈ Complex.re ⁻¹' {(1:ℝ)}, ‖F ζ‖ ≤ C0 * Real.exp (2*(1-a)^2+2) * (k:ℝ)^(a-1) * (∫ x, (U x^2+1)^(p/2) ∂(surface n))^2 := by
    intro ζ hζ
    have hζ : ζ.re = 1 := hζ
    have hz : z ζ = 1 - (a:ℂ) + ((-(a*ζ.im) : ℝ):ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z, hζ]
    have h1 := quad_kernel (n := n) (k := k) (by omega) (fun j => ec (z ζ) j) _ b hb _ (by
      intro x y
      simp only [hz]
      exact hker (-(a*ζ.im)) x y) (f ζ) (hf ζ)
    have h2 : ∫ x, ‖f ζ x‖ ∂(surface n) ≤ ∫ x, (U x^2+1)^(p/2) ∂(surface n) := by
      refine integral_mono (cont_int _ (hf ζ).norm) (cont_int _ (Continuous.rpow_const (by fun_prop) fun x => Or.inl (hpos x).ne')) fun x => ?_
      simp only []
      rw [nf, hζ, hexp]
      have e1 : (U x^2+1)^(p/2) = (U x^2+1)^((1:ℝ)/2) * (U x^2+1)^(p/4*1+(p/4-1/2)) := by
        rw [← Real.rpow_add (hpos x)]; congr 1; ring
      rw [e1]
      gcongr
      rw [← Real.sqrt_eq_rpow]
      exact Real.abs_le_sqrt (by linarith)
    have h4 : 0 ≤ ∫ x, ‖f ζ x‖ ∂(surface n) := integral_nonneg fun x => norm_nonneg _
    calc ‖F ζ‖ = ‖Complex.exp (2 * (z ζ)^2)‖ * ‖Q ζ‖ := norm_mul _ _
      _ ≤ Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2)) * ((C0 * Real.exp (Real.pi * |-(a*ζ.im)|) * (k:ℝ)^(a - 1)) * (∫ x, (U x^2+1)^(p/2) ∂(surface n))^2) := by
          rw [nE]
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = C0 * (Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2)) * Real.exp (Real.pi * |-(a*ζ.im)|)) * (k:ℝ)^(a-1) * (∫ x, (U x^2+1)^(p/2) ∂(surface n))^2 := by ring
      _ ≤ _ := by
          have hE : Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2)) * Real.exp (Real.pi * |-(a*ζ.im)|) ≤ Real.exp (2*(1-a)^2+2) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.2
            rw [hζ, abs_neg, mul_one]
            have hpi := Real.pi_lt_four
            have := sq_abs (a*ζ.im)
            nlinarith [sq_nonneg (|a*ζ.im| - 1), abs_nonneg (a*ζ.im)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC0.le) (by positivity)) (by positivity)
  -- boundedness
  have bdd : BddAbove (norm ∘ F '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    have hD : Continuous fun x => |U x| * Real.exp ((p/4*1 + (p/4-1/2)) * L x) := hU.abs.mul (Real.continuous_exp.comp (continuous_const.mul hL))
    obtain ⟨D, hD'⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
    have hfD : ∀ ζ : ℂ, ζ.re ≤ 1 → ∀ x, ‖f ζ x‖ ≤ D := by
      intro ζ h1 x
      rw [nf]
      refine le_trans ?_ ((le_abs_self _).trans (hD' x (Set.mem_univ _)))
      have := hL0 x
      gcongr
    have hD0 : 0 ≤ D := by
      obtain ⟨x⟩ : Nonempty (Sphere n) := by
        by_contra h; rw [not_nonempty_iff] at h
        have h2 := measure_univ (μ := surface n)
        rw [Set.eq_empty_of_isEmpty (Set.univ : Set (Sphere n)), measure_empty] at h2; exact zero_ne_one h2
      exact (norm_nonneg _).trans (hfD 0 (by simp) x)
    refine ⟨Real.exp (2*(1+a)^2 + (k*(1+a) + k^2)) * (((k:ℝ)+1) * D^2), ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζ' : 0 ≤ ζ.re ∧ ζ.re ≤ 1 := hζ
    have nz : ‖z ζ‖ ≤ (1+a) + |a*ζ.im| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (z ζ).re = 1 - a*ζ.re := by simp [z]
      have e2 : (z ζ).im = -(a*ζ.im) := by simp [z]
      rw [e1, e2, abs_neg]
      gcongr
      rw [abs_le]; constructor <;> nlinarith
    have h1 := quad_l2 (n := n) (k := k) (by omega) (fun j => ec (z ζ) j) _ b hb (Real.exp (k*‖z ζ‖)) (Real.exp_pos _).le
      (fun j hj => by
        unfold ec
        split_ifs
        · refine (bc_norm _ _).trans (Real.exp_le_exp.2 ?_)
          have : ((j/2:ℕ):ℝ) ≤ k := by exact_mod_cast (by omega : j/2 ≤ k)
          gcongr
        · rw [norm_zero]; positivity) (f ζ) (hf ζ)
    have h2 : ∫ x, ‖f ζ x‖^2 ∂(surface n) ≤ D^2 := by
      have := integral_mono (μ := surface n) (cont_int _ ((hf ζ).norm.pow 2)) (integrable_const (D^2)) (fun x => pow_le_pow_left₀ (norm_nonneg _) (hfD ζ hζ'.2 x) 2)
      simpa using this
    change ‖F ζ‖ ≤ _
    calc ‖F ζ‖ = ‖Complex.exp (2 * (z ζ)^2)‖ * ‖Q ζ‖ := norm_mul _ _
      _ ≤ Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2)) * (Real.exp (k*‖z ζ‖) * D^2) := by
          rw [nE]; refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2) + k*‖z ζ‖) * (1 * D^2) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
          have hE : Real.exp (2*((1-a*ζ.re)^2 - (a*ζ.im)^2) + k*‖z ζ‖) ≤ Real.exp (2*(1+a)^2 + (k*(1+a) + k^2)) := by
            apply Real.exp_le_exp.2
            have h5 : (k:ℝ)*‖z ζ‖ ≤ k*((1+a) + |a*ζ.im|) := by gcongr
            have h6 := sq_abs (a*ζ.im)
            have h7 : (1-a*ζ.re)^2 ≤ (1+a)^2 := by
              apply sq_le_sq'
              · nlinarith
              · nlinarith
            nlinarith [sq_nonneg (|a*ζ.im| - k/2), sq_nonneg (|a*ζ.im|), sq_nonneg (k:ℝ)]
          have hk' : (1:ℝ) * D^2 ≤ ((k:ℝ)+1) * D^2 := by
            have : (0:ℝ) ≤ k := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D)
          exact mul_le_mul hE hk' (by positivity) (by positivity)
  have hs0 : 0 < 1/a := by positivity
  have hs1 : 1/a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha1.le
  have main := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := ((1/a : ℝ):ℂ)) (l := 0) (u := 1) zero_lt_one
    (by constructor <;> simp only [Complex.ofReal_re] <;> linarith) dF.diffContOnCl bdd b0 b1
  simp only [Complex.ofReal_re, sub_zero, div_one] at main
  refine le_trans ?_ main
  -- value at 1/a
  have hz0 : z ((1/a:ℝ):ℂ) = 0 := by
    have : (a:ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
    simp only [z]; push_cast; field_simp; ring
  have hfr : ∀ x, f ((1/a:ℝ):ℂ) x = ((U x * (U x^2+1)^(p/2-1) : ℝ):ℂ) := by
    intro x
    simp only [f, α, β]
    rw [← hexp]
    push_cast
    congr 2
    have : (a:ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
    have h2 : (a:ℂ) - 1 ≠ 0 := by exact_mod_cast ha0.ne'
    congr 1
    rw [hp]; push_cast; field_simp; ring
  let g : Sphere n → ℝ := fun x => U x * (U x^2+1)^(p/2-1)
  have hg : Continuous g := hU.mul (Continuous.rpow_const (by fun_prop) fun x => Or.inl (hpos x).ne')
  let d : Fin (Module.finrank ℝ (harmSub n k)) → ℝ := fun i => ∫ x, value (b k i) x * g x ∂(surface n)
  have hci : ∀ i, ci (b k i) (f ((1/a:ℝ):ℂ)) = ((d i : ℝ):ℂ) := by
    intro i
    simp only [ci, d]
    rw [← integral_complex_ofReal]
    congr 1; ext x; rw [hfr, ← Complex.ofReal_mul]
  have hFv : F ((1/a:ℝ):ℂ) = ((∑ i, d i^2 : ℝ):ℂ) := by
    simp only [F, Q, hz0, ec_zero]
    rw [Finset.sum_eq_single (0, k)]
    · simp only [hci]; simp
    · rintro ⟨q1, q2⟩ hq hne
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have : q1 ≠ 0 := by
        intro h; subst h; apply hne; simp at hq'; rw [hq']
      simp [this]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
  rw [hFv, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  have hexpd := basis_expand (hb k) hu
  have hN : ∫ x, U x^2 * (U x^2+1)^(p/2-1) ∂(surface n) = ∑ i, scalar u (b k i) * d i := by
    have h1 : ∀ x, U x^2 * (U x^2+1)^(p/2-1) = ∑ i, scalar u (b k i) * (value (b k i) x * g x) := by
      intro x
      have h2 := congrArg (fun q => value q x) hexpd
      simp only [value, map_sum, MvPolynomial.smul_eval] at h2
      have h3 : U x = ∑ i, scalar u (b k i) * value (b k i) x := h2
      have h4 : U x^2 * (U x^2+1)^(p/2-1) = U x * g x := by simp only [g]; ring
      rw [h4]; nth_rewrite 1 [h3]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h1]
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · intro i _
      exact cont_int _ (continuous_const.mul ((value_cont _).mul hg))
  have hone : ∑ i, scalar u (b k i)^2 = 1 := by
    rw [← hu1]
    nth_rewrite 2 [hexpd]
    rw [scalar_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scalar_smul, scalar_comm (b k i) u]; ring
  change (∫ x, U x^2 * (U x^2+1)^(p/2-1) ∂(surface n))^2 ≤ _
  rw [hN]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [hone, one_mul]

lemma sphere_nonempty (n : ℕ) : Nonempty (Sphere n) := by
  haveI := surface_prob n
  by_contra h; rw [not_nonempty_iff] at h
  have h2 := MeasureTheory.measure_univ (μ := surface n)
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set (Sphere n)), MeasureTheory.measure_empty] at h2; exact zero_ne_one h2

open MeasureTheory in
lemma sogge_crit {n : ℕ} (hn : 2 ≤ n) (a p : ℝ) (ha : a = ((n:ℝ)+1)/2) (hp : p = 2*a/(a-1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ u : Poly n, Harmonic k u → scalar u u = 1 →
      ∫ x, |value u x|^p ∂(surface n) ≤ C * k := by
  haveI := surface_prob n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : 1 < a := by rw [ha]; linarith
  have ha0 : 0 < a - 1 := by linarith
  have hp2 : 2 < p := by rw [hp, lt_div_iff₀ ha0]; linarith
  obtain ⟨C0, hC0, hker⟩ := kern_bound n hn
  set K1 := Real.exp 2 with hK1
  set K2 := C0 * Real.exp (2*(1-a)^2+2) with hK2
  set D := 2 + (2:ℝ)^(p/2) with hD
  have hDpos : 0 < D := by positivity
  have hK2p : 0 < K2 := by positivity
  have hK1p : 0 < K1 := Real.exp_pos _
  let A := K1^(1-1/a) * K2^(1/a) * D^(2/a)
  have hA : 0 < A := by positivity
  refine ⟨D * A^(a/(a-1)), by positivity, ?_⟩
  intro k hk u hu hu1
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have st := stein hn C0 hC0 k hk a p ha hp (by
    intro γ x y; have := hker k hk γ x y; rw [← ha] at this; exact this) u hu hu1
  set N := ∫ x, (value u x)^2 * ((value u x)^2+1)^(p/2-1) ∂(surface n) with hN
  set M := ∫ x, ((value u x)^2+1)^(p/2) ∂(surface n) with hM
  have hU := value_cont u
  have hpos : ∀ x, 0 < (value u x)^2+1 := fun x => by positivity
  have c1 : Continuous fun x => (value u x)^2 * ((value u x)^2+1)^(p/2-1) := (hU.pow 2).mul (Continuous.rpow_const (by fun_prop) fun x => Or.inl (hpos x).ne')
  have c2 : Continuous fun x => ((value u x)^2+1)^(p/2) := Continuous.rpow_const (by fun_prop) fun x => Or.inl (hpos x).ne'
  have hN1 : 1 ≤ N := by
    have : scalar u u ≤ N := by
      refine integral_mono (cont_int _ (hU.mul hU)) (cont_int _ c1) fun x => ?_
      have h1 : 1 ≤ ((value u x)^2+1)^(p/2-1) := Real.one_le_rpow (by nlinarith [sq_nonneg (value u x)]) (by linarith)
      simp only []
      nlinarith [sq_nonneg (value u x)]
    rwa [hu1] at this
  have hMN : M ≤ D * N := by
    have h1 : M ≤ ∫ x, (2 * ((value u x)^2 * ((value u x)^2+1)^(p/2-1)) + (2:ℝ)^(p/2)) ∂(surface n) := by
      refine integral_mono (cont_int _ c2) (cont_int _ ((continuous_const.mul c1).add continuous_const)) fun x => ?_
      simp only []
      have hr : 0 < ((value u x)^2+1)^(p/2-1) := Real.rpow_pos_of_pos (hpos x) _
      rcases le_total 1 ((value u x)^2) with h | h
      · have e : ((value u x)^2+1)^(p/2) = ((value u x)^2+1)^(p/2-1) * ((value u x)^2+1) := by
          rw [← Real.rpow_add_one (hpos x).ne']; ring_nf
        have : (0:ℝ) < (2:ℝ)^(p/2) := by positivity
        rw [e]; nlinarith
      · have : ((value u x)^2+1)^(p/2) ≤ (2:ℝ)^(p/2) := Real.rpow_le_rpow (hpos x).le (by linarith) (by linarith)
        have : 0 ≤ 2 * ((value u x)^2 * ((value u x)^2+1)^(p/2-1)) := by positivity
        linarith
    have e := integral_add (μ := surface n) (f := fun x => 2 * ((value u x)^2 * ((value u x)^2+1)^(p/2-1))) (g := fun _ => (2:ℝ)^(p/2)) (cont_int _ (continuous_const.mul c1)) (integrable_const _)
    rw [e, integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have : (0:ℝ) < (2:ℝ)^(p/2) := by positivity
    rw [hD]; nlinarith
  have hN0 : 0 < N := by linarith
  have hM0 : 0 ≤ M := integral_nonneg fun x => (Real.rpow_pos_of_pos (hpos x) _).le
  have ha' : 0 < a := by linarith
  -- N^(1-1/a) ≤ A k^((a-1)/a)
  have h2 : N^2 ≤ A * (k:ℝ)^((a-1)/a) * N^(1+1/a) := by
    refine st.trans ?_
    have e1 : (K1 * N)^(1-1/a) = K1^(1-1/a) * N^(1-1/a) := Real.mul_rpow hK1p.le hN0.le
    have e2 : (K2 * (k:ℝ)^(a-1) * M^2)^(1/a) ≤ K2^(1/a) * (k:ℝ)^((a-1)/a) * (D^(2/a) * N^(2/a)) := by
      calc (K2 * (k:ℝ)^(a-1) * M^2)^(1/a) ≤ (K2 * (k:ℝ)^(a-1) * (D*N)^2)^(1/a) := by
            apply Real.rpow_le_rpow (by positivity) _ (by positivity); gcongr
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le,
              ← Real.rpow_natCast (D*N) 2, ← Real.rpow_mul (by positivity), Real.mul_rpow hDpos.le hN0.le]
            rw [show (a-1)*(1/a) = (a-1)/a by ring, show ((2:ℕ):ℝ)*(1/a) = 2/a by push_cast; ring]
    rw [e1]
    calc _ ≤ K1^(1-1/a) * N^(1-1/a) * (K2^(1/a) * (k:ℝ)^((a-1)/a) * (D^(2/a) * N^(2/a))) := by gcongr
      _ = A * (k:ℝ)^((a-1)/a) * (N^(1-1/a) * N^(2/a)) := by simp only [A]; ring
      _ = _ := by rw [← Real.rpow_add hN0]; congr 2; ring
  have h3 : N^((a-1)/a) ≤ A * (k:ℝ)^((a-1)/a) := by
    have e : N^2 = N^((a-1)/a) * N^(1+1/a) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_natCast]; congr 1; push_cast; field_simp; ring
    rw [e] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : N ≤ A^(a/(a-1)) * k := by
    have h5 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ a/(a-1))
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hN0.le, ← Real.rpow_mul hk0.le, show (a-1)/a*(a/(a-1)) = 1 by field_simp, Real.rpow_one, Real.rpow_one] at h5
    exact h5
  calc ∫ x, |value u x|^p ∂(surface n) ≤ M := by
        refine integral_mono (cont_int _ (Continuous.rpow_const hU.abs fun x => Or.inr (by linarith))) (cont_int _ c2) fun x => ?_
        simp only []
        have : |value u x|^p = ((value u x)^2)^(p/2) := by
          rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
        rw [this]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)
    _ ≤ D * N := hMN
    _ ≤ D * (A^(a/(a-1)) * k) := by gcongr
    _ = _ := by ring

open MeasureTheory in
lemma norm_real {n : ℕ} (u : Poly n) (p : ENNReal) (h0 : p ≠ 0) (ht : p ≠ ⊤) :
    harmonicNorm u p = (∫ x, |value u x|^p.toReal ∂(surface n))^(p.toReal⁻¹) := by
  haveI := surface_prob n
  have hm : MemLp (value u) p (surface n) := (value_cont u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [harmonicNorm, hm.eLpNorm_eq_integral_rpow_norm h0 ht, ENNReal.toReal_ofReal (by positivity)]
  rfl

open MeasureTheory in
lemma norm_top_le {n : ℕ} (u : Poly n) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x, |value u x| ≤ B) : harmonicNorm u ⊤ ≤ B := by
  rw [harmonicNorm, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hB (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall h))

open MeasureTheory in
lemma norm_top_ge {n : ℕ} (u : Poly n) (g : Sphere n → ℝ) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, g x * |value u x| ∂(surface n) ≤ harmonicNorm u ⊤ * ∫ x, g x ∂(surface n) := by
  haveI := surface_prob n
  have hm : MemLp (value u) ⊤ (surface n) := (value_cont u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : ∀ᵐ x ∂(surface n), |value u x| ≤ harmonicNorm u ⊤ := by
    have h1 := ae_le_eLpNormEssSup (f := value u) (μ := surface n)
    filter_upwards [h1] with x hx
    rw [harmonicNorm, eLpNorm_exponent_top]
    have h2 : eLpNormEssSup (value u) (surface n) ≠ ⊤ := by rw [← eLpNorm_exponent_top]; exact hm.2.ne
    have h3 := ENNReal.toReal_mono h2 hx
    simpa using h3
  rw [← integral_const_mul]
  refine integral_mono_ae (cont_int _ (hg.mul (value_cont u).abs)) (cont_int _ (continuous_const.mul hg)) ?_
  filter_upwards [hae] with x hx
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hx (hg0 x)

open MeasureTheory in
/-- weighted lower bound, valid for finite p ≥ 1 or p = ⊤. 0 ≤ g ≤ B, ∫ g ≤ A -/
lemma norm_lower {n : ℕ} (u : Poly n) (g : Sphere n → ℝ) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hgB : ∀ x, g x ≤ B) (hgA : ∫ x, g x ∂(surface n) ≤ A) (p : ENNReal) (hp : 2 < p) :
    ∫ x, g x * |value u x| ∂(surface n) ≤ harmonicNorm u p * (A^(1-reciprocal p) * B^(reciprocal p)) := by
  haveI := surface_prob n
  by_cases ht : p = ⊤
  · subst ht
    refine (norm_top_ge u g hg hg0).trans ?_
    simp only [reciprocal, if_true, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left hgA ENNReal.toReal_nonneg
  have h0 : p ≠ 0 := by rintro rfl; simp at hp
  have hr : 2 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) ht).2 hp; simpa using this
  rw [norm_real u p h0 ht]
  simp only [reciprocal, if_neg ht]
  set r := p.toReal
  have hc : r.HolderConjugate (r.conjExponent) := Real.HolderConjugate.conjExponent (by linarith)
  set s := r.conjExponent
  have hs1 : 1 < s := hc.symm.lt
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := surface n) hc (f := fun x => |value u x|) (g := g)
    (Filter.Eventually.of_forall fun x => abs_nonneg _) (Filter.Eventually.of_forall hg0)
    ((value_cont u).abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [mul_comm (g _)]
  refine h1.trans ?_
  rw [one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∫ x, g x^s ∂(surface n) ≤ B^(s-1) * A := by
    calc ∫ x, g x^s ∂(surface n) ≤ ∫ x, B^(s-1) * g x ∂(surface n) := by
          refine integral_mono (cont_int _ (hg.rpow_const fun x => Or.inr (by linarith))) (cont_int _ (continuous_const.mul hg)) fun x => ?_
          simp only []
          rcases (hg0 x).eq_or_lt with h | h
          · rw [← h, Real.zero_rpow (by linarith), mul_zero]
          · have : g x^s = g x^(s-1) * g x := by rw [← Real.rpow_add_one h.ne']; ring_nf
            rw [this]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le (hgB x) (by linarith)) h.le
      _ = B^(s-1) * ∫ x, g x ∂(surface n) := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hsr : 1/s = 1 - r⁻¹ := by have := hc.inv_add_inv_eq_one; rw [one_div]; linarith
  have h3 : 0 ≤ ∫ x, g x^s ∂(surface n) := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _
  calc (∫ x, g x^s ∂(surface n))^(1/s) ≤ (B^(s-1) * A)^(1/s) := Real.rpow_le_rpow h3 h2 (by positivity)
    _ = A^(1-r⁻¹) * B^(r⁻¹) := by
      rw [Real.mul_rpow (by positivity) hA.le, ← Real.rpow_mul hB.le, ← hsr]
      have : (s-1)*(1/s) = r⁻¹ := by
        have : s ≠ 0 := by linarith
        have h5 : (s-1)*(1/s) = 1 - 1/s := by field_simp
        rw [h5, hsr]; ring
      rw [this]; ring

/-- the diagonal value of the zonal harmonic -/
lemma zon_diag {n : ℕ} (x : Sphere n) (k : ℕ) : cv (zon (cx x) (k+1)) x = bc n (k+1) + bc n k := by
  let ev : CPoly n →+* ℂ := MvPolynomial.eval (fun i => ((x.1 i : ℝ) : ℂ))
  have hl : cv (lin (cx x)) x = 1 := by
    have := cx_sq x
    simp only [cv, lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [← this]; exact Finset.sum_congr rfl fun _ _ => by simp [cx, pow_two]
  have hfac := GS_factor x x 1 1 (by norm_num) (by rw [hl]; norm_num)
  have hrho : ev (rho n) = 1 := cv_rho x
  have e1 : (PowerSeries.mk fun j => cv (geg (cx x) j) x) = PowerSeries.map ev (GS (cx x)) := by
    ext j; simp [GS, cv, ev]
  have e2 : (PowerSeries.mk fun j => cv (zon (cx x) j) x) = PowerSeries.map ev (GT (cx x)) := by
    ext j; simp [zon, cv, ev]
  have hD : PowerSeries.map ev (GD (cx x)) = (1 - PowerSeries.X)^2 := by
    have hl' : ev (lin (cx x)) = 1 := hl
    simp only [GD, map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C, hrho, hl', map_ofNat]; ring
  set S := PowerSeries.map ev (GS (cx x)) with hS
  -- ODE for (1-X) S : equals the series of (1-X)^(-n)
  have o := congrArg (PowerSeries.map ev) (GS_ode (cx x))
  have e3 : ∀ F : PowerSeries (CPoly n), PowerSeries.map ev (PowerSeries.derivative (CPoly n) F) = PowerSeries.derivative ℂ (PowerSeries.map ev F) := by
    intro F; ext j; simp [PowerSeries.coeff_derivative]
  have hl' : ev (lin (cx x)) = 1 := hl
  rw [map_mul, e3, hD] at o
  simp only [map_mul, map_add, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C, hrho, hl', map_natCast, mul_one] at o
  have o1 : (1 - PowerSeries.X) * PowerSeries.derivative ℂ S = ((n:PowerSeries ℂ)+1) * S := by
    have h0 : (1 - PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
      intro h; have := congrArg (PowerSeries.coeff 0) h; simp at this
    apply mul_left_cancel₀ h0
    linear_combination o
  have b := bin_ode (n:ℂ) 1
  simp only [one_pow, mul_one, map_one, map_natCast] at b
  have h2 : (1 - PowerSeries.X) * S = PowerSeries.mk fun j => bc n j := by
    rw [← sub_eq_zero]
    apply ode_uniq (1 - PowerSeries.X) (n:PowerSeries ℂ) _ (by simp)
    · have d1 : PowerSeries.derivative ℂ (PowerSeries.X : PowerSeries ℂ) = 1 := PowerSeries.derivative_X
      rw [map_sub, Derivation.leibniz, map_sub, d1, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]
      linear_combination (1 - PowerSeries.X) * o1 - b
    · have q : PowerSeries.coeff 0 S = 1 := by rw [hS, PowerSeries.coeff_map]; simp [GS, geg]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at q
      simp [bc, q]
  have h3 : PowerSeries.map ev (GT (cx x)) = (PowerSeries.mk fun j => bc n j) + PowerSeries.X * (PowerSeries.mk fun j => bc n j) := by
    rw [← h2, GT]
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C, hrho, mul_one]
    ring
  have := congrArg (PowerSeries.coeff (k+1)) (e2.trans h3)
  simpa [PowerSeries.coeff_succ_X_mul] using this

/-- real binomial-type coefficient, comparable to (j+1)^(n-1) -/
lemma bc_nat (n : ℕ) (hn : 1 ≤ n) (j : ℕ) : bc n j = ((Nat.choose (j+(n-1)) (n-1) : ℕ):ℂ) := by
  induction j with
  | zero => simp [bc]
  | succ j ih =>
    rw [bc, ih]
    have h3 : (j+1) * Nat.choose (j+1+(n-1)) (n-1) = (j+n) * Nat.choose (j+(n-1)) (n-1) := by
      have h4 := Nat.choose_mul_succ_eq (j+(n-1)) (n-1)
      have e1 : j+(n-1)+1-(n-1) = j+1 := by omega
      have e2 : j+(n-1)+1 = j+n := by omega
      rw [e1] at h4
      rw [show j+1+(n-1) = j+(n-1)+1 by omega]
      rw [mul_comm, ← h4, e2]; ring
    have h5 : ((j:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [mul_div_assoc', div_eq_iff h5]
    have h6 : ((j:ℂ)+1) * ((Nat.choose (j+1+(n-1)) (n-1) : ℕ):ℂ) = ((j:ℂ)+n) * ((Nat.choose (j+(n-1)) (n-1) : ℕ):ℂ) := by exact_mod_cast h3
    linear_combination -h6

lemma dim_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : Sphere n) :
    value (zR x (k+1)) x = (Nat.choose (k+1+(n-1)) (n-1) : ℝ) + Nat.choose (k+(n-1)) (n-1) := by
  have h := zon_diag x k
  rw [← toC_zR, cv_toC, bc_nat n hn, bc_nat n hn] at h
  exact_mod_cast h

lemma dim_bounds (n : ℕ) (hn : 1 ≤ n) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : Sphere n,
    c * (k:ℝ)^(n-1) ≤ value (zR x k) x ∧ value (zR x k) x ≤ C * (k:ℝ)^(n-1) := by
  refine ⟨1/((n-1).factorial:ℝ), 2*(n+1)^(n-1), by positivity, by positivity, ?_⟩
  intro k hk x
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [dim_eq hn]
  have up : ∀ i ≤ j+1, (Nat.choose (i+(n-1)) (n-1) : ℝ) ≤ (n+1)^(n-1) * ((j+1:ℕ):ℝ)^(n-1) := by
    intro i hi
    have h1 : (Nat.choose (i+(n-1)) (n-1)) ≤ (i+(n-1))^(n-1) := Nat.choose_le_pow _ _
    have h2 : (i+(n-1))^(n-1) ≤ ((n+1)*(j+1))^(n-1) := Nat.pow_le_pow_left (by
      have : i + (n-1) ≤ (j+1) + n := by omega
      nlinarith) _
    have h3 := h1.trans h2
    rw [mul_pow] at h3
    exact_mod_cast h3
  constructor
  · have h1 : ((j+1+(n-1)+1-(n-1)))^(n-1) ≤ Nat.descFactorial (j+1+(n-1)) (n-1) := Nat.pow_sub_le_descFactorial _ _
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    have h2 : (j+1)^(n-1) ≤ (n-1).factorial * Nat.choose (j+1+(n-1)) (n-1) := (Nat.pow_le_pow_left (by omega) _).trans h1
    have h3 : ((j+1:ℕ):ℝ)^(n-1) ≤ ((n-1).factorial:ℝ) * (Nat.choose (j+1+(n-1)) (n-1) : ℝ) := by exact_mod_cast h2
    have h4 : (0:ℝ) < ((n-1).factorial:ℝ) := by positivity
    have h5 : (0:ℝ) ≤ (Nat.choose (j+(n-1)) (n-1) : ℝ) := Nat.cast_nonneg _
    rw [one_div, inv_mul_le_iff₀ h4]
    nlinarith
  · have h1 := up (j+1) le_rfl
    have h2 := up j (by omega)
    linarith

lemma sup_bound {n k : ℕ} (hn : 1 ≤ n) {u : Poly n} (hu : Harmonic k u) (h1 : scalar u u = 1) (x : Sphere n) :
    (value u x)^2 ≤ value (zR x k) x := by
  obtain ⟨b, hb⟩ := basis_exists hn k
  have e := basis_expand hb hu
  have h2 : value u x = ∑ i, scalar u (b i) * value (b i) x := by
    have := congrArg (fun p => value p x) e
    simp only [value, map_sum, MvPolynomial.smul_eval] at this
    exact this
  have h3 : ∑ i, scalar u (b i)^2 = 1 := by
    rw [← h1]
    nth_rewrite 2 [e]
    rw [scalar_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scalar_smul, scalar_comm (b i) u]; ring
  rw [h2, addition hn hb]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [h3, one_mul]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => pow_two _)


/-- polynomials in ζ, ζ̄ -/
abbrev WPoly (n : ℕ) := MvPolynomial (Fin (n+1) ⊕ Fin (n+1)) ℂ

noncomputable def ipS {n : ℕ} (v w : Sphere n) : ℝ := inner ℝ v.1 w.1
noncomputable def ta {n : ℕ} (q : Sphere n × Sphere n) : ℝ := 1 - (ipS q.1 q.2)^2
noncomputable def ze {n : ℕ} (q : Sphere n × Sphere n) (i : Fin (n+1)) : ℂ :=
  ((Real.sqrt (ta q) * q.1.1 i : ℝ) : ℂ) + ((q.2.1 i - ipS q.1 q.2 * q.1.1 i : ℝ):ℂ) * Complex.I
noncomputable def zb {n : ℕ} (q : Sphere n × Sphere n) (i : Fin (n+1)) : ℂ :=
  ((Real.sqrt (ta q) * q.1.1 i : ℝ) : ℂ) - ((q.2.1 i - ipS q.1 q.2 * q.1.1 i : ℝ):ℂ) * Complex.I

lemma ipS_eq {n : ℕ} (v w : Sphere n) : ipS v w = ∑ i, v.1 i * w.1 i := by
  simp [ipS, PiLp.inner_apply, mul_comm]

lemma ta_nonneg {n : ℕ} (q : Sphere n × Sphere n) : 0 ≤ ta q := by
  have h := abs_real_inner_le_norm q.1.1 q.2.1
  have h1 : ‖q.1.1‖ = 1 := by simpa using q.1.2
  have h2 : ‖q.2.1‖ = 1 := by simpa using q.2.2
  rw [h1, h2, mul_one] at h
  have : (ipS q.1 q.2)^2 ≤ 1 := by rw [← sq_abs]; have := abs_nonneg (ipS q.1 q.2); unfold ipS at *; nlinarith
  unfold ta; linarith

lemma ze_sq {n : ℕ} (q : Sphere n × Sphere n) : ∑ i, ze q i ^ 2 = 0 ∧ ∑ i, zb q i ^ 2 = 0 ∧ ∑ i, ze q i * zb q i = ((2 * ta q : ℝ):ℂ) := by
  have hs := Real.sq_sqrt (ta_nonneg q)
  have h1 := sphere_sq q.1
  have h2 := sphere_sq q.2
  have h3 := (ipS_eq q.1 q.2).symm
  have e1 : ∑ i, (Real.sqrt (ta q) * q.1.1 i)^2 = ta q := by
    simp only [mul_pow, ← Finset.mul_sum, h1, hs, mul_one]
  have e2 : ∑ i, (q.2.1 i - ipS q.1 q.2 * q.1.1 i)^2 = ta q := by
    have : ∀ i, (q.2.1 i - ipS q.1 q.2 * q.1.1 i)^2 = q.2.1 i^2 - 2 * ipS q.1 q.2 * (q.1.1 i * q.2.1 i) + (ipS q.1 q.2)^2 * q.1.1 i^2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, ta]; ring
  have e3 : ∑ i, (Real.sqrt (ta q) * q.1.1 i) * (q.2.1 i - ipS q.1 q.2 * q.1.1 i) = 0 := by
    have : ∀ i, (Real.sqrt (ta q) * q.1.1 i) * (q.2.1 i - ipS q.1 q.2 * q.1.1 i) = Real.sqrt (ta q) * (q.1.1 i * q.2.1 i) - Real.sqrt (ta q) * ipS q.1 q.2 * q.1.1 i^2 := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h3]; ring
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ i, ze q i^2 = (((Real.sqrt (ta q) * q.1.1 i)^2 : ℝ):ℂ) - (((q.2.1 i - ipS q.1 q.2 * q.1.1 i)^2:ℝ):ℂ) + 2 * Complex.I * (((Real.sqrt (ta q) * q.1.1 i) * (q.2.1 i - ipS q.1 q.2 * q.1.1 i):ℝ):ℂ) := by
      intro i; simp only [ze]; push_cast; linear_combination (((q.2.1 i:ℝ):ℂ) - (ipS q.1 q.2:ℂ) * (q.1.1 i:ℂ))^2 * Complex.I_sq
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, e1, e2, e3]; simp
  · have : ∀ i, zb q i^2 = (((Real.sqrt (ta q) * q.1.1 i)^2 : ℝ):ℂ) - (((q.2.1 i - ipS q.1 q.2 * q.1.1 i)^2:ℝ):ℂ) - 2 * Complex.I * (((Real.sqrt (ta q) * q.1.1 i) * (q.2.1 i - ipS q.1 q.2 * q.1.1 i):ℝ):ℂ) := by
      intro i; simp only [zb]; push_cast; linear_combination (((q.2.1 i:ℝ):ℂ) - (ipS q.1 q.2:ℂ) * (q.1.1 i:ℂ))^2 * Complex.I_sq
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, e1, e2, e3]; simp
  · have : ∀ i, ze q i * zb q i = (((Real.sqrt (ta q) * q.1.1 i)^2 : ℝ):ℂ) + (((q.2.1 i - ipS q.1 q.2 * q.1.1 i)^2:ℝ):ℂ) := by
      intro i; simp only [zb, ze]; push_cast; linear_combination -(((q.2.1 i:ℝ):ℂ) - (ipS q.1 q.2:ℂ) * (q.1.1 i:ℂ))^2 * Complex.I_sq
    simp only [this, Finset.sum_add_distrib, ← Complex.ofReal_sum, e1, e2]; push_cast; ring

noncomputable def wv {n : ℕ} (P : WPoly n) (q : Sphere n × Sphere n) : ℂ := MvPolynomial.eval (Sum.elim (ze q) (zb q)) P

lemma ip_cont {n : ℕ} : Continuous fun q : Sphere n × Sphere n => ipS q.1 q.2 := by
  unfold ipS
  exact (continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)

lemma ta_cont {n : ℕ} : Continuous (ta : Sphere n × Sphere n → ℝ) := continuous_const.sub (ip_cont.pow 2)

lemma coord_cont {n : ℕ} (i : Fin (n+1)) : Continuous fun x : Sphere n => x.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

lemma ze_cont {n : ℕ} (i : Fin (n+1)) : Continuous fun q : Sphere n × Sphere n => ze q i := by
  have h1 := (coord_cont i).comp (continuous_fst (X := Sphere n) (Y := Sphere n))
  have h2 := (coord_cont i).comp (continuous_snd (X := Sphere n) (Y := Sphere n))
  exact (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp ta_cont).mul h1)).add ((Complex.continuous_ofReal.comp (h2.sub (ip_cont.mul h1))).mul continuous_const)

lemma zb_cont {n : ℕ} (i : Fin (n+1)) : Continuous fun q : Sphere n × Sphere n => zb q i := by
  have h1 := (coord_cont i).comp (continuous_fst (X := Sphere n) (Y := Sphere n))
  have h2 := (coord_cont i).comp (continuous_snd (X := Sphere n) (Y := Sphere n))
  exact (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp ta_cont).mul h1)).sub ((Complex.continuous_ofReal.comp (h2.sub (ip_cont.mul h1))).mul continuous_const)

lemma wv_cont {n : ℕ} (P : WPoly n) : Continuous (wv P) := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
  rcases i with i | i
  · exact ze_cont i
  · exact zb_cont i

noncomputable def wmeas (n : ℕ) : MeasureTheory.Measure (Sphere n × Sphere n) := (surface n).prod (surface n)

noncomputable def E {n : ℕ} (j : ℕ) (P : WPoly n) : ℂ := ∫ q, ((ta q : ℝ):ℂ)^j * wv P q ∂(wmeas n)

lemma wmeas_prob (n : ℕ) : MeasureTheory.IsProbabilityMeasure (wmeas n) := by
  haveI := surface_prob n
  unfold wmeas; infer_instance

noncomputable def EL (n j : ℕ) : WPoly n →ₗ[ℂ] ℂ where
  toFun := E j
  map_add' P Q := by
    haveI := wmeas_prob n
    simp only [E, wv, map_add, mul_add]
    exact MeasureTheory.integral_add (cont_int _ (((Complex.continuous_ofReal.comp ta_cont).pow j).mul (wv_cont P))) (cont_int _ (((Complex.continuous_ofReal.comp ta_cont).pow j).mul (wv_cont Q)))
  map_smul' c P := by
    simp only [E, wv, MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext q; ring

noncomputable def Dab {n : ℕ} (a b : Fin (n+1)) (P : WPoly n) : WPoly n :=
  MvPolynomial.X (Sum.inl a) * MvPolynomial.pderiv (Sum.inl b) P - MvPolynomial.X (Sum.inl b) * MvPolynomial.pderiv (Sum.inl a) P
  + (MvPolynomial.X (Sum.inr a) * MvPolynomial.pderiv (Sum.inr b) P - MvPolynomial.X (Sum.inr b) * MvPolynomial.pderiv (Sum.inr a) P)

lemma E_rot {n : ℕ} (j : ℕ) (a b : Fin (n+1)) (P : WPoly n) : E j (Dab a b P) = 0 := by
  haveI := surface_prob n
  haveI := wmeas_prob n
  by_cases hab : a = b
  · subst hab; simp [E, wv, Dab]
  have hip : ∀ t (q : Sphere n × Sphere n), ipS (rotS (rotE hab t) q.1) (rotS (rotE hab t) q.2) = ipS q.1 q.2 := by
    intro t q; simp only [ipS, rotS]; exact (rotE hab t).inner_map_map _ _
  refine flow_int (wmeas n) (fun t q => (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2)) (fun t => (rotS_mp _).prod (rotS_mp _))
    (fun t => ((rotS_cont _).comp continuous_fst).prodMk ((rotS_cont _).comp continuous_snd))
    (fun q => ((ta q : ℝ):ℂ)^j * wv P q) _ (((Complex.continuous_ofReal.comp ta_cont).pow j).mul (wv_cont P))
    (((Complex.continuous_ofReal.comp ta_cont).pow j).mul (wv_cont _)) ?_
  intro q t
  have hta : ∀ t, ta (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) = ta q := by
    intro t; simp only [ta, hip]
  simp only [hta]
  refine HasDerivAt.const_mul _ ?_
  have d1 := fun i => (rotE_deriv hab t q.1.1 i)
  have d2 := fun i => (rotE_deriv hab t q.2.1 i)
  have dz : ∀ i, HasDerivAt (fun t => ze (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) i)
      ((if i = a then - ze (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) b else 0) + (if i = b then ze (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) a else 0)) t := by
    intro i
    simp only [ze, hta, hip]
    have h1 := ((d1 i).const_mul (Real.sqrt (ta q))).ofReal_comp
    have h2 := (((d2 i).sub ((d1 i).const_mul (ipS q.1 q.2))).ofReal_comp).mul_const Complex.I
    refine (h1.add h2).congr_deriv ?_
    simp only [rotS]
    split_ifs <;> push_cast <;> ring
  have db : ∀ i, HasDerivAt (fun t => zb (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) i)
      ((if i = a then - zb (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) b else 0) + (if i = b then zb (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) a else 0)) t := by
    intro i
    simp only [zb, hta, hip]
    have h1 := ((d1 i).const_mul (Real.sqrt (ta q))).ofReal_comp
    have h2 := (((d2 i).sub ((d1 i).const_mul (ipS q.1 q.2))).ofReal_comp).mul_const Complex.I
    refine (h1.sub h2).congr_deriv ?_
    simp only [rotS]
    split_ifs <;> push_cast <;> ring
  have := eval_deriv P (fun t => Sum.elim (ze (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2)) (zb (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2)))
    (Sum.elim (fun i => (if i = a then - ze (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) b else 0) + (if i = b then ze (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) a else 0))
      (fun i => (if i = a then - zb (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) b else 0) + (if i = b then zb (rotS (rotE hab t) q.1, rotS (rotE hab t) q.2) a else 0))) t
    (by rintro (i | i); exacts [dz i, db i])
  refine this.congr_deriv ?_
  simp only [wv, Dab, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sub, map_mul, MvPolynomial.eval_X]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

noncomputable def uL {n : ℕ} (u : CPoly n) : WPoly n := MvPolynomial.rename Sum.inl u
noncomputable def linB {n : ℕ} (x : Fin (n+1) → ℂ) : WPoly n := ∑ i, MvPolynomial.C (x i) * MvPolynomial.X (Sum.inr i)

lemma pd_uL {n : ℕ} (a : Fin (n+1)) (u : CPoly n) : MvPolynomial.pderiv (Sum.inl a) (uL u) = uL (MvPolynomial.pderiv a u) := by
  exact MvPolynomial.pderiv_rename Sum.inl_injective a u

lemma pd_uL' {n : ℕ} (a : Fin (n+1)) (u : CPoly n) : MvPolynomial.pderiv (Sum.inr a) (uL u) = 0 := by
  classical
  unfold uL
  induction u using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp => simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X, smul_zero, add_zero]; simp

lemma pd_linB {n : ℕ} (x : Fin (n+1) → ℂ) (a : Fin (n+1)) : MvPolynomial.pderiv (Sum.inr a) (linB x) = MvPolynomial.C (x a) := by
  classical
  simp only [linB, map_sum, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb, hb]
  · simp

lemma pd_linB' {n : ℕ} (x : Fin (n+1) → ℂ) (a : Fin (n+1)) : MvPolynomial.pderiv (Sum.inl a) (linB x) = 0 := by
  classical
  simp only [linB, map_sum, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero]
  simp

lemma E_mix {n : ℕ} (j : ℕ) (P : WPoly n) : E j ((∑ i, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) * P) = 2 * E (j+1) P := by
  unfold E
  rw [← MeasureTheory.integral_const_mul]
  congr 1; ext q
  have := (ze_sq q).2.2
  simp only [wv, map_mul, map_sum, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, this]
  push_cast; ring

lemma E_rhoR {n : ℕ} (j : ℕ) (P : WPoly n) : E j ((∑ i, MvPolynomial.X (Sum.inr i) ^ 2) * P) = 0 := by
  unfold E
  have : ∀ q : Sphere n × Sphere n, ((ta q : ℝ):ℂ)^j * wv ((∑ i, MvPolynomial.X (Sum.inr i) ^ 2) * P) q = 0 := by
    intro q
    have := (ze_sq q).2.1
    simp only [wv, map_mul, map_sum, map_pow, MvPolynomial.eval_X, Sum.elim_inr, this]
    ring
  simp only [this, MeasureTheory.integral_zero]

set_option maxHeartbeats 2000000 in
lemma beam_step {n : ℕ} (hn : 2 ≤ n) (j k : ℕ) (x : Fin (n+1) → ℂ) (u : CPoly n) (hu : HarmC (k+1) u) (a : Fin (n+1)) :
    (((n:ℂ)+2*k)*((n:ℂ)+k) - (k+1)) * E j (MvPolynomial.X (Sum.inr a) * (uL u * linB x ^ k)) =
      2*((n:ℂ)+2*k-1) * E (j+1) (uL (MvPolynomial.pderiv a u) * linB x ^ k) := by
  classical
  set h := linB x ^ k with hh
  let v : Fin (n+1) → WPoly n := fun b => uL (MvPolynomial.pderiv b u)
  let zz : Fin (n+1) → WPoly n := fun b => MvPolynomial.X (Sum.inl b)
  let yy : Fin (n+1) → WPoly n := fun b => MvPolynomial.X (Sum.inr b)
  let dh : Fin (n+1) → WPoly n := fun b => MvPolynomial.pderiv (Sum.inr b) h
  set mix : WPoly n := ∑ i, zz i * yy i with hmix
  set rr : WPoly n := ∑ i, yy i ^ 2 with hrr
  set T : WPoly n := ∑ b, yy b * v b with hT
  have h1 : ∀ b, MvPolynomial.pderiv (Sum.inl b) h = 0 := by
    intro b; rw [hh, Derivation.leibniz_pow, pd_linB']; simp
  have euler_h : ∑ b, yy b * dh b = (k:WPoly n) * h := by
    have : ∀ b, yy b * dh b = ((k:WPoly n) * linB x^(k-1)) * (MvPolynomial.C (x b) * yy b) := by
      intro b; simp only [dh, hh, Derivation.leibniz_pow, pd_linB, smul_eq_mul, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum]
    change _ * linB x = _
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp
    · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h0]
  have euler_u : ∑ b, zz b * v b = ((k:WPoly n)+1) * uL u := by
    have := congrArg uL hu.1.sum_X_mul_pderiv
    simp only [uL, map_sum, map_mul, MvPolynomial.rename_X, map_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast] at this
    exact this
  have euler_v : ∀ c, ∑ b, zz b * uL (MvPolynomial.pderiv c (MvPolynomial.pderiv b u)) = (k:WPoly n) * v c := by
    intro c
    have := congrArg uL (hu.1.pderiv (i := c)).sum_X_mul_pderiv
    simp only [uL, map_sum, map_mul, MvPolynomial.rename_X, map_nsmul, nsmul_eq_mul, Nat.add_sub_cancel, map_natCast] at this
    simp only [pderiv_comm' c]
    exact this
  have lap : ∑ b, uL (MvPolynomial.pderiv b (MvPolynomial.pderiv b u)) = 0 := by
    have := congrArg uL hu.2
    simpa only [uL, map_sum, map_zero] using this
  have pz : ∀ c b, MvPolynomial.pderiv (Sum.inl c) (zz b) = if b = c then 1 else 0 := by
    intro c b; simp only [zz, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inl.injEq]

  have pz' : ∀ c b, MvPolynomial.pderiv (Sum.inr c) (zz b) = 0 := by
    intro c b; simp [zz, MvPolynomial.pderiv_X, Pi.single_apply]
  have py : ∀ c b, MvPolynomial.pderiv (Sum.inr c) (yy b) = if b = c then 1 else 0 := by
    intro c b; simp only [yy, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inr.injEq]
  have py' : ∀ c b, MvPolynomial.pderiv (Sum.inl c) (yy b) = 0 := by
    intro c b; simp [yy, MvPolynomial.pderiv_X, Pi.single_apply]
  have card : ∀ P : WPoly n, ∑ _b : Fin (n+1), P = ((n:WPoly n)+1) * P := by
    intro P; simp
  -- identity 1
  have I1 : ∑ b, Dab a b (yy b * uL u * h) = zz a * T * h - mix * (v a * h) + ((n:WPoly n)+k) * (yy a * (uL u * h)) - rr * (dh a * uL u) := by
    have : ∀ b, Dab a b (yy b * uL u * h) = zz a * (yy b * v b) * h - (zz b * yy b) * (v a * h)
        + (yy a * (uL u * h) + yy a * uL u * (yy b * dh b)) - yy b^2 * (dh a * uL u) - (if b = a then yy a * (uL u * h) else 0) := by
      intro b
      change zz a * MvPolynomial.pderiv (Sum.inl b) (yy b * uL u * h) - zz b * MvPolynomial.pderiv (Sum.inl a) (yy b * uL u * h)
       + (yy a * MvPolynomial.pderiv (Sum.inr b) (yy b * uL u * h) - yy b * MvPolynomial.pderiv (Sum.inr a) (yy b * uL u * h)) = _
      simp only [Derivation.leibniz, smul_eq_mul, h1, py, py', pd_uL, pd_uL', if_true]
      split_ifs with hb
      · subst hb; simp only [v, dh]; ring
      · simp only [v, dh]; ring
    rw [Finset.sum_congr rfl fun b _ => this b]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, euler_h, card, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [← hT, ← hmix, ← hrr]
    ring
  have I2 : ∑ c, ∑ b, Dab c b (zz a * yy c * v b * h) = mix * (v a * h) - ((k:WPoly n)+1) * (yy a * (uL u * h))
      - ((n:WPoly n) + 2*k) * (zz a * T * h) + rr * (zz a * ∑ b, v b * dh b) := by
    have : ∀ c b, Dab c b (zz a * yy c * v b * h) =
        (if a = b then 1 else 0) * ((zz c * yy c) * (v b * h)) + (zz c * yy c) * (zz a * h) * uL (MvPolynomial.pderiv b (MvPolynomial.pderiv b u))
        - (if a = c then 1 else 0) * (yy c * h * (zz b * v b)) - zz a * h * (yy c * (zz b * uL (MvPolynomial.pderiv c (MvPolynomial.pderiv b u))))
        + (if c = b then 1 else 0) * (zz a * h * (yy c * v b)) + yy c^2 * (zz a * (v b * dh b))
        - zz a * h * (yy b * v b) - (yy c * dh c) * (zz a * (yy b * v b)) := by
      intro c b
      change zz c * MvPolynomial.pderiv (Sum.inl b) (zz a * yy c * v b * h) - zz b * MvPolynomial.pderiv (Sum.inl c) (zz a * yy c * v b * h)
       + (yy c * MvPolynomial.pderiv (Sum.inr b) (zz a * yy c * v b * h) - yy b * MvPolynomial.pderiv (Sum.inr c) (zz a * yy c * v b * h)) = _
      simp only [Derivation.leibniz, smul_eq_mul, h1, py, py', pz, pz', v, pd_uL, pd_uL', if_true, dh]
      ring
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => this c b]
    have e4 : ∑ c, ∑ b, zz a * h * (yy c * (zz b * uL (MvPolynomial.pderiv c (MvPolynomial.pderiv b u)))) = zz a * h * ((k:WPoly n) * T) := by
      simp only [← Finset.mul_sum, euler_v]
      congr 1
      rw [hT, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ c, ∑ b, (if a = c then 1 else 0) * (yy c * h * (zz b * v b)) = yy a * h * (((k:WPoly n)+1) * uL u) := by
      have : ∀ c, ∑ b, (if a = c then (1:WPoly n) else 0) * (yy c * h * (zz b * v b)) = if a = c then yy c * h * (((k:WPoly n)+1) * uL u) else 0 := by
        intro c; rw [← Finset.mul_sum, ← Finset.mul_sum, euler_u]; split_ifs <;> simp
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e4, e3]
    have e5 : ∑ c, ∑ b, (if a = b then 1 else 0) * ((zz c * yy c) * (v b * h)) = mix * (v a * h) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul, ← hmix]
    have e6 : ∑ c, ∑ b, (if c = b then 1 else 0) * (zz a * h * (yy c * v b)) = zz a * h * T := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, ← hT]
    simp only [e5, e6, ← Finset.mul_sum, ← Finset.sum_mul, lap, euler_h, card]
    simp only [← hT, ← hmix, ← hrr]
    ring
  have hc : ∀ (c : ℂ) (P : WPoly n), E j (MvPolynomial.C c * P) = c * E j P := by
    intro c P; rw [← MvPolynomial.smul_eq_C_mul]; exact (EL n j).map_smul c P
  have J1 := congrArg (EL n j) I1
  have J2 := congrArg (EL n j) I2
  rw [map_sum, Finset.sum_eq_zero fun b _ => (show EL n j (Dab a b _) = 0 from E_rot j a b _)] at J1
  simp only [map_sum] at J2
  rw [Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun b _ => (show EL n j (Dab c b _) = 0 from E_rot j c b _)] at J2
  have n1 : ((n:WPoly n)+(k:WPoly n)) = MvPolynomial.C ((n:ℂ)+k) := by simp
  have n2 : ((k:WPoly n)+1) = MvPolynomial.C ((k:ℂ)+1) := by simp
  have n3 : ((n:WPoly n)+2*(k:WPoly n)) = MvPolynomial.C ((n:ℂ)+2*k) := by simp only [map_add, map_mul, map_natCast, map_ofNat]
  rw [n1, map_sub, map_add, map_sub] at J1
  rw [n2, n3, map_add, map_sub, map_sub] at J2
  change 0 = E j _ - E j _ + E j _ - E j _ at J1
  change 0 = E j _ - E j _ - E j _ + E j _ at J2
  rw [hc, hrr, E_rhoR, hmix, E_mix] at J1
  rw [hc, hc, hrr, E_rhoR, hmix, E_mix] at J2
  change _ * E j (yy a * (uL u * h)) = _ * E (j+1) (v a * h)
  linear_combination -((n:ℂ)+2*k) * J1 - J2

lemma beam_iso {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : ∀ j : ℕ, ∃ β : ℂ, ∀ (u : CPoly n) (x : Fin (n+1) → ℂ), HarmC k u →
    E j (uL u * linB x ^ k) = β * MvPolynomial.eval x u := by
  induction k with
  | zero =>
    intro j
    refine ⟨E j (1 : WPoly n), fun u x hu => ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, u = MvPolynomial.C c := ⟨_, (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hu.1.totalDegree_le))⟩
    have := (EL n j).map_smul c 1
    rw [MvPolynomial.smul_eq_C_mul] at this
    change E j _ = c * E j (1 : WPoly n) at this
    simp only [uL, MvPolynomial.rename_C, pow_zero, MvPolynomial.eval_C]
    rw [this]; ring
  | succ k ih =>
    intro j
    obtain ⟨β, hβ⟩ := ih (j+1)
    set K : ℂ := (((n:ℂ)+2*k)*((n:ℂ)+k) - (k+1)) with hK
    have hK0 : K ≠ 0 := by
      have h1 : K = (((n+2*k)*(n+k) - (k+1) : ℕ):ℂ) := by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; rw [hK]
      rw [h1]
      have : k+1 < (n+2*k)*(n+k) := by nlinarith
      exact_mod_cast (by omega : (n+2*k)*(n+k) - (k+1) ≠ 0)
    refine ⟨K⁻¹ * (2*((n:ℂ)+2*k-1)) * β * (k+1), fun u x hu => ?_⟩
    have e : uL u * linB x ^ (k+1) = ∑ a, MvPolynomial.C (x a) * (MvPolynomial.X (Sum.inr a) * (uL u * linB x ^ k)) := by
      rw [pow_succ]; nth_rewrite 2 [linB]; rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∀ a, E j (MvPolynomial.C (x a) * (MvPolynomial.X (Sum.inr a) * (uL u * linB x ^ k))) =
        K⁻¹ * (2*((n:ℂ)+2*k-1)) * β * (x a * MvPolynomial.eval x (MvPolynomial.pderiv a u)) := by
      intro a
      have h3 := beam_step hn j k x u hu a
      rw [hβ _ x (hu.pderiv a)] at h3
      rw [← MvPolynomial.smul_eq_C_mul]
      refine ((EL n j).map_smul (x a) _).trans ?_
      change x a * E j _ = _
      rw [← hK] at h3
      have h4 : E j (MvPolynomial.X (Sum.inr a) * (uL u * linB x ^ k)) = K⁻¹ * (2*((n:ℂ)+2*k-1) * (β * MvPolynomial.eval x (MvPolynomial.pderiv a u))) := by
        rw [← h3, inv_mul_cancel_left₀ hK0]
      rw [h4]; ring
    have h3 := congrArg (MvPolynomial.eval x) hu.1.sum_X_mul_pderiv
    simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h3
    rw [e]
    refine (map_sum (EL n j) _ _).trans ?_
    refine (Finset.sum_congr rfl fun a _ => h2 a).trans ?_
    rw [← Finset.mul_sum, h3]; push_cast; ring

lemma eval_zb {n : ℕ} (u : Poly n) (q : Sphere n × Sphere n) :
    MvPolynomial.eval (zb q) (toC u) = (starRingEnd ℂ) (MvPolynomial.eval (ze q) (toC u)) := by
  have h : ∀ i, zb q i = (starRingEnd ℂ) (ze q i) := by
    intro i; simp [zb, ze, sub_eq_add_neg]
  unfold toC
  induction u using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hp, h]

noncomputable def ev2 {n : ℕ} (u : Poly n) (q : Sphere n × Sphere n) : ℝ := ‖MvPolynomial.eval (ze q) (toC u)‖^2

lemma ev2_cont {n : ℕ} (u : Poly n) : Continuous (ev2 u) :=
  (((MvPolynomial.continuous_eval _).comp (continuous_pi fun i => ze_cont i)).norm).pow 2

open MeasureTheory in
lemma iso {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : ∃ B : ℝ, ∀ u : Poly n, Harmonic k u → ∫ q, ev2 u q ∂(wmeas n) = B * scalar u u := by
  haveI := surface_prob n
  haveI := wmeas_prob n
  obtain ⟨β, hβ⟩ := beam_iso hn k 0
  have hc : ((cR n k : ℝ):ℂ) ≠ 0 := by exact_mod_cast (cR_pos n k).ne'
  have key : ∀ u : Poly n, Harmonic k u → ((∫ q, ev2 u q ∂(wmeas n) : ℝ):ℂ) = ((cR n k : ℝ):ℂ)⁻¹ * β * ((scalar u u : ℝ):ℂ) := by
    intro u hu
    have h1 : ∀ q, ((ev2 u q : ℝ):ℂ) = ((cR n k : ℝ):ℂ)⁻¹ * ∫ y, MvPolynomial.eval (ze q) (toC u) * (cv (lin (zb q)) y ^ k * cv (toC u) y) ∂(surface n) := by
      intro q
      have f := funk (n := n) (by omega) (zb q) k (toC u) (harm_toC hu)
      have f2 : cint (lin (zb q) ^ k * toC u) = ∫ y, cv (lin (zb q)) y ^ k * cv (toC u) y ∂(surface n) := by
        simp only [cint, cv, map_mul, map_pow]
      rw [integral_const_mul, ← f2, f, eval_zb]
      rw [ev2, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      field_simp
    have cc : Continuous fun p : (Sphere n × Sphere n) × Sphere n => MvPolynomial.eval (ze p.1) (toC u) * (cv (lin (zb p.1)) p.2 ^ k * cv (toC u) p.2) := by
      have a1 : Continuous fun q : Sphere n × Sphere n => MvPolynomial.eval (ze q) (toC u) := (MvPolynomial.continuous_eval _).comp (continuous_pi fun i => ze_cont i)
      have a2 : Continuous fun p : (Sphere n × Sphere n) × Sphere n => cv (lin (zb p.1)) p.2 := by
        simp only [cv, lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        exact continuous_finset_sum _ fun i _ => ((zb_cont i).comp continuous_fst).mul (Complex.continuous_ofReal.comp ((coord_cont i).comp continuous_snd))
      exact (a1.comp continuous_fst).mul ((a2.pow k).mul ((cv_cont _).comp continuous_snd))
    rw [← integral_complex_ofReal]
    simp only [h1]
    rw [integral_const_mul, integral_integral_swap (cont_int _ cc)]
    have h2 : ∀ y : Sphere n, ∫ q, MvPolynomial.eval (ze q) (toC u) * (cv (lin (zb q)) y ^ k * cv (toC u) y) ∂(wmeas n) = β * (cv (toC u) y * cv (toC u) y) := by
      intro y
      have h3 := hβ (toC u) (cx y) (harm_toC hu)
      have h4 : E 0 (uL (toC u) * linB (cx y) ^ k) = ∫ q, MvPolynomial.eval (ze q) (toC u) * cv (lin (zb q)) y ^ k ∂(wmeas n) := by
        unfold E
        congr 1; ext q
        simp only [pow_zero, one_mul, wv, uL, map_mul, map_pow, MvPolynomial.eval_rename, Sum.elim_comp_inl]
        congr 2
        simp only [linB, cv, lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr, cx]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h4] at h3
      simp only [← mul_assoc]
      rw [integral_mul_const, h3]
      rfl
    simp only [h2]
    rw [integral_const_mul, scalar_eq, mul_assoc]
    simp only [cint, cv, map_mul]
  refine ⟨(((cR n k : ℝ):ℂ)⁻¹ * β).re, fun u hu => ?_⟩
  have := congrArg Complex.re (key u hu)
  rwa [Complex.re_mul_ofReal, Complex.ofReal_re] at this



noncomputable def DD (n j : ℕ) : ℝ := cR n j * 2^j

lemma DD_pos (n j : ℕ) : 0 < DD n j := mul_pos (cR_pos n j) (by positivity)

lemma DD_succ (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : DD n (j+1) * (1 + (((n:ℝ)-1)/2)/((j:ℝ)+1)) = DD n j := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  simp only [DD, cR]
  have : (2*(j:ℝ)+n+1) ≠ 0 := by positivity
  field_simp
  ring

lemma DD_upper (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    DD n j * ((j:ℝ)+1+((n:ℝ)-1)/2)^(((n:ℝ)-1)/2) ≤ (1+((n:ℝ)-1)/2)^(((n:ℝ)-1)/2) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs := DD_succ n hn
  set α : ℝ := ((n:ℝ)-1)/2 with hα
  have h0 : 0 < α := by rw [hα]; linarith
  induction j with
  | zero => simp [DD, cR]
  | succ j ih =>
    refine le_trans ?_ ih
    rw [← hs j, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (DD_pos n _).le
    have hM : 0 < (j:ℝ)+1+α := by positivity
    have h1 : (((j+1:ℕ):ℝ)+1+α) = ((j:ℝ)+1+α) * (1 + 1/((j:ℝ)+1+α)) := by push_cast; field_simp; ring
    rw [h1, Real.mul_rpow hM.le (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : (1 + 1/((j:ℝ)+1+α))^α ≤ Real.exp (α/((j:ℝ)+1+α)) := by
      calc _ ≤ (Real.exp (1/((j:ℝ)+1+α)))^α := Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (1/((j:ℝ)+1+α))]) h0.le
        _ = _ := by rw [← Real.exp_mul]; congr 1; ring
    refine h2.trans ?_
    have hp : 0 < 1 + α/((j:ℝ)+1) := by positivity
    rw [← Real.le_log_iff_exp_le hp]
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos hp)
    field_simp; ring

lemma DD_lower (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : DD n 1 ≤ DD n (j+1) * ((j:ℝ)+1)^(((n:ℝ)-1)/2) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs := DD_succ n hn
  set α : ℝ := ((n:ℝ)-1)/2 with hα
  have h0 : 0 < α := by rw [hα]; linarith
  induction j with
  | zero => simp
  | succ j ih =>
    refine ih.trans ?_
    rw [← hs (j+1), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (DD_pos n _).le
    have hM : 0 < (j:ℝ)+1 := by positivity
    have h1 : (((j+1:ℕ):ℝ)+1) = ((j:ℝ)+1) * (1 + 1/((j:ℝ)+1)) := by push_cast; field_simp
    have hp : 0 < 1 + 1/((j:ℝ)+1) := by positivity
    have h3 : Real.exp (1/((j:ℝ)+2)) ≤ 1 + 1/((j:ℝ)+1) := by
      rw [← Real.le_log_iff_exp_le hp]
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos hp)
      field_simp; ring
    have h2 : 1 + α/(((j+1:ℕ):ℝ)+1) ≤ (1 + 1/((j:ℝ)+1))^α := by
      calc _ ≤ Real.exp (α/(((j+1:ℕ):ℝ)+1)) := by linarith [Real.add_one_le_exp (α/(((j+1:ℕ):ℝ)+1))]
        _ = (Real.exp (1/((j:ℝ)+2)))^α := by rw [← Real.exp_mul]; congr 1; push_cast; field_simp; ring
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 h0.le
    calc _ ≤ (1 + 1/((j:ℝ)+1))^α * ((j:ℝ)+1)^α := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [h1, Real.mul_rpow hM.le hp.le, mul_comm]

lemma sup_abs {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ u : Poly n, Harmonic k u → scalar u u = 1 →
    ∀ x, |value u x| ≤ C * (k:ℝ)^(((n:ℝ)-1)/2) := by
  obtain ⟨c, C, hc, hC, h⟩ := dim_bounds n (by omega)
  refine ⟨Real.sqrt C, by positivity, fun k hk u hu h1 x => ?_⟩
  have h2 := (sup_bound (by omega) hu h1 x).trans (h k hk x).2
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have e : (k:ℝ)^(n-1) = ((k:ℝ)^(((n:ℝ)-1)/2))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e] at h2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hC.le]; exact h2

lemma upper_fin {n : ℕ} (u : Poly n) (p : ENNReal) (hp : 2 < p) (ht : p ≠ ⊤) (K e k : ℝ) (hK : 0 < K) (hk : 1 ≤ k)
    (he : e ≤ exponent n p)
    (h : ∫ x, |value u x|^p.toReal ∂(surface n) ≤ K * k^(e * p.toReal)) :
    harmonicNorm u p ≤ K^(p.toReal⁻¹) * k^(exponent n p) := by
  have hs : 0 < p.toReal := ENNReal.toReal_pos (by rintro rfl; simp at hp) ht
  have hk0 : 0 < k := by linarith
  rw [norm_real u p (by rintro rfl; simp at hp) ht]
  calc _ ≤ (K * k^(e * p.toReal))^(p.toReal⁻¹) := Real.rpow_le_rpow (MeasureTheory.integral_nonneg fun x => by positivity) h (by positivity)
    _ = K^(p.toReal⁻¹) * k^e := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hk0.le, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk he) (by positivity)

open MeasureTheory in
lemma upper {n : ℕ} (hn : 2 ≤ n) (p : ENNReal) (hp : 2 < p) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ u : Poly n, Harmonic k u →
    scalar u u = 1 → harmonicNorm u p ≤ C * (k:ℝ)^(exponent n p) := by
  haveI := surface_prob n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨S, hS, hsup⟩ := sup_abs hn
  by_cases ht : p = ⊤
  · refine ⟨S, hS, fun k hk u hu h1 => ?_⟩
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    subst ht
    refine (norm_top_le u _ (by positivity) (hsup k hk u hu h1)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 ?_) hS.le
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp [reciprocal]; ring
  have hr : reciprocal p = p.toReal⁻¹ := by simp [reciprocal, ht]
  have hs2 : 2 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) ht).2 hp
    simpa using this
  have hrpc : ∀ q : ℝ, 0 ≤ q → ∀ u : Poly n, Integrable (fun x => |value u x|^q) (surface n) := fun q hq u =>
    cont_int _ ((value_cont u).abs.rpow_const fun x => Or.inr hq)
  obtain ⟨C, hC, hcrit⟩ := sogge_crit hn (((n:ℝ)+1)/2) (2*(((n:ℝ)+1)/2)/((((n:ℝ)+1)/2)-1)) rfl rfl
  set pc : ℝ := 2*(((n:ℝ)+1)/2)/((((n:ℝ)+1)/2)-1) with hpc
  have hpc1 : pc * (n-1) = 2 * (n+1) := by
    have : ((n:ℝ)+1)/2 - 1 ≠ 0 := by intro h; linarith
    rw [hpc, div_mul_eq_mul_div, div_eq_iff this]; ring
  have hpc2 : 2 < pc := by nlinarith
  set s := p.toReal with hsdef
  have hs0 : s ≠ 0 := by linarith
  rcases le_total s pc with h | h
  · refine ⟨(1+C)^(s⁻¹), by positivity, fun k hk u hu h1 => ?_⟩
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0:ℝ) < k := by linarith
    refine upper_fin u p hp ht (1+C) (((n:ℝ)-1)/2*(1/2-reciprocal p)) k (by positivity) hk1 (le_max_left _ _) ?_
    rw [← hsdef]
    have e1 : (((n:ℝ)-1)/2*(1/2-reciprocal p)) * s = (n-1)/4*(s-2) := by rw [hr]; field_simp; ring
    rw [e1]
    set M : ℝ := (k:ℝ)^(((n:ℝ)-1)/4) with hM
    have hM0 : 0 < M := by positivity
    have pt : ∀ x, |value u x|^s ≤ M^(s-2) * |value u x|^(2:ℝ) + M^(s-pc) * |value u x|^pc := by
      intro x
      rcases (abs_nonneg (value u x)).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hs0]; positivity
      rcases le_total |value u x| M with h2 | h2
      · have : |value u x|^s = |value u x|^(s-2) * |value u x|^(2:ℝ) := by rw [← Real.rpow_add h0]; congr 1; ring
        rw [this]
        have := Real.rpow_le_rpow h0.le h2 (by linarith : 0 ≤ s-2)
        have h3 : 0 ≤ M^(s-pc) * |value u x|^pc := by positivity
        have h4 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ |value u x|^(2:ℝ))
        linarith
      · have : |value u x|^s = |value u x|^(s-pc) * |value u x|^pc := by rw [← Real.rpow_add h0]; congr 1; ring
        rw [this]
        have := Real.rpow_le_rpow_of_nonpos hM0 h2 (by linarith : s-pc ≤ 0)
        have h3 : 0 ≤ M^(s-2) * |value u x|^(2:ℝ) := by positivity
        have h4 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ |value u x|^pc)
        linarith
    have i2 : ∫ x, |value u x|^(2:ℝ) ∂(surface n) = 1 := by
      rw [← h1]; unfold scalar; congr 1; ext x
      rw [Real.rpow_two, sq_abs, sq]
    calc _ ≤ ∫ x, (M^(s-2) * |value u x|^(2:ℝ) + M^(s-pc) * |value u x|^pc) ∂(surface n) :=
          integral_mono (hrpc s (by linarith) u) (((hrpc 2 (by norm_num) u).const_mul _).add ((hrpc pc (by linarith) u).const_mul _)) pt
      _ = M^(s-2) + M^(s-pc) * ∫ x, |value u x|^pc ∂(surface n) := by
          rw [integral_add ((hrpc 2 (by norm_num) u).const_mul _) ((hrpc pc (by linarith) u).const_mul _), integral_const_mul, integral_const_mul, i2, mul_one]
      _ ≤ M^(s-2) + M^(s-pc) * (C * k) := by
          have := mul_le_mul_of_nonneg_left (hcrit k hk u hu h1) (by positivity : 0 ≤ M^(s-pc))
          linarith
      _ = _ := by
          have a1 : M^(s-2) = (k:ℝ)^(((n:ℝ)-1)/4*(s-2)) := by rw [hM, ← Real.rpow_mul hk0.le]
          have a2 : M^(s-pc) * k = (k:ℝ)^(((n:ℝ)-1)/4*(s-2)) := by
            rw [hM, ← Real.rpow_mul hk0.le]
            nth_rewrite 2 [← Real.rpow_one (k:ℝ)]
            rw [← Real.rpow_add hk0]; congr 1; linarith
          rw [a1]; linear_combination C * a2
  · refine ⟨(S^(s-pc)*C)^(s⁻¹), by positivity, fun k hk u hu h1 => ?_⟩
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0:ℝ) < k := by linarith
    refine upper_fin u p hp ht (S^(s-pc)*C) ((n : ℝ)*(1/2-reciprocal p)-1/2) k (by positivity) hk1 (le_max_right _ _) ?_
    rw [← hsdef]
    have pt : ∀ x, |value u x|^s ≤ (S * (k:ℝ)^(((n:ℝ)-1)/2))^(s-pc) * |value u x|^pc := by
      intro x
      rcases (abs_nonneg (value u x)).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hs0]; positivity
      have : |value u x|^s = |value u x|^(s-pc) * |value u x|^pc := by rw [← Real.rpow_add h0]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le (hsup k hk u hu h1 x) (by linarith)) (by positivity)
    calc _ ≤ ∫ x, (S * (k:ℝ)^(((n:ℝ)-1)/2))^(s-pc) * |value u x|^pc ∂(surface n) :=
          integral_mono (hrpc s (by linarith) u) ((hrpc pc (by linarith) u).const_mul _) pt
      _ = (S * (k:ℝ)^(((n:ℝ)-1)/2))^(s-pc) * ∫ x, |value u x|^pc ∂(surface n) := integral_const_mul _ _
      _ ≤ (S * (k:ℝ)^(((n:ℝ)-1)/2))^(s-pc) * (C * k) := mul_le_mul_of_nonneg_left (hcrit k hk u hu h1) (by positivity)
      _ = _ := by
          have a2 : ((k:ℝ)^(((n:ℝ)-1)/2))^(s-pc) * k = (k:ℝ)^(((n : ℝ)*(1/2-reciprocal p)-1/2)*s) := by
            rw [← Real.rpow_mul hk0.le]
            nth_rewrite 2 [← Real.rpow_one (k:ℝ)]
            rw [← Real.rpow_add hk0]; congr 1
            have : ((n : ℝ)*(1/2-reciprocal p)-1/2)*s = (n-1)/2*s - n := by rw [hr]; field_simp; ring
            rw [this]; linarith
          rw [← a2, Real.mul_rpow hS.le (by positivity)]; ring

lemma finrank_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (x : Sphere n) : (Module.finrank ℝ (harmSub n k) : ℝ) = value (zR x k) x := by
  obtain ⟨b, hb⟩ := basis_exists hn k
  haveI := surface_prob n
  obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have h1 : ∀ y : Sphere n, value (zR x (l+1)) x = ∑ i, value (b i) y * value (b i) y := fun y => by
    rw [← addition hn hb y y, dim_eq hn, dim_eq hn]
  have h2 : ∫ _y, value (zR x (l+1)) x ∂(surface n) = ∑ i, scalar (b i) (b i) := by
    simp only [scalar]; rw [← MeasureTheory.integral_finset_sum (f := fun i y => value (b i) y * value (b i) y) _ (fun i _ => cont_int _ ((value_cont _).mul (value_cont _)))]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)
  simp only [hb.1.1] at h2
  simp at h2; exact h2.symm

lemma W1_wit {n : ℕ} (r : ℕ) (e : Fin r → Poly n) (he : Prove2MeHanSphericalHarmonics.Orthonormal e)
    (m : ℕ) (hm : m ≤ 2*r) : ∃ x : Sphere n, (m:ℝ)/2 ≤ ∑ i, (value (e i) x)^2 := by
  haveI := surface_prob n
  have hi : ∀ i, MeasureTheory.Integrable (fun x => (value (e i) x)^2) (surface n) := fun i => cont_int _ ((value_cont _).pow 2)
  obtain ⟨x, hx⟩ := MeasureTheory.exists_integral_le (μ := surface n) (f := fun x => ∑ i, (value (e i) x)^2) (MeasureTheory.integrable_finset_sum _ fun i _ => hi i)
  refine ⟨x, le_trans ?_ hx⟩
  rw [MeasureTheory.integral_finset_sum _ fun i _ => hi i]
  have : ∀ i, ∫ x, (value (e i) x)^2 ∂(surface n) = 1 := by
    intro i; rw [← he.1 i]; unfold scalar; congr 1; ext x; ring
  simp only [this]
  have : (m:ℝ) ≤ 2 * r := by exact_mod_cast hm
  simp; linarith

lemma zR_abs {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (x y : Sphere n) : |value (zR x k) y| ≤ value (zR x k) x := by
  obtain ⟨b, hb⟩ := basis_exists hn k
  obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have h1 := addition hn hb x y
  have h2 := addition hn hb x x
  have h3 := addition hn hb y y
  have h4 : value (zR y (l+1)) y = value (zR x (l+1)) x := by rw [dim_eq hn, dim_eq hn]
  rw [h4] at h3
  have key := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => value (b i) x) (fun i => value (b i) y)
  rw [← h1] at key
  simp only [sq (value (b _) _)] at key
  rw [← h2, ← h3, ← sq] at key
  refine abs_le_of_sq_le_sq key ?_
  rw [h2]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma pois_ps {n : ℕ} (x y : Sphere n) : ∃ w : ℂ, ‖w‖ = 1 ∧
    PS (fun r => (1 - r^2) * ((1 - w*r)^(-((((n:ℝ)+1)/2 : ℝ):ℂ)) * (1 - (starRingEnd ℂ) w*r)^(-((((n:ℝ)+1)/2 : ℝ):ℂ)))) (PowerSeries.mk fun j => cv (zon (cx x) j) y) := by
  set a : ℝ := ((n:ℝ)+1)/2 with ha
  obtain ⟨t, ht1, ht2, ht⟩ := cv_lin_real x y
  set θ := Real.arccos t
  set w := Complex.exp ((θ:ℝ) * Complex.I) with hw
  set w' := Complex.exp (((-θ : ℝ):ℂ) * Complex.I) with hw'
  have hconj : (starRingEnd ℂ) w = w' := by
    rw [hw, hw', ← Complex.exp_conj]; simp
  have hww : w * w' = 1 := by
    rw [hw, hw', ← Complex.exp_add]; push_cast; rw [neg_mul, add_neg_cancel, Complex.exp_zero]
  have hsum : w + w' = 2 * cv (lin (cx x)) y := by
    rw [ht, hw, hw', Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, Real.cos_arccos ht1 ht2]; ring
  have nw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have nw' : ‖w'‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨w, nw, ?_⟩
  rw [hconj]
  have hfac := GS_factor x y w w' hww hsum
  have hac : ((n:ℂ)+1)/2 = (a:ℂ) := by rw [ha]; push_cast; ring
  rw [hac] at hfac
  have P3 := (PS_one_sub_sq.mul ((PS_bin (a:ℂ) w nw.le).mul (PS_bin (a:ℂ) w' nw'.le)))
  rw [hfac] at P3
  let ev : CPoly n →+* ℂ := MvPolynomial.eval (fun i => ((y.1 i : ℝ) : ℂ))
  have hGT : (1 - PowerSeries.X^2 : PowerSeries ℂ) * (PowerSeries.mk fun j => cv (geg (cx x) j) y) = PowerSeries.mk fun j => cv (zon (cx x) j) y := by
    have hrho : ev (rho n) = 1 := cv_rho y
    have e1 : (PowerSeries.mk fun j => cv (geg (cx x) j) y) = PowerSeries.map ev (GS (cx x)) := by
      ext j; simp [GS, cv, ev]
    have e2 : (PowerSeries.mk fun j => cv (zon (cx x) j) y) = PowerSeries.map ev (GT (cx x)) := by
      ext j; simp [zon, cv, ev]
    rw [e1, e2, GT]
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C, hrho, mul_one]
  rw [hGT] at P3
  exact P3

lemma poisson {n : ℕ} (x y : Sphere n) (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    ∃ g : ℝ, HasSum (fun j => value (zR x j) y * r^j) g ∧ 0 ≤ g ∧ g ≤ 2 * ((1-r)⁻¹)^(n:ℕ) := by
  obtain ⟨w, hw, hP⟩ := pois_ps x y
  set a : ℝ := ((n:ℝ)+1)/2 with ha
  have hr : ‖((r:ℝ):ℂ)‖ < 1 := by simpa [abs_of_pos h0] using h1
  obtain ⟨-, hs⟩ := hP (r:ℂ) hr
  have hsub : 0 < 1 - r := by linarith
  have hn1 : 1 - r ≤ ‖1 - w * r‖ := by
    have := norm_sub_norm_le (1:ℂ) (w*r)
    rw [norm_mul, hw, one_mul, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] at this
    exact this
  have hre : 0 < (1 - w * r).re := by
    have h2 : (w * r).re ≤ ‖w * r‖ := Complex.re_le_norm _
    rw [norm_mul, hw, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] at h2
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hconj : (1 - (starRingEnd ℂ) w*r)^(-(a:ℂ)) = (starRingEnd ℂ) ((1 - w*r)^(-(a:ℂ))) := by
    have harg : (1 - w*r).arg ≠ Real.pi := by
      intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
    have e1 : (1 - (starRingEnd ℂ) w*r) = (starRingEnd ℂ) (1 - w*r) := by simp
    have e2 : (-(a:ℂ)) = (starRingEnd ℂ) (-(a:ℂ)) := by simp
    rw [e1, Complex.conj_cpow _ _ harg, ← e2]
  have hval : (1 - (r:ℂ)^2) * ((1 - w*r)^(-(a:ℂ)) * (1 - (starRingEnd ℂ) w*r)^(-(a:ℂ))) = (((1-r^2) * (‖1 - w*r‖^(-a))^2 : ℝ):ℂ) := by
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ‖(1 - w*r)^(-(a:ℂ))‖ = ‖1 - w*r‖^(-a) := by
      have := Complex.norm_cpow_real (1 - w*r) (-a)
      simpa using this
    rw [this]; push_cast; ring
  simp only [PowerSeries.coeff_mk] at hs
  have hs' : HasSum (fun j => ((value (zR x j) y * r^j : ℝ):ℂ)) (((1-r^2) * (‖1 - w*r‖^(-a))^2 : ℝ):ℂ) := by
    rw [← hval]
    refine hs.congr_fun ?_ |> fun h => h
    intro j; rw [← toC_zR, cv_toC]; push_cast; rfl
  refine ⟨_, Complex.hasSum_ofReal.1 hs', ?_, ?_⟩
  · have : 0 ≤ 1 - r^2 := by nlinarith
    positivity
  · have e3 : (‖1 - w*r‖^(-a))^2 ≤ ((1-r)⁻¹)^(n+1) := by
      calc _ ≤ ((1-r)^(-a))^2 := by
            have := Real.rpow_le_rpow_of_nonpos hsub hn1 (by rw [ha, neg_nonpos]; positivity : -a ≤ 0)
            gcongr
        _ = _ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hsub.le, ← Real.rpow_natCast, Real.inv_rpow hsub.le, ← Real.rpow_neg hsub.le]
            congr 1; rw [ha]; push_cast; ring
    calc _ ≤ (1-r^2) * ((1-r)⁻¹)^(n+1) := mul_le_mul_of_nonneg_left e3 (by nlinarith)
      _ = (1+r) * ((1-r)⁻¹)^n := by
        have hi : (1-r)*(1-r)⁻¹ = 1 := mul_inv_cancel₀ hsub.ne'
        rw [pow_succ]; linear_combination (1+r)*((1-r)⁻¹)^n*hi
      _ ≤ _ := by
        have : 0 ≤ ((1-r)⁻¹)^n := by positivity
        nlinarith

open MeasureTheory in
/-- Poisson lower bound -/
lemma pois_lower {n : ℕ} (hn : 2 ≤ n) (p : ENNReal) (hp : 2 < p) (k : ℕ) (hk : 1 ≤ k) (u : Poly n) (hu : Harmonic k u) (x : Sphere n) (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    r^k * |value u x| ≤ harmonicNorm u p * (2 * ((1-r)⁻¹)^(n:ℕ))^(reciprocal p) := by
  haveI := surface_prob n
  choose g hg hg0 hgB using fun y => poisson x y r h0 h1
  obtain ⟨c, C, hc, hC, hd⟩ := dim_bounds n (by omega)
  have hz0 : ∀ y, value (zR x 0) y = 1 := by
    intro y
    have := cv_toC (zR x 0) y
    rw [toC_zR, zon_zero] at this
    simp only [geg, cv, map_one] at this
    exact_mod_cast this.symm
  have hB : ∀ j y, |value (zR x j) y * r^j| ≤ C * ((j:ℝ)^(n-1) * r^j) + r^j := by
    intro j y
    have hrj := pow_pos h0 j
    rw [abs_mul, abs_of_pos hrj]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hz0]; simp; positivity
    · have := (zR_abs (by omega) hj x y).trans (hd j hj x).2
      have := mul_le_mul_of_nonneg_right this hrj.le
      linarith
  have hBs : Summable fun j : ℕ => C * ((j:ℝ)^(n-1) * r^j) + r^j :=
    ((summable_pow_mul_geometric_of_norm_lt_one (n-1) (r := r) (by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1)).mul_left C).add
      (summable_geometric_of_lt_one h0.le h1)
  have hgt : g = fun y => ∑' j, value (zR x j) y * r^j := funext fun y => (hg y).tsum_eq.symm
  have hgc : Continuous g := by
    rw [hgt]
    exact continuous_tsum (fun j => (value_cont _).mul continuous_const) hBs (fun j y => by rw [Real.norm_eq_abs]; exact hB j y)
  have hint : ∀ l v, Harmonic l v → ∫ y, g y * value v y ∂(surface n) = r^l * value v x := by
    intro l v hv
    have H := hasSum_integral_of_dominated_convergence (μ := surface n) (F := fun j y => value (zR x j) y * r^j * value v y) (f := fun y => g y * value v y)
      (fun j y => (C * ((j:ℝ)^(n-1) * r^j) + r^j) * |value v y|)
      (fun j => (((value_cont _).mul continuous_const).mul (value_cont v)).aestronglyMeasurable)
      (fun j => Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB j y) (abs_nonneg _))
      (Filter.Eventually.of_forall fun y => hBs.mul_right _)
      (by simp only [tsum_mul_right]; exact cont_int _ (continuous_const.mul (value_cont v).abs))
      (Filter.Eventually.of_forall fun y => (hg y).mul_right _)
    have e : ∀ j, ∫ y, value (zR x j) y * r^j * value v y ∂(surface n) = r^j * scalar (zR x j) v := by
      intro j; unfold scalar; rw [← integral_const_mul]; congr 1; ext y; ring
    simp only [e] at H
    have H2 := hasSum_single (f := fun j => r^j * scalar (zR x j) v) l (fun j hj => by
      rw [scalar_orth (by omega) hj _ _ (zR_harm x j) hv, mul_zero])
    rw [H.unique H2, zR_repr (by omega) x l v hv]
  have h1' := hint 0 1 ⟨MvPolynomial.isHomogeneous_one _ _, by simp⟩
  have hv1 : ∀ y : Sphere n, value (1:Poly n) y = 1 := fun y => by simp [value]
  simp only [hv1, mul_one, pow_zero] at h1'
  have L := norm_lower u g hgc hg0 1 (2*((1-r)⁻¹)^n) one_pos (by have := sub_pos.2 h1; positivity) hgB h1'.le p hp
  rw [Real.one_rpow, one_mul] at L
  refine le_trans ?_ L
  have := hint k u hu
  calc r^k * |value u x| = |∫ y, g y * value u y ∂(surface n)| := by rw [this, abs_mul, abs_of_pos (pow_pos h0 k)]
    _ ≤ ∫ y, |g y * value u y| ∂(surface n) := abs_integral_le_integral_abs
    _ = _ := by congr 1; ext y; rw [abs_mul, abs_of_nonneg (hg0 y)]

lemma recip_nonneg (p : ENNReal) : 0 ≤ reciprocal p := by
  unfold reciprocal; split_ifs
  · exact le_rfl
  · positivity

lemma zonal_lower {n : ℕ} (hn : 2 ≤ n) (p : ENNReal) (hp : 2 < p) (η : ℝ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
    ∀ k : ℕ, 1 ≤ k → ∀ u : Poly n, Harmonic k u → (∃ x, η * Real.sqrt (value (zR x k) x) ≤ |value u x|) →
      c * (k:ℝ)^((n:ℝ)*(1/2-reciprocal p)-1/2) ≤ harmonicNorm u p := by
  obtain ⟨c, C, hc, hC, hd⟩ := dim_bounds n (by omega)
  have hρ := recip_nonneg p
  set ρ := reciprocal p
  refine ⟨Real.exp (-1) * (η * Real.sqrt c) / ((2:ℝ)^(n+1))^ρ, by positivity, fun k hk u hu ⟨x,hx⟩ => ?_⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : 0 < (k:ℝ)/(k+1) := by positivity
  have hr1 : (k:ℝ)/(k+1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have P := pois_lower hn p hp k hk u hu x _ hr0 hr1
  have e1 : (1 - (k:ℝ)/(k+1))⁻¹ = k+1 := by
    have : 1 - (k:ℝ)/(k+1) = ((k:ℝ)+1)⁻¹ := by field_simp; ring
    rw [this, inv_inv]
  rw [e1] at P
  have h2 : Real.exp (-1) ≤ ((k:ℝ)/(k+1))^k := by
    have h : Real.exp (-(1/(k:ℝ))) ≤ k/(k+1) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hr0, inv_div]
      have := Real.add_one_le_exp (1/(k:ℝ))
      have e : ((k:ℝ)+1)/k = 1/k+1 := by field_simp; ring
      rw [e]; exact this
    calc Real.exp (-1) = (Real.exp (-(1/(k:ℝ))))^k := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ _ := by gcongr
  have h3 : Real.sqrt c * (k:ℝ)^(((n:ℝ)-1)/2) ≤ Real.sqrt (value (zR x k) x) := by
    apply Real.le_sqrt_of_sq_le
    have e : (k:ℝ)^(n-1) = ((k:ℝ)^(((n:ℝ)-1)/2))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [mul_pow, Real.sq_sqrt hc.le, ← e]; exact (hd k hk x).1
  have h4 : (2*((k:ℝ)+1)^n)^ρ ≤ ((2:ℝ)^(n+1))^ρ * (k:ℝ)^((n:ℝ)*ρ) := by
    calc _ ≤ ((2:ℝ)^(n+1) * (k:ℝ)^n)^ρ := by
          apply Real.rpow_le_rpow (by positivity) _ hρ
          calc 2*((k:ℝ)+1)^n ≤ 2*(2*k)^n := by gcongr; linarith
            _ = _ := by rw [mul_pow]; ring
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (k:ℝ) n, ← Real.rpow_mul hk0.le]
  have h5 : Real.exp (-1) * (η*(Real.sqrt c * (k:ℝ)^(((n:ℝ)-1)/2))) ≤ harmonicNorm u p * (((2:ℝ)^(n+1))^ρ * (k:ℝ)^((n:ℝ)*ρ)) :=
    calc _ ≤ ((k:ℝ)/(k+1))^k * |value u x| := mul_le_mul h2 ((mul_le_mul_of_nonneg_left h3 hη.le).trans hx) (by positivity) (by positivity)
      _ ≤ _ := P
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 ENNReal.toReal_nonneg
  have e2 : (k:ℝ)^((n:ℝ)*(1/2-ρ)-1/2) = (k:ℝ)^(((n:ℝ)-1)/2) / (k:ℝ)^((n:ℝ)*ρ) := by rw [← Real.rpow_sub hk0]; congr 1; ring
  rw [e2, div_mul_div_comm, div_le_iff₀ (by positivity)]
  calc _ = _ := by ring
    _ ≤ _ := h5

lemma lin_pow_harm {n : ℕ} (ζ : Fin (n+1) → ℂ) (hζ : ∑ i, ζ i^2 = 0) (k : ℕ) : HarmC k (lin ζ ^ k) := by
  refine ⟨by simpa using (lin_hom ζ).pow k, ?_⟩
  have : ∀ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i (lin ζ^k)) =
      ((k:CPoly n) * ((k-1:ℕ):CPoly n) * lin ζ^(k-1-1)) * MvPolynomial.C (ζ i^2) := by
    intro i
    simp only [Derivation.leibniz_pow, map_nsmul, Derivation.leibniz, pderiv_lin, smul_eq_mul, nsmul_eq_mul, MvPolynomial.pderiv_C, Derivation.map_natCast, mul_zero, zero_add, add_zero, map_pow]
    ring
  simp only [this, ← Finset.mul_sum, ← map_sum, hζ, map_zero, mul_zero]

lemma re_im {n : ℕ} (P : CPoly n) : ∃ p1 p2 : Poly n, P = toC p1 + MvPolynomial.C Complex.I * toC p2 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨MvPolynomial.C c.re, MvPolynomial.C c.im, ?_⟩
    simp only [toC, MvPolynomial.map_C, ← map_mul, ← map_add]
    congr 1
    have := Complex.re_add_im c
    simp only [Complex.ofRealHom_eq_coe]
    rw [mul_comm]; exact this.symm
  | add p q hp hq =>
    obtain ⟨a, b, h1⟩ := hp
    obtain ⟨c, d, h2⟩ := hq
    refine ⟨a+c, b+d, ?_⟩
    rw [h1, h2]; simp only [toC, map_add]; ring
  | mul_X p i hp =>
    obtain ⟨a, b, h1⟩ := hp
    refine ⟨a * MvPolynomial.X i, b * MvPolynomial.X i, ?_⟩
    rw [h1]; simp only [toC, map_mul, MvPolynomial.map_X]; ring

lemma reim_coeff {n : ℕ} (a b : Poly n) (m : Fin (n+1) →₀ ℕ) (h : MvPolynomial.coeff m (toC a + MvPolynomial.C Complex.I * toC b) = 0) :
    a.coeff m = 0 ∧ b.coeff m = 0 := by
  simp only [toC, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

lemma reim_harm {n k : ℕ} (a b : Poly n) (h : HarmC k (toC a + MvPolynomial.C Complex.I * toC b)) : Harmonic k a ∧ Harmonic k b := by
  have hl : (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i a)) = 0 ∧ (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i b)) = 0 := by
    have h2 := h.2
    have e : ∀ i : Fin (n+1), MvPolynomial.pderiv i (MvPolynomial.pderiv i (toC a + MvPolynomial.C Complex.I * toC b)) =
        toC (MvPolynomial.pderiv i (MvPolynomial.pderiv i a)) + MvPolynomial.C Complex.I * toC (MvPolynomial.pderiv i (MvPolynomial.pderiv i b)) := by
      intro i
      simp only [toC, map_add, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, MvPolynomial.pderiv_map, mul_zero]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have e2 : ∀ f : Fin (n+1) → Poly n, ∑ i, toC (f i) = toC (∑ i, f i) := by intro f; simp only [toC, map_sum]
    rw [e2, e2] at h2
    have := fun m => reim_coeff _ _ m (by rw [h2]; simp)
    exact ⟨MvPolynomial.ext _ _ fun m => by rw [(this m).1]; simp, MvPolynomial.ext _ _ fun m => by rw [(this m).2]; simp⟩
  refine ⟨⟨?_, hl.1⟩, ⟨?_, hl.2⟩⟩
  · intro m hm
    exact h.1 fun h0 => hm (reim_coeff a b m h0).1
  · intro m hm
    exact h.1 fun h0 => hm (reim_coeff a b m h0).2

lemma cv_lin {n : ℕ} (x : Fin (n+1) → ℂ) (y : Sphere n) : cv (lin x) y = ∑ i, x i * ((y.1 i : ℝ):ℂ) := by
  simp only [cv, lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

open MeasureTheory in
lemma beam_data {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (q : Sphere n × Sphere n) : ∃ p1 p2 : Poly n, Harmonic k p1 ∧ Harmonic k p2 ∧
    (∀ y, cv (lin (ze q)) y ^ k = (value p1 y : ℂ) + Complex.I * (value p2 y : ℂ)) ∧
    (∀ u, Harmonic k u → (cR n k)^2 * ev2 u q = (scalar u p1)^2 + (scalar u p2)^2) ∧
    scalar p1 p1 + scalar p2 p2 = cR n k * (2 * ta q)^k := by
  haveI := surface_prob n
  obtain ⟨p1, p2, hp⟩ := re_im (lin (ze q) ^ k)
  have hH := lin_pow_harm (ze q) (ze_sq q).1 k
  obtain ⟨h1, h2⟩ := reim_harm p1 p2 (hp ▸ hH)
  have h3 : ∀ y, cv (lin (ze q)) y ^ k = (value p1 y : ℂ) + Complex.I * (value p2 y : ℂ) := by
    intro y
    have := congrArg (fun P => cv P y) hp
    rw [← cv_toC, ← cv_toC]
    simpa only [cv, map_pow, map_add, map_mul, MvPolynomial.eval_C] using this
  refine ⟨p1, p2, h1, h2, h3, ?_, ?_⟩
  · intro u hu
    have f := funk hn (ze q) k (toC u) (harm_toC hu)
    rw [hp, add_mul, cint_add, mul_assoc, cint_C_mul, ← scalar_eq, ← scalar_eq] at f
    have g := congrArg (fun z : ℂ => Complex.normSq z) f
    simp only [Complex.normSq_mul, Complex.normSq_ofReal] at g
    rw [Complex.normSq_eq_norm_sq (MvPolynomial.eval _ _)] at g
    have e : Complex.normSq ((scalar p1 u : ℂ) + Complex.I * (scalar p2 u : ℂ)) = (scalar p1 u)^2 + (scalar p2 u)^2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [e] at g
    rw [scalar_comm u p1, scalar_comm u p2, g, ev2]; ring
  · have hH' := lin_pow_harm (zb q) (ze_sq q).2.1 k
    have f := funk hn (ze q) k _ hH'
    have e1 : MvPolynomial.eval (ze q) (lin (zb q) ^ k) = ((2 * ta q : ℝ):ℂ)^k := by
      rw [map_pow, ← (ze_sq q).2.2]
      simp only [lin, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e2 : ∀ y : Sphere n, cv (lin (zb q)) y = (starRingEnd ℂ) (cv (lin (ze q)) y) := by
      intro y
      rw [cv_lin, cv_lin, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_ofReal]; congr 1
      simp [zb, ze, sub_eq_add_neg]
    have e3 : cint (lin (ze q) ^ k * lin (zb q) ^ k) = ((scalar p1 p1 + scalar p2 p2 : ℝ):ℂ) := by
      have : scalar p1 p1 + scalar p2 p2 = ∫ y, (value p1 y * value p1 y + value p2 y * value p2 y) ∂(surface n) := by
        unfold scalar
        exact (integral_add (f := fun y => value p1 y * value p1 y) (g := fun y => value p2 y * value p2 y) (cont_int _ ((value_cont _).mul (value_cont _))) (cont_int _ ((value_cont _).mul (value_cont _)))).symm
      rw [this, ← integral_complex_ofReal]
      unfold cint; congr 1; ext y
      have : cv (lin (ze q) ^ k * lin (zb q) ^ k) y = cv (lin (ze q)) y ^ k * cv (lin (zb q)) y ^ k := by simp only [cv, map_mul, map_pow]
      rw [this, e2, ← map_pow, h3, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      linear_combination -(value p2 y : ℂ)^2 * Complex.I_sq
    rw [e3, e1] at f
    exact_mod_cast f

lemma bessel2 {n : ℕ} (α β y : Fin (n+1) → ℝ) (t : ℝ) (ht : 0 < t) (h1 : ∑ i, α i^2 = t) (h2 : ∑ i, β i^2 = t)
    (h3 : ∑ i, α i * β i = 0) (hy : ∑ i, y i^2 = 1) : (∑ i, α i * y i)^2 + (∑ i, β i * y i)^2 ≤ t := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, α i * y i := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ i, β i * y i := ⟨_, rfl⟩
  have e : ∑ i, (t*y i - A*α i - B*β i)^2 = t*(t - (A^2+B^2)) := by
    have : ∀ i, (t*y i - A*α i - B*β i)^2 = t^2*y i^2 + A^2*α i^2 + B^2*β i^2 - 2*t*A*(α i*y i) - 2*t*B*(β i*y i) + 2*A*B*(α i*β i) := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, hy, ← hA, ← hB]; ring
  have h0 : 0 ≤ t*(t - (A^2+B^2)) := by rw [← e]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← hA, ← hB]
  have := nonneg_of_mul_nonneg_right h0 ht
  linarith

lemma lin_ze_le {n : ℕ} (q : Sphere n × Sphere n) (hq : 0 < ta q) (y : Sphere n) : ‖cv (lin (ze q)) y‖ ≤ Real.sqrt (ta q) := by
  have hs := Real.sq_sqrt (ta_nonneg q)
  have h1 := sphere_sq q.1
  have h2 := sphere_sq q.2
  have h3 := (ipS_eq q.1 q.2).symm
  have e1 : ∑ i, (Real.sqrt (ta q) * q.1.1 i)^2 = ta q := by
    simp only [mul_pow, ← Finset.mul_sum, h1, hs, mul_one]
  have e2 : ∑ i, (q.2.1 i - ipS q.1 q.2 * q.1.1 i)^2 = ta q := by
    have : ∀ i, (q.2.1 i - ipS q.1 q.2 * q.1.1 i)^2 = q.2.1 i^2 - 2 * ipS q.1 q.2 * (q.1.1 i * q.2.1 i) + (ipS q.1 q.2)^2 * q.1.1 i^2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, ta]; ring
  have e3 : ∑ i, (Real.sqrt (ta q) * q.1.1 i) * (q.2.1 i - ipS q.1 q.2 * q.1.1 i) = 0 := by
    have : ∀ i, (Real.sqrt (ta q) * q.1.1 i) * (q.2.1 i - ipS q.1 q.2 * q.1.1 i) = Real.sqrt (ta q) * (q.1.1 i * q.2.1 i) - Real.sqrt (ta q) * ipS q.1 q.2 * q.1.1 i^2 := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h3]; ring
  have key := bessel2 _ _ (fun i => y.1 i) (ta q) hq e1 e2 e3 (sphere_sq y)
  apply Real.le_sqrt_of_sq_le
  refine le_trans (le_of_eq ?_) key
  have : cv (lin (ze q)) y = ((∑ i, (Real.sqrt (ta q) * q.1.1 i) * y.1 i : ℝ):ℂ) + ((∑ i, (q.2.1 i - ipS q.1 q.2 * q.1.1 i) * y.1 i : ℝ):ℂ) * Complex.I := by
    rw [cv_lin, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ze]; push_cast; ring
  rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

open MeasureTheory in
lemma surface_openpos (n : ℕ) : (surface n).IsOpenPosMeasure := by
  have h1 : (volume : Measure (Ambient n)).toSphere.IsOpenPosMeasure := by infer_instance
  unfold surface
  refine ⟨fun U hU hne => ?_⟩
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (hU.measure_ne_zero _ hne)

lemma ta_pos_ex {n : ℕ} (hn : 1 ≤ n) : ∃ q : Sphere n × Sphere n, 0 < ta q := by
  have hab : (⟨0, by omega⟩ : Fin (n+1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨(⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩, ⟨EuclideanSpace.single ⟨1, by omega⟩ 1, by simp⟩), ?_⟩
  simp [ta, ipS, EuclideanSpace.inner_single_left]

open MeasureTheory in
lemma iso_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ u : Poly n, Harmonic k u → ∫ q, ev2 u q ∂(wmeas n) = B * scalar u u := by
  obtain ⟨B, hB⟩ := iso hn k
  haveI := surface_prob n
  haveI := surface_openpos n
  haveI : (wmeas n).IsOpenPosMeasure := by unfold wmeas; infer_instance
  haveI := wmeas_prob n
  refine ⟨B, ?_, hB⟩
  obtain ⟨q, hq⟩ := ta_pos_ex (n := n) (by omega)
  obtain ⟨p1, p2, h1, h2, h3, h4, h5⟩ := beam_data (n := n) (by omega) k q
  have hpos : 0 < scalar p1 p1 + scalar p2 p2 := by rw [h5]; have := cR_pos n k; positivity
  by_contra hB0
  push Not at hB0
  have hz : ∀ u, Harmonic k u → ev2 u q = 0 := by
    intro u hu
    have hi : ∫ q, ev2 u q ∂(wmeas n) ≤ 0 := by rw [hB u hu]; exact mul_nonpos_of_nonpos_of_nonneg hB0 (scalar_nonneg u)
    have hn0 : ∀ q, 0 ≤ ev2 u q := fun q => by unfold ev2; positivity
    have h0 := le_antisymm hi (integral_nonneg hn0)
    rw [integral_eq_zero_iff_of_nonneg hn0 (cont_int _ (ev2_cont u))] at h0
    have := (Continuous.ae_eq_iff_eq (wmeas n) (ev2_cont u) continuous_zero).1 h0
    exact congrFun this q
  have a1 := h4 p1 h1
  have a2 := h4 p2 h2
  rw [hz p1 h1, mul_zero] at a1
  rw [hz p2 h2, mul_zero] at a2
  have b1 : (scalar p1 p1)^2 = 0 := by linarith [sq_nonneg (scalar p1 p1), sq_nonneg (scalar p1 p2)]
  have b2 : (scalar p2 p2)^2 = 0 := by linarith [sq_nonneg (scalar p2 p2), sq_nonneg (scalar p2 p1)]
  have c1 := (pow_eq_zero_iff two_ne_zero).1 b1
  have c2 := (pow_eq_zero_iff two_ne_zero).1 b2
  linarith

def Wb (n k : ℕ) : Set (Poly n) := {w | Harmonic k w ∧ ∃ q : Sphere n × Sphere n, 0 < ta q ∧
  ∀ y, |value w y| ≤ ‖cv (lin (ze q)) y‖^k / (Real.sqrt (ta q)^k * Real.sqrt (DD n k))}

lemma parseval {n k m : ℕ} {b : Fin m → Poly n} (hb : BasisOf k b) {u : Poly n} (hu : Harmonic k u) :
    scalar u u = ∑ i, scalar (b i) u ^2 := by
  have h := congrArg (fun p => scalar p u) (basis_expand hb hu)
  simp only [scalar_sum, scalar_smul] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [scalar_comm u (b i)]; ring

open MeasureTheory in
lemma W2_wit {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (r : ℕ) (e : Fin r → Poly n) (he : Prove2MeHanSphericalHarmonics.Orthonormal e)
    (heh : ∀ i, Harmonic k (e i)) (hr : 0 < r) (hm : Module.finrank ℝ (harmSub n k) ≤ 2*r) :
    ∃ w ∈ Wb n k, 1/8 ≤ ∑ i, scalar (e i) w ^2 := by
  haveI := wmeas_prob n
  obtain ⟨B, hB0, hB⟩ := iso_pos hn k
  obtain ⟨b, hb⟩ := basis_exists (n := n) (by omega) k
  have hi : ∀ u : Poly n, Integrable (ev2 u) (wmeas n) := fun u => cont_int _ (ev2_cont u)
  have hie : Integrable (fun q => ∑ i, ev2 (e i) q) (wmeas n) := integrable_finset_sum _ fun i _ => hi _
  have hib : Integrable (fun q => (1/4) * ∑ i, ev2 (b i) q) (wmeas n) := (integrable_finset_sum _ fun i _ => hi _).const_mul _
  obtain ⟨q, hq⟩ := exists_integral_le (μ := wmeas n) (f := fun q => ∑ i, ev2 (e i) q - (1/4) * ∑ i, ev2 (b i) q) (hie.sub hib)
  have hpos : 0 < ∑ i, ev2 (e i) q - (1/4) * ∑ i, ev2 (b i) q := by
    refine lt_of_lt_of_le ?_ hq
    rw [integral_sub hie hib, integral_const_mul, integral_finset_sum _ fun i _ => hi _, integral_finset_sum _ fun i _ => hi _]
    simp only [hB _ (heh _), hB _ (hb.2.1 _), he.1, hb.1.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have a1 : (Module.finrank ℝ (harmSub n k) : ℝ) ≤ 2*r := by exact_mod_cast hm
    have a2 : (0:ℝ) < r := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right a1 hB0.le, mul_pos a2 hB0]
  obtain ⟨p1, p2, h1, h2, h3, h4, h5⟩ := beam_data (n := n) (by omega) k q
  have s1 : (cR n k)^2 * ∑ i, ev2 (e i) q = ∑ i, scalar (e i) p1^2 + ∑ i, scalar (e i) p2^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h4 _ (heh i)
  have s2 : (cR n k)^2 * ∑ i, ev2 (b i) q = scalar p1 p1 + scalar p2 p2 := by
    rw [Finset.mul_sum, parseval hb h1, parseval hb h2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h4 _ (hb.2.1 i)
  have hlt : (scalar p1 p1 + scalar p2 p2)/4 < ∑ i, scalar (e i) p1^2 + ∑ i, scalar (e i) p2^2 := by
    have := mul_pos (pow_pos (cR_pos n k) 2) hpos
    rw [mul_sub, s1, mul_left_comm, s2] at this
    linarith
  have ht : 0 < ta q := by
    rcases (ta_nonneg q).eq_or_lt with h | h
    · exfalso
      rw [← h, mul_zero, zero_pow (by omega), mul_zero] at h5
      have z1 := scalar_def0 (by omega) h1 (by linarith [scalar_nonneg p1, scalar_nonneg p2])
      have z2 := scalar_def0 (by omega) h2 (by linarith [scalar_nonneg p1, scalar_nonneg p2])
      have z : ∀ u : Poly n, scalar u 0 = 0 := by intro u; simp [scalar, value]
      rw [z1, z2] at hlt
      simp [z] at hlt
    · exact h
  have hM : (Real.sqrt (ta q)^k * Real.sqrt (DD n k))^2 = scalar p1 p1 + scalar p2 p2 := by
    rw [h5, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt ht.le, Real.sq_sqrt (DD_pos n k).le, DD, mul_pow]; ring
  have hM0 : 0 < Real.sqrt (ta q)^k * Real.sqrt (DD n k) := by have := DD_pos n k; positivity
  have fin : ∀ p, Harmonic k p → (∀ y, |value p y| ≤ ‖cv (lin (ze q)) y‖^k) →
      (Real.sqrt (ta q)^k * Real.sqrt (DD n k))^2/8 ≤ ∑ i, scalar (e i) p^2 → ∃ w ∈ Wb n k, 1/8 ≤ ∑ i, scalar (e i) w ^2 := by
    intro p hp hpy hs
    refine ⟨(Real.sqrt (ta q)^k * Real.sqrt (DD n k))⁻¹ • p, ⟨(harmSub n k).smul_mem _ hp, q, ht, fun y => ?_⟩, ?_⟩
    · have : value ((Real.sqrt (ta q)^k * Real.sqrt (DD n k))⁻¹ • p) y = (Real.sqrt (ta q)^k * Real.sqrt (DD n k))⁻¹ * value p y := by
        simp only [value, MvPolynomial.smul_eval]
      rw [this, abs_mul, abs_of_pos (inv_pos.2 hM0), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hpy y) (inv_pos.2 hM0).le
    · generalize Real.sqrt (ta q)^k * Real.sqrt (DD n k) = M at *
      have : ∀ i, scalar (e i) (M⁻¹ • p)^2 = (M^2)⁻¹ * scalar (e i) p^2 := by
        intro i; rw [scalar_comm, scalar_smul, scalar_comm, mul_pow, inv_pow]
      simp only [this, ← Finset.mul_sum]
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
  have hn2 : ∀ y, ‖cv (lin (ze q)) y‖^k = ‖(value p1 y:ℂ) + Complex.I * (value p2 y : ℂ)‖ := by intro y; rw [← norm_pow, h3]
  rcases le_total (∑ i, scalar (e i) p1^2) (∑ i, scalar (e i) p2^2) with h | h
  · refine fin p2 h2 (fun y => ?_) (by rw [hM]; linarith)
    rw [hn2]
    have := Complex.abs_im_le_norm ((value p1 y:ℂ) + Complex.I * (value p2 y : ℂ))
    simpa using this
  · refine fin p1 h1 (fun y => ?_) (by rw [hM]; linarith)
    rw [hn2]
    have := Complex.abs_re_le_norm ((value p1 y:ℂ) + Complex.I * (value p2 y : ℂ))
    simpa using this

open MeasureTheory in
lemma beam_low1 {n : ℕ} (hn : 2 ≤ n) (p : ENNReal) (hp : 2 < p) (k : ℕ) (u w : Poly n) (hw : w ∈ Wb n k) :
    |scalar u w| * Real.sqrt (DD n k) ≤ harmonicNorm u p * (DD n (k/2))^(1-reciprocal p) := by
  haveI := surface_prob n
  obtain ⟨hwh, q, ht, hy⟩ := hw
  have hLc : Continuous fun y : Sphere n => ‖cv (lin (ze q)) y‖ := (cv_cont _).norm
  have hLle := lin_ze_le q ht
  have hTs := Real.sq_sqrt ht.le
  have hT0 := Real.sqrt_pos.2 ht
  have hD0 := Real.sqrt_pos.2 (DD_pos n k)
  have i2 : ∫ y, ‖cv (lin (ze q)) y‖^(2*(k/2)) ∂(surface n) = DD n (k/2) * Real.sqrt (ta q)^(2*(k/2)) := by
    obtain ⟨p1, p2, h1, h2, h3, h4, h5⟩ := beam_data (n := n) (by omega) (k/2) q
    have : ∫ y, ‖cv (lin (ze q)) y‖^(2*(k/2)) ∂(surface n) = scalar p1 p1 + scalar p2 p2 := by
      unfold scalar
      rw [← integral_add (f := fun y => value p1 y * value p1 y) (g := fun y => value p2 y * value p2 y) (cont_int _ ((value_cont _).mul (value_cont _))) (cont_int _ ((value_cont _).mul (value_cont _)))]
      congr 1; ext y
      rw [pow_mul', ← norm_pow, h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
    rw [this, h5, pow_mul (Real.sqrt (ta q)) 2, hTs, DD, mul_pow]; ring
  generalize Real.sqrt (ta q) = T at *
  generalize Real.sqrt (DD n k) = D at *
  have hDj := DD_pos n (k/2)
  have hgc : Continuous fun y : Sphere n => ‖cv (lin (ze q)) y‖^k/(T^k*D) := (hLc.pow k).div_const _
  have hA : ∫ y, ‖cv (lin (ze q)) y‖^k/(T^k*D) ∂(surface n) ≤ DD n (k/2) / D := by
    have e : ∀ x : ℝ, x^k = x^(k%2) * x^(2*(k/2)) := fun x => by rw [← pow_add, Nat.mod_add_div]
    calc _ ≤ ∫ y, (T^(k%2)/(T^k*D)) * ‖cv (lin (ze q)) y‖^(2*(k/2)) ∂(surface n) := by
          refine integral_mono (cont_int _ hgc) (cont_int _ (continuous_const.mul (hLc.pow _))) fun y => ?_
          try simp only
          rw [e ‖cv (lin (ze q)) y‖, div_mul_eq_mul_div]
          have := pow_le_pow_left₀ (norm_nonneg _) (hLle y) (k%2)
          gcongr
      _ = _ := by rw [integral_const_mul, i2, e T]; field_simp
  have L := norm_lower u (fun y => ‖cv (lin (ze q)) y‖^k/(T^k*D)) hgc (fun y => by positivity) (DD n (k/2) / D) (1/D) (by positivity) (by positivity)
    (fun y => by
      try simp only
      rw [div_le_div_iff₀ (by positivity) hD0, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hLle y) k) hD0.le) hA p hp
  have hs : |scalar u w| ≤ ∫ y, ‖cv (lin (ze q)) y‖^k/(T^k*D) * |value u y| ∂(surface n) := by
    unfold scalar
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono (cont_int _ ((value_cont u).mul (value_cont w)).abs) (cont_int _ (hgc.mul (value_cont u).abs)) fun y => ?_
    simp only [Pi.mul_apply]
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hy y) (abs_nonneg _)
  have e2 : (DD n (k/2) / D)^(1-reciprocal p) * (1/D)^(reciprocal p) = (DD n (k/2))^(1-reciprocal p) / D := by
    rw [Real.div_rpow hDj.le hD0.le, Real.div_rpow zero_le_one hD0.le, Real.one_rpow, div_mul_div_comm, mul_one, ← Real.rpow_add hD0]
    norm_num
  rw [e2] at L
  have := hs.trans L
  rwa [← mul_div_assoc, le_div_iff₀ hD0] at this

lemma recip_le (p : ENNReal) (hp : 2 < p) : reciprocal p ≤ 1/2 := by
  unfold reciprocal; split_ifs with h
  · norm_num
  · have : 2 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal (by simp) h).2 hp
      simpa using this
    rw [one_div]; exact inv_anti₀ (by norm_num) this.le

lemma beam_lower {n : ℕ} (hn : 2 ≤ n) (p : ENNReal) (hp : 2 < p) (η : ℝ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
    ∀ k : ℕ, 1 ≤ k → ∀ u : Poly n, (∃ w ∈ Wb n k, η ≤ |scalar u w|) →
      c * (k:ℝ)^(((n:ℝ)-1)/2*(1/2-reciprocal p)) ≤ harmonicNorm u p := by
  have hρ := recip_le p hp
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have low := DD_lower n hn
  have upp := DD_upper n hn
  have h1 := fun k u w hw => beam_low1 hn p hp k u w hw
  set ρ := reciprocal p
  have hα : 0 < ((n:ℝ)-1)/2 := by linarith
  set α : ℝ := ((n:ℝ)-1)/2
  have hD1 := DD_pos n 1
  refine ⟨η * Real.sqrt (DD n 1) / ((1+α)^α * 2^α)^(1-ρ), by positivity, fun k hk u ⟨w, hw, hwη⟩ => ?_⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have a1 : Real.sqrt (DD n 1) ≤ Real.sqrt (DD n k) * (k:ℝ)^(α/2) := by
    have := low (k-1)
    rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at this
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, this.trans (le_of_eq ?_)⟩
    rw [mul_pow, Real.sq_sqrt (DD_pos n k).le, ← Real.rpow_natCast ((k:ℝ)^(α/2)), ← Real.rpow_mul hk0.le]; congr 2; push_cast; ring
  have a2 : DD n (k/2) ≤ ((1+α)^α * 2^α) * (k:ℝ)^(-α) := by
    have h2 := upp (k/2)
    have h3 : (k:ℝ)/2 ≤ ((k/2:ℕ):ℝ)+1+α := by
      have : (k:ℝ) ≤ 2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : k ≤ 2*(k/2)+1)
      linarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 hα.le
    have h5 := (mul_le_mul_of_nonneg_left h4 (DD_pos n (k/2)).le).trans h2
    rw [Real.div_rpow hk0.le (by norm_num), ← mul_div_assoc, div_le_iff₀ (by positivity)] at h5
    rw [Real.rpow_neg hk0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h5
  have a3 : (DD n (k/2))^(1-ρ) ≤ ((1+α)^α * 2^α)^(1-ρ) * (k:ℝ)^(-α*(1-ρ)) := by
    refine (Real.rpow_le_rpow (DD_pos n _).le a2 (by linarith)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le]
  have hN : 0 ≤ harmonicNorm u p := ENNReal.toReal_nonneg
  have hK : 0 < ((1+α)^α * (2:ℝ)^α)^(1-ρ) := by positivity
  have h := h1 k u w hw
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  have e : (k:ℝ)^(-α*(1-ρ)) * (k:ℝ)^(α/2) * (k:ℝ)^(α*(1/2-ρ)) = 1 := by
    rw [← Real.rpow_add hk0, ← Real.rpow_add hk0, show -α*(1-ρ) + α/2 + α*(1/2-ρ) = 0 by ring, Real.rpow_zero]
  have b1 : η * Real.sqrt (DD n 1) ≤ (|scalar u w| * Real.sqrt (DD n k)) * (k:ℝ)^(α/2) := by
    rw [mul_assoc]; exact mul_le_mul hwη a1 (Real.sqrt_nonneg _) (abs_nonneg _)
  have b2 : (|scalar u w| * Real.sqrt (DD n k)) * (k:ℝ)^(α/2) ≤ (harmonicNorm u p * (((1+α)^α * 2^α)^(1-ρ) * (k:ℝ)^(-α*(1-ρ)))) * (k:ℝ)^(α/2) :=
    mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left a3 hN)) (by positivity)
  calc _ ≤ (harmonicNorm u p * (((1+α)^α * 2^α)^(1-ρ) * (k:ℝ)^(-α*(1-ρ)))) * (k:ℝ)^(α/2) * (k:ℝ)^(α*(1/2-ρ)) :=
        mul_le_mul_of_nonneg_right (b1.trans b2) (by positivity)
    _ = harmonicNorm u p * ((1+α)^α * 2^α)^(1-ρ) * ((k:ℝ)^(-α*(1-ρ)) * (k:ℝ)^(α/2) * (k:ℝ)^(α*(1/2-ρ))) := by ring
    _ = _ := by rw [e, mul_one]

lemma good_k {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : ∃ b : Fin (Module.finrank ℝ (harmSub n k)) → Poly n, BasisOf k b ∧
    (1 ≤ k → ∀ i, (∃ x, (1/60) * Real.sqrt (value (zR x k) x) ≤ |value (b i) x|) ∧ (∃ w ∈ Wb n k, 1/60 ≤ |scalar (b i) w|)) := by
  by_cases hk : 1 ≤ k
  swap
  · obtain ⟨b, hb⟩ := basis_exists (n := n) (by omega) k
    exact ⟨b, hb, fun h => absurd h hk⟩
  obtain ⟨c, C, hc, hC, hd⟩ := dim_bounds n (by omega)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hv : ∀ x : Sphere n, 0 < value (zR x k) x := fun x => lt_of_lt_of_le (by positivity) (hd k hk x).1
  have hsc : ∀ (u : Poly n), Harmonic k u → ∀ x : Sphere n, scalar u ((Real.sqrt (value (zR x k) x))⁻¹ • zR x k) = (Real.sqrt (value (zR x k) x))⁻¹ * value u x := by
    intro u hu x
    rw [scalar_comm, scalar_smul, zR_repr (by omega) x k u hu]
  obtain ⟨b, hb, hw⟩ := good_basis (n := n) (by omega) k (1/3) (by norm_num)
    {w | ∃ x : Sphere n, w = (Real.sqrt (value (zR x k) x))⁻¹ • zR x k} (Wb n k)
    (by rintro w ⟨x, rfl⟩; exact (harmSub n k).smul_mem _ (zR_harm x k)) (fun w hw => hw.1)
    (by
      intro r e he heh hr hm
      obtain ⟨x, hx⟩ := W1_wit r e he _ hm
      refine ⟨_, ⟨x, rfl⟩, ?_⟩
      simp only [hsc _ (heh _), mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt (hv x).le]
      rw [finrank_eq (by omega) hk x] at hx
      rw [← div_eq_inv_mul, le_div_iff₀ (hv x)]
      linarith [hv x])
    (by
      intro r e he heh hr hm
      obtain ⟨w, hw, h⟩ := W2_wit hn hk r e he heh hr hm
      exact ⟨w, hw, le_trans (by norm_num) h⟩)
  refine ⟨b, hb, fun _ i => ⟨?_, ?_⟩⟩
  · obtain ⟨w, ⟨x, rfl⟩, h⟩ := (hw i).1
    refine ⟨x, ?_⟩
    have hs := Real.sqrt_pos.2 (hv x)
    rw [hsc _ (hb.2.1 i), abs_mul, abs_of_pos (inv_pos.2 hs), ← div_eq_inv_mul, le_div_iff₀ hs] at h
    linarith
  · obtain ⟨w, hw, h⟩ := (hw i).2
    exact ⟨w, hw, le_trans (by norm_num) h⟩

end Prove2MeHanSphericalHarmonics.Proof_simultaneous_bases

open Prove2MeHanSphericalHarmonics.Proof_simultaneous_bases

theorem Prove2MeHanSphericalHarmonics.simultaneous_bases (n : ℕ) (hn : 2 ≤ n) :
    ∃ size : ℕ → ℕ, ∃ b : ∀ k : ℕ, Fin (size k) → Poly n,
      (∀ k : ℕ, 1 ≤ k → BasisOf k (b k)) ∧
      ∀ p : ENNReal, 2 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (size k),
          c*(k : ℝ)^(exponent n p) ≤ harmonicNorm (b k i) p ∧
          harmonicNorm (b k i) p ≤ C*(k : ℝ)^(exponent n p) := by
  choose b hb hw using good_k hn
  refine ⟨_, b, fun k _ => hb k, fun p hp => ?_⟩
  obtain ⟨c1, hc1, L1⟩ := zonal_lower hn p hp (1/60) (by norm_num)
  obtain ⟨c2, hc2, L2⟩ := beam_lower hn p hp (1/60) (by norm_num)
  obtain ⟨C, hC, hU⟩ := upper hn p hp
  refine ⟨min c1 c2, C, lt_min hc1 hc2, hC, fun k hk i => ⟨?_, hU k hk _ ((hb k).2.1 i) ((hb k).1.1 i)⟩⟩
  have l1 := L1 k hk _ ((hb k).2.1 i) (hw k hk i).1
  have l2 := L2 k hk _ (hw k hk i).2
  unfold exponent
  rcases le_total (((n : ℝ)-1)/2*(1/2-reciprocal p)) ((n : ℝ)*(1/2-reciprocal p)-1/2) with h | h
  · rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans l1
  · rw [max_eq_left h]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans l2
