-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSteinerbergerSmallAverageNorm.Proof_two_sphere_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSteinerbergerSmallAverageNorm

open Prove2MeSteinerbergerSmallAverageNorm

open scoped BigOperators

namespace Prove2MeSteinerbergerSmallAverageNorm.Proof_two_sphere_bound

noncomputable def sI (p : Poly 2) : ℝ := ∫ x : Sphere 2, value p x ∂(surface 2)

instance surf_prob : MeasureTheory.IsProbabilityMeasure (surface 2) := by
  constructor
  have h1 : (MeasureTheory.volume : MeasureTheory.Measure (Ambient 2)).toSphere Set.univ ≠ 0 := by
    intro h
    rw [MeasureTheory.Measure.measure_univ_eq_zero] at h
    exact MeasureTheory.Measure.toSphere_ne_zero _ h
  have h2 := MeasureTheory.measure_ne_top (MeasureTheory.volume : MeasureTheory.Measure (Ambient 2)).toSphere Set.univ
  simp only [surface, MeasureTheory.Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h1 h2

lemma value_cont (p : Poly 2) : Continuous (value p) := by
  unfold value
  have h : Continuous fun v : Fin 3 → ℝ => MvPolynomial.eval v p := MvPolynomial.continuous_eval p
  exact h.comp (continuous_pi fun i => by fun_prop)

lemma cont_int (f : Sphere 2 → ℝ) (hf : Continuous f) : MeasureTheory.Integrable f (surface 2) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma sI_add (p q : Poly 2) : sI (p+q) = sI p + sI q := by
  unfold sI
  rw [← MeasureTheory.integral_add (cont_int _ (value_cont p)) (cont_int _ (value_cont q))]
  simp [value]

lemma sI_C (c : ℝ) (p : Poly 2) : sI (MvPolynomial.C c * p) = c * sI p := by
  unfold sI
  rw [← MeasureTheory.integral_const_mul]
  simp [value]

noncomputable def sL : Poly 2 →ₗ[ℝ] ℝ where
  toFun := sI
  map_add' := sI_add
  map_smul' c p := by rw [MvPolynomial.smul_eq_C_mul, sI_C]; rfl

lemma sL_eq (p : Poly 2) : sL p = sI p := rfl

lemma sI_sum {ι : Type*} (s : Finset ι) (f : ι → Poly 2) : sI (∑ i ∈ s, f i) = ∑ i ∈ s, sI (f i) := by
  simp only [← sL_eq, map_sum]

lemma sI_sub (p q : Poly 2) : sI (p-q) = sI p - sI q := by
  simp only [← sL_eq, map_sub]

lemma sI_zero : sI 0 = 0 := by simp only [← sL_eq, map_zero]

lemma scalar_eq (p q : Poly 2) : scalar p q = sI (p*q) := by
  simp [scalar, sI, value]

lemma sI_mono (p q : Poly 2) (h : ∀ x : Sphere 2, value p x ≤ value q x) : sI p ≤ sI q :=
  MeasureTheory.integral_mono (cont_int _ (value_cont p)) (cont_int _ (value_cont q)) h

lemma hn1 (p : Poly 2) : harmonicNorm p 1 = ∫ x : Sphere 2, |value p x| ∂(surface 2) := by
  unfold harmonicNorm
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm,
    ← MeasureTheory.integral_norm_eq_lintegral_enorm (value_cont p).aestronglyMeasurable]
  simp [Real.norm_eq_abs]

open MvPolynomial in
lemma eval_hom_smul (p : MvPolynomial (Fin 3) ℝ) (e : ℕ) (hp : p.IsHomogeneous e) (r : ℝ) (v w : Fin 3 → ℝ) (hw : ∀ i, w i = r * v i) : eval w p = r^e * eval v p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = e := by
    rw [← hp (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp_rw [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

open MeasureTheory MvPolynomial in
lemma polar_hom (p : Poly 2) (e : ℕ) (hp : p.IsHomogeneous e) :
    Integrable (fun x : Ambient 2 => eval (fun i => x i) p * Real.exp (-‖x‖^2)) volume ∧
    ∫ x : Ambient 2, eval (fun i => x i) p * Real.exp (-‖x‖^2) =
      (∫ x : Sphere 2, value p x ∂(volume : Measure (Ambient 2)).toSphere) *
        ∫ r in Set.Ioi (0:ℝ), r^(e+2) * Real.exp (-r^2) := by
  set μ := (volume : Measure (Ambient 2))
  set F := fun x : Ambient 2 => eval (fun i => x i) p * Real.exp (-‖x‖^2) with hF
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Ambient 2) - 1 = 2 := by simp
  rw [hdim] at hmp
  have hme : MeasurableEmbedding (homeomorphUnitSphereProd (Ambient 2)) := Homeomorph.measurableEmbedding _
  have hkey : ∀ x : ({(0)}ᶜ : Set (Ambient 2)), F x = (fun z : Sphere 2 × Set.Ioi (0:ℝ) => value p z.1 * ((z.2:ℝ)^e * Real.exp (-(z.2:ℝ)^2))) (homeomorphUnitSphereProd _ x) := by
    intro x
    have hx : ‖(x:Ambient 2)‖ ≠ 0 := norm_ne_zero_iff.2 (fun h => x.2 h)
    have h2 : eval (fun i => (x:Ambient 2) i) p = ‖(x:Ambient 2)‖^e * eval (fun i => (‖(x:Ambient 2)‖⁻¹ • (x:Ambient 2)) i) p := by
      apply eval_hom_smul p e hp
      intro i
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp
    simp only [hF, value, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [h2]; ring
  have hR : Integrable (fun r : Set.Ioi (0:ℝ) => (r:ℝ)^e * Real.exp (-(r:ℝ)^2)) (Measure.volumeIoiPow 2) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integrable_withDensity_iff_integrable_smul (by fun_prop)]
    have hnn : (0:ℝ) ≤ ((e+2:ℕ):ℝ) := Nat.cast_nonneg _
    have h0 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := ((e+2:ℕ):ℝ)) (by linarith)
    have h1 := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 h0
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    have : 0 ≤ (x:ℝ)^2 := by positivity
    simp only [Function.comp, NNReal.smul_def, Real.coe_toNNReal _ this, smul_eq_mul, Real.rpow_natCast]
    ring_nf
  have hRI : ∫ r : Set.Ioi (0:ℝ), (r:ℝ)^e * Real.exp (-(r:ℝ)^2) ∂(Measure.volumeIoiPow 2) = ∫ r in Set.Ioi (0:ℝ), r^(e+2) * Real.exp (-r^2) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (by fun_prop), integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a^2) • (a^e * Real.exp (-a^2)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have : 0 ≤ x^2 := by positivity
    simp only [NNReal.smul_def, Real.coe_toNNReal _ this, smul_eq_mul]
    ring
  have hs : Integrable (value p) μ.toSphere :=
    (value_cont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod := hs.mul_prod hR
  constructor
  · have h3 : Integrable (fun x : ({(0)}ᶜ : Set (Ambient 2)) => F x) (μ.comap (↑)) := by
      have := (hmp.integrable_comp_emb hme).2 hprod
      refine this.congr (Filter.Eventually.of_forall fun x => (hkey x).symm)
    have h4 := (integrableOn_iff_comap_subtypeVal (μ := μ) (f := F) (measurableSet_singleton (0:Ambient 2)).compl).2 h3
    rwa [IntegrableOn, restrict_compl_singleton] at h4
  · calc ∫ x, F x ∂μ = ∫ x : ({(0)}ᶜ : Set (Ambient 2)), F x ∂(μ.comap (↑)) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
      _ = _ := by
          simp_rw [hkey]
          rw [hmp.integral_comp hme (fun z : Sphere 2 × Set.Ioi (0:ℝ) => value p z.1 * ((z.2:ℝ)^e * Real.exp (-(z.2:ℝ)^2))), ← hRI]
          exact integral_prod_mul (μ := μ.toSphere) (ν := Measure.volumeIoiPow 2) (value p) (fun r : Set.Ioi (0:ℝ) => (r:ℝ)^e * Real.exp (-(r:ℝ)^2))

open MvPolynomial in
lemma eval_hasDeriv (p : Poly 2) (i : Fin 3) (x : Ambient 2) :
    HasLineDerivAt ℝ (fun x : Ambient 2 => eval (fun j => x j) p) (eval (fun j => x j) (pderiv i p)) x (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℝ) a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have h1 : HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single i (1:ℝ) : Ambient 2) j) (if j = i then 1 else 0) 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).mul_const (if j = i then (1:ℝ) else 0)).const_add (x j)
      simpa [Pi.single_apply] using h
    have h2 := hp.mul h1
    simp only [Derivation.leibniz, pderiv_X, map_mul, eval_X]
    refine h2.congr_deriv ?_
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h, Pi.single_apply, Ne.symm h]; ring

lemma gauss_hasDeriv (i : Fin 3) (x : Ambient 2) :
    HasLineDerivAt ℝ (fun x : Ambient 2 => Real.exp (-‖x‖^2)) (-2 * (x i * Real.exp (-‖x‖^2))) x (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt
  have h0 : (fun t : ℝ => Real.exp (-‖x + t • (EuclideanSpace.single i (1:ℝ) : Ambient 2)‖^2)) = fun t => Real.exp (-(‖x‖^2 + t * (2 * x i) + t^2)) := by
    ext t
    rw [norm_add_sq_real, norm_smul, inner_smul_right, EuclideanSpace.inner_single_right]
    simp
    ring
  rw [h0]
  have h1 : HasDerivAt (fun t : ℝ => ‖x‖^2 + t * (2 * x i) + t^2) (2 * x i) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => t^2) 0 0 := by simpa using hasDerivAt_pow 2 (0:ℝ)
    have h3 : HasDerivAt (fun t : ℝ => ‖x‖^2 + t * (2 * x i)) (2 * x i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (2 * x i)).const_add (‖x‖^2)
    exact (h3.add h2).congr_deriv (by ring)
  refine h1.neg.exp.congr_deriv ?_
  simp
  ring

lemma gam (n : ℕ) : ∫ r in Set.Ioi (0:ℝ), r^n * Real.exp (-r^2) = 1/2 * Real.Gamma (((n:ℝ)+1)/2) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have := integral_rpow_mul_exp_neg_rpow (p := ((2:ℕ):ℝ)) (q := (n:ℝ)) (by norm_num) (by linarith)
  simp only [Real.rpow_natCast] at this
  rw [this]; norm_num

lemma radial (d : ℕ) : ∫ r in Set.Ioi (0:ℝ), r^(d+3) * Real.exp (-r^2) = (d+2)/2 * ∫ r in Set.Ioi (0:ℝ), r^(d+1) * Real.exp (-r^2) := by
  rw [gam, gam]
  have : (((d+3:ℕ):ℝ)+1)/2 = (((d+1:ℕ):ℝ)+1)/2 + 1 := by push_cast; ring
  rw [this, Real.Gamma_add_one (by positivity)]
  push_cast; ring

lemma radial_pos (d : ℕ) : 0 < ∫ r in Set.Ioi (0:ℝ), r^(d+1) * Real.exp (-r^2) := by
  rw [gam]
  have := Real.Gamma_pos_of_pos (s := (((d+1:ℕ):ℝ)+1)/2) (by positivity)
  positivity

open MeasureTheory MvPolynomial in
lemma star {f : Poly 2} {d : ℕ} (hf : f.IsHomogeneous d) (i : Fin 3) :
    ((d:ℝ)+2) * sI (MvPolynomial.X i * f) = sI (MvPolynomial.pderiv i f) := by
  have hX : (X i * f : Poly 2).IsHomogeneous (d+1) := by
    have := (isHomogeneous_X ℝ i).mul hf
    rwa [Nat.add_comm 1 d] at this
  have pX := polar_hom _ _ hX
  have pf := polar_hom _ _ hf
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hf.totalDegree_le)⟩
    have pd := polar_hom (pderiv i (C c)) 0 (by simpa using isHomogeneous_zero (Fin 3) ℝ 0)
    have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Ambient 2)))
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun x : Ambient 2 => eval (fun j => x j) (C c : Poly 2)) (f' := fun x : Ambient 2 => eval (fun j => x j) (pderiv i (C c : Poly 2)))
      (g := fun x : Ambient 2 => Real.exp (-‖x‖^2)) (g' := fun x : Ambient 2 => -2 * (x i * Real.exp (-‖x‖^2))) (v := EuclideanSpace.single i 1)
      pd.1 ((pX.1.const_mul (-2)).congr (Filter.Eventually.of_forall fun x => by simp; ring)) pf.1
      (fun x _ => eval_hasDeriv _ i x) (fun x _ => gauss_hasDeriv i x)
    have e1 : ∫ x : Ambient 2, ((ContinuousLinearMap.mul ℝ ℝ) (eval (fun j => x j) (C c : Poly 2))) (-2 * (x i * Real.exp (-‖x‖^2))) = -2 * ∫ x : Ambient 2, eval (fun j => x j) (X i * C c : Poly 2) * Real.exp (-‖x‖^2) := by
      rw [← integral_const_mul]; congr 1; ext x; simp; ring
    rw [e1, pX.2] at key
    have hz : pderiv i (C c : Poly 2) = 0 := by simp
    rw [hz] at key ⊢
    simp only [ContinuousLinearMap.mul_apply', map_zero, zero_mul, integral_zero, neg_zero] at key
    have hp := radial_pos 2
    have h0 : ∫ x : Sphere 2, value (X i * C c) x ∂(volume : Measure (Ambient 2)).toSphere = 0 := by
      norm_num at key hp
      rcases key with h | h
      · exact h
      · exact absurd h hp.ne'
    have : sI (X i * C c) = 0 := by
      unfold sI surface
      rw [integral_smul_measure, h0, smul_zero]
    rw [this, sI_zero, mul_zero]
  · have pd := polar_hom (pderiv i f) (d-1) hf.pderiv
    have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Ambient 2)))
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun x : Ambient 2 => eval (fun j => x j) f) (f' := fun x : Ambient 2 => eval (fun j => x j) (pderiv i f))
      (g := fun x : Ambient 2 => Real.exp (-‖x‖^2)) (g' := fun x : Ambient 2 => -2 * (x i * Real.exp (-‖x‖^2))) (v := EuclideanSpace.single i 1)
      pd.1 ((pX.1.const_mul (-2)).congr (Filter.Eventually.of_forall fun x => by simp; ring)) pf.1
      (fun x _ => eval_hasDeriv _ i x) (fun x _ => gauss_hasDeriv i x)
    have e1 : ∫ x : Ambient 2, ((ContinuousLinearMap.mul ℝ ℝ) (eval (fun j => x j) f)) (-2 * (x i * Real.exp (-‖x‖^2))) = -2 * ∫ x : Ambient 2, eval (fun j => x j) (X i * f : Poly 2) * Real.exp (-‖x‖^2) := by
      rw [← integral_const_mul]; congr 1; ext x; simp; ring
    rw [e1, pX.2] at key
    simp only [ContinuousLinearMap.mul_apply'] at key
    rw [pd.2] at key
    have r1 := radial d
    have r2 := radial_pos d
    rw [show d+1+2 = d+3 by ring, r1, show d-1+2 = d+1 by omega] at key
    have h0 : ((d:ℝ)+2) * ∫ x : Sphere 2, value (X i * f) x ∂(volume : Measure (Ambient 2)).toSphere = ∫ x : Sphere 2, value (pderiv i f) x ∂(volume : Measure (Ambient 2)).toSphere := by
      apply mul_right_cancel₀ r2.ne'
      linarith
    unfold sI surface
    rw [integral_smul_measure, integral_smul_measure, ← h0, smul_eq_mul, smul_eq_mul]
    ring

open MvPolynomial in
lemma pderiv_cm (i j : Fin 3) (p : Poly 2) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  by_cases h : i = j
  · subst h; rfl
  · ext m
    simp only [coeff_pderiv]
    rw [add_right_comm]
    simp [Finsupp.single_apply, h, Ne.symm h]
    ring

open MvPolynomial in
lemma harm_pderiv {k : ℕ} {p : Poly 2} (hp : Harmonic k p) (i : Fin 3) : Harmonic (k-1) (pderiv i p) := by
  refine ⟨hp.1.pderiv, ?_⟩
  have h : ∀ j : Fin 3, pderiv j (pderiv j (pderiv i p)) = pderiv i (pderiv j (pderiv j p)) := by
    intro j
    rw [pderiv_cm j i p, pderiv_cm j i]
  have h2 : (∑ j : Fin 3, pderiv j (pderiv j (pderiv i p))) = pderiv i (∑ j : Fin 3, pderiv j (pderiv j p)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => h j
  exact h2.trans (by rw [show (∑ j : Fin 3, pderiv j (pderiv j p)) = 0 from hp.2, map_zero])

open MvPolynomial in
lemma orth_aux (d : ℕ) : ∀ (k : ℕ) (p q : Poly 2), Harmonic k p → q.IsHomogeneous d → d < k → sI (p*q) = 0 := by
  induction d with
  | zero =>
    intro k p q hp hq hd
    obtain ⟨c, rfl⟩ : ∃ c, q = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hq.totalDegree_le)⟩
    have he := hp.1.sum_X_mul_pderiv
    have h1 : ∑ i, sI (X i * pderiv i p) = k * sI p := by
      rw [← sI_sum, he, ← sL_eq, map_nsmul]; simp [sL_eq]
    have h2 : ∑ i, sI (X i * pderiv i p) = 0 := by
      have h3 : ∀ i : Fin 3, (((k-1:ℕ):ℝ)+2) * sI (X i * pderiv i p) = sI (pderiv i (pderiv i p)) := fun i => star hp.1.pderiv i
      have h4 : (((k-1:ℕ):ℝ)+2) * ∑ i, sI (X i * pderiv i p) = 0 := by
        rw [Finset.mul_sum]; simp_rw [h3]; rw [← sI_sum, hp.2, sI_zero]
      exact (mul_eq_zero.1 h4).resolve_left (by positivity)
    rw [mul_comm, sI_C]
    have hk : (k:ℝ) ≠ 0 := by positivity
    rw [h2] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd h hk
    · rw [h, mul_zero]
  | succ d ih =>
    intro k p q hp hq hd
    have he := hp.1.sum_X_mul_pderiv
    have h1 : ∑ i, sI (X i * (pderiv i p * q)) = k * sI (p*q) := by
      rw [← sI_sum]
      have : ∑ i, X i * (pderiv i p * q) = k • (p*q) := by
        rw [← smul_mul_assoc, ← he, Finset.sum_mul]; simp_rw [mul_assoc]
      rw [this, ← sL_eq, map_nsmul]; simp [sL_eq]
    have h3 : ∀ i : Fin 3, (((k-1+(d+1):ℕ):ℝ)+2) * sI (X i * (pderiv i p * q)) = sI (pderiv i (pderiv i p) * q) := fun i => by
      rw [star (hp.1.pderiv.mul hq) i, pderiv_mul, sI_add, ih (k-1) (pderiv i p) (pderiv i q) (harm_pderiv hp i) (by simpa using hq.pderiv (i := i)) (by omega), add_zero]
    have h4 : (((k-1+(d+1):ℕ):ℝ)+2) * ∑ i, sI (X i * (pderiv i p * q)) = 0 := by
        rw [Finset.mul_sum]; simp_rw [h3]; rw [← sI_sum, ← Finset.sum_mul, hp.2, zero_mul, sI_zero]
    have h2 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    have hk : (k:ℝ) ≠ 0 := by
      have : 0 < k := by omega
      positivity
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hk

lemma orth {k d : ℕ} {p q : Poly 2} (hp : Harmonic k p) (hq : q.IsHomogeneous d) (hd : d < k) : sI (p*q) = 0 := orth_aux d k p q hp hq hd

open MvPolynomial in
noncomputable def dot (v : Fin 3 → ℝ) : Poly 2 := ∑ i, C (v i) * X i
open MvPolynomial in
noncomputable def pd (v : Fin 3 → ℝ) (p : Poly 2) : Poly 2 := ∑ i, C (v i) * pderiv i p

lemma dot_hom (v) : (dot v).IsHomogeneous 1 := by
  unfold dot
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C _ (v i)).mul (MvPolynomial.isHomogeneous_X ℝ i)
lemma pd_hom (v) {p : Poly 2} {d : ℕ} (hp : p.IsHomogeneous d) : (pd v p).IsHomogeneous (d-1) := by
  unfold pd
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C _ (v i)).mul (hp.pderiv (i := i))

lemma harm_add {k} {p q : Poly 2} (hp : Harmonic k p) (hq : Harmonic k q) : Harmonic k (p+q) := by
  refine ⟨hp.1.add hq.1, ?_⟩
  simp only [map_add, Finset.sum_add_distrib, hp.2, hq.2, add_zero]
lemma harm_C {k} {p : Poly 2} (c : ℝ) (hp : Harmonic k p) : Harmonic k (MvPolynomial.C c * p) := by
  refine ⟨by simpa using (MvPolynomial.isHomogeneous_C _ c).mul hp.1, ?_⟩
  simp only [MvPolynomial.pderiv_C_mul, ← Finset.mul_sum, hp.2, mul_zero, ← Finset.smul_sum, smul_zero]
lemma harm_zero {k} : Harmonic k (0 : Poly 2) := ⟨MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
lemma harm_sum {k} {ι : Type*} (s : Finset ι) (f : ι → Poly 2) (h : ∀ i ∈ s, Harmonic k (f i)) : Harmonic k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Harmonic k) (fun _ _ => harm_add) harm_zero h
lemma harm_pd {k} {p : Poly 2} (v) (hp : Harmonic k p) : Harmonic (k-1) (pd v p) :=
  harm_sum _ _ fun i _ => harm_C _ (harm_pderiv hp i)
lemma pd_mul (v) (p q : Poly 2) : pd v (p*q) = pd v p * q + p * pd v q := by
  simp only [pd, MvPolynomial.pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma pd_dot (v w) : pd v (dot w) = MvPolynomial.C (∑ i, v i * w i) := by
  simp [pd, dot, Fin.sum_univ_three, MvPolynomial.pderiv_X, Pi.single_apply]
lemma star_v {f : Poly 2} {d : ℕ} (hf : f.IsHomogeneous d) (v) :
    ((d:ℝ)+2) * sI (dot v * f) = sI (pd v f) := by
  simp only [dot, pd, Finset.sum_mul, sI_sum, Finset.mul_sum, mul_assoc, sI_C]
  exact Finset.sum_congr rfl fun i _ => by rw [← star hf i]; ring
lemma pd_pow (v) (p : Poly 2) (n : ℕ) : pd v (p^(n+1)) = MvPolynomial.C ((n:ℝ)+1) * p^n * pd v p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pd_mul, ih]; push_cast; simp only [map_add, MvPolynomial.C_1]; ring

noncomputable def cc : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)+1)/(2*k+3) * cc k

lemma cc_pos (k) : 0 < cc k := by
  induction k with
  | zero => simp [cc]
  | succ k ih => rw [cc]; positivity

lemma pow_repr (v : Fin 3 → ℝ) (k : ℕ) : ∀ p : Poly 2, Harmonic k p → sI ((dot v)^k * p) = cc k * MvPolynomial.eval v p := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨c, rfl⟩ : ∃ c, p = MvPolynomial.C c := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp.1.totalDegree_le)⟩
    simp [cc, sI, value]
  | succ k ih =>
    intro p hp
    have hd : ((dot v)^k * p).IsHomogeneous (k+(k+1)) := by
      have := ((dot_hom v).pow k).mul hp.1
      rwa [Nat.one_mul] at this
    have h1 := star_v hd v
    have h2 : sI (pd v ((dot v)^k * p)) = sI ((dot v)^k * pd v p) := by
      rw [pd_mul, sI_add]
      have : sI (pd v ((dot v)^k) * p) = 0 := by
        cases k with
        | zero => simp [pd, sI_zero]
        | succ k =>
          rw [pd_pow, pd_dot, mul_assoc, mul_assoc, sI_C]
          have h3 : (dot v)^k * (MvPolynomial.C (∑ i, v i * v i) * p) = MvPolynomial.C (∑ i, v i * v i) * (p * (dot v)^k) := by ring
          rw [h3, sI_C, orth hp (d := k) (by simpa using (dot_hom v).pow k) (by omega)]
          simp
      rw [this, zero_add]
    have h4 : MvPolynomial.eval v (pd v p) = (k+1) * MvPolynomial.eval v p := by
      have := congrArg (MvPolynomial.eval v) hp.1.sum_X_mul_pderiv
      simpa [pd] using this
    rw [h2, ih _ (harm_pd v hp), h4] at h1
    rw [pow_succ', mul_assoc, cc]
    push_cast at h1
    have : (2*(k:ℝ)+3) ≠ 0 := by positivity
    field_simp
    linarith

lemma cheb_repr (v : Fin 3 → ℝ) (k : ℕ) (p : Poly 2) (hp : Harmonic k p) :
    sI (Polynomial.aeval (dot v) (Polynomial.Chebyshev.T ℝ k) * p) = 2^(k-1) * cc k * MvPolynomial.eval v p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast, Finset.sum_mul, sI_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · have h : (Polynomial.Chebyshev.T ℝ k).coeff k = 2^(k-1) := by
      have := Polynomial.Chebyshev.leadingCoeff_T ℝ k
      rwa [Polynomial.leadingCoeff, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast] at this
    rw [h, MvPolynomial.smul_eq_C_mul, mul_assoc, sI_C, pow_repr v k p hp]; ring
  · intro i hi
    rw [MvPolynomial.smul_eq_C_mul, mul_assoc, sI_C, mul_comm (dot v ^ i), orth hp (d := i) (by simpa using (dot_hom v).pow i) (Finset.mem_range.1 hi), mul_zero]

lemma sph_sq (x : Sphere 2) : ∑ i, (x.val i)^2 = 1 := by
  have h : ‖x.val‖ = 1 := by simpa using x.2
  have := EuclideanSpace.real_norm_sq_eq x.val
  rw [h] at this; linarith

lemma dot_le (v : Fin 3 → ℝ) (hv : ∑ i, v i^2 = 1) (y : Sphere 2) : |value (dot v) y| ≤ 1 := by
  have hy := sph_sq y
  have : value (dot v) y = ∑ i, v i * y.val i := by simp [value, dot]
  rw [this]
  rw [Fin.sum_univ_three] at *
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v 0 - y.val 0), sq_nonneg (v 1 - y.val 1), sq_nonneg (v 2 - y.val 2), sq_nonneg (v 0 + y.val 0), sq_nonneg (v 1 + y.val 1), sq_nonneg (v 2 + y.val 2)]

lemma sup_bd (k : ℕ) (p : Poly 2) (hp : Harmonic k p) (x : Sphere 2) :
    2^(k-1) * cc k * |value p x| ≤ harmonicNorm p 1 := by
  have h := cheb_repr (fun i => x.val i) k p hp
  have hc := cc_pos k
  have : 2^(k-1) * cc k * |value p x| = |sI (Polynomial.aeval (dot fun i => x.val i) (Polynomial.Chebyshev.T ℝ k) * p)| := by
    rw [h, abs_mul, abs_of_pos (by positivity : 0 < 2^(k-1) * cc k)]; rfl
  rw [this, hn1]
  unfold sI
  refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
  refine MeasureTheory.integral_mono (cont_int _ (value_cont _).abs) (cont_int _ (value_cont _).abs) fun y => ?_
  have e : value (Polynomial.aeval (dot fun i => x.val i) (Polynomial.Chebyshev.T ℝ k) * p) y = (Polynomial.Chebyshev.T ℝ k).eval (value (dot fun i => x.val i) y) * value p y := by
    unfold value
    rw [map_mul]
    congr 1
    have := Polynomial.hom_eval₂ (Polynomial.Chebyshev.T ℝ k) (algebraMap ℝ (Poly 2)) (MvPolynomial.eval fun i => y.val i) (dot fun i => x.val i)
    rw [Polynomial.aeval_def, this]
    have h2 : (MvPolynomial.eval fun i => y.val i).comp (algebraMap ℝ (Poly 2)) = RingHom.id ℝ := by ext; simp
    rw [h2]; rfl
  simp only
  rw [e, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Polynomial.Chebyshev.abs_eval_T_real_le_one _ (dot_le _ (sph_sq x) y))

lemma cc_low (k : ℕ) : 1 ≤ (2^k * cc k)^2 * (2*k+1) := by
  induction k with
  | zero => simp [cc]
  | succ k ih =>
    have : (2^(k+1) * cc (k+1))^2 * (2*((k+1:ℕ):ℝ)+1) = (2^k * cc k)^2 * (2*k+1) * ((2*k+2)^2 / ((2*k+3)*(2*k+1))) := by
      rw [cc]; push_cast; field_simp; ring
    rw [this]
    have h2 : 1 ≤ ((2*(k:ℝ)+2)^2 / ((2*k+3)*(2*k+1))) := by
      rw [one_le_div (by positivity)]; nlinarith
    nlinarith

lemma lower_one (k : ℕ) (p : Poly 2) (hp : Harmonic k p) (h1 : scalar p p = 1) :
    1 ≤ 2 * Real.sqrt (2*k+1) * (harmonicNorm p 1)^2 := by
  have hc := cc_pos k
  set L := harmonicNorm p 1 with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hs : ∀ x, |value p x| ≤ 2 * Real.sqrt (2*k+1) * L := by
    intro x
    have h2 := sup_bd k p hp x
    have h3 : 2^k * cc k ≤ 2 * (2^(k-1) * cc k) := by
      have : (2:ℝ)^k ≤ 2 * 2^(k-1) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have h4 : 1 ≤ (2^k * cc k) * Real.sqrt (2*k+1) := by
      have h5 := cc_low k
      have h6 : ((2^k * cc k) * Real.sqrt (2*k+1))^2 = (2^k * cc k)^2 * (2*k+1) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [← h6] at h5
      exact (one_le_sq_iff₀ (by positivity)).1 h5
    have hq := Real.sqrt_nonneg (2*(k:ℝ)+1)
    calc |value p x| ≤ ((2^k * cc k) * Real.sqrt (2*k+1)) * |value p x| := le_mul_of_one_le_left (abs_nonneg _) h4
      _ ≤ (2 * (2^(k-1) * cc k) * Real.sqrt (2*k+1)) * |value p x| := by gcongr
      _ = 2 * Real.sqrt (2*k+1) * (2^(k-1) * cc k * |value p x|) := by ring
      _ ≤ _ := by gcongr
  have h7 : scalar p p ≤ ∫ x : Sphere 2, (2 * Real.sqrt (2*k+1) * L) * |value p x| ∂(surface 2) := by
    unfold scalar
    refine MeasureTheory.integral_mono (cont_int _ ((value_cont p).mul (value_cont p))) (cont_int _ ((value_cont p).abs.const_mul _)) fun x => ?_
    simp only
    rw [← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)
  rw [MeasureTheory.integral_const_mul, ← hn1, h1, ← hL] at h7
  linarith

open MvPolynomial in
noncomputable def GG : ℕ → ℤ → Poly 2 × Poly 2
  | 0, m => (if m = 0 then 1 else 0, 0)
  | k+1, m => (X 2 * (GG k m).1 + C (1/2) * (X 0 * (GG k (m-1)).1 - X 1 * (GG k (m-1)).2) - C (1/2) * (X 0 * (GG k (m+1)).1 + X 1 * (GG k (m+1)).2),
      X 2 * (GG k m).2 + C (1/2) * (X 0 * (GG k (m-1)).2 + X 1 * (GG k (m-1)).1) - C (1/2) * (X 0 * (GG k (m+1)).2 - X 1 * (GG k (m+1)).1))

noncomputable def GU (k : ℕ) (m : ℤ) : Poly 2 := (GG k m).1
noncomputable def GV (k : ℕ) (m : ℤ) : Poly 2 := (GG k m).2

open MvPolynomial in
lemma GU_succ (k m) : GU (k+1) m = X 2 * GU k m + C (1/2) * (X 0 * GU k (m-1) - X 1 * GV k (m-1)) - C (1/2) * (X 0 * GU k (m+1) + X 1 * GV k (m+1)) := by
  simp only [GU, GV, GG]
open MvPolynomial in
lemma GV_succ (k m) : GV (k+1) m = X 2 * GV k m + C (1/2) * (X 0 * GV k (m-1) + X 1 * GU k (m-1)) - C (1/2) * (X 0 * GV k (m+1) - X 1 * GU k (m+1)) := by
  simp only [GU, GV, GG]
open MvPolynomial in
lemma GU_zero (m) : GU 0 m = C (if m = 0 then 1 else 0) := by
  simp only [GU, GG]; split_ifs <;> simp
lemma GV_zero (m) : GV 0 m = 0 := by simp only [GV, GG]

open MvPolynomial in
lemma G_der (k : ℕ) : ∀ m : ℤ,
    pderiv 0 (GU (k+1) m) = ((k:Poly 2)+1) * C (1/2) * (GU k (m-1) - GU k (m+1)) ∧
    pderiv 1 (GU (k+1) m) = -(((k:Poly 2)+1) * C (1/2) * (GV k (m-1) + GV k (m+1))) ∧
    pderiv 2 (GU (k+1) m) = ((k:Poly 2)+1) * GU k m ∧
    pderiv 0 (GV (k+1) m) = ((k:Poly 2)+1) * C (1/2) * (GV k (m-1) - GV k (m+1)) ∧
    pderiv 1 (GV (k+1) m) = ((k:Poly 2)+1) * C (1/2) * (GU k (m-1) + GU k (m+1)) ∧
    pderiv 2 (GV (k+1) m) = ((k:Poly 2)+1) * GV k m := by
  have x01 : pderiv (0:Fin (2+1)) (X 1 : Poly 2) = 0 := pderiv_X_of_ne (by decide)
  have x02 : pderiv (0:Fin (2+1)) (X 2 : Poly 2) = 0 := pderiv_X_of_ne (by decide)
  have x10 : pderiv (1:Fin (2+1)) (X 0 : Poly 2) = 0 := pderiv_X_of_ne (by decide)
  have x12 : pderiv (1:Fin (2+1)) (X 2 : Poly 2) = 0 := pderiv_X_of_ne (by decide)
  have x20 : pderiv (2:Fin (2+1)) (X 0 : Poly 2) = 0 := pderiv_X_of_ne (by decide)
  have x21 : pderiv (2:Fin (2+1)) (X 1 : Poly 2) = 0 := pderiv_X_of_ne (by decide)
  induction k with
  | zero =>
    intro m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [GU_succ, GV_succ, GU_zero, GV_zero, map_add, map_sub, pderiv_mul, pderiv_X_self, x01, x02, x10, x12, x20, x21, pderiv_C, map_zero, Nat.cast_zero] <;> ring
  | succ k ih =>
    intro m
    have e1 : m - 1 + 1 = m := by ring
    have e2 : m + 1 - 1 = m := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first | rw [GU_succ (k+1) m] | rw [GV_succ (k+1) m]
      simp only [map_add, map_sub, pderiv_mul, pderiv_X_self, x01, x02, x10, x12, x20, x21, pderiv_C, (ih _).1, (ih _).2.1, (ih _).2.2.1, (ih _).2.2.2.1, (ih _).2.2.2.2.1, (ih _).2.2.2.2.2, e1, e2]
      simp only [GU_succ k, GV_succ k, e1, e2]
      push_cast
      ring

open MvPolynomial in
lemma G_hom (k : ℕ) : ∀ m, (GU k m).IsHomogeneous k ∧ (GV k m).IsHomogeneous k := by
  induction k with
  | zero => intro m; exact ⟨by rw [GU_zero]; exact isHomogeneous_C _ _, by rw [GV_zero]; exact isHomogeneous_zero _ _ _⟩
  | succ k ih =>
    intro m
    have hx : ∀ (i : Fin 3) (p : Poly 2), p.IsHomogeneous k → (X i * p : Poly 2).IsHomogeneous (k+1) := fun i p hp => by
      have := (isHomogeneous_X ℝ i).mul hp
      rwa [Nat.add_comm 1 k] at this
    have hc : ∀ (c : ℝ) (p : Poly 2), p.IsHomogeneous (k+1) → (C c * p : Poly 2).IsHomogeneous (k+1) := fun c p hp => by
      simpa using (isHomogeneous_C _ c).mul hp
    rw [GU_succ, GV_succ]
    exact ⟨((hx _ _ (ih _).1).add (hc _ _ ((hx _ _ (ih _).1).sub (hx _ _ (ih _).2)))).sub (hc _ _ ((hx _ _ (ih _).1).add (hx _ _ (ih _).2))),
      ((hx _ _ (ih _).2).add (hc _ _ ((hx _ _ (ih _).2).add (hx _ _ (ih _).1)))).sub (hc _ _ ((hx _ _ (ih _).2).sub (hx _ _ (ih _).1)))⟩

open MvPolynomial in
lemma G_harm (k : ℕ) (m : ℤ) : Harmonic k (GU k m) ∧ Harmonic k (GV k m) := by
  refine ⟨⟨(G_hom k m).1, ?_⟩, ⟨(G_hom k m).2, ?_⟩⟩
  all_goals
    show (∑ i : Fin 3, _) = 0
    rw [Fin.sum_univ_three]
    rcases k with _ | _ | k
    · simp only [GU_zero, GV_zero, pderiv_C, map_zero, add_zero]
    · have hz : ∀ (i : Fin (2+1)) m, pderiv i (GU 0 m) = 0 := fun i m => by rw [GU_zero, pderiv_C]
      have h1 : ∀ (i : Fin (2+1)) , pderiv i ((0:ℕ):Poly 2) = 0 := fun i => by simp
      have h2 : ∀ (i : Fin (2+1)) , pderiv i (1:Poly 2) = 0 := fun i => by simp
      simp only [(G_der 0 _).1, (G_der 0 _).2.1, (G_der 0 _).2.2.1, (G_der 0 _).2.2.2.1, (G_der 0 _).2.2.2.2.1, (G_der 0 _).2.2.2.2.2, map_neg, map_add, map_sub, pderiv_mul, hz, h1, h2, GV_zero, map_zero, pderiv_C]
      ring
    · have h1 : ∀ (i : Fin (2+1)) , pderiv i (((k+1:ℕ):Poly 2)) = 0 := fun i => by
        have : ((k+1:ℕ):Poly 2) = C ((k+1:ℕ):ℝ) := by simp
        rw [this, pderiv_C]
      have h2 : ∀ (i : Fin (2+1)) , pderiv i (1:Poly 2) = 0 := fun i => by simp
      have h4 : (C (1/2) * C (1/2) * 4 : Poly 2) = 1 := by
        have : (4:Poly 2) = C 4 := (map_ofNat C 4).symm
        rw [this, ← C_mul, ← C_mul]; norm_num
      have e1 : m - 1 + 1 = m := by ring
      have e2 : m + 1 - 1 = m := by ring
      simp only [(G_der _ _).1, (G_der _ _).2.1, (G_der _ _).2.2.1, (G_der _ _).2.2.2.1, (G_der _ _).2.2.2.2.1, (G_der _ _).2.2.2.2.2, map_neg, map_add, map_sub, pderiv_mul, h1, h2, pderiv_C, e1, e2]
      first
        | linear_combination (-(((k+1:ℕ):Poly 2)+1) * ((k:Poly 2)+1) * GU k m) * h4
        | linear_combination (-(((k+1:ℕ):Poly 2)+1) * ((k:Poly 2)+1) * GV k m) * h4

noncomputable def NN : ℕ → ℤ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | k+1, m => ((k:ℝ)+1)/(2*k+3) * (NN k m + 1/2 * NN k (m-1) + 1/2 * NN k (m+1))
noncomputable def sg (m : ℤ) : ℝ := if Even m then 1 else -1
noncomputable def dl (a b : ℤ) : ℝ := if a = b then 1 else 0
lemma sg_add (m) : sg (m+1) = - sg m := by
  unfold sg; by_cases h : Even m <;> simp [h, Int.even_add_one]
lemma sg_sub (m) : sg (m-1) = - sg m := by
  have := sg_add (m-1); rw [sub_add_cancel] at this; linarith
lemma dl_congr {a b c d : ℤ} (h : a = b ↔ c = d) : dl a b = dl c d := by
  unfold dl; simp only [h]

lemma NN_nonneg (k) : ∀ m, 0 ≤ NN k m := by
  induction k with
  | zero => intro m; rw [NN]; split_ifs <;> norm_num
  | succ k ih => intro m; rw [NN]; have := ih m; have := ih (m-1); have := ih (m+1); positivity

lemma NN_pos (k : ℕ) : ∀ m : ℤ, |m| ≤ k → 0 < NN k m := by
  induction k with
  | zero => intro m hm; have : m = 0 := by simpa using hm
            rw [NN]; simp [this]
  | succ k ih =>
    intro m hm; rw [NN]
    have h0 := NN_nonneg k m
    have h1 := NN_nonneg k (m-1)
    have h2 := NN_nonneg k (m+1)
    rw [abs_le] at hm
    push_cast at hm
    have : 0 < NN k m + 1/2 * NN k (m-1) + 1/2 * NN k (m+1) := by
      by_cases a : 0 < m
      · have := ih (m-1) (by rw [abs_le]; omega)
        linarith
      · by_cases b : m < 0
        · have := ih (m+1) (by rw [abs_le]; omega)
          linarith
        · have := ih m (by rw [abs_le]; omega)
          linarith
    positivity

lemma NN_ratio (k : ℕ) : ∀ m : ℤ, ((k:ℝ)+m+1) * NN k (m+1) = ((k:ℝ)-m) * NN k m := by
  induction k with
  | zero =>
    intro m; simp only [NN]
    by_cases h : m = 0
    · simp [h]
    · by_cases h2 : m + 1 = 0
      · have : (m:ℝ) = -1 := by exact_mod_cast (by omega : m = -1)
        simp [h, h2, this]
      · simp [h, h2]
  | succ k ih =>
    intro m
    have a := ih (m-1)
    have b := ih m
    have c := ih (m+1)
    rw [sub_add_cancel] at a
    simp only [NN]
    rw [show m + 1 - 1 = m by ring]
    push_cast at *
    linear_combination ((k:ℝ)+1)/(2*k+3) * (1/2) * (c + 2 * b - (-1) * a)

lemma NN_rel (k : ℕ) (m : ℤ) : ((k:ℝ)+1)^2 * (2*k+1) * NN k m = (2*k+3) * (k+1+m) * (k+1-m) * NN (k+1) m := by
  have a := NN_ratio k (m-1)
  have b := NN_ratio k m
  rw [sub_add_cancel] at a
  rw [NN]
  push_cast at *
  have h3 : (2*(k:ℝ)+3) ≠ 0 := by positivity
  have e : (2*(k:ℝ)+3) * (k+1+m) * (k+1-m) * (((k:ℝ)+1)/(2*k+3) * (NN k m + 1/2 * NN k (m-1) + 1/2 * NN k (m+1))) = (k+1+m) * (k+1-m) * (k+1) * (NN k m + 1/2 * NN k (m-1) + 1/2 * NN k (m+1)) := by
    field_simp
  rw [e]
  linear_combination 1/2 * ((k:ℝ)+1) * (k+1+m) * a - 1/2 * ((k:ℝ)+1) * (k+1-m) * b

lemma starH {k : ℕ} {p Q : Poly 2} (hp : p.IsHomogeneous k) (hQ : Harmonic (k+1) Q) (i : Fin 3) :
    sI (MvPolynomial.X i * p * Q) = 1/(2*k+3) * sI (p * MvPolynomial.pderiv i Q) := by
  have h := star (hp.mul hQ.1) i
  have h2 : sI (MvPolynomial.pderiv i p * Q) = 0 := by
    rw [mul_comm]; exact orth hQ (d := k-1) hp.pderiv (by omega)
  rw [MvPolynomial.pderiv_mul, sI_add, h2, zero_add] at h
  rw [mul_assoc, ← h]
  push_cast
  field_simp; ring

lemma sI_neg (p : Poly 2) : sI (-p) = - sI p := by simp only [← sL_eq, map_neg]

open MvPolynomial in
lemma gram (k : ℕ) : ∀ m n : ℤ,
    sI (GU k m * GU k n) = 1/2 * NN k m * (dl m n + sg m * dl m (-n)) ∧
    sI (GV k m * GV k n) = 1/2 * NN k m * (dl m n - sg m * dl m (-n)) ∧
    sI (GU k m * GV k n) = 0 := by
  induction k with
  | zero =>
    intro m n
    have h1 : sI (C 1 : Poly 2) = 1 := by simp [sI, value]
    rw [GU_zero, GU_zero, GV_zero, GV_zero, mul_zero, sI_zero, ← C_mul, mul_comm, ← mul_one (C _), ← C_1, sI_C, h1]
    simp only [NN, dl, sg]
    refine ⟨?_, ?_, by rw [mul_zero, sI_zero]⟩
    all_goals
      by_cases hm : m = 0
      · subst hm
        by_cases hn : n = 0
        · subst hn; norm_num
        · have : ¬ (0 = n) := fun h => hn h.symm
          simp [hn, this]
      · simp [hm]
  | succ k ih =>
    intro m n
    have d1 : dl (m-1) (n-1) = dl m n := dl_congr (by omega)
    have d2 : dl (m+1) (n+1) = dl m n := dl_congr (by omega)
    have d3 : dl (m-1) (-(n+1)) = dl m (-n) := dl_congr (by omega)
    have d4 : dl (m+1) (-(n-1)) = dl m (-n) := dl_congr (by omega)
    have key : ∀ Q : Poly 2, Harmonic (k+1) Q →
        sI (GU (k+1) m * Q) = 1/(2*k+3) * (sI (GU k m * pderiv 2 Q) + 1/2 * (sI (GU k (m-1) * pderiv 0 Q) - sI (GV k (m-1) * pderiv 1 Q)) - 1/2 * (sI (GU k (m+1) * pderiv 0 Q) + sI (GV k (m+1) * pderiv 1 Q))) ∧
        sI (GV (k+1) m * Q) = 1/(2*k+3) * (sI (GV k m * pderiv 2 Q) + 1/2 * (sI (GV k (m-1) * pderiv 0 Q) + sI (GU k (m-1) * pderiv 1 Q)) - 1/2 * (sI (GV k (m+1) * pderiv 0 Q) - sI (GU k (m+1) * pderiv 1 Q))) := by
      intro Q hQ
      rw [GU_succ, GV_succ]
      simp only [add_mul, sub_mul, mul_assoc (C _), sI_add, sI_sub, sI_C, starH (G_hom k _).1 hQ, starH (G_hom k _).2 hQ]
      constructor <;> ring
    have hc : ∀ p q : Poly 2, sI (p * (((k:Poly 2)+1) * C (1/2) * q)) = ((k:ℝ)+1)/2 * sI (p * q) := by
      intro p q
      have : p * (((k:Poly 2)+1) * C (1/2) * q) = C (((k:ℝ)+1)/2) * (p*q) := by
        rw [show ((k:ℝ)+1)/2 = ((k:ℝ)+1)*(1/2) by ring, C_mul, C_add]; simp only [map_natCast, C_1]; ring
      rw [this, sI_C]
    have hc2 : ∀ p q : Poly 2, sI (p * (((k:Poly 2)+1) * q)) = ((k:ℝ)+1) * sI (p * q) := by
      intro p q
      have : p * (((k:Poly 2)+1) * q) = C ((k:ℝ)+1) * (p*q) := by
        rw [C_add]; simp only [map_natCast, C_1]; ring
      rw [this, sI_C]
    have hVU : ∀ a b, sI (GV k a * GU k b) = 0 := fun a b => by rw [mul_comm]; exact (ih b a).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [(key _ (G_harm (k+1) n).1).1]
      simp only [(G_der k _).1, (G_der k _).2.1, (G_der k _).2.2.1, mul_neg, sI_neg, hc, hc2, mul_add, mul_sub, sI_add, sI_sub, (ih _ _).1, (ih _ _).2.1, d1, d2, d3, d4, sg_add, sg_sub, NN]
      ring
    · rw [(key _ (G_harm (k+1) n).2).2]
      simp only [(G_der k _).2.2.2.1, (G_der k _).2.2.2.2.1, (G_der k _).2.2.2.2.2, mul_neg, sI_neg, hc, hc2, mul_add, mul_sub, sI_add, sI_sub, (ih _ _).1, (ih _ _).2.1, d1, d2, d3, d4, sg_add, sg_sub, NN]
      ring
    · rw [(key _ (G_harm (k+1) n).2).1]
      simp only [(G_der k _).2.2.2.1, (G_der k _).2.2.2.2.1, (G_der k _).2.2.2.2.2, mul_neg, sI_neg, hc, hc2, mul_add, mul_sub, sI_add, sI_sub, (ih _ _).2.2, hVU]
      ring

noncomputable def Hs (k : ℕ) : Submodule ℝ (Poly 2) where
  carrier := {p | Harmonic k p}
  add_mem' := harm_add
  zero_mem' := harm_zero
  smul_mem' c p hp := by rw [MvPolynomial.smul_eq_C_mul]; exact harm_C c hp

lemma mem_Hs {k p} : p ∈ Hs k ↔ Harmonic k p := Iff.rfl

noncomputable def mon (a b c : ℕ) : Fin (2+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c]
lemma mon_eq (m : Fin (2+1) →₀ ℕ) : m = mon (m 0) (m 1) (m 2) := by
  ext i; fin_cases i <;> simp [mon]

open MvPolynomial in
lemma harm_zero_of {k : ℕ} {p : Poly 2} (hp : Harmonic k p)
    (h0 : ∀ a b, a + b = k → coeff (mon a b 0) p = 0) (h1 : ∀ a b, a + b + 1 = k → coeff (mon a b 1) p = 0) : p = 0 := by
  have key : ∀ c : ℕ, ∀ m : Fin (2+1) →₀ ℕ, m 2 = c → coeff m p = 0 := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro m hm
      by_contra hne
      have hdeg : m 0 + m 1 + m 2 = k := by
        rw [← hp.1 hne]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
      rcases c with _ | _ | c
      · rw [mon_eq m, hm] at hne; exact hne (h0 _ _ (by omega))
      · rw [mon_eq m, hm] at hne; exact hne (h1 _ _ (by omega))
      · set m' := mon (m 0) (m 1) c with hm'
        have e := congrArg (coeff m') hp.2
        have ev : m' 2 = c := by simp [hm', mon]
        rw [Fin.sum_univ_three] at e
        simp only [coeff_add, coeff_pderiv, coeff_zero] at e
        have z0 : coeff (m' + Finsupp.single 0 1 + Finsupp.single 0 1) p = 0 := ih c (by omega) _ (by simp [ev])
        have z1 : coeff (m' + Finsupp.single 1 1 + Finsupp.single 1 1) p = 0 := ih c (by omega) _ (by simp [ev])
        have z2 : m' + Finsupp.single 2 1 + Finsupp.single 2 1 = m := by
          have s0 : (Finsupp.single (2:Fin (2+1)) 1 : Fin (2+1) →₀ ℕ) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
          have s1 : (Finsupp.single (2:Fin (2+1)) 1 : Fin (2+1) →₀ ℕ) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
          have s2 : (Finsupp.single (2:Fin (2+1)) 1 : Fin (2+1) →₀ ℕ) 2 = 1 := Finsupp.single_eq_same
          have t0 : m' 0 = m 0 := by simp [hm', mon]
          have t1 : m' 1 = m 1 := by simp [hm', mon]
          rw [mon_eq (m' + Finsupp.single 2 1 + Finsupp.single 2 1), mon_eq m]
          simp only [Finsupp.add_apply, s0, s1, s2, t0, t1, ev, hm, add_zero]
        rw [z0, z1, z2] at e
        simp only [zero_mul, zero_add] at e
        have p1 : (0:ℝ) < ((m' 2 : ℕ):ℝ) + 1 := by positivity
        have p2 : (0:ℝ) < (((m' + Finsupp.single 2 1 : Fin (2+1) →₀ ℕ) 2 : ℕ):ℝ) + 1 := by positivity
        exact hne ((mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_right p1.ne')).resolve_right p2.ne')
  ext m; rw [key _ m rfl, coeff_zero]

noncomputable def cmap (k : ℕ) : Hs k →ₗ[ℝ] (Fin (2*k+1) → ℝ) where
  toFun p i := if (i:ℕ) ≤ k then MvPolynomial.coeff (mon i (k-i) 0) p.1 else MvPolynomial.coeff (mon (i-k-1) (k-1-(i-k-1)) 1) p.1
  map_add' p q := by ext i; simp only [Submodule.coe_add, MvPolynomial.coeff_add, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c p := by ext i; simp only [Submodule.coe_smul, MvPolynomial.coeff_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

lemma cmap_inj (k) : Function.Injective (cmap k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  refine harm_zero_of p.2 ?_ ?_
  · intro a b hab
    have := congrFun hp ⟨a, by omega⟩
    simp only [cmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [if_pos (by omega), show k - a = b by omega] at this; exact this
  · intro a b hab
    have := congrFun hp ⟨k+1+a, by omega⟩
    simp only [cmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [if_neg (by omega), show k+1+a-k-1 = a by omega, show k-1-a = b by omega] at this; exact this

instance fin_Hs (k) : Module.Finite ℝ (Hs k) := Module.Finite.of_injective _ (cmap_inj k)
lemma hs_rank_le (k) : Module.finrank ℝ (Hs k) ≤ 2*k+1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (cmap_inj k)

lemma norm_le_one (p : Poly 2) (h : scalar p p = 1) : harmonicNorm p 1 ≤ 1 := by
  rw [hn1]
  have h1 : ∫ x : Sphere 2, |value p x| ∂(surface 2) ≤ ∫ x : Sphere 2, (1/2 * (value p x * value p x) + 1/2) ∂(surface 2) := by
    refine MeasureTheory.integral_mono (cont_int _ (value_cont p).abs) (cont_int _ (by have := value_cont p; fun_prop)) fun x => ?_
    simp only
    rw [← abs_mul_abs_self (value p x)]; nlinarith [sq_nonneg (|value p x| - 1)]
  rw [MeasureTheory.integral_add (cont_int _ (by have := value_cont p; fun_prop)) (cont_int _ (by fun_prop)), MeasureTheory.integral_const_mul] at h1
  unfold scalar at h
  rw [h] at h1
  simpa using (h1.trans (by simp; norm_num))

lemma sq_def {k : ℕ} {p : Poly 2} (hp : Harmonic k p) (h : sI (p*p) = 0) : p = 0 := by
  have hz : ∀ x, value p x = 0 := by
    have h1 : harmonicNorm p 1 ≤ 0 := by
      rw [hn1]
      have h2 : ∀ ε : ℝ, 0 < ε → ∫ x : Sphere 2, |value p x| ∂(surface 2) ≤ 0 + ε := by
        intro ε hε
        have h1 : ∫ x : Sphere 2, |value p x| ∂(surface 2) ≤ ∫ x : Sphere 2, (1/(4*ε) * (value p x * value p x) + ε) ∂(surface 2) := by
          refine MeasureTheory.integral_mono (cont_int _ (value_cont p).abs) (cont_int _ (by have := value_cont p; fun_prop)) fun x => ?_
          simp only
          rw [← abs_mul_abs_self (value p x)]
          have : 1/(4*ε) * (|value p x| * |value p x|) + ε - |value p x| = 1/(4*ε) * (|value p x| - 2*ε)^2 := by field_simp; ring
          have : 0 ≤ 1/(4*ε) * (|value p x| - 2*ε)^2 := by positivity
          linarith
        rw [MeasureTheory.integral_add (cont_int _ (by have := value_cont p; fun_prop)) (cont_int _ (by fun_prop)), MeasureTheory.integral_const_mul] at h1
        have h3 : ∫ x : Sphere 2, value p x * value p x ∂(surface 2) = 0 := by rw [← h, ← scalar_eq]; rfl
        rw [h3] at h1
        simpa using h1
      exact le_of_forall_pos_le_add h2
    intro x
    have h3 := sup_bd k p hp x
    have h4 := cc_pos k
    have h5 : 0 < 2^(k-1) * cc k := by positivity
    have h6 : |value p x| ≤ 0 := by
      by_contra h7; push Not at h7
      have := mul_pos h5 h7; linarith
    exact abs_nonpos_iff.1 h6
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  by_cases hv : (WithLp.toLp 2 v : Ambient 2) = 0
  · have : ∃ x : Sphere 2, True := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, trivial⟩
    obtain ⟨x, -⟩ := this
    rw [eval_hom_smul p k hp.1 0 (fun i => x.val i) v (fun i => by
      have := congrArg (fun w : Ambient 2 => w i) hv
      simpa using this)]
    have := hz x; unfold value at this; rw [this, mul_zero]
  · have hn : ‖(WithLp.toLp 2 v : Ambient 2)‖ ≠ 0 := norm_ne_zero_iff.2 hv
    let x : Sphere 2 := ⟨‖(WithLp.toLp 2 v : Ambient 2)‖⁻¹ • (WithLp.toLp 2 v : Ambient 2), by simp [norm_smul, hn]⟩
    rw [eval_hom_smul p k hp.1 ‖(WithLp.toLp 2 v : Ambient 2)‖ (fun i => x.val i) v (fun i => by
      simp only [x, PiLp.smul_apply, smul_eq_mul]; field_simp)]
    have := hz x; unfold value at this; rw [this, mul_zero]

noncomputable def Y (k i : ℕ) : Poly 2 := if i ≤ k then GU k i else GV k ((i:ℤ)-k)
lemma Y_harm (k i) : Harmonic k (Y k i) := by
  unfold Y; split_ifs
  · exact (G_harm k _).1
  · exact (G_harm k _).2
lemma dl_self (a) : dl a a = 1 := by simp [dl]
lemma dl_ne {a b : ℤ} (h : a ≠ b) : dl a b = 0 := by simp [dl, h]
lemma Y_orth (k i j : ℕ) (h : i ≠ j) : sI (Y k i * Y k j) = 0 := by
  unfold Y; split_ifs with h1 h2 h2
  · rw [(gram k _ _).1, dl_ne (by omega), dl_ne (by omega)]; ring
  · exact (gram k _ _).2.2
  · rw [mul_comm]; exact (gram k _ _).2.2
  · rw [(gram k _ _).2.1, dl_ne (by omega), dl_ne (by omega)]; ring
lemma Y_pos (k i : ℕ) (h : i < 2*k+1) : 0 < sI (Y k i * Y k i) := by
  unfold Y; split_ifs with h1
  · have hN := NN_pos k (i:ℤ) (by rw [abs_le]; omega)
    rw [(gram k _ _).1, dl_self]
    by_cases h0 : i = 0
    · subst h0
      have : sg 0 = 1 := by simp [sg]
      simp only [Nat.cast_zero, neg_zero, dl_self, this] at *
      linarith
    · rw [dl_ne (by omega)]; linarith
  · have hN := NN_pos k ((i:ℤ)-k) (by rw [abs_le]; omega)
    rw [(gram k _ _).2.1, dl_self, dl_ne (by omega)]; linarith

lemma hs_rank (k) : Module.finrank ℝ (Hs k) = 2*k+1 := by
  apply le_antisymm (hs_rank_le k)
  have hli : LinearIndependent ℝ (fun i : Fin (2*k+1) => (⟨Y k i, Y_harm k i⟩ : Hs k)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 : ∑ i, MvPolynomial.C (g i) * Y k i = 0 := by
      have := congrArg (fun p : Hs k => (p : Poly 2)) hg
      simpa [MvPolynomial.smul_eq_C_mul] using this
    have h2 : sI ((∑ i, MvPolynomial.C (g i) * Y k i) * Y k j) = 0 := by rw [h1, zero_mul, sI_zero]
    rw [Finset.sum_mul, sI_sum, Finset.sum_eq_single j] at h2
    · rw [mul_assoc, sI_C] at h2
      exact (mul_eq_zero.1 h2).resolve_right (Y_pos k j j.2).ne'
    · intro i _ hij
      rw [mul_assoc, sI_C, Y_orth k i j (fun h => hij (Fin.ext h)), mul_zero]
    · simp
  simpa using hli.fintype_card_le_finrank

lemma sI_sq_nonneg (p : Poly 2) : 0 ≤ sI (p*p) :=
  MeasureTheory.integral_nonneg fun x => by simp only [value, map_mul]; exact mul_self_nonneg _

noncomputable def hcore (k : ℕ) : InnerProductSpace.Core ℝ (Hs k) where
  inner p q := sI (p.1 * q.1)
  conj_inner_symm p q := by simp [mul_comm]
  re_inner_nonneg p := by simpa using sI_sq_nonneg p.1
  add_left p q r := by simp [add_mul, sI_add]
  smul_left p q r := by simp [MvPolynomial.smul_eq_C_mul, mul_assoc, sI_C]
  definite p h := Subtype.ext (sq_def p.2 h)

lemma ext_onb (k : ℕ) {ι : Type} [Fintype ι] (v : ι → Poly 2) (hv : ∀ i, Harmonic k (v i))
    (hon : Prove2MeSteinerbergerSmallAverageNorm.Orthonormal v) :
    ∃ b : Fin (2*k+1) → Poly 2, (∀ i, Harmonic k (b i)) ∧ Prove2MeSteinerbergerSmallAverageNorm.Orthonormal b ∧
      (∀ p, Harmonic k p → p ∈ Submodule.span ℝ (Set.range b)) ∧
      ∑ i, harmonicNorm (b i) 1 ≤ ∑ j, harmonicNorm (v j) 1 + ((2*k+1 : ℝ) - Fintype.card ι) := by
  classical
  letI : NormedAddCommGroup (Hs k) := (hcore k).toNormedAddCommGroup
  letI : InnerProductSpace ℝ (Hs k) := InnerProductSpace.ofCore (hcore k).toCore
  have hin : ∀ p q : Hs k, inner ℝ p q = scalar p.1 q.1 := fun p q => (scalar_eq _ _).symm
  let w : ι → Hs k := fun i => ⟨v i, hv i⟩
  have hw : _root_.Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hin]
    split_ifs with h
    · subst h; exact hon.1 i
    · exact hon.2 i j h
  have hcard : Fintype.card ι ≤ 2*k+1 := by
    have := hw.linearIndependent.fintype_card_le_finrank
    rwa [hs_rank] at this
  obtain ⟨g⟩ : Nonempty (ι ↪ Fin (2*k+1)) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  have hw2 : _root_.Orthonormal ℝ ((Set.range g).domRestrict (Function.extend g w 0)) := by
    rw [orthonormal_iff_ite] at hw ⊢
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp only [Set.domRestrict_apply, g.injective.extend_apply, hw i j]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (fun h2 => h (g.injective (congrArg Subtype.val h2)))]
  obtain ⟨b, hb⟩ := hw2.exists_orthonormalBasis_extension_of_card_eq (by rw [hs_rank]; simp)
  have hbo := b.orthonormal
  rw [orthonormal_iff_ite] at hbo
  have hb1 : ∀ i, scalar (b i).1 (b i).1 = 1 := fun i => by rw [← hin, hbo, if_pos rfl]
  refine ⟨fun i => (b i).1, fun i => (b i).2, ⟨hb1, fun i j h => ?_⟩, ?_, ?_⟩
  · rw [← hin, hbo, if_neg h]
  · intro p hp
    have h1 : (⟨p, hp⟩ : Hs k) ∈ Submodule.span ℝ (Set.range b) := by
      have := b.toBasis.span_eq
      rw [OrthonormalBasis.coe_toBasis] at this
      rw [this]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (Hs k).subtype) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    exact h2
  · rw [← Finset.sum_add_sum_compl (Finset.univ.map g)]
    apply add_le_add
    · rw [Finset.sum_map]
      apply le_of_eq
      refine Finset.sum_congr rfl fun j _ => ?_
      show harmonicNorm (b (g j)).1 1 = _
      rw [hb (g j) ⟨j, rfl⟩, g.injective.extend_apply]
    · have h3 : ∑ i ∈ (Finset.univ.map g)ᶜ, harmonicNorm (b i).1 1 ≤ ∑ i ∈ (Finset.univ.map g)ᶜ, (1:ℝ) :=
        Finset.sum_le_sum fun i _ => norm_le_one _ (hb1 i)
      refine h3.trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_compl, Finset.card_map, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub hcard]
      push_cast; ring

lemma deg_sq_le {degree : ℕ → ℕ} {b : ℕ → Poly 2} (h : OrderedEigenbasis degree b) (j : ℕ) : (degree j)^2 ≤ j := by
  classical
  obtain ⟨hm, -, -, hs⟩ := h
  set T := (Finset.range j).filter (fun i => degree i < degree j) with hT
  have h1 : T.card = ∑ k ∈ Finset.range (degree j), (T.filter (fun i => degree i = k)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => by simpa using (Finset.mem_filter.1 hi).2)
  have h2 : ∀ k ∈ Finset.range (degree j), 2*k+1 ≤ (T.filter (fun i => degree i = k)).card := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h3 : Hs k ≤ Submodule.span ℝ (((T.filter (fun i => degree i = k)).image b : Finset (Poly 2)) : Set (Poly 2)) := by
      intro p hp
      refine Submodule.span_mono ?_ (hs k p hp)
      rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨i, ?_, rfl⟩
      rw [hT, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨?_, by omega⟩, hi⟩
      by_contra h4
      have := hm (not_lt.1 h4)
      omega
    have h5 := Submodule.finrank_mono h3
    rw [hs_rank] at h5
    exact h5.trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  have h3 : ∀ K : ℕ, ∑ k ∈ Finset.range K, (2*k+1) = K^2 := by
    intro K; induction K with
    | zero => rfl
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  calc (degree j)^2 = ∑ k ∈ Finset.range (degree j), (2*k+1) := (h3 _).symm
    _ ≤ T.card := by rw [h1]; exact Finset.sum_le_sum h2
    _ ≤ (Finset.range j).card := Finset.card_filter_le _ _
    _ = j := Finset.card_range j

lemma lower_final (degree : ℕ → ℕ) (b : ℕ → Poly 2) (h : OrderedEigenbasis degree b) (N : ℕ) (hN : 1 ≤ N) :
    1/2*(N : ℝ)^((7 : ℝ)/8) ≤ cumulative b N := by
  have hN0 : (0:ℝ) < N := by positivity
  set r := (N:ℝ)^((1:ℝ)/8) with hr
  have hr0 : 0 < r := by positivity
  have hr8 : r^8 = N := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hr7 : (N:ℝ)^((7:ℝ)/8) = r^7 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hr1 : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have each : ∀ j ∈ Finset.range N, 1/(2*r) ≤ harmonicNorm (b j) 1 := by
    intro j hj
    have h1 := lower_one _ _ (h.2.2.1 j) (h.2.1.1 j)
    have h2 := deg_sq_le h j
    have h3 : ((degree j:ℝ))^2 ≤ (r^4)^2 := by
      have : (((degree j)^2:ℕ):ℝ) ≤ N := by exact_mod_cast h2.trans (Finset.mem_range.1 hj).le
      push_cast at this
      calc _ ≤ (N:ℝ) := this
        _ = _ := by rw [← hr8]; ring
    have h4 : (degree j:ℝ) ≤ r^4 := by
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 h3
    have h5 : Real.sqrt (2*degree j+1) ≤ 2*r^2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : 1 ≤ r^4 := one_le_pow₀ hr1
      nlinarith
    set L := harmonicNorm (b j) 1
    have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
    have h6 : 1 ≤ (2*r*L)^2 := by
      calc 1 ≤ _ := h1
        _ ≤ 2*(2*r^2)*L^2 := by gcongr
        _ = _ := by ring
    have h7 : 1 ≤ 2*r*L := (one_le_sq_iff₀ (by positivity)).1 h6
    rw [div_le_iff₀ (by positivity)]; linarith
  have := Finset.sum_le_sum each
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  unfold cumulative
  refine le_trans (le_of_eq ?_) this
  rw [hr7, ← hr8]; field_simp

lemma mom (v : Fin 3 → ℝ) (hv : ∑ i, v i * v i = 1) (n : ℕ) : sI ((dot v)^n) = 1/2 * ∫ t in (-1:ℝ)..1, t^n := by
  have h1 : sI (1 : Poly 2) = 1 := by simp [sI, value]
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, h1]; simp; norm_num
  | one =>
    have := star_v (f := (1 : Poly 2)) (d := 0) (MvPolynomial.isHomogeneous_one _ _) v
    have h2 : pd v (1 : Poly 2) = 0 := by simp [pd]
    rw [h2, sI_zero, mul_one] at this
    norm_num at this
    rw [pow_one, this]; simp
  | more n ih _ =>
    have h := star_v (f := (dot v)^(n+1)) (d := n+1) (by simpa using (dot_hom v).pow (n+1)) v
    rw [pd_pow, pd_dot, hv, MvPolynomial.C_1, mul_one, sI_C, ih] at h
    rw [integral_pow] at h ⊢
    rw [pow_succ' (dot v) (n+1)]
    have h3 : ((-1:ℝ))^(n+2+1) = (-1)^(n+1) := by rw [show n+2+1 = (n+1)+2 by ring, pow_add]; norm_num
    rw [show n+2+1 = (n+1)+2 by ring] at *
    rw [h3]
    simp only [one_pow] at h ⊢
    push_cast at *
    field_simp at h ⊢
    linarith

lemma mom_poly (v : Fin 3 → ℝ) (hv : ∑ i, v i * v i = 1) (P : Polynomial ℝ) :
    ∫ y : Sphere 2, P.eval (value (dot v) y) ∂(surface 2) = 1/2 * ∫ t in (-1:ℝ)..1, P.eval t := by
  have hc := value_cont (dot v)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    have i1 : MeasureTheory.Integrable (fun y => p.eval (value (dot v) y)) (surface 2) := cont_int _ (p.continuous.comp hc)
    have i2 : MeasureTheory.Integrable (fun y => q.eval (value (dot v) y)) (surface 2) := cont_int _ (q.continuous.comp hc)
    rw [MeasureTheory.integral_add i1 i2, hp, hq, intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)]
    ring
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul]
    have := mom v hv n
    unfold sI at this
    simp only [value, map_pow] at this
    unfold value
    rw [this]; ring

lemma band (v : Fin 3 → ℝ) (hv : ∑ i, v i * v i = 1) (K : ℝ) (hK : 0 < K) :
    ∫ y : Sphere 2, 1/(1+K*(value (dot v) y)^2) ∂(surface 2) ≤ 2/Real.sqrt K := by
  have hc := value_cont (dot v)
  have hpos : ∀ t : ℝ, 1+K*t^2 ≠ 0 := fun t => by positivity
  have hgc : Continuous fun t : ℝ => 1/(1+K*t^2) := by
    refine continuous_const.div (by fun_prop) hpos
  have hint : ∫ t in (-1:ℝ)..1, 1/(1+K*t^2) ≤ 4/Real.sqrt K := by
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    have h1 : ∀ t : ℝ, 1/(1+K*t^2) = (fun x => 1/(1+x^2)) (Real.sqrt K * t) := by
      intro t; simp only [mul_pow, Real.sq_sqrt hK.le]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_mul_left (fun x => 1/(1+x^2)) hs.ne', integral_one_div_one_add_sq, smul_eq_mul, inv_mul_eq_div]
    gcongr
    have := Real.arctan_lt_pi_div_two (Real.sqrt K * 1)
    have := Real.neg_pi_div_two_lt_arctan (Real.sqrt K * (-1))
    have := Real.pi_le_four
    linarith
  have key : ∀ ε : ℝ, 0 < ε → ∫ y : Sphere 2, 1/(1+K*(value (dot v) y)^2) ∂(surface 2) ≤ 2/Real.sqrt K + ε := by
    intro ε hε
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hgc.continuousOn (ε/2) (by positivity)
    have a1 : ∫ y : Sphere 2, 1/(1+K*(value (dot v) y)^2) ∂(surface 2) ≤ ∫ y : Sphere 2, (P.eval (value (dot v) y) + ε/2) ∂(surface 2) := by
      refine MeasureTheory.integral_mono (cont_int _ (hgc.comp hc)) (cont_int _ ((P.continuous.comp hc).add continuous_const)) fun y => ?_
      have := hP (value (dot v) y) (abs_le.1 (dot_le v (by simpa [sq] using hv) y))
      rw [abs_lt] at this
      simp only; linarith
    have i1 : MeasureTheory.Integrable (fun y => P.eval (value (dot v) y)) (surface 2) := cont_int _ (P.continuous.comp hc)
    rw [MeasureTheory.integral_add i1 (cont_int _ continuous_const), mom_poly v hv] at a1
    have a2 : ∫ t in (-1:ℝ)..1, P.eval t ≤ ∫ t in (-1:ℝ)..1, (1/(1+K*t^2) + ε/2) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (P.continuous.intervalIntegrable _ _) ((hgc.add continuous_const).intervalIntegrable _ _) fun t ht => ?_
      have := hP t ht
      rw [abs_lt] at this; linarith
    rw [intervalIntegral.integral_add (hgc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)] at a2
    simp at a1 a2 hint
    have : 4/Real.sqrt K = 2 * (2/Real.sqrt K) := by ring
    simp only [one_div]
    linarith
  exact le_of_forall_pos_le_add key

open MvPolynomial in
noncomputable def ZZ (k : ℕ) (ω δ : ℝ) (j : ℤ) : Poly 2 := C (Real.cos (ω*j+δ)) * GU k j + C (Real.sin (ω*j+δ)) * GV k j
open MvPolynomial in
noncomputable def TT (k M : ℕ) (ω δ : ℝ) (g : ℕ → ℝ) : Poly 2 := ∑ j ∈ Finset.range (M+1), C (g j) * ZZ k ω δ j

lemma ZZ_harm (k ω δ j) : Harmonic k (ZZ k ω δ j) := harm_add (harm_C _ (G_harm k j).1) (harm_C _ (G_harm k j).2)
lemma TT_harm (k M ω δ g) : Harmonic k (TT k M ω δ g) := harm_sum _ _ fun j _ => harm_C _ (ZZ_harm k ω δ j)

open MvPolynomial in
lemma ZZ_gram (k : ℕ) (ω δ : ℝ) (i j : ℕ) (h : i ≠ j) : sI (ZZ k ω δ i * ZZ k ω δ j) = 0 := by
  unfold ZZ
  have e : ∀ (a b c d : ℝ) (p q r s : Poly 2), (C a * p + C b * q) * (C c * r + C d * s) = C (a*c) * (p*r) + C (a*d) * (p*s) + C (b*c) * (r*q) + C (b*d) * (q*s) := by
    intros; simp only [C_mul]; ring
  rw [e]
  simp only [sI_add, sI_C, (gram k _ _).1, (gram k _ _).2.1, (gram k _ _).2.2]
  rw [dl_ne (by omega), dl_ne (by omega)]; ring

open MvPolynomial in
lemma ZZ_self (k : ℕ) (ω δ : ℝ) (i : ℕ) : sI (ZZ k ω δ i * ZZ k ω δ i) ≤ NN k i := by
  unfold ZZ
  have e : ∀ (a b c d : ℝ) (p q r s : Poly 2), (C a * p + C b * q) * (C c * r + C d * s) = C (a*c) * (p*r) + C (a*d) * (p*s) + C (b*c) * (r*q) + C (b*d) * (q*s) := by
    intros; simp only [C_mul]; ring
  rw [e]
  simp only [sI_add, sI_C, (gram k _ _).1, (gram k _ _).2.1, (gram k _ _).2.2, dl_self]
  have hN := NN_nonneg k i
  set t := sg (i:ℤ) * dl (i:ℤ) (-(i:ℤ)) with ht
  have h1 : t ≤ 1 ∧ -1 ≤ t := by
    rw [ht]; unfold sg dl; split_ifs <;> norm_num
  have h2 := Real.sin_sq_add_cos_sq (ω*((i:ℤ):ℝ)+δ)
  set c := Real.cos (ω*((i:ℤ):ℝ)+δ)
  set s := Real.sin (ω*((i:ℤ):ℝ)+δ)
  have h3 : c*c*(1+t) + s*s*(1-t) ≤ 2 := by nlinarith [mul_self_nonneg c, mul_self_nonneg s, mul_nonneg (mul_self_nonneg c) (sub_nonneg.2 h1.1), mul_nonneg (mul_self_nonneg s) (by linarith [h1.2] : 0 ≤ 1 + t)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hN]

lemma TT_norm (k M : ℕ) (ω δ : ℝ) (g : ℕ → ℝ) : sI (TT k M ω δ g * TT k M ω δ g) ≤ ∑ j ∈ Finset.range (M+1), g j^2 * NN k j := by
  unfold TT
  rw [Finset.sum_mul, sI_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mul_sum, sI_sum, Finset.sum_eq_single j]
  · have : MvPolynomial.C (g j) * ZZ k ω δ j * (MvPolynomial.C (g j) * ZZ k ω δ j) = MvPolynomial.C (g j^2) * (ZZ k ω δ j * ZZ k ω δ j) := by
      rw [sq, MvPolynomial.C_mul]; ring
    rw [this, sI_C]
    exact mul_le_mul_of_nonneg_left (ZZ_self k ω δ j) (sq_nonneg _)
  · intro i _ hij
    have : MvPolynomial.C (g j) * ZZ k ω δ j * (MvPolynomial.C (g i) * ZZ k ω δ i) = MvPolynomial.C (g j * g i) * (ZZ k ω δ j * ZZ k ω δ i) := by
      rw [MvPolynomial.C_mul]; ring
    rw [this, sI_C, ZZ_gram k ω δ j i (Ne.symm hij), mul_zero]
  · intro h; exact absurd hj h

lemma pd_add (v) (p q : Poly 2) : pd v (p+q) = pd v p + pd v q := by
  simp only [pd, map_add, mul_add, Finset.sum_add_distrib]
lemma pd_C (v) (c : ℝ) (p : Poly 2) : pd v (MvPolynomial.C c * p) = MvPolynomial.C c * pd v p := by
  simp only [pd, MvPolynomial.pderiv_C_mul, Finset.mul_sum, MvPolynomial.smul_eq_C_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma pd_sum (v) {ι : Type*} (s : Finset ι) (f : ι → Poly 2) : pd v (∑ i ∈ s, f i) = ∑ i ∈ s, pd v (f i) := by
  simp only [pd, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

noncomputable def nv (s ω z : ℝ) : Fin 3 → ℝ := ![s*Real.cos ω, s*Real.sin ω, z]

open MvPolynomial in
lemma pd_ZZ (k : ℕ) (ω δ s z : ℝ) (j : ℤ) : pd (nv s ω z) (ZZ (k+1) ω δ j) =
    C ((k:ℝ)+1) * (C z * ZZ k ω δ j + C (s/2) * ZZ k ω δ (j-1) - C (s/2) * ZZ k ω δ (j+1)) := by
  have a1 : ω*((j-1:ℤ):ℝ)+δ = (ω*j+δ) - ω := by push_cast; ring
  have a2 : ω*((j+1:ℤ):ℝ)+δ = (ω*j+δ) + ω := by push_cast; ring
  unfold ZZ
  rw [a1, a2, Real.cos_add _ ω, Real.sin_add _ ω, Real.cos_sub, Real.sin_sub, pd_add, pd_C, pd_C]
  unfold pd
  have n0 : nv s ω z 0 = s*Real.cos ω := rfl
  have n1 : nv s ω z 1 = s*Real.sin ω := rfl
  have n2 : nv s ω z 2 = z := rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three, n0, n1, n2]
  simp only [(G_der k _).1, (G_der k _).2.1, (G_der k _).2.2.1, (G_der k _).2.2.2.1, (G_der k _).2.2.2.2.1, (G_der k _).2.2.2.2.2]
  rw [show s/2 = s*(1/2) by ring]
  simp only [C_mul, C_add, C_sub, map_natCast, C_1]
  ring

open MvPolynomial in
lemma pd_TT (k M : ℕ) (ω δ s z : ℝ) (h : ℕ → ℝ) (h0 : h 0 = 0) (hM : h M = 0) (hM1 : h (M+1) = 0) :
    pd (nv s ω z) (TT (k+1) M ω δ h) = C ((k:ℝ)+1) * TT k M ω δ (fun j => z * h j + s/2 * (h (j+1) - h (j-1))) := by
  unfold TT
  rw [pd_sum]
  simp only [pd_C, pd_ZZ]
  have s1 : ∑ j ∈ Finset.range (M+1), C (h j) * ZZ k ω δ ((j:ℤ)-1) = ∑ j ∈ Finset.range (M+1), C (h (j+1)) * ZZ k ω δ j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun j => C (h (j+1)) * ZZ k ω δ (j:ℤ)), h0, hM1]
    simp
  have s2 : ∑ j ∈ Finset.range (M+1), C (h j) * ZZ k ω δ ((j:ℤ)+1) = ∑ j ∈ Finset.range (M+1), C (h (j-1)) * ZZ k ω δ j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => C (h (j-1)) * ZZ k ω δ (j:ℤ)), hM]
    simp [h0]
  calc _ = C ((k:ℝ)+1) * (C z * ∑ j ∈ Finset.range (M+1), C (h j) * ZZ k ω δ j + C (s/2) * ∑ j ∈ Finset.range (M+1), C (h j) * ZZ k ω δ ((j:ℤ)-1) - C (s/2) * ∑ j ∈ Finset.range (M+1), C (h j) * ZZ k ω δ ((j:ℤ)+1)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [s1, s2]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [C_mul, C_add, C_sub]; ring

lemma quad (k : ℕ) (p : Poly 2) (hp : Harmonic (k+1) p) (v : Fin 3 → ℝ) (hv : ∑ i, v i * v i = 1) :
    (2*(k:ℝ)+5) * sI ((dot v)^2 * (p*p)) = sI (p*p) + 2/(2*k+3) * sI (pd v p * pd v p) := by
  have h1 := star_v (f := dot v * (p*p)) (d := 1+((k+1)+(k+1))) ((dot_hom v).mul (hp.1.mul hp.1)) v
  have h2 := star_v (f := p * pd v p) (d := (k+1)+(k+1-1)) (hp.1.mul (pd_hom v hp.1)) v
  rw [pd_mul, pd_dot, hv, MvPolynomial.C_1, one_mul, pd_mul, sI_add] at h1
  rw [pd_mul, sI_add, orth hp (pd_hom v (pd_hom v hp.1)) (by omega), add_zero] at h2
  have e : dot v * (pd v p * p + p * pd v p) = MvPolynomial.C 2 * (dot v * (p * pd v p)) := by
    rw [show (MvPolynomial.C 2 : Poly 2) = 2 from map_ofNat _ 2]; ring
  rw [e, sI_C, ← mul_assoc, ← sq] at h1
  simp only [Nat.add_sub_cancel] at h2
  push_cast at h1 h2
  rw [← h2]
  have : (2*(k:ℝ)+3) ≠ 0 := by positivity
  field_simp
  linear_combination (2*(k:ℝ)+3) * h1

noncomputable def md (B l n : ℕ) : ℝ := Real.sin (Real.pi*(n+1/2)/(2*B)) * Real.cos (Real.pi/B*(n+1/2+B/2)*(l+1/2))

lemma Tz (B : ℕ) (hB : 0 < B) (j : ℤ) (φ : ℝ) (h0 : 0 < |j|) (h1 : |j| < 2*B) :
    ∑ n ∈ Finset.range (2*B), Real.cos (Real.pi*j*(n+1/2)/B + φ) = 0 := by
  have hB' : (B:ℝ) ≠ 0 := by positivity
  have hs : Real.sin (Real.pi*j/(2*B)) ≠ 0 := by
    intro h
    rw [Real.sin_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2 : (n:ℝ) * (2*B) = j := by
      field_simp at hn
      linarith
    have h3 : n * (2*B) = j := by exact_mod_cast h2
    rw [← h3, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2*B)] at h0 h1
    have h4 : |n| < 1 := by
      by_contra h5; push Not at h5; nlinarith
    have h5 : 0 < |n| := by
      by_contra h5
      have : |n| = 0 := le_antisymm (not_lt.1 h5) (abs_nonneg _)
      rw [this] at h0; simp at h0
    omega
  have h2 : ∀ N : ℕ, 2 * Real.sin (Real.pi*j/(2*B)) * ∑ n ∈ Finset.range N, Real.cos (Real.pi*j*(n+1/2)/B + φ) = Real.sin (Real.pi*j*N/B+φ) - Real.sin φ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have e1 : Real.pi*j*((N+1:ℕ):ℝ)/B+φ = (Real.pi*j*(N+1/2)/B + φ) + Real.pi*j/(2*B) := by push_cast; field_simp; ring
      have e2 : Real.pi*j*N/B+φ = (Real.pi*j*(N+1/2)/B + φ) - Real.pi*j/(2*B) := by field_simp; ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
  have h3 := h2 (2*B)
  have e : Real.pi*j*((2*B:ℕ):ℝ)/B+φ = φ + j * (2*Real.pi) := by push_cast; field_simp; ring
  rw [e, Real.sin_add_int_mul_two_pi, sub_self] at h3
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hs)

lemma Tq (B : ℕ) (hB : 0 < B) (j q : ℤ) (h1 : |j| ≤ 2*B) (ho : Odd (j+q)) :
    ∑ n ∈ Finset.range (2*B), Real.cos (Real.pi*j*(n+1/2)/B + q*Real.pi/2) = 0 := by
  have hB' : (B:ℝ) ≠ 0 := by positivity
  by_cases h : 0 < |j| ∧ |j| < 2*B
  · exact Tz B hB j _ h.1 h.2
  · have : ∃ e : ℤ, j = e * (2*B) := by
      by_cases hj : j = 0
      · exact ⟨0, by simp [hj]⟩
      · have : 0 < |j| := abs_pos.2 hj
        have h2 : |j| = 2*B := by omega
        rcases abs_choice j with h3 | h3
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
    obtain ⟨e, rfl⟩ := this
    obtain ⟨r, hr⟩ := ho
    apply Finset.sum_eq_zero
    intro n _
    rw [Real.cos_eq_zero_iff]
    refine ⟨e*(2*n+1) + r - e*B, ?_⟩
    have hr' : (e:ℝ)*(2*B)+q = 2*r+1 := by exact_mod_cast hr
    push_cast
    have : (q:ℝ) = 2*r+1 - e*(2*B) := by linarith
    rw [this]; field_simp; ring

lemma md_prod (B l l' n : ℕ) (hB : 0 < B) : md B l n * md B l' n =
   1/4 * (Real.cos (Real.pi*((l:ℤ)-l':ℤ)*(n+1/2)/B + ((l:ℤ)-l':ℤ)*Real.pi/2) + Real.cos (Real.pi*((l:ℤ)+l'+1:ℤ)*(n+1/2)/B + ((l:ℤ)+l'+1:ℤ)*Real.pi/2))
   - 1/8 * (Real.cos (Real.pi*((l:ℤ)-l'+1:ℤ)*(n+1/2)/B + ((l:ℤ)-l':ℤ)*Real.pi/2) + Real.cos (Real.pi*((l:ℤ)-l'-1:ℤ)*(n+1/2)/B + ((l:ℤ)-l':ℤ)*Real.pi/2)
     + Real.cos (Real.pi*((l:ℤ)+l'+1+1:ℤ)*(n+1/2)/B + ((l:ℤ)+l'+1:ℤ)*Real.pi/2) + Real.cos (Real.pi*((l:ℤ)+l'+1-1:ℤ)*(n+1/2)/B + ((l:ℤ)+l'+1:ℤ)*Real.pi/2)) := by
  have hB' : (B:ℝ) ≠ 0 := by positivity
  unfold md
  set a := Real.pi*(n+1/2)/(2*B) with ha
  set x := Real.pi/B*(n+1/2+B/2)*(l+1/2) with hx
  set y := Real.pi/B*(n+1/2+B/2)*(l'+1/2) with hy
  have e1 : Real.pi*((l:ℤ)-l':ℤ)*(n+1/2)/B + ((l:ℤ)-l':ℤ)*Real.pi/2 = x - y := by rw [hx, hy]; push_cast; field_simp; ring
  have e2 : Real.pi*((l:ℤ)+l'+1:ℤ)*(n+1/2)/B + ((l:ℤ)+l'+1:ℤ)*Real.pi/2 = x + y := by rw [hx, hy]; push_cast; field_simp; ring
  have e3 : Real.pi*((l:ℤ)-l'+1:ℤ)*(n+1/2)/B + ((l:ℤ)-l':ℤ)*Real.pi/2 = (x - y) + 2*a := by rw [hx, hy, ha]; push_cast; field_simp; ring
  have e4 : Real.pi*((l:ℤ)-l'-1:ℤ)*(n+1/2)/B + ((l:ℤ)-l':ℤ)*Real.pi/2 = (x - y) - 2*a := by rw [hx, hy, ha]; push_cast; field_simp; ring
  have e5 : Real.pi*((l:ℤ)+l'+1+1:ℤ)*(n+1/2)/B + ((l:ℤ)+l'+1:ℤ)*Real.pi/2 = (x + y) + 2*a := by rw [hx, hy, ha]; push_cast; field_simp; ring
  have e6 : Real.pi*((l:ℤ)+l'+1-1:ℤ)*(n+1/2)/B + ((l:ℤ)+l'+1:ℤ)*Real.pi/2 = (x + y) - 2*a := by rw [hx, hy, ha]; push_cast; field_simp; ring
  rw [e1, e2, e3, e4, e5, e6]
  have h1 := Real.cos_add (x-y) (2*a)
  have h2 := Real.cos_sub (x-y) (2*a)
  have h3 := Real.cos_add (x+y) (2*a)
  have h4 := Real.cos_sub (x+y) (2*a)
  rw [h1, h2, h3, h4, Real.cos_two_mul a, Real.cos_add x y, Real.cos_sub x y]
  have h5 := Real.sin_sq_add_cos_sq a
  linear_combination (Real.cos x * Real.cos y) * h5

lemma md_same (B l l' : ℕ) (hl : l < B) (hl' : l' < B) :
    ∑ n ∈ Finset.range (2*B), md B l n * md B l' n = if l = l' then (B:ℝ)/2 else 0 := by
  have hB : 0 < B := by omega
  simp_rw [md_prod B l l' _ hB]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [Tz B hB ((l:ℤ)+l'+1) _ (by rw [abs_of_pos (by positivity)]; positivity) (by rw [abs_of_pos (by positivity)]; omega),
    Tq B hB ((l:ℤ)-l'+1) ((l:ℤ)-l') (by rw [abs_le]; omega) ⟨(l:ℤ)-l', by ring⟩,
    Tq B hB ((l:ℤ)-l'-1) ((l:ℤ)-l') (by rw [abs_le]; omega) ⟨(l:ℤ)-l'-1, by ring⟩,
    Tq B hB ((l:ℤ)+l'+1+1) ((l:ℤ)+l'+1) (by rw [abs_le]; omega) ⟨(l:ℤ)+l'+1, by ring⟩,
    Tq B hB ((l:ℤ)+l'+1-1) ((l:ℤ)+l'+1) (by rw [abs_le]; omega) ⟨(l:ℤ)+l', by ring⟩]
  split_ifs with h
  · subst h; simp; ring
  · rw [Tz B hB ((l:ℤ)-l') _ (abs_pos.2 (by omega)) (by rw [abs_lt]; omega)]; ring

lemma md_adj (B l l' : ℕ) (hB : 0 < B) : ∑ n ∈ Finset.range B, md B l (n+B) * md B l' n = 0 := by
  have hB' : (B:ℝ) ≠ 0 := by positivity
  have h := Finset.sum_range_reflect (fun n => md B l (n+B) * md B l' n) B
  have h2 : ∑ n ∈ Finset.range B, md B l (B-1-n+B) * md B l' (B-1-n) = - ∑ n ∈ Finset.range B, md B l (n+B) * md B l' n := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    have c : ((B-1-n:ℕ):ℝ) = B-1-n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    unfold md
    rw [Nat.cast_add, Nat.cast_add, c]
    have e1 : Real.pi*((B:ℝ)-1-n+B+1/2)/(2*B) = Real.pi/2 + (Real.pi/2 - Real.pi*(n+1/2)/(2*B)) := by field_simp; ring
    have e2 : Real.pi*((B:ℝ)-1-n+1/2)/(2*B) = Real.pi/2 - Real.pi*(n+1/2)/(2*B) := by field_simp; ring
    have e3 : Real.pi*((n:ℝ)+B+1/2)/(2*B) = Real.pi*(n+1/2)/(2*B) + Real.pi/2 := by field_simp; ring
    have e4 : Real.pi/B*((B:ℝ)-1-n+B+1/2+B/2)*(l+1/2) = ((2*l+1:ℕ):ℝ)*(2*Real.pi) - Real.pi/B*((n:ℝ)+B+1/2+B/2)*(l+1/2) := by push_cast; field_simp; ring
    have e5 : Real.pi/B*((B:ℝ)-1-n+1/2+B/2)*(l'+1/2) = Real.pi - Real.pi/B*((n:ℝ)+1/2+B/2)*(l'+1/2) + ((l':ℕ):ℝ)*(2*Real.pi) := by field_simp; ring
    rw [e1, e2, e3, e4, e5, Real.cos_nat_mul_two_pi_sub, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, add_comm (Real.pi/2) (Real.pi/2 - _), Real.sin_add_pi_div_two, Real.cos_pi_div_two_sub]
    ring
  rw [h2] at h
  linarith

lemma sqrt_shift {X N' Yv g : ℝ} (hN : 0 ≤ N') (h : g = 0 ∨ (0 < N' ∧ X = N' * Yv)) :
    Real.sqrt X * (g / Real.sqrt N') = Real.sqrt Yv * g := by
  rcases h with h | ⟨h1, h2⟩
  · simp [h]
  · have := Real.sqrt_pos.2 h1
    rw [h2, Real.sqrt_mul hN]; field_simp

lemma main_bd {κ m r j B q0 : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hm : 0 ≤ m) (hmr : r^2 = κ^2 - m^2) (hj : 0 ≤ j) (hjκ : j ≤ κ)
    (hq : 0 ≤ q0) (hq2 : q0^2 = κ^2 - j^2) (hB : |j - m| ≤ B) :
    |-m/κ * q0 + r/κ * j| ≤ B * (1 + 2*κ/r) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hmκ : m ≤ κ := by nlinarith
  have hrκ : r ≤ κ := by nlinarith
  have h1 : |r - q0| * r ≤ B * (2*κ) := by
    calc |r - q0| * r ≤ |r - q0| * (r + q0) := by gcongr; linarith
      _ = |(j-m)*(j+m)| := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ r + q0), ← abs_mul]; congr 1
        linear_combination hmr - hq2
      _ = |j-m| * (j+m) := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ j + m)]
      _ ≤ B * (2*κ) := by gcongr; linarith
  have h2 : |r - q0| ≤ B * (2*κ) / r := by rwa [le_div_iff₀ hr]
  have e : -m/κ * q0 + r/κ * j = (r * (j - m) + m * (r - q0)) / κ := by field_simp; ring
  rw [e, abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
  calc |r * (j - m) + m * (r - q0)| ≤ |r * (j-m)| + |m * (r-q0)| := abs_add_le _ _
    _ = r * |j-m| + m * |r - q0| := by rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg hm]
    _ ≤ κ * B + κ * (B * (2*κ) / r) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
lemma pt_bd (k : ℕ) (j : ℕ) (g : ℕ → ℝ) (γ B m r : ℝ) (hB : 0 < B) (hγ : 0 ≤ γ) (hr : 0 < r) (hm : 0 ≤ m)
    (hmr : r^2 = ((k:ℝ)+1)^2 - m^2) (hj : j ≤ k+1) (hg : ∀ i, |g i| ≤ γ) (hg0 : g 0 = 0) (hgk : ∀ i, k+1 ≤ i → g i = 0)
    (hd : ∀ i, |g (i+1) - g i| ≤ γ*(2/B)) (hs : g j ≠ 0 → |(j:ℝ) - m| ≤ B) :
    ((k:ℝ)+1)^2 * NN k j * ((-m/((k:ℝ)+1)) * (g j / Real.sqrt (NN (k+1) j)) + (r/((k:ℝ)+1))/2 * (g (j+1) / Real.sqrt (NN (k+1) ((j+1:ℕ):ℤ)) - g (j-1) / Real.sqrt (NN (k+1) ((j-1:ℕ):ℤ))))^2
      ≤ 3 * (γ * (B*(1+2*((k:ℝ)+1)/r) + 4*((k:ℝ)+1)/B + 2))^2 := by
  set κ := (k:ℝ)+1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hrκ' : r ≤ κ := by
    have : r^2 ≤ κ^2 := by rw [hmr]; linarith [sq_nonneg m]
    exact (sq_le_sq₀ hr.le hκ0.le).1 this
  have hjκ : (j:ℝ) ≤ κ := by rw [hκ]; exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  set R := (2*(k:ℝ)+3)/(2*k+1) with hR
  have hR0 : 0 < R := by positivity
  have hR3 : R ≤ 3 := by rw [hR, div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  set X := κ^2 * NN k j with hX
  have hX0 : 0 ≤ X := by have := NN_nonneg k j; positivity
  have hrel : X = R * (κ+j)*(κ-j) * NN (k+1) j := by
    have := NN_rel k j
    rw [hX, hR]; push_cast at this
    field_simp
    linear_combination this
  have hpos : ∀ i : ℕ, i ≤ k+1 → 0 < NN (k+1) (i:ℤ) := fun i hi => NN_pos (k+1) i (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi)
  have e0 : Real.sqrt X * (g j / Real.sqrt (NN (k+1) j)) = Real.sqrt (R*((κ+j)*(κ-j))) * g j :=
    sqrt_shift (NN_nonneg _ _) (Or.inr ⟨hpos j hj, by rw [hrel]; ring⟩)
  have e1 : Real.sqrt X * (g (j+1) / Real.sqrt (NN (k+1) ((j+1:ℕ):ℤ))) = Real.sqrt (R*((κ+j)*(κ+j+1))) * g (j+1) := by
    apply sqrt_shift (NN_nonneg _ _)
    by_cases h : k+1 ≤ j+1
    · exact Or.inl (hgk _ h)
    · right
      refine ⟨hpos _ (by omega), ?_⟩
      have := NN_ratio (k+1) j
      push_cast at this ⊢
      rw [hrel]; rw [← hκ] at this
      linear_combination (-R*(κ+j)) * this
  have e2 : Real.sqrt X * (g (j-1) / Real.sqrt (NN (k+1) ((j-1:ℕ):ℤ))) = Real.sqrt (R*((κ-j)*(κ-j+1))) * g (j-1) := by
    apply sqrt_shift (NN_nonneg _ _)
    rcases j with _ | i
    · exact Or.inl hg0
    · right
      refine ⟨hpos _ (by omega), ?_⟩
      have := NN_ratio (k+1) i
      push_cast at this ⊢
      try simp only [Nat.add_sub_cancel]
      push_cast at hrel
      rw [hrel]; rw [← hκ] at this
      linear_combination (R*(κ-(i+1))) * this
  have y1 : 0 ≤ κ - j := by linarith
  set q0 := Real.sqrt ((κ+j)*(κ-j)) with hq0
  set q1 := Real.sqrt ((κ+j)*(κ+j+1)) with hq1
  set q2 := Real.sqrt ((κ-j)*(κ-j+1)) with hq2
  have b1 : κ+j ≤ q1 ∧ q1 ≤ κ+j+1 := ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
  have b2 : κ-j ≤ q2 ∧ q2 ≤ κ-j+1 := ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
  set S := (-m/κ * q0 + r/κ * j) * g j + (r/κ)/2 * ((κ+j)*(g (j+1) - g j) + (q1-(κ+j))*g (j+1) + (κ-j)*(g j - g (j-1)) - (q2-(κ-j))*g (j-1)) with hS
  have eq : X * ((-m/κ) * (g j / Real.sqrt (NN (k+1) j)) + (r/κ)/2 * (g (j+1) / Real.sqrt (NN (k+1) ((j+1:ℕ):ℤ)) - g (j-1) / Real.sqrt (NN (k+1) ((j-1:ℕ):ℤ))))^2 = R * S^2 := by
    rw [Real.sqrt_mul hR0.le] at e0 e1 e2
    have : Real.sqrt X * ((-m/κ) * (g j / Real.sqrt (NN (k+1) j)) + (r/κ)/2 * (g (j+1) / Real.sqrt (NN (k+1) ((j+1:ℕ):ℤ)) - g (j-1) / Real.sqrt (NN (k+1) ((j-1:ℕ):ℤ)))) = Real.sqrt R * S := by
      rw [hS]
      linear_combination (-m/κ) * e0 + (r/κ)/2 * e1 - (r/κ)/2 * e2
    have h2 := congrArg (fun x => x^2) this
    simp only [mul_pow, Real.sq_sqrt hX0, Real.sq_sqrt hR0.le] at h2
    exact h2
  rw [eq]
  have hrκ : r/κ ≤ 1 := (div_le_one hκ0).2 hrκ'
  have hrκ0 : 0 ≤ r/κ := by positivity
  have hd2 : |g j - g (j-1)| ≤ γ*(2/B) := by
    rcases j with _ | i
    · simp; positivity
    · exact hd i
  have f1 : |(-m/κ * q0 + r/κ * j) * g j| ≤ B*(1+2*κ/r) * γ := by
    by_cases h : g j = 0
    · rw [h]; simp; positivity
    · rw [abs_mul]
      have := main_bd hκ0 hr hm hmr hj0 hjκ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]; ring : q0^2 = κ^2 - j^2) (hs h)
      exact mul_le_mul this (hg j) (abs_nonneg _) (by positivity)
  have f2 : |(κ+j)*(g (j+1) - g j)| ≤ 2*κ*(γ*(2/B)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (hd j) (abs_nonneg _) (by positivity)
  have f3 : |(q1-(κ+j))*g (j+1)| ≤ 1*γ := by
    rw [abs_mul, abs_of_nonneg (by linarith [b1.1])]
    exact mul_le_mul (by linarith [b1.2]) (hg _) (abs_nonneg _) (by positivity)
  have f4 : |(κ-j)*(g j - g (j-1))| ≤ 2*κ*(γ*(2/B)) := by
    rw [abs_mul, abs_of_nonneg y1]
    exact mul_le_mul (by linarith) hd2 (abs_nonneg _) (by positivity)
  have f5 : |(q2-(κ-j))*g (j-1)| ≤ 1*γ := by
    rw [abs_mul, abs_of_nonneg (by linarith [b2.1])]
    exact mul_le_mul (by linarith [b2.2]) (hg _) (abs_nonneg _) (by positivity)
  have f6 : |(κ+j)*(g (j+1) - g j) + (q1-(κ+j))*g (j+1) + (κ-j)*(g j - g (j-1)) - (q2-(κ-j))*g (j-1)| ≤ 2*(2*κ*(γ*(2/B))) + 2*γ := by
    rw [abs_le] at *
    constructor <;> linarith [f2.1, f2.2, f3.1, f3.2, f4.1, f4.2, f5.1, f5.2]
  have hSb : |S| ≤ γ * (B*(1+2*κ/r) + 4*κ/B + 2) := by
    calc |S| ≤ _ := abs_add_le _ _
      _ ≤ B*(1+2*κ/r) * γ + 1/2 * (2*(2*κ*(γ*(2/B))) + 2*γ) := by
        refine add_le_add f1 ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith) f6 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
        have : γ * (B*(1+2*κ/r) + 4*κ/B + 2) - (B*(1+2*κ/r) * γ + 1/2 * (2*(2*κ*(γ*(2/B))) + 2*γ)) = γ := by field_simp; ring
        linarith
  have hS2 : S^2 ≤ (γ * (B*(1+2*κ/r) + 4*κ/B + 2))^2 := by
    rw [← sq_abs S]; exact pow_le_pow_left₀ (abs_nonneg _) hSb 2
  exact mul_le_mul hR3 hS2 (sq_nonneg _) (by norm_num)

lemma supp_sum (a B M : ℕ) (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (h0 : ∀ j, ¬ (a ≤ j ∧ j < a+(2*B+2)) → f j = 0) (h1 : ∀ j ∈ Finset.range M, f j ≤ C) :
    ∑ j ∈ Finset.range M, f j ≤ (2*B+2)*C := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => a ≤ j ∧ j < a+(2*B+2)), Finset.sum_eq_zero (s := Finset.filter (fun j => ¬ (a ≤ j ∧ j < a+(2*B+2))) _) (fun j hj => h0 j (Finset.mem_filter.1 hj).2), add_zero]
  have h2 := Finset.sum_le_card_nsmul ((Finset.range M).filter (fun j => a ≤ j ∧ j < a+(2*B+2))) f C (fun j hj => h1 j (Finset.mem_filter.1 hj).1)
  refine h2.trans ?_
  rw [nsmul_eq_mul]
  have h3 : ((Finset.range M).filter (fun j => a ≤ j ∧ j < a+(2*B+2))).card ≤ 2*B+2 := by
    refine (Finset.card_le_card (t := Finset.Ico a (a+(2*B+2))) fun j hj => ?_).trans (by simp)
    exact Finset.mem_Ico.2 (Finset.mem_filter.1 hj).2
  have h4 : (((Finset.range M).filter (fun j => a ≤ j ∧ j < a+(2*B+2))).card:ℝ) ≤ 2*B+2 := by exact_mod_cast h3
  gcongr

set_option maxHeartbeats 2000000 in
lemma packet (k a B : ℕ) (hB : 1 ≤ B) (hB1 : B^2 ≤ k+1) (hB2 : k+1 ≤ 4*B^2) (haB : a+2*B ≤ k) (g : ℕ → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) (hγ2 : γ^2 = 2/B)
    (hg : ∀ i, |g i| ≤ γ) (hs : ∀ i, ¬ (a < i ∧ i ≤ a+2*B) → g i = 0) (hd : ∀ i, |g (i+1) - g i| ≤ γ*(2/B))
    (r q : ℝ) (hr : 0 < r) (hmr : r^2 = ((k:ℝ)+1)^2 - ((a:ℝ)+B)^2) (hq : 0 < q) (hq4 : q^4 = (k:ℝ)+1) (ω δ : ℝ) :
    ∫ y : Sphere 2, |value (TT (k+1) (k+1) ω δ (fun j => g j / Real.sqrt (NN (k+1) j))) y| ∂(surface 2) ≤ 2653 * (((k:ℝ)+1)/r) / q := by
  set κ := (k:ℝ)+1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0:ℝ) < B := by linarith
  set h := (fun j : ℕ => g j / Real.sqrt (NN (k+1) j)) with hh
  set F := TT (k+1) (k+1) ω δ h with hF
  set u := κ/r with hu
  have hrκ : r ≤ κ := by nlinarith [sq_nonneg ((a:ℝ)+B)]
  have hu1 : 1 ≤ u := by rw [hu, one_le_div hr]; exact hrκ
  set v := nv (r/κ) ω (-((a:ℝ)+B)/κ) with hv
  have hv1 : ∑ i, v i * v i = 1 := by
    rw [Fin.sum_univ_three]
    have n0 : v 0 = r/κ*Real.cos ω := rfl
    have n1 : v 1 = r/κ*Real.sin ω := rfl
    have n2 : v 2 = -((a:ℝ)+B)/κ := rfl
    rw [n0, n1, n2]
    have := Real.sin_sq_add_cos_sq ω
    field_simp
    linear_combination r^2 * this + hmr
  have hFh : Harmonic (k+1) F := TT_harm _ _ _ _ _
  have hpos : ∀ i : ℕ, i ≤ k+1 → 0 < NN (k+1) (i:ℤ) := fun i hi => NN_pos (k+1) i (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi)
  have hF1 : sI (F*F) ≤ 8 := by
    refine (TT_norm _ _ _ _ _).trans ?_
    refine (supp_sum a B _ _ (2/B) (by positivity) (fun j hj => ?_) (fun j hj => ?_)).trans ?_
    · simp only [hh]; rw [hs j (by omega)]; simp
    · simp only [hh]
      have h1 := hpos j (by have := Finset.mem_range.1 hj; omega)
      rw [div_pow, Real.sq_sqrt h1.le, div_mul_cancel₀ _ h1.ne', ← hγ2, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg j) 2
    · rw [← mul_div_assoc, div_le_iff₀ hB0]; linarith
  have hg0 : g 0 = 0 := hs 0 (by omega)
  have hD : sI (pd v F * pd v F) ≤ 10584 * κ * u^2 := by
    rw [hF, hv, pd_TT k (k+1) ω δ (r/κ) (-((a:ℝ)+B)/κ) h (by simp [hh, hg0]) (by simp only [hh]; rw [hs _ (by omega)]; simp) (by simp only [hh]; rw [hs _ (by omega)]; simp)]
    set H := (fun j => -((a:ℝ)+B)/κ * h j + r/κ/2 * (h (j+1) - h (j-1))) with hH
    have e : MvPolynomial.C ((k:ℝ)+1) * TT k (k+1) ω δ H * (MvPolynomial.C ((k:ℝ)+1) * TT k (k+1) ω δ H) = MvPolynomial.C (κ^2) * (TT k (k+1) ω δ H * TT k (k+1) ω δ H) := by
      rw [sq, MvPolynomial.C_mul]; ring
    rw [e, sI_C]
    have h1 := mul_le_mul_of_nonneg_left (TT_norm k (k+1) ω δ H) (sq_nonneg κ)
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine (supp_sum a B _ _ (3 * (γ * (B*(1+2*κ/r) + 4*κ/B + 2))^2) (by positivity) (fun j hj => ?_) (fun j hj => ?_)).trans ?_
    · have : H j = 0 := by
        simp only [hH, hh]
        rw [hs j (by omega), hs (j+1) (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; simp [hg0]
        · rw [hs (j-1) (by omega)]; simp
      rw [this]; simp
    · have := pt_bd k j g γ B ((a:ℝ)+B) r hB0 hγ hr (by positivity) hmr (by have := Finset.mem_range.1 hj; omega) hg hg0 (fun i hi => hs i (by omega)) hd (fun hne => by
        have h2 : a < j ∧ j ≤ a+2*B := by by_contra h3; exact hne (hs j h3)
        have h3 : (a:ℝ) < j := by exact_mod_cast h2.1
        have h4 : (j:ℝ) ≤ a+2*B := by exact_mod_cast h2.2
        rw [abs_le]; constructor <;> linarith)
      calc _ = κ^2 * NN k j * (H j)^2 := by ring
        _ ≤ _ := this
    · have hk4 : κ ≤ 4*B^2 := by rw [hκ]; exact_mod_cast hB2
      have hk1 : (B:ℝ)^2 ≤ κ := by rw [hκ]; exact_mod_cast hB1
      have t1 : 4*κ/B ≤ 16*B := by rw [div_le_iff₀ hB0]; nlinarith
      have t2 : B*(1+2*κ/r) + 4*κ/B + 2 ≤ 21*(B*u) := by
        have : B*(1+2*κ/r) = B + 2*(B*u) := by rw [hu]; ring
        have : (B:ℝ) ≤ B*u := le_mul_of_one_le_right hB0.le hu1
        linarith
      have t3 : (B*(1+2*κ/r) + 4*κ/B + 2)^2 ≤ (21*(B*u))^2 := pow_le_pow_left₀ (by positivity) t2 2
      rw [mul_pow, hγ2]
      calc (2*(B:ℝ)+2)*(3*(2/B*(B*(1+2*κ/r) + 4*κ/B + 2)^2)) ≤ (4*B)*(3*(2/B*(21*(B*u))^2)) := by gcongr; linarith
        _ = 10584 * B^2 * u^2 := by field_simp; ring
        _ ≤ _ := by gcongr
  have hQ := quad k F hFh v hv1
  have hQ2 : κ * sI ((dot v)^2 * (F*F)) ≤ 5296*u^2 := by
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have t1 : 2/(2*(k:ℝ)+3) * sI (pd v F * pd v F) ≤ 10584*u^2 := by
      calc _ ≤ 2/(2*(k:ℝ)+3) * (10584 * κ * u^2) := by gcongr
        _ = (2*κ/(2*(k:ℝ)+3)) * (10584*u^2) := by ring
        _ ≤ 1 * (10584*u^2) := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    have t2 : 0 ≤ sI ((dot v)^2 * (F*F)) := by
      have := sI_sq_nonneg (dot v * F)
      rwa [show dot v * F * (dot v * F) = (dot v)^2 * (F*F) by ring] at this
    have : (2*(k:ℝ)+5) = 2*κ + 3 := by rw [hκ]; ring
    rw [this] at hQ
    nlinarith
  have hw : ∀ y : Sphere 2, (0:ℝ) < 1+κ*(value (dot v) y)^2 := fun y => by positivity
  have hcd := value_cont (dot v)
  have hcF := value_cont F
  have hc1 : Continuous fun y : Sphere 2 => 1/(1+κ*(value (dot v) y)^2) := continuous_const.div (by fun_prop) fun y => (hw y).ne'
  set lam := q*u with hlam
  have hl0 : 0 < lam := by positivity
  have hle : ∫ y : Sphere 2, |value F y| ∂(surface 2) ≤ ∫ y : Sphere 2, (lam/2 * (1/(1+κ*(value (dot v) y)^2)) + (1/(2*lam)) * (value (F*F) y + κ * value ((dot v)^2*(F*F)) y)) ∂(surface 2) := by
    refine MeasureTheory.integral_mono (cont_int _ hcF.abs) (cont_int _ ((hc1.const_mul _).add (((value_cont _).add ((value_cont _).const_mul _)).const_mul _))) fun y => ?_
    have e : value (F*F) y + κ * value ((dot v)^2*(F*F)) y = (1+κ*(value (dot v) y)^2) * |value F y|^2 := by
      rw [sq_abs]; simp only [value, map_mul, map_pow]; ring
    simp only
    rw [e]
    have hw' := hw y
    set w := 1+κ*(value (dot v) y)^2
    set x := |value F y|
    have : lam/2 * (1/w) + (1/(2*lam)) * (w * x^2) - x = (lam - w*x)^2/(2*lam*w) := by field_simp; ring
    have : 0 ≤ (lam - w*x)^2/(2*lam*w) := by positivity
    linarith
  have hcA := value_cont (F*F)
  have hcB := value_cont ((dot v)^2*(F*F))
  have i1 : MeasureTheory.Integrable (fun y => lam/2 * (1/(1+κ*(value (dot v) y)^2))) (surface 2) := cont_int _ (hc1.const_mul _)
  have i2 : MeasureTheory.Integrable (fun y => (1/(2*lam)) * (value (F*F) y + κ * value ((dot v)^2*(F*F)) y)) (surface 2) := cont_int _ (by fun_prop)
  have i3 : MeasureTheory.Integrable (fun y => κ * value ((dot v)^2*(F*F)) y) (surface 2) := cont_int _ (by fun_prop)
  rw [MeasureTheory.integral_add i1 i2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_add (cont_int _ hcA) i3, MeasureTheory.integral_const_mul] at hle
  have hb := band v hv1 κ hκ0
  have hsq : Real.sqrt κ = q^2 := by rw [← hq4, show q^4 = (q^2)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq] at hb
  have hsum : ∫ y : Sphere 2, value (F*F) y ∂(surface 2) + κ * ∫ y : Sphere 2, value ((dot v)^2*(F*F)) y ∂(surface 2) ≤ 5304*u^2 := by
    have : 1 ≤ u^2 := one_le_pow₀ hu1
    change sI (F*F) + κ * sI ((dot v)^2*(F*F)) ≤ _
    linarith
  calc _ ≤ _ := hle
    _ ≤ lam/2 * (2/q^2) + (1/(2*lam)) * (5304*u^2) := by gcongr
    _ = _ := by rw [hlam]; field_simp; ring

noncomputable def PK (σ : Bool) (k : ℕ) (c : ℕ → ℝ) : Poly 2 :=
  ∑ j ∈ Finset.range (k+1+1), MvPolynomial.C (c j * (Real.sqrt 2 / Real.sqrt (NN (k+1) j))) * (if σ then GU (k+1) j else GV (k+1) j)

lemma PK_harm (σ k c) : Harmonic (k+1) (PK σ k c) := harm_sum _ _ fun j _ => harm_C _ (by
  split_ifs
  · exact (G_harm _ _).1
  · exact (G_harm _ _).2)

lemma PK_orth (σ σ' : Bool) (k : ℕ) (c c' : ℕ → ℝ) (h0 : c 0 = 0) :
    sI (PK σ k c * PK σ' k c') = if σ = σ' then ∑ j ∈ Finset.range (k+1+1), c j * c' j else 0 := by
  have hsw : ∀ (a b : ℝ) (p q : Poly 2), MvPolynomial.C a * p * (MvPolynomial.C b * q) = MvPolynomial.C (a*b) * (p*q) := by
    intros; rw [MvPolynomial.C_mul]; ring
  have hVU : ∀ a b, sI (GV (k+1) a * GU (k+1) b) = 0 := fun a b => by rw [mul_comm]; exact (gram _ b a).2.2
  unfold PK
  rw [Finset.sum_mul, sI_sum]
  by_cases hσ : σ = σ'
  · subst hσ
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, sI_sum, Finset.sum_eq_single j]
    · rw [hsw, sI_C]
      by_cases hj0 : j = 0
      · subst hj0; rw [h0]; simp
      · have hN : 0 < NN (k+1) (j:ℤ) := NN_pos (k+1) j (by rw [abs_of_nonneg (by positivity)]; have := Finset.mem_range.1 hj; push_cast; omega)
        have hs := Real.sqrt_pos.2 hN
        have e1 : Real.sqrt (NN (k+1) (j:ℤ))^2 = NN (k+1) (j:ℤ) := Real.sq_sqrt hN.le
        have e2 : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
        have e3 : sI ((if σ = true then GU (k+1) j else GV (k+1) j) * (if σ = true then GU (k+1) j else GV (k+1) j)) = 1/2 * NN (k+1) j := by
          split_ifs
          · rw [(gram _ _ _).1, dl_self, dl_ne (by omega)]; ring
          · rw [(gram _ _ _).2.1, dl_self, dl_ne (by omega)]; ring
        rw [e3]
        have : c j * (Real.sqrt 2 / Real.sqrt (NN (k+1) (j:ℤ))) * (c' j * (Real.sqrt 2 / Real.sqrt (NN (k+1) (j:ℤ)))) = c j * c' j * (Real.sqrt 2^2 / Real.sqrt (NN (k+1) (j:ℤ))^2) := by ring
        rw [this, e1, e2]; field_simp
    · intro i _ hij
      rw [hsw, sI_C]
      have : sI ((if σ = true then GU (k+1) j else GV (k+1) j) * (if σ = true then GU (k+1) i else GV (k+1) i)) = 0 := by
        by_cases hj0 : j = 0 ∧ i = 0
        · omega
        · split_ifs
          · rw [(gram _ _ _).1, dl_ne (by omega), dl_ne (by omega)]; ring
          · rw [(gram _ _ _).2.1, dl_ne (by omega), dl_ne (by omega)]; ring
      rw [this, mul_zero]
    · intro h; exact absurd hj h
  · rw [if_neg hσ]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.mul_sum, sI_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hsw, sI_C]
    have : sI ((if σ = true then GU (k+1) j else GV (k+1) j) * (if σ' = true then GU (k+1) i else GV (k+1) i)) = 0 := by
      cases σ <;> cases σ' <;> simp at hσ ⊢
      · exact hVU _ _
      · exact (gram _ _ _).2.2
    rw [this, mul_zero]

noncomputable def gw (B a j : ℕ) : ℝ := if a < j ∧ j ≤ a+2*B then Real.sqrt (2/B) * Real.sin (Real.pi*((j:ℝ)-1-a+1/2)/(2*B)) else 0
noncomputable def mc (B a l j : ℕ) : ℝ := if a < j ∧ j ≤ a+2*B then Real.sqrt (2/B) * md B l (j-1-a) else 0

lemma mc_eq (B a l j : ℕ) : mc B a l j = gw B a j * Real.cos (Real.pi/B*(l+1/2) * j + Real.pi/B*(l+1/2)*(-1-a+1/2+B/2)) := by
  unfold mc gw md
  split_ifs with h
  · have : ((j-1-a:ℕ):ℝ) = (j:ℝ)-1-a := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have e : Real.pi/B*((j:ℝ)-1-a+1/2+B/2)*(l+1/2) = Real.pi/B*(l+1/2) * j + Real.pi/B*(l+1/2)*(-1-a+1/2+B/2) := by ring
    rw [this, e]; ring
  · simp

lemma PK_split (k : ℕ) (g : ℕ → ℝ) (ω δ : ℝ) :
    PK true k (fun j => g j * Real.cos (ω*j+δ)) = MvPolynomial.C (Real.sqrt 2/2) * (TT (k+1) (k+1) ω δ (fun j => g j / Real.sqrt (NN (k+1) j)) + TT (k+1) (k+1) (-ω) (-δ) (fun j => g j / Real.sqrt (NN (k+1) j))) ∧
    PK false k (fun j => g j * Real.cos (ω*j+δ)) = MvPolynomial.C (Real.sqrt 2/2) * (TT (k+1) (k+1) ω (Real.pi/2+δ) (fun j => g j / Real.sqrt (NN (k+1) j)) + TT (k+1) (k+1) (-ω) (Real.pi/2-δ) (fun j => g j / Real.sqrt (NN (k+1) j))) := by
  have h2 : ∀ p : Poly 2, p = MvPolynomial.C (1/2) * (p + p) := by
    intro p
    have : (MvPolynomial.C (1/2) * 2 : Poly 2) = 1 := by
      rw [show (2:Poly 2) = MvPolynomial.C 2 from (map_ofNat _ 2).symm, ← MvPolynomial.C_mul]; norm_num
    linear_combination (-p) * this
  constructor
  · unfold PK TT
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a1 : -ω*((j:ℤ):ℝ)+(-δ) = -(ω*j+δ) := by push_cast; ring
    unfold ZZ
    rw [a1, Real.cos_neg, Real.sin_neg, if_pos rfl]
    conv_lhs => rw [h2 (GU (k+1) j)]
    rw [show Real.sqrt 2/2 = Real.sqrt 2 * (1/2) by ring, show ∀ x y : ℝ, x / y = x * y⁻¹ from fun x y => div_eq_mul_inv x y]
    simp only [div_eq_mul_inv, MvPolynomial.C_mul, MvPolynomial.C_neg, Int.cast_natCast]
    ring
  · unfold PK TT
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a1 : -ω*((j:ℤ):ℝ)+(Real.pi/2-δ) = Real.pi/2 - (ω*j+δ) := by push_cast; ring
    have a2 : ω*((j:ℤ):ℝ)+(Real.pi/2+δ) = (ω*j+δ) + Real.pi/2 := by push_cast; ring
    unfold ZZ
    rw [a1, a2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, if_neg (by simp)]
    conv_lhs => rw [h2 (GV (k+1) j)]
    rw [show Real.sqrt 2/2 = Real.sqrt 2 * (1/2) by ring]
    simp only [div_eq_mul_inv, MvPolynomial.C_mul, MvPolynomial.C_neg]
    ring

lemma gw_bd (B a : ℕ) (hB : 1 ≤ B) : (∀ i, |gw B a i| ≤ Real.sqrt (2/B)) ∧ (∀ i, |gw B a (i+1) - gw B a i| ≤ Real.sqrt (2/B)*(2/B)) := by
  have hBr : (0:ℝ) < B := by positivity
  have hγ := Real.sqrt_nonneg (2/(B:ℝ))
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have small : ∀ x : ℝ, |x| ≤ Real.pi/(2*B) → |Real.sin x| ≤ 2/B := by
    intro x hx
    refine Real.abs_sin_le_abs.trans (hx.trans ?_)
    rw [div_le_div_iff₀ (by positivity) hBr]; nlinarith
  constructor
  · intro i; unfold gw; split_ifs
    · rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_of_le_one_right hγ (Real.abs_sin_le_one _)
    · simpa using hγ
  · intro i
    unfold gw
    split_ifs with h1 h2 h2
    · rw [← mul_sub, abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ
      refine (Real.abs_sin_sub_sin_le _ _).trans ?_
      have : Real.pi*(((i+1:ℕ):ℝ)-1-a+1/2)/(2*B) - Real.pi*((i:ℝ)-1-a+1/2)/(2*B) = Real.pi/(2*B) := by push_cast; field_simp; ring
      rw [this, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hBr]; nlinarith
    · have : i = a := by omega
      subst this
      rw [sub_zero, abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left (small _ ?_) hγ
      have : Real.pi*(((i+1:ℕ):ℝ)-1-i+1/2)/(2*B) = Real.pi/(2*B) * (1/2) := by push_cast; field_simp; ring
      rw [this, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    · have : i = a+2*B := by omega
      subst this
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ
      have : Real.pi*(((a+2*B:ℕ):ℝ)-1-a+1/2)/(2*B) = Real.pi - Real.pi/(2*B) * (1/2) := by push_cast; field_simp; ring
      rw [this, Real.sin_pi_sub]
      apply small
      rw [abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    · simp; positivity

lemma hn_add (p q : Poly 2) : harmonicNorm (p+q) 1 ≤ harmonicNorm p 1 + harmonicNorm q 1 := by
  rw [hn1, hn1, hn1, ← MeasureTheory.integral_add (cont_int _ (value_cont p).abs) (cont_int _ (value_cont q).abs)]
  refine MeasureTheory.integral_mono (cont_int _ (value_cont _).abs) (cont_int _ ((value_cont p).abs.add (value_cont q).abs)) fun y => ?_
  simp only [value, map_add]; exact abs_add_le _ _
lemma hn_C (c : ℝ) (p : Poly 2) : harmonicNorm (MvPolynomial.C c * p) 1 = |c| * harmonicNorm p 1 := by
  rw [hn1, hn1, ← MeasureTheory.integral_const_mul]
  simp only [value, map_mul, MvPolynomial.eval_C, abs_mul]

lemma PK_norm (σ : Bool) (k a B l : ℕ) (hB : 1 ≤ B) (hB1 : B^2 ≤ k+1) (hB2 : k+1 ≤ 4*B^2) (haB : a+2*B ≤ k)
    (r q : ℝ) (hr : 0 < r) (hmr : r^2 = ((k:ℝ)+1)^2 - ((a:ℝ)+B)^2) (hq : 0 < q) (hq4 : q^4 = (k:ℝ)+1) :
    harmonicNorm (PK σ k (mc B a l)) 1 ≤ 3980 * (((k:ℝ)+1)/r) / q := by
  have hBr : (0:ℝ) < B := by positivity
  have hp := fun ω δ => packet k a B hB hB1 hB2 haB (gw B a) (Real.sqrt (2/B)) (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)) (gw_bd B a hB).1
    (fun i hi => by unfold gw; rw [if_neg hi]) (gw_bd B a hB).2 r q hr hmr hq hq4 ω δ
  have hs2 : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hX : 0 ≤ (((k:ℝ)+1)/r) / q := by positivity
  have fin : ∀ p1 p2 : Poly 2, harmonicNorm p1 1 ≤ 2653 * (((k:ℝ)+1)/r) / q → harmonicNorm p2 1 ≤ 2653 * (((k:ℝ)+1)/r) / q →
      harmonicNorm (MvPolynomial.C (Real.sqrt 2/2) * (p1+p2)) 1 ≤ 3980 * (((k:ℝ)+1)/r) / q := by
    intro p1 p2 h1 h2
    rw [hn_C, abs_of_nonneg (by positivity)]
    have h3 := hn_add p1 p2
    rw [mul_div_assoc] at h1 h2 ⊢
    calc _ ≤ (3/2)/2 * (2653 * ((((k:ℝ)+1)/r) / q) + 2653 * ((((k:ℝ)+1)/r) / q)) := by
          exact mul_le_mul (by linarith) (h3.trans (add_le_add h1 h2)) ENNReal.toReal_nonneg (by norm_num)
      _ ≤ _ := by linarith
  have e : mc B a l = fun j => gw B a j * Real.cos (Real.pi/B*(l+1/2) * j + Real.pi/B*(l+1/2)*(-1-a+1/2+B/2)) := funext fun j => mc_eq B a l j
  rw [e]
  cases σ
  · rw [(PK_split k (gw B a) _ _).2]
    exact fin _ _ (by rw [hn1]; exact hp _ _) (by rw [hn1]; exact hp _ _)
  · rw [(PK_split k (gw B a) _ _).1]
    exact fin _ _ (by rw [hn1]; exact hp _ _) (by rw [hn1]; exact hp _ _)

lemma window (M s Ln : ℕ) (f : ℕ → ℝ) (hM : s + Ln ≤ M) (h0 : ∀ j, ¬ (s ≤ j ∧ j < s+Ln) → f j = 0) :
    ∑ j ∈ Finset.range M, f j = ∑ n ∈ Finset.range Ln, f (s+n) := by
  have h1 : ∑ j ∈ Finset.Ico s (s+Ln), f j = ∑ j ∈ Finset.range M, f j := by
    apply Finset.sum_subset
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j _ hj; exact h0 j (fun h => hj (Finset.mem_Ico.2 h))
  rw [← h1, Finset.sum_Ico_eq_sum_range]; simp

lemma mc_adj (B l l' h k : ℕ) (hB : 1 ≤ B) (hk : (h+1)*B+2*B ≤ k) :
    ∑ j ∈ Finset.range (k+1+1), mc B (h*B) l j * mc B ((h+1)*B) l' j = 0 := by
  have e0 : (h+1)*B = h*B+B := by ring
  rw [window _ ((h+1)*B+1) B _ (by omega)]
  · have : ∀ n ∈ Finset.range B, mc B (h*B) l ((h+1)*B+1+n) * mc B ((h+1)*B) l' ((h+1)*B+1+n) = (Real.sqrt (2/B))^2 * (md B l (n+B) * md B l' n) := by
      intro n hn
      have hn' := Finset.mem_range.1 hn
      unfold mc
      rw [if_pos (by omega), if_pos (by omega), show (h+1)*B+1+n-1-h*B = n+B by omega, show (h+1)*B+1+n-1-(h+1)*B = n by omega]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, md_adj B l l' (by omega), mul_zero]
  · intro j hj
    unfold mc
    by_cases h1 : h*B < j ∧ j ≤ h*B+2*B
    · rw [if_neg (by omega : ¬ ((h+1)*B < j ∧ j ≤ (h+1)*B+2*B)), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma mc_far (B l l' h h' k : ℕ) (hh : h+2 ≤ h') :
    ∑ j ∈ Finset.range (k+1+1), mc B (h*B) l j * mc B (h'*B) l' j = 0 := by
  have e0 : h*B+2*B ≤ h'*B := by calc h*B+2*B = (h+2)*B := by ring
                                    _ ≤ _ := Nat.mul_le_mul_right _ hh
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold mc
  by_cases h1 : h*B < j ∧ j ≤ h*B+2*B
  · rw [if_neg (by omega : ¬ (h'*B < j ∧ j ≤ h'*B+2*B)), mul_zero]
  · rw [if_neg h1, zero_mul]

lemma mc_orth (B l l' h h' k : ℕ) (hB : 1 ≤ B) (hl : l < B) (hl' : l' < B) (hk : h*B+2*B ≤ k) (hk' : h'*B+2*B ≤ k) :
    ∑ j ∈ Finset.range (k+1+1), mc B (h*B) l j * mc B (h'*B) l' j = if h = h' ∧ l = l' then 1 else 0 := by
  have sw : ∀ (a b l l' : ℕ), ∑ j ∈ Finset.range (k+1+1), mc B a l j * mc B b l' j = ∑ j ∈ Finset.range (k+1+1), mc B b l' j * mc B a l j := fun a b l l' => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rcases lt_trichotomy h h' with hh | hh | hh
  · rw [if_neg (by omega)]
    by_cases h1 : h' = h+1
    · subst h1; exact mc_adj B l l' h k hB hk'
    · exact mc_far B l l' h h' k (by omega)
  · subst hh
    rw [window _ (h*B+1) (2*B) _ (by omega)]
    · have : ∀ n ∈ Finset.range (2*B), mc B (h*B) l (h*B+1+n) * mc B (h*B) l' (h*B+1+n) = (Real.sqrt (2/B))^2 * (md B l n * md B l' n) := by
        intro n hn
        have hn' := Finset.mem_range.1 hn
        unfold mc
        rw [if_pos (by omega), if_pos (by omega), show h*B+1+n-1-h*B = n by omega]; ring
      have hBr : (0:ℝ) < B := by positivity
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, md_same B l l' hl hl', Real.sq_sqrt (by positivity)]
      by_cases h2 : l = l'
      · rw [if_pos h2, if_pos ⟨rfl, h2⟩]; field_simp
      · rw [if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
    · intro j hj
      unfold mc
      rw [if_neg (by omega), zero_mul]
  · rw [if_neg (by omega), sw]
    by_cases h1 : h = h'+1
    · subst h1; exact mc_adj B l' l h' k hB hk
    · exact mc_far B l' l h' h k (by omega)

lemma sum_inv_sqrt (H : ℕ) : ∑ h ∈ Finset.range H, 1/Real.sqrt ((H:ℝ)-h) ≤ 2*Real.sqrt H := by
  have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1/Real.sqrt ((i:ℝ)+1) ≤ 2*Real.sqrt n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have a1 : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
      have a2 : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
      have a3 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
      have a4 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ))
      have a0 := Real.sqrt_nonneg (n:ℝ)
      have : 1/Real.sqrt ((n:ℝ)+1) ≤ 2*(Real.sqrt ((n:ℝ)+1) - Real.sqrt n) := by
        rw [div_le_iff₀ a1]; nlinarith
      linarith
  rw [← Finset.sum_range_reflect] at *
  refine le_trans (le_of_eq ?_) (h1 H)
  refine Finset.sum_congr rfl fun h hh => ?_
  have := Finset.mem_range.1 hh
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  congr 2; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma level_succ (k : ℕ) (q : ℝ) (hq : 0 < q) (hq4 : q^4 = (k:ℝ)+1) :
    ∃ b : Fin (2*(k+1)+1) → Poly 2, (∀ i, Harmonic (k+1) (b i)) ∧ Prove2MeSteinerbergerSmallAverageNorm.Orthonormal b ∧
      (∀ p, Harmonic (k+1) p → p ∈ Submodule.span ℝ (Set.range b)) ∧ ∑ i, harmonicNorm (b i) 1 ≤ 15925*q^3 := by
  have hq1 : 1 ≤ q := by
    by_contra h; push Not at h
    have : q^4 < 1 := pow_lt_one₀ hq.le h (by norm_num)
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  set B := Nat.sqrt (k+1) with hBdef
  have hB1 : B^2 ≤ k+1 := Nat.sqrt_le' _
  have hB : 1 ≤ B := Nat.sqrt_pos.2 (by omega)
  have hB3 : k+1 < (B+1)^2 := Nat.lt_succ_sqrt' _
  have hB2 : k+1 ≤ 4*B^2 := by nlinarith
  have hBr : (0:ℝ) < B := by positivity
  set Hn := k/B - 1 with hHn
  have hdiv : k/B*B ≤ k := Nat.div_mul_le_self k B
  have hdiv2 : k < k/B*B + B := by
    have := Nat.lt_div_mul_add (a := k) (b := B) (by omega)
    linarith
  have hh : ∀ h : ℕ, h < Hn → h*B+2*B ≤ k := by
    intro h hlt
    have : (h+2)*B ≤ k/B*B := Nat.mul_le_mul_right _ (by omega)
    linarith
  let v : Fin Hn × Fin B × Bool → Poly 2 := fun x => PK x.2.2 k (mc B (x.1*B) x.2.1)
  have hm0 : ∀ a l, mc B a l 0 = 0 := fun a l => by unfold mc; rw [if_neg (by omega)]
  have hv : ∀ x, Harmonic (k+1) (v x) := fun x => PK_harm _ _ _
  have hvv : ∀ x y, scalar (v x) (v y) = if x = y then 1 else 0 := by
    rintro ⟨h, l, σ⟩ ⟨h', l', σ'⟩
    rw [scalar_eq]
    simp only [v]
    rw [PK_orth _ _ _ _ _ (hm0 _ _), mc_orth B l l' h h' k hB l.2 l'.2 (hh _ h.2) (hh _ h'.2)]
    simp only [Prod.mk.injEq, Fin.ext_iff]
    by_cases c1 : σ = σ' <;> by_cases c2 : (h:ℕ) = h' <;> by_cases c3 : (l:ℕ) = l' <;> simp [c1, c2, c3]
  have hon : Prove2MeSteinerbergerSmallAverageNorm.Orthonormal v :=
    ⟨fun x => by rw [hvv, if_pos rfl], fun x y hxy => by rw [hvv, if_neg hxy]⟩
  obtain ⟨b, b1, b2, b3, b4⟩ := ext_onb (k+1) v hv hon
  refine ⟨b, b1, b2, b3, b4.trans ?_⟩
  have hsB := Real.sqrt_pos.2 hBr
  have each : ∀ x : Fin Hn × Fin B × Bool, harmonicNorm (v x) 1 ≤ 3980 * q / Real.sqrt B * (1/Real.sqrt ((Hn:ℝ)-(x.1:ℕ))) := by
    rintro ⟨h, l, σ⟩
    have h1 : (h:ℕ) < Hn := h.2
    have h2 : (0:ℝ) < (Hn:ℝ)-(h:ℕ) := by
      have : ((h:ℕ):ℝ) < Hn := by exact_mod_cast h1
      linarith
    have h3 : ((Hn:ℝ)+1)*B ≤ k := by
      have : (Hn+1)*B ≤ k/B*B := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast this.trans hdiv
    set m := ((h:ℕ):ℝ)*B+B with hm
    have h4 : ((Hn:ℝ)-(h:ℕ))*B ≤ (k:ℝ)+1 - m := by rw [hm]; linarith
    have hm1 : 0 ≤ m := by positivity
    have h5 : ((k:ℝ)+1) * (((Hn:ℝ)-(h:ℕ))*B) ≤ ((k:ℝ)+1)^2 - m^2 := by
      calc ((k:ℝ)+1) * (((Hn:ℝ)-(h:ℕ))*B) ≤ ((k:ℝ)+1) * ((k:ℝ)+1 - m) := by gcongr
        _ ≤ ((k:ℝ)+1+m) * ((k:ℝ)+1 - m) := by
          have : 0 ≤ (k:ℝ)+1-m := le_trans (by positivity) h4
          exact mul_le_mul_of_nonneg_right (by linarith) this
        _ = _ := by ring
    have h6 : 0 < ((k:ℝ)+1)^2 - m^2 := lt_of_lt_of_le (by positivity) h5
    set r := Real.sqrt (((k:ℝ)+1)^2 - m^2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h6
    have h7 := PK_norm σ k ((h:ℕ)*B) B l hB hB1 hB2 (hh _ h1) r q hr0 (by rw [hr, Real.sq_sqrt h6.le]; push_cast; rw [hm]) hq hq4
    refine h7.trans ?_
    have hsH := Real.sqrt_pos.2 h2
    have h8 : q^2 * (Real.sqrt ((Hn:ℝ)-(h:ℕ)) * Real.sqrt B) ≤ r := by
      rw [hr]
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, mul_pow, Real.sq_sqrt h2.le, Real.sq_sqrt hBr.le]
      calc _ = q^4 * (((Hn:ℝ)-(h:ℕ))*B) := by ring
        _ ≤ _ := by rw [hq4]; exact h5
    have h9 : ((k:ℝ)+1)/r ≤ q^2 / (Real.sqrt ((Hn:ℝ)-(h:ℕ)) * Real.sqrt B) := by
      rw [div_le_div_iff₀ hr0 (by positivity), ← hq4]
      calc _ = q^2 * (q^2 * (Real.sqrt ((Hn:ℝ)-(h:ℕ)) * Real.sqrt B)) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 3980 * (q^2 / (Real.sqrt ((Hn:ℝ)-(h:ℕ)) * Real.sqrt B)) / q := by gcongr
      _ = _ := by field_simp
  have hsum : ∑ x, harmonicNorm (v x) 1 ≤ 15920*q^3 := by
    refine (Finset.sum_le_sum fun x _ => each x).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun h => 1/Real.sqrt ((Hn:ℝ)-(h:ℕ))) Hn]
    have h1 := sum_inv_sqrt Hn
    have h2 : Real.sqrt B * Real.sqrt Hn ≤ q^2 := by
      rw [← Real.sqrt_mul hBr.le, Real.sqrt_le_left (by positivity)]
      have : Hn*B ≤ k := (Nat.mul_le_mul_right B (Nat.sub_le (k/B) 1)).trans hdiv
      have h3 : (Hn:ℝ)*B ≤ k := by exact_mod_cast this
      calc (B:ℝ)*Hn ≤ (k:ℝ)+1 := by linarith
        _ = _ := by rw [← hq4]; ring
    have h4 : (B:ℝ) = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hBr.le).symm
    push_cast
    calc _ ≤ (B:ℝ)*2 * (3980*q/Real.sqrt B * (2*Real.sqrt Hn)) := by gcongr
      _ = 15920 * q * (Real.sqrt B * Real.sqrt Hn) := by
        nth_rewrite 1 [h4]; field_simp; ring
      _ ≤ 15920 * q * q^2 := by gcongr
      _ = _ := by ring
  have hcard : (2*((k+1:ℕ):ℝ)+1) - (Fintype.card (Fin Hn × Fin B × Bool):ℝ) ≤ 5*q^3 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have h1 : k/B*B ≤ (Hn+1)*B := Nat.mul_le_mul_right _ (by omega)
    have h2 : k < (Hn+1)*B+B := by omega
    have h3 : (k:ℝ)+1 ≤ ((Hn:ℝ)+1)*B+B := by exact_mod_cast h2
    have h4 : (B:ℝ) ≤ q^2 := by
      have : (B:ℝ)^2 ≤ (q^2)^2 := by
        calc (B:ℝ)^2 ≤ (k:ℝ)+1 := by exact_mod_cast hB1
          _ = _ := by rw [← hq4]; ring
      exact (sq_le_sq₀ hBr.le (by positivity)).1 this
    have h5 : q^2 ≤ q^3 := pow_le_pow_right₀ hq1 (by norm_num)
    have h6 : 1 ≤ q^3 := one_le_pow₀ hq1
    push_cast
    nlinarith
  linarith

lemma level (K : ℕ) :
    ∃ b : Fin (2*K+1) → Poly 2, (∀ i, Harmonic K (b i)) ∧ Prove2MeSteinerbergerSmallAverageNorm.Orthonormal b ∧
      (∀ p, Harmonic K p → p ∈ Submodule.span ℝ (Set.range b)) ∧ ∑ i, harmonicNorm (b i) 1 ≤ 15925*((K:ℝ)+1)^((3:ℝ)/4) := by
  rcases K with _ | k
  · obtain ⟨b, b1, b2, b3, b4⟩ := ext_onb 0 (ι := Fin 0) (fun i => i.elim0) (fun i => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩
    refine ⟨b, b1, b2, b3, b4.trans ?_⟩
    simp
  · have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    obtain ⟨b, b1, b2, b3, b4⟩ := level_succ k (((k:ℝ)+1)^((1:ℝ)/4)) (by positivity) (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; norm_num)
    refine ⟨b, b1, b2, b3, b4.trans ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
    have : (1:ℝ)/4*((3:ℕ):ℝ) = 3/4 := by norm_num
    rw [this]
    push_cast
    gcongr
    linarith

lemma upper_final : ∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 2, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → cumulative b N ≤ C*(N : ℝ)^((7 : ℝ)/8) := by
  choose bb h1 h2 h3 h4 using level
  have hlt : ∀ j : ℕ, j - (Nat.sqrt j)^2 < 2*(Nat.sqrt j)+1 := fun j => by
    have a1 := Nat.sqrt_le' j
    have a2 := Nat.lt_succ_sqrt' j
    have : (Nat.sqrt j).succ^2 = (Nat.sqrt j)^2 + (2*(Nat.sqrt j)+1) := by rw [Nat.succ_eq_add_one]; ring
    omega
  let b : ℕ → Poly 2 := fun j => bb (Nat.sqrt j) ⟨j - (Nat.sqrt j)^2, hlt j⟩
  have hbk : ∀ (k : ℕ) (i : Fin (2*k+1)), Nat.sqrt (k^2+i) = k ∧ b (k^2+i) = bb k i := by
    intro k i
    have e : Nat.sqrt (k^2+i) = k := Nat.sqrt_add_eq' k (by have := i.2; omega)
    refine ⟨e, ?_⟩
    have gen : ∀ (m : ℕ) (hm : m = k) (h : k^2+(i:ℕ) - m^2 < 2*m+1), bb m ⟨k^2+(i:ℕ) - m^2, h⟩ = bb k i := by
      intro m hm h; subst hm; congr 1; ext; simp
    exact gen _ e _
  have hharm : ∀ j, Harmonic (Nat.sqrt j) (b j) := fun j => h1 _ _
  refine ⟨Nat.sqrt, b, ⟨fun a c h => Nat.sqrt_le_sqrt h, ⟨fun i => (h2 _).1 _, ?_⟩, hharm, ?_⟩, 63700, by norm_num, ?_⟩
  · intro i j hij
    rcases lt_trichotomy (Nat.sqrt i) (Nat.sqrt j) with h | h | h
    · rw [scalar_eq, mul_comm]; exact orth (hharm j) (hharm i).1 h
    · have hi : i = (Nat.sqrt i)^2 + (i - (Nat.sqrt i)^2) := by have := Nat.sqrt_le' i; omega
      have hj : j = (Nat.sqrt i)^2 + (j - (Nat.sqrt i)^2) := by have := Nat.sqrt_le' j; rw [h]; omega
      have li := hlt i
      have lj := hlt j
      rw [← h] at lj
      have e1 := (hbk (Nat.sqrt i) ⟨_, li⟩).2
      have e2 := (hbk (Nat.sqrt i) ⟨_, lj⟩).2
      simp only at e1 e2
      rw [← hi] at e1
      rw [← hj] at e2
      rw [e1, e2]
      apply (h2 _).2
      intro h5
      have := congrArg Fin.val h5
      simp only at this
      omega
    · rw [scalar_eq]; exact orth (hharm i) (hharm j).1 h
  · intro k p hp
    refine Submodule.span_mono ?_ (h3 k p hp)
    rintro _ ⟨i, rfl⟩
    exact ⟨k^2+i, (hbk k i).1, (hbk k i).2⟩
  · intro N hN
    have hN0 : (0:ℝ) < N := by positivity
    have sq : ∀ K : ℕ, ∑ j ∈ Finset.range (K^2), harmonicNorm (b j) 1 ≤ 15925 * (K:ℝ) * (K:ℝ)^((3:ℝ)/4) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        have e : (K+1)^2 = K^2 + (2*K+1) := by ring
        rw [e, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range (fun i => harmonicNorm (b (K^2+i)) 1)]
        have h5 := h4 K
        have h6 : ∑ i : Fin (2*K+1), harmonicNorm (b (K^2+i)) 1 = ∑ i, harmonicNorm (bb K i) 1 :=
          Finset.sum_congr rfl fun i _ => by rw [(hbk K i).2]
        rw [h6]
        have h7 : (K:ℝ)^((3:ℝ)/4) ≤ ((K:ℝ)+1)^((3:ℝ)/4) := by gcongr; linarith
        push_cast
        have hK : (0:ℝ) ≤ K := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h7 hK]
    set K := Nat.sqrt N with hK
    have k1 : N ≤ (K+1)^2 := (Nat.lt_succ_sqrt' N).le
    have k2 : K^2 ≤ N := Nat.sqrt_le' N
    have k3 : 1 ≤ K := Nat.sqrt_pos.2 (by omega)
    have h5 : cumulative b N ≤ ∑ j ∈ Finset.range ((K+1)^2), harmonicNorm (b j) 1 := by
      unfold cumulative
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 k1) fun _ _ _ => ENNReal.toReal_nonneg
    refine h5.trans ((sq (K+1)).trans ?_)
    set x := ((K+1:ℕ):ℝ) with hx
    have hx0 : 0 < x := by positivity
    have e1 : 15925 * x * x^((3:ℝ)/4) = 15925 * (x^2)^((7:ℝ)/8) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le, mul_assoc]
      congr 1
      nth_rewrite 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]; norm_num
    have e2 : x^2 ≤ 4*(N:ℝ) := by
      have : (K+1)^2 ≤ 4*N := by nlinarith
      rw [hx]; exact_mod_cast this
    rw [e1]
    have e3 : (x^2)^((7:ℝ)/8) ≤ (4*(N:ℝ))^((7:ℝ)/8) := Real.rpow_le_rpow (by positivity) e2 (by norm_num)
    rw [Real.mul_rpow (by norm_num) hN0.le] at e3
    have e4 : (4:ℝ)^((7:ℝ)/8) ≤ 4 := by
      calc (4:ℝ)^((7:ℝ)/8) ≤ 4^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    have e5 : 0 ≤ (N:ℝ)^((7:ℝ)/8) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e4 e5]

end Prove2MeSteinerbergerSmallAverageNorm.Proof_two_sphere_bound

open Prove2MeSteinerbergerSmallAverageNorm.Proof_two_sphere_bound

theorem Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 2, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((7 : ℝ)/8)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 2, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((7 : ℝ)/8) ≤ cumulative b N) := by
  refine ⟨upper_final, fun degree b h => ⟨1/2, by norm_num, fun N hN => lower_final degree b h N hN⟩⟩
