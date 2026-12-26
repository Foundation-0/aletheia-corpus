-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSteinerbergerSmallAverageNorm.Proof_optimal_cumulative_bound.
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

namespace Prove2MeSteinerbergerSmallAverageNorm.Proof_optimal_cumulative_bound

open MeasureTheory

lemma surf_prob : IsProbabilityMeasure (surface 3) := by
  constructor
  unfold surface
  have h1 : (volume : Measure (Ambient 3)).toSphere Set.univ ≠ 0 := by
    have := Measure.toSphere_ne_zero (volume : Measure (Ambient 3))
    exact fun h => this (Measure.measure_univ_eq_zero.mp h)
  have h2 : (volume : Measure (Ambient 3)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h1 h2

lemma eval_chain (q : Poly 3) (c : ℝ → Fin 4 → ℝ) (c' : Fin 4 → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => c s i) (c' i) t) :
    HasDerivAt (fun s => MvPolynomial.eval (c s) q)
      (∑ i, MvPolynomial.eval (c t) (MvPolynomial.pderiv i q) * c' i) t := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    have := hp.add hq
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact this
  | mul_X p n hp =>
    have := hp.mul (h n)
    simp only [map_mul, MvPolynomial.eval_X]
    refine this.congr_deriv ?_
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · simp [Pi.single_apply, apply_ite]
    · apply Finset.sum_congr rfl; intros; ring

lemma value_cont (p : Poly 3) : Continuous (value p) := by
  unfold value
  have h : Continuous fun v : Fin 4 → ℝ => MvPolynomial.eval v p := MvPolynomial.continuous_eval p
  exact h.comp (by fun_prop)

lemma cont_int {f : Sphere 3 → ℝ} (hf : Continuous f) : Integrable f (surface 3) := by
  have := surf_prob
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

open scoped Pointwise in
lemma surf_inv (R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (f : Sphere 3 → ℝ) (hf : Continuous f) :
    ∫ x : Sphere 3, f ⟨R x.1, by simp⟩ ∂(surface 3) = ∫ x, f x ∂(surface 3) := by
  let T : Sphere 3 → Sphere 3 := fun x => ⟨R x.1, by simp⟩
  have hT : Continuous T := by fun_prop
  have hmp : MeasurePreserving T (volume : Measure (Ambient 3)).toSphere (volume : Measure (Ambient 3)).toSphere := by
    refine ⟨hT.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hT.measurable hs, Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ (hT.measurable hs)]
    congr 1
    have : Set.Ioo (0:ℝ) 1 • (Subtype.val '' (T ⁻¹' s)) = R ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨T z, hz, rfl⟩, by simp [T]⟩
      · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, h⟩
        refine ⟨r, hr, R.symm z.1, ⟨⟨R.symm z.1, by simp⟩, ?_, rfl⟩, ?_⟩
        · simpa [T] using hz
        · apply R.injective; simpa using h
    rw [this]
    exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _
  unfold surface
  simp only [integral_smul_measure]
  congr 1
  have h3 := integral_map (μ := (volume : Measure (Ambient 3)).toSphere) hT.measurable.aemeasurable (f := f) (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h3
  exact h3.symm

noncomputable def rotM (i j : Fin 4) (t : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun l =>
  if l = i then Real.cos t * v i - Real.sin t * v j else
  if l = j then Real.sin t * v i + Real.cos t * v j else v l

lemma rot_exists (i j : Fin 4) (hij : i ≠ j) (t : ℝ) : ∃ R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
    ∀ x l, (R x) l = rotM i j t (fun a => x a) l := by
  let L : Ambient 3 →ₗ[ℝ] Ambient 3 :=
    { toFun := fun x => WithLp.toLp 2 (rotM i j t (fun a => x a))
      map_add' := by
        intro x y; ext l; simp only [rotM, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := by
        intro r x; ext l; simp only [rotM, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hL : ∀ x, ‖L x‖ = ‖x‖ := by
    intro x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    have hs := Real.sin_sq_add_cos_sq t
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, rotM]
    generalize Real.sin t = s at *
    generalize Real.cos t = c at *
    obtain ⟨d, hd⟩ : ∃ d, d = (x i ^2 + x j ^2) * (s^2+c^2-1) := ⟨_, rfl⟩
    have h0 : d = 0 := by rw [hd, hs]; ring
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [Fin.sum_univ_four] at hd ⊢; linear_combination h0 - hd)
  let LI : Ambient 3 →ₗᵢ[ℝ] Ambient 3 := ⟨L, hL⟩
  exact ⟨LI.toLinearIsometryEquiv rfl, fun x l => rfl⟩

lemma param_deriv (F F' : ℝ → Sphere 3 → ℝ) (hF : ∀ t, Continuous (F t))
    (hF' : Continuous fun z : ℝ × Sphere 3 => F' z.1 z.2)
    (h : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂(surface 3)) (∫ x, F' 0 x ∂(surface 3)) 0 := by
  have := surf_prob
  have hF'c' : ∀ t, Continuous (F' t) := fun t => hF'.comp (by fun_prop : Continuous fun x : Sphere 3 => (t, x))
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_univ (X := Sphere 3))).exists_bound_of_continuousOn hF'.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := surface 3) (F := F) (F' := F') (x₀ := (0:ℝ)) (s := Set.Icc (-1) 1) (bound := fun _ => M)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun t => (hF t).aestronglyMeasurable) (cont_int (hF 0))
    (hF'c' 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t ht => hM (t, x) ⟨ht, Set.mem_univ _⟩)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x t _ => h t x)).2

noncomputable def rotD (i j : Fin 4) (t : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun l =>
  if l = i then - Real.sin t * v i - Real.cos t * v j else
  if l = j then Real.cos t * v i - Real.sin t * v j else 0

lemma rotM_deriv (i j : Fin 4) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) :
    HasDerivAt (fun s => rotM i j s v l) (rotD i j t v l) t := by
  simp only [rotM, rotD]
  split_ifs
  · exact ((Real.hasDerivAt_cos t).mul_const (v i)).sub ((Real.hasDerivAt_sin t).mul_const (v j))
  · exact (((Real.hasDerivAt_sin t).mul_const (v i)).add ((Real.hasDerivAt_cos t).mul_const (v j))).congr_deriv (by ring)
  · exact hasDerivAt_const _ _

lemma rotM_cont (i j : Fin 4) : Continuous fun z : ℝ × Sphere 3 => rotM i j z.1 (fun a => z.2.1 a) := by
  unfold rotM
  refine continuous_pi fun l => ?_
  split_ifs <;> fun_prop

lemma rotD_cont (i j l : Fin 4) : Continuous fun z : ℝ × Sphere 3 => rotD i j z.1 (fun a => z.2.1 a) l := by
  unfold rotD
  split_ifs <;> fun_prop

lemma rotev_cont (i j : Fin 4) (p : Poly 3) : Continuous fun z : ℝ × Sphere 3 => MvPolynomial.eval (rotM i j z.1 (fun a => z.2.1 a)) p :=
  (MvPolynomial.continuous_eval p).comp (rotM_cont i j)

lemma rotev_cont' (i j : Fin 4) (p : Poly 3) (t : ℝ) : Continuous fun x : Sphere 3 => MvPolynomial.eval (rotM i j t (fun a => x.1 a)) p := by
  have h : Continuous fun x : Sphere 3 => rotM i j t (fun a => x.1 a) := by
    unfold rotM
    refine continuous_pi fun l => ?_
    split_ifs <;> fun_prop
  exact (MvPolynomial.continuous_eval p).comp h

lemma rot_const (i j : Fin 4) (hij : i ≠ j) (q : Poly 3) (t : ℝ) :
    ∫ x : Sphere 3, MvPolynomial.eval (rotM i j t (fun a => x.1 a)) q ∂(surface 3) = ∫ x, value q x ∂(surface 3) := by
  obtain ⟨R, hR⟩ := rot_exists i j hij t
  rw [← surf_inv R (value q) (value_cont q)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have : rotM i j t (fun a => x.1 a) = fun l => (R x.1) l := by funext l; exact (hR _ _).symm
  simp only [this, value]

lemma rot_deriv (i j : Fin 4) (hij : i ≠ j) (q : Poly 3) :
    ∫ x, value (MvPolynomial.X i * MvPolynomial.pderiv j q - MvPolynomial.X j * MvPolynomial.pderiv i q) x ∂(surface 3) = 0 := by
  have key := param_deriv (fun t x => MvPolynomial.eval (rotM i j t (fun a => x.1 a)) q)
    (fun t x => ∑ l, MvPolynomial.eval (rotM i j t (fun a => x.1 a)) (MvPolynomial.pderiv l q) * rotD i j t (fun a => x.1 a) l)
    (rotev_cont' i j q)
    (continuous_finset_sum _ fun l _ => (rotev_cont i j _).mul (rotD_cont i j l))
    (fun t x => eval_chain q _ _ t (fun l => rotM_deriv i j _ t l))
  simp only [rot_const i j hij q] at key
  have h3 := key.unique (hasDerivAt_const _ _)
  rw [← h3]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have h0 : rotM i j 0 (fun a => x.1 a) = fun a => x.1 a := by
    funext l; simp only [rotM]; split_ifs with h1 h2 <;> simp [*]
  simp only [h0, value, map_sub, map_mul, MvPolynomial.eval_X]
  rw [Finset.sum_eq_add i j hij (by intro c _ hc; simp [rotD, hc.1, hc.2]) (by simp) (by simp)]
  simp [rotD, hij.symm]; ring

noncomputable def II (p : Poly 3) : ℝ := ∫ x, value p x ∂(surface 3)

lemma II_add (p q : Poly 3) : II (p + q) = II p + II q := by
  unfold II
  rw [← integral_add (cont_int (value_cont p)) (cont_int (value_cont q))]
  simp [value]
lemma II_smul (a : ℝ) (q : Poly 3) : II (MvPolynomial.C a * q) = a * II q := by
  unfold II
  rw [← integral_const_mul]
  simp [value]
noncomputable def IL : Poly 3 →ₗ[ℝ] ℝ := ⟨⟨II, II_add⟩, by intro r x; rw [MvPolynomial.smul_eq_C_mul]; exact II_smul r x⟩
lemma II_sub (p q : Poly 3) : II (p - q) = II p - II q := map_sub IL p q
lemma II_sum {ι : Type*} (s : Finset ι) (f : ι → Poly 3) : II (∑ i ∈ s, f i) = ∑ i ∈ s, II (f i) := map_sum IL f s
lemma II_zero : II 0 = 0 := map_zero IL
lemma II_nat (n : ℕ) (q : Poly 3) : II ((n : Poly 3) * q) = n * II q := by
  rw [← II_smul]; simp
lemma II_congr {p q : Poly 3} (h : ∀ x, value p x = value q x) : II p = II q := by
  unfold II; congr 1; funext x; exact h x

lemma sph_sq (x : Sphere 3) : ∑ i : Fin 4, x.1 i ^ 2 = 1 := by
  have h : ‖x.1‖ = 1 := by simp
  have := EuclideanSpace.norm_sq_eq x.1
  rw [h] at this
  simpa using this.symm

lemma ibp_alg (v D : Fin 4 → ℝ) (q d : ℝ) (i : Fin 4) (hs : ∑ j, v j ^ 2 = 1) (he : ∑ j, v j * D j = d * q) :
    (d+3) * (v i * q) - D i = ∑ j, (v i * (v j * D j + q * 1) - v j * (v j * D i + q * (if i = j then 1 else 0))) := by
  have e1 : ∑ j, (v i * (v j * D j + q * 1) - v j * (v j * D i + q * (if i = j then 1 else 0)))
      = v i * (∑ j, v j * D j) + 4 * (v i * q) - (∑ j, v j ^ 2) * D i - v i * q := by
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  rw [e1, hs, he]; ring

lemma ibp (i : Fin 4) (d : ℕ) (q : Poly 3) (hq : q.IsHomogeneous d) :
    ((d:ℝ) + 3) * II (MvPolynomial.X i * q) = II (MvPolynomial.pderiv i q) := by
  have h1 : ∀ j, II (MvPolynomial.X i * MvPolynomial.pderiv j (MvPolynomial.X j * q) - MvPolynomial.X j * MvPolynomial.pderiv i (MvPolynomial.X j * q)) = 0 := by
    intro j
    by_cases hij : i = j
    · subst hij; rw [sub_self, II_zero]
    · exact rot_deriv i j hij _
  have h2 := Finset.sum_eq_zero (fun j (_ : j ∈ Finset.univ) => h1 j)
  rw [← II_sum] at h2
  have h3 : II (MvPolynomial.C ((d:ℝ)+3) * (MvPolynomial.X i * q) - MvPolynomial.pderiv i q) = 0 := by
    rw [← h2]
    apply II_congr
    intro x
    have he := congrArg (fun p => value p x) hq.sum_X_mul_pderiv
    have hs := sph_sq x
    simp only [value, map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at he
    have := ibp_alg (fun j => x.1 j) (fun j => MvPolynomial.eval (fun i => x.1 i) (MvPolynomial.pderiv j q)) _ d i hs he
    simp only [value, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [this]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst hij
      simp [Derivation.leibniz]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, hij, hji]
  rw [II_sub, II_smul] at h3
  linarith

lemma pd_comm (i j : Fin 4) (u : Poly 3) : MvPolynomial.pderiv i (MvPolynomial.pderiv j u) = MvPolynomial.pderiv j (MvPolynomial.pderiv i u) := by
  have h : ⁅(MvPolynomial.pderiv i : Derivation ℝ (Poly 3) (Poly 3)), (MvPolynomial.pderiv j : Derivation ℝ (Poly 3) (Poly 3))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro l
    simp only [Derivation.commutator_apply, MvPolynomial.pderiv_X, Pi.single_apply, Derivation.zero_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun D : Derivation ℝ (Poly 3) (Poly 3) => D u) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h2
  exact sub_eq_zero.mp h2

lemma harm_pd {k : ℕ} {u : Poly 3} (hu : Harmonic k u) (i : Fin 4) : Harmonic (k-1) (MvPolynomial.pderiv i u) := by
  refine ⟨hu.1.pderiv, ?_⟩
  have h : ∀ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (MvPolynomial.pderiv i u)) = MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv j u)) := by
    intro j
    rw [pd_comm j i, pd_comm j i]
  simp only [h]
  rw [← map_sum, hu.2, map_zero]

lemma orth_low : ∀ l k : ℕ, l < k → ∀ u q : Poly 3, Harmonic k u → q.IsHomogeneous l → II (q * u) = 0 := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro k hk u q hu hq
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hq0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq.totalDegree_le)
    rw [hq0, II_smul]
    have he := hu.1.sum_X_mul_pderiv
    have h1 : ∀ i, ((k:ℝ)+2) * II (MvPolynomial.X i * MvPolynomial.pderiv i u) = II (MvPolynomial.pderiv i (MvPolynomial.pderiv i u)) := by
      intro i
      rw [← ibp i (k-1) _ hu.1.pderiv, Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : ((k:ℝ)+2) * ((k:ℝ) * II u) = 0 := by
      rw [← II_nat, ← nsmul_eq_mul, ← he, II_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i, ← II_sum, hu.2, II_zero]
    have h4 : (k:ℝ) ≠ 0 := by positivity
    have h5 : (k:ℝ) + 2 ≠ 0 := by positivity
    have : II u = 0 := by simpa [h4, h5] using h3
    rw [this, mul_zero]
  · have he := hq.sum_X_mul_pderiv
    have h1 : ∀ i, II (MvPolynomial.X i * MvPolynomial.pderiv i q * u) = 0 := by
      intro i
      have h2 := ibp i ((l-1)+k) (MvPolynomial.pderiv i q * u) (hq.pderiv.mul hu.1)
      rw [Derivation.leibniz, II_add, smul_eq_mul, smul_eq_mul, mul_comm u, ih (l-1) (by omega) (k-1) (by omega) _ _ (harm_pd hu i) hq.pderiv,
        ih (l-1-1) (by omega) k (by omega) _ _ hu hq.pderiv.pderiv, ← mul_assoc] at h2
      have : (((l-1+k : ℕ):ℝ)+3) ≠ 0 := by positivity
      rw [add_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left this
    have h3 : (l:ℝ) * II (q * u) = 0 := by
      rw [← II_nat, ← mul_assoc, ← nsmul_eq_mul, ← he, Finset.sum_mul, II_sum]
      exact Finset.sum_eq_zero fun i _ => h1 i
    have : (l:ℝ) ≠ 0 := by positivity
    simpa [this] using h3

lemma C2 : (2:Poly 3) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
noncomputable def lin (x : Sphere 3) : Poly 3 := ∑ i, MvPolynomial.C (x.1 i) * MvPolynomial.X i
noncomputable def nsq : Poly 3 := ∑ i, MvPolynomial.X i * MvPolynomial.X i
noncomputable def zon (x : Sphere 3) : ℕ → Poly 3
  | 0 => 1
  | 1 => 2 * lin x
  | (n+2) => 2 * (lin x * zon x (n+1)) - nsq * zon x n
noncomputable def Dx (x : Sphere 3) (q : Poly 3) : Poly 3 := ∑ i, MvPolynomial.C (x.1 i) * MvPolynomial.pderiv i q
noncomputable def Lap (q : Poly 3) : Poly 3 := ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i q)

lemma lin_hom (x) : (lin x).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (x.1 i)).mul (MvPolynomial.isHomogeneous_X ℝ i)
lemma nsq_hom : nsq.IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)
lemma two_hom {k : ℕ} {q : Poly 3} (h : q.IsHomogeneous k) : (2 * q).IsHomogeneous k := by
  have := (MvPolynomial.isHomogeneous_C (Fin 4) (2:ℝ)).mul h
  rw [← C2, zero_add] at this; exact this
lemma zon_hom (x) : ∀ k, (zon x k).IsHomogeneous k
  | 0 => MvPolynomial.isHomogeneous_one _ _
  | 1 => two_hom (lin_hom x)
  | (n+2) => by
    rw [zon]
    refine (two_hom ?_).sub ?_
    · have := (lin_hom x).mul (zon_hom x (n+1)); rwa [show 1 + (n+1) = n+2 by ring] at this
    · have := nsq_hom.mul (zon_hom x n); rwa [show 2 + n = n+2 by ring] at this

lemma Dx_mul (x p q) : Dx x (p*q) = Dx x p * q + p * Dx x q := by
  simp only [Dx, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma Dx_sub (x p q) : Dx x (p-q) = Dx x p - Dx x q := by
  simp only [Dx, map_sub, mul_sub, Finset.sum_sub_distrib]
lemma pd_two (i : Fin (3+1)) : MvPolynomial.pderiv i (2 : Poly 3) = 0 := by
  rw [C2]; exact MvPolynomial.pderiv_C
lemma Dx_two (x p) : Dx x (2*p) = 2 * Dx x p := by
  rw [Dx_mul]; simp [Dx, pd_two]
lemma Dx_2 (x) : Dx x 2 = 0 := by simp [Dx, pd_two]
lemma pd_lin (x) (i : Fin (3+1)) : MvPolynomial.pderiv i (lin x) = MvPolynomial.C (x.1 i) := by
  simp only [lin, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_zero, add_zero, smul_eq_mul, mul_zero]
  fin_cases i <;> simp [Fin.sum_univ_four, Pi.single_apply]
lemma pd_nsq (i : Fin (3+1)) : MvPolynomial.pderiv i nsq = 2 * MvPolynomial.X i := by
  simp only [nsq, map_sum, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul]
  fin_cases i <;> simp [Fin.sum_univ_four, Pi.single_apply] <;> ring
lemma sumC (x : Sphere 3) : ∑ i : Fin (3+1), MvPolynomial.C (x.1 i) * MvPolynomial.C (x.1 i) = (1 : Poly 3) := by
  have h := congrArg (MvPolynomial.C (σ := Fin 4)) (sph_sq x)
  rw [map_sum, map_one] at h
  rw [← h]; exact Finset.sum_congr rfl fun i _ => by rw [← map_mul, sq]
lemma Dx_lin (x) : Dx x (lin x) = 1 := by
  simp only [Dx, pd_lin]; exact sumC x
lemma Dx_nsq (x) : Dx x nsq = 2 * lin x := by
  simp only [Dx, pd_nsq, lin, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
lemma Dx_one (x) : Dx x 1 = 0 := by simp [Dx]

lemma Dx_zon (x) : ∀ k, Dx x (zon x (k+1)) = ((k:Poly 3) + 2) * zon x k
  | 0 => by simp [zon, Dx_two, Dx_lin]
  | 1 => by
    simp only [zon, Dx_sub, Dx_two, Dx_mul, Dx_lin, Dx_nsq, Dx_one, Dx_2]; push_cast; ring
  | (n+2) => by
    have h1 := Dx_zon x (n+1)
    have h2 := Dx_zon x n
    rw [zon, Dx_sub, Dx_two, Dx_mul, Dx_mul, h1, h2, Dx_lin, Dx_nsq]
    rw [show zon x (n+2) = 2 * (lin x * zon x (n+1)) - nsq * zon x n from rfl]
    push_cast; ring

lemma Lap_sub (p q) : Lap (p-q) = Lap p - Lap q := by simp [Lap, Finset.sum_sub_distrib]
lemma Lap_two (p) : Lap (2*p) = 2 * Lap p := by
  simp only [Lap, Derivation.leibniz, pd_two, smul_eq_mul, mul_zero, add_zero, Finset.mul_sum]
lemma Lap_lin (x q) : Lap (lin x * q) = 2 * Dx x q + lin x * Lap q := by
  simp only [Lap, Dx, Derivation.leibniz, pd_lin, smul_eq_mul, map_add, MvPolynomial.pderiv_C, mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma Lap_nsq (q : Poly 3) (k : ℕ) (hq : q.IsHomogeneous k) : Lap (nsq * q) = (8 + 4 * (k : Poly 3)) * q + nsq * Lap q := by
  have he := hq.sum_X_mul_pderiv
  rw [nsmul_eq_mul] at he
  have : (8 + 4 * (k : Poly 3)) * q + nsq * Lap q = ∑ i : Fin (3+1), (2 * q + 4 * (MvPolynomial.X i * MvPolynomial.pderiv i q) + nsq * MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he]
    simp [Lap, Finset.mul_sum]; ring
  rw [this]
  simp only [Lap, Derivation.leibniz, pd_nsq, smul_eq_mul, map_add, pd_two, mul_zero, add_zero, MvPolynomial.pderiv_X_self]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma zon_harm (x) : ∀ k, Lap (zon x k) = 0
  | 0 => by simp [zon, Lap]
  | 1 => by
    have := Lap_lin x 1
    simp only [Dx_one, mul_zero, mul_one, zero_add] at this
    rw [zon, Lap_two, this]; simp [Lap]
  | (n+2) => by
    rw [zon, Lap_sub, Lap_two, Lap_lin, Lap_nsq _ n (zon_hom x n), zon_harm x (n+1), zon_harm x n, Dx_zon]
    ring

lemma zon_H (x k) : Harmonic k (zon x k) := ⟨zon_hom x k, zon_harm x k⟩

lemma Dx_H (x) {k : ℕ} {u : Poly 3} (hu : Harmonic (k+1) u) : Harmonic k (Dx x u) := by
  constructor
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (x.1 i)).mul (harm_pd hu i).1
  · have h := fun i => (harm_pd hu i).2
    change Lap _ = 0
    have : Lap (Dx x u) = ∑ i, MvPolynomial.C (x.1 i) * Lap (MvPolynomial.pderiv i u) := by
      simp only [Lap, Dx, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero, Finset.mul_sum]
      exact Finset.sum_comm
    rw [this]; exact Finset.sum_eq_zero fun i _ => by rw [show Lap _ = 0 from h i, mul_zero]

lemma ibp_lin (x : Sphere 3) (d : ℕ) (q : Poly 3) (hq : q.IsHomogeneous d) :
    ((d:ℝ) + 3) * II (lin x * q) = II (Dx x q) := by
  simp only [lin, Dx, Finset.sum_mul, II_sum, Finset.mul_sum, mul_assoc, II_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [← ibp i d q hq]; ring

lemma repro : ∀ k (u : Poly 3) (x : Sphere 3), Harmonic k u → ((k:ℝ)+1) * II (u * zon x k) = value u x := by
  intro k
  induction k with
  | zero =>
    intro u x hu
    have hq0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hu.1.totalDegree_le)
    have := surf_prob
    rw [hq0, II_smul]; simp [zon, II, value]
  | succ k ih =>
    intro u x hu
    have h1 : II (u * zon x (k+1)) = 2 * II (lin x * (u * zon x k)) := by
      have h2 : II (u * (2 * (lin x * zon x k))) = 2 * II (lin x * (u * zon x k)) := by
        rw [show u * (2 * (lin x * zon x k)) = MvPolynomial.C 2 * (lin x * (u * zon x k)) by rw [← C2]; ring, II_smul]
      cases k with
      | zero => rw [← h2]; simp [zon]
      | succ n =>
        rw [← h2, zon, mul_sub, II_sub]
        have : II (u * (nsq * zon x n)) = 0 := by
          rw [← orth_low n (n+2) (by omega) u (zon x n) hu (zon_hom x n)]
          apply II_congr
          intro y
          have := sph_sq y
          have h3 : value nsq y = 1 := by simpa [value, nsq, ← sq] using this
          simp only [value, map_mul] at h3 ⊢
          rw [h3]; ring
        rw [this, sub_zero]
    have h4 : II (u * Dx x (zon x k)) = 0 := by
      cases k with
      | zero => simp [zon, Dx_one, II_zero]
      | succ n =>
        rw [Dx_zon, show u * (((n:Poly 3)+2) * zon x n) = ((n+2 : ℕ) : Poly 3) * (zon x n * u) by push_cast; ring, II_nat,
          orth_low n (n+2) (by omega) u (zon x n) hu (zon_hom x n), mul_zero]
    have h5 := ibp_lin x (k+1+k) _ (hu.1.mul (zon_hom x k))
    rw [Dx_mul, II_add, h4, add_zero] at h5
    have h6 := ih _ x (Dx_H x hu)
    have h7 : value (Dx x u) x = ((k:ℝ)+1) * value u x := by
      have := congrArg (fun p => value p x) hu.1.sum_X_mul_pderiv
      simpa [value, Dx] using this
    rw [h7] at h6
    have h8 : II (Dx x u * zon x k) = value u x := mul_left_cancel₀ (by positivity) h6
    rw [h1, ← h8, ← h5]; push_cast; ring

noncomputable def chU (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * c
  | (n+2) => 2 * (c * chU c (n+1)) - chU c n

lemma chU_diff (t : ℝ) : ∀ n : ℕ, chU (Real.cos t) (n+2) - chU (Real.cos t) n = 2 * Real.cos (((n:ℝ)+2) * t)
  | 0 => by
    simp only [chU]; rw [show (((0:ℕ):ℝ)+2)*t = 2*t by push_cast; ring, Real.cos_two_mul]; ring
  | 1 => by
    simp only [chU]; rw [show (((1:ℕ):ℝ)+2)*t = 3*t by push_cast; ring, Real.cos_three_mul]; ring
  | (n+2) => by
    have h1 := chU_diff t (n+1)
    have h2 := chU_diff t n
    have h3 : chU (Real.cos t) (n+2+2) = 2 * (Real.cos t * chU (Real.cos t) (n+1+2)) - chU (Real.cos t) (n+2) := rfl
    have h4 : chU (Real.cos t) (n+2) = 2 * (Real.cos t * chU (Real.cos t) (n+1)) - chU (Real.cos t) n := rfl
    have h5 : Real.cos ((((n+2:ℕ):ℝ)+2)*t) = 2 * Real.cos t * Real.cos ((((n+1:ℕ):ℝ)+2)*t) - Real.cos (((n:ℝ)+2)*t) := by
      have e1 : (((n+2:ℕ):ℝ)+2)*t = (((n+1:ℕ):ℝ)+2)*t + t := by push_cast; ring
      have e2 : ((n:ℝ)+2)*t = (((n+1:ℕ):ℝ)+2)*t - t := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
    rw [h5]
    linear_combination h3 - h4 + 2 * Real.cos t * h1 - h2

lemma chU_bd {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : ∀ n : ℕ, |chU c n| ≤ n + 1
  | 0 => by simp [chU]
  | 1 => by simp only [chU]; rw [abs_le]; constructor <;> push_cast <;> linarith
  | (n+2) => by
    have h3 := chU_bd h1 h2 n
    have h4 := chU_diff (Real.arccos c) n
    rw [Real.cos_arccos h1 h2] at h4
    have h5 := Real.abs_cos_le_one (((n:ℝ)+2) * Real.arccos c)
    rw [abs_le] at h3 h5 ⊢
    push_cast
    constructor <;> linarith

lemma chU_comb {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) (n : ℕ) : |chU c (n+2) - (chU c (n+4) + chU c n)/2| ≤ 2 := by
  have h3 := chU_diff (Real.arccos c) n
  have h4 := chU_diff (Real.arccos c) (n+2)
  rw [Real.cos_arccos h1 h2] at h3 h4
  have h5 := Real.abs_cos_le_one (((n:ℝ)+2) * Real.arccos c)
  have h6 := Real.abs_cos_le_one ((((n+2:ℕ):ℝ)+2) * Real.arccos c)
  rw [show n+2+2 = n+4 from rfl] at h4
  rw [abs_le] at h5 h6 ⊢
  constructor <;> linarith

noncomputable def dt (x y : Sphere 3) : ℝ := ∑ i : Fin (3+1), x.1 i * y.1 i
lemma dt_comm (x y) : dt x y = dt y x := Finset.sum_congr rfl fun i _ => mul_comm _ _
lemma dt_self (x) : dt x x = 1 := by
  rw [← sph_sq x]; exact Finset.sum_congr rfl fun i _ => by ring
lemma dt_bd (x y) : -1 ≤ dt x y ∧ dt x y ≤ 1 := by
  have h1 := sph_sq x
  have h2 := sph_sq y
  have h3 : 0 ≤ ∑ i : Fin (3+1), (x.1 i - y.1 i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : 0 ≤ ∑ i : Fin (3+1), (x.1 i + y.1 i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e3 : ∑ i : Fin (3+1), (x.1 i - y.1 i)^2 = ∑ i : Fin (3+1), x.1 i ^ 2 + ∑ i : Fin (3+1), y.1 i ^ 2 - 2 * dt x y := by
    rw [dt, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : ∑ i : Fin (3+1), (x.1 i + y.1 i)^2 = ∑ i : Fin (3+1), x.1 i ^ 2 + ∑ i : Fin (3+1), y.1 i ^ 2 + 2 * dt x y := by
    rw [dt, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3, h1, h2] at h3
  rw [e4, h1, h2] at h4
  constructor <;> linarith
lemma zon_val (x y : Sphere 3) : ∀ k, value (zon x k) y = chU (dt x y) k
  | 0 => by simp [zon, chU, value]
  | 1 => by simp [zon, chU, value, lin, dt]
  | (n+2) => by
    have h1 := zon_val x y (n+1)
    have h2 := zon_val x y n
    have h3 : value nsq y = 1 := by simpa [value, nsq, ← sq] using sph_sq y
    have h4 : value (lin x) y = dt x y := by simp [value, lin, dt]
    simp only [value] at h1 h2 h3 h4
    simp only [zon, chU, value, map_sub, map_mul, h1, h2, h3, h4, map_ofNat, one_mul]

lemma chU_one : ∀ k : ℕ, chU 1 k = k + 1
  | 0 => by simp [chU]
  | 1 => by simp [chU]; norm_num
  | (n+2) => by simp only [chU, chU_one (n+1), chU_one n]; push_cast; ring

/-- normalized kernel -/
noncomputable def ZZ (k : ℕ) (x : Sphere 3) : Poly 3 := MvPolynomial.C ((k:ℝ)+1) * zon x k
lemma ZZ_H (k x) : Harmonic k (ZZ k x) := by
  constructor
  · have := (MvPolynomial.isHomogeneous_C (Fin 4) ((k:ℝ)+1)).mul (zon_hom x k)
    rw [zero_add] at this; exact this
  · have h : Lap (zon x k) = 0 := zon_harm x k
    have : Lap (ZZ k x) = MvPolynomial.C ((k:ℝ)+1) * Lap (zon x k) := by
      simp only [Lap, ZZ, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero, Finset.mul_sum]
    change Lap _ = 0
    rw [this, h, mul_zero]
lemma ZZ_val (k x y) : value (ZZ k x) y = ((k:ℝ)+1) * chU (dt x y) k := by
  rw [← zon_val]; simp [ZZ, value]
lemma ZZ_rep {k u} (hu : Harmonic k u) (x) : II (ZZ k x * u) = value u x := by
  rw [← repro k u x hu, ← II_smul]; congr 1; rw [ZZ]; ring
lemma ZZ_diag (k x) : value (ZZ k x) x = ((k:ℝ)+1)^2 := by
  rw [ZZ_val, dt_self, chU_one]; ring

lemma scalar_II (p q : Poly 3) : scalar p q = II (p*q) := by simp [scalar, II, value]
lemma II_sq_nonneg (p : Poly 3) : 0 ≤ II (p*p) := by
  unfold II; apply integral_nonneg; intro x; simp only [value, map_mul]; exact mul_self_nonneg _
lemma II_one : II 1 = 1 := by have := surf_prob; simp [II, value]
lemma II_mono_c (p : Poly 3) (c : ℝ) (h : ∀ x, value p x ≤ c) : II p ≤ c := by
  have := surf_prob
  calc II p ≤ ∫ _x, c ∂(surface 3) := integral_mono (cont_int (value_cont p)) (integrable_const _) h
    _ = c := by simp

lemma ON_mul {ι : Type*} [DecidableEq ι] {b : ι → Poly 3} (hb : Orthonormal b) (i j) : II (b i * b j) = if i = j then 1 else 0 := by
  rw [← scalar_II]; split_ifs with h
  · rw [h, hb.1]
  · exact hb.2 i j h

lemma bessel_card {ι : Type*} {b : ι → Poly 3} (hb : Orthonormal b) (k : ℕ) (T : Finset ι)
    (hT : ∀ i ∈ T, Harmonic k (b i)) : (T.card : ℝ) ≤ ((k:ℝ)+1)^2 := by
  classical
  have h1 : ∀ x, value (∑ i ∈ T, b i * b i) x ≤ ((k:ℝ)+1)^2 := by
    intro x
    let r : Poly 3 := ZZ k x - ∑ i ∈ T, MvPolynomial.C (value (b i) x) * b i
    have h2 := II_sq_nonneg r
    have h3 : ∀ i ∈ T, II (r * b i) = 0 := by
      intro i hi
      simp only [r, sub_mul, II_sub, Finset.sum_mul, II_sum, mul_assoc, II_smul, ZZ_rep (hT i hi), ON_mul hb]
      simp [hi]
    have h4 : r * r = r * ZZ k x - ∑ i ∈ T, MvPolynomial.C (value (b i) x) * (r * b i) := by
      conv_lhs => rw [show r * r = r * (ZZ k x - ∑ i ∈ T, MvPolynomial.C (value (b i) x) * b i) from rfl, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4, II_sub, II_sum, Finset.sum_eq_zero (fun i hi => by rw [II_smul, h3 i hi, mul_zero]), sub_zero, mul_comm, ] at h2
    have h5 : II (ZZ k x * r) = value (ZZ k x) x - ∑ i ∈ T, value (b i) x * value (b i) x := by
      simp only [r, mul_sub, II_sub, Finset.mul_sum, II_sum]
      rw [ZZ_rep (ZZ_H k x)]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      rw [show ZZ k x * (MvPolynomial.C (value (b i) x) * b i) = MvPolynomial.C (value (b i) x) * (ZZ k x * b i) by ring, II_smul, ZZ_rep (hT i hi)]
    rw [h5, ZZ_diag] at h2
    have h6 : value (∑ i ∈ T, b i * b i) x = ∑ i ∈ T, value (b i) x * value (b i) x := by simp [value]
    rw [h6]; linarith
  have h7 := II_mono_c _ _ h1
  rw [II_sum, Finset.sum_congr rfl (fun i _ => ON_mul hb i i)] at h7
  simpa using h7

lemma lev_exists {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) :
    ∃ S : ℕ → Finset ℕ, ∀ k i, i ∈ S k ↔ degree i = k := by
  have h : ∀ k, {i | degree i = k}.Finite := by
    intro k
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := (show {i | degree i = k}.Infinite from hinf).exists_subset_card_eq ((k+1)^2+1)
    have := bessel_card hb.2.1 k T (fun i hi => by
      have h1 : degree i = k := hT hi
      rw [← h1]; exact hb.2.2.1 i)
    rw [hc] at this; push_cast at this; linarith
  exact ⟨fun k => (h k).toFinset, fun k i => by simp⟩

lemma expand {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) {k : ℕ} {S : Finset ℕ}
    (hS : ∀ i, i ∈ S ↔ degree i = k) {p : Poly 3} (hp : Harmonic k p) :
    p = ∑ i ∈ S, MvPolynomial.C (II (p * b i)) * b i := by
  have h := hb.2.2.2 k p hp
  clear hp
  induction h using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨j, hj, rfl⟩ := hq
    simp only [ON_mul hb.2.1]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro h; exact absurd ((hS j).2 hj) h
  | zero => simp [II_zero]
  | add p q _ _ hp hq =>
    simp only [add_mul, II_add, map_add, Finset.sum_add_distrib]
    rw [← hp, ← hq]
  | smul a q _ hq =>
    simp only [MvPolynomial.smul_eq_C_mul, mul_assoc, II_smul, map_mul, ← Finset.mul_sum]
    rw [← hq]

lemma addn {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) {k : ℕ} {S : Finset ℕ}
    (hS : ∀ i, i ∈ S ↔ degree i = k) (x y : Sphere 3) :
    value (ZZ k x) y = ∑ i ∈ S, value (b i) x * value (b i) y := by
  have h := congrArg (fun p => value p y) (expand hb hS (ZZ_H k x))
  change value (ZZ k x) y = value _ y at h
  rw [h]
  have h2 : ∀ i ∈ S, II (ZZ k x * b i) = value (b i) x := fun i hi => ZZ_rep (by rw [← (hS i).1 hi]; exact hb.2.2.1 i) x
  rw [show value (∑ i ∈ S, MvPolynomial.C (II (ZZ k x * b i)) * b i) y = ∑ i ∈ S, II (ZZ k x * b i) * value (b i) y by simp [value]]
  exact Finset.sum_congr rfl fun i hi => by rw [h2 i hi]

lemma lev_card {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) {k : ℕ} {S : Finset ℕ}
    (hS : ∀ i, i ∈ S ↔ degree i = k) : (S.card : ℝ) = ((k:ℝ)+1)^2 := by
  have h1 : II (∑ i ∈ S, b i * b i) = II (MvPolynomial.C (((k:ℝ)+1)^2) * 1) := by
    apply II_congr; intro x
    rw [show value (∑ i ∈ S, b i * b i) x = ∑ i ∈ S, value (b i) x * value (b i) x by simp [value], ← addn hb hS, ZZ_diag]
    simp [value]
  rw [II_smul, II_one, II_sum, Finset.sum_congr rfl (fun i _ => ON_mul hb.2.1 i i)] at h1
  simpa using h1

def BM (f : Sphere 3 → ℝ) : Prop := Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M
lemma BM.int {f} (h : BM f) : Integrable f (surface 3) := by
  have := surf_prob
  obtain ⟨h1, M, hM⟩ := h
  exact Integrable.of_bound h1.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
lemma BM.mul {f g} (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨h1, M, hM⟩ := hf
  obtain ⟨h2, N, hN⟩ := hg
  refine ⟨h1.mul h2, M * N, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM x) (hN x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
lemma BM.sub {f g} (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  obtain ⟨h1, M, hM⟩ := hf
  obtain ⟨h2, N, hN⟩ := hg
  exact ⟨h1.sub h2, M + N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩
lemma BM.abs {f} (hf : BM f) : BM (fun x => |f x|) := by
  obtain ⟨h1, M, hM⟩ := hf
  exact ⟨h1.abs, M, fun x => by rw [abs_abs]; exact hM x⟩
lemma BM_val (p : Poly 3) : BM (value p) := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Sphere 3)).exists_bound_of_continuousOn (value_cont p).continuousOn
  exact ⟨(value_cont p).measurable, M, fun x => hM x (Set.mem_univ _)⟩

lemma val_lincomb (T : Finset ℕ) (c : ℕ → ℝ) (b : ℕ → Poly 3) (x) :
    value (∑ i ∈ T, MvPolynomial.C (c i) * b i) x = ∑ i ∈ T, c i * value (b i) x := by simp [value]

noncomputable def cf (f : Sphere 3 → ℝ) (p : Poly 3) : ℝ := ∫ x, f x * value p x ∂(surface 3)

lemma cf_sum {f} (hf : BM f) (T : Finset ℕ) (c : ℕ → ℝ) (b : ℕ → Poly 3) :
    cf f (∑ i ∈ T, MvPolynomial.C (c i) * b i) = ∑ i ∈ T, c i * cf f (b i) := by
  unfold cf
  simp only [val_lincomb, Finset.mul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]; congr 1; funext x; ring
  · intro i _
    have := (hf.mul (BM_val (b i))).int.const_mul (c i)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring

lemma bessel_f {f} (hf : BM f) {b : ℕ → Poly 3} (hb : Orthonormal b) (T : Finset ℕ) :
    ∑ i ∈ T, cf f (b i) ^ 2 ≤ ∫ x, f x * f x ∂(surface 3) := by
  let p : Poly 3 := ∑ i ∈ T, MvPolynomial.C (cf f (b i)) * b i
  have h1 : 0 ≤ ∫ x, (f x - value p x) * (f x - value p x) ∂(surface 3) := integral_nonneg fun x => mul_self_nonneg _
  have h2 : ∫ x, (f x - value p x) * (f x - value p x) ∂(surface 3) = ∫ x, f x * f x ∂(surface 3) - 2 * cf f p + II (p*p) := by
    have e : (fun x => (f x - value p x) * (f x - value p x)) = fun x => (f x * f x - 2 * (f x * value p x)) + value (p*p) x := by
      funext x; simp only [value, map_mul]; ring
    have i12 : Integrable (fun x => f x * f x - 2 * (f x * value p x)) (surface 3) := ((hf.mul hf).int).sub ((hf.mul (BM_val p)).int.const_mul 2)
    rw [e, integral_add i12 (BM_val _).int,
      integral_sub (hf.mul hf).int ((hf.mul (BM_val p)).int.const_mul 2), integral_const_mul]
    rfl
  have h3 : cf f p = ∑ i ∈ T, cf f (b i) ^ 2 := by
    simp only [p]; rw [cf_sum hf]; exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : II (p*p) = ∑ i ∈ T, cf f (b i) ^ 2 := by
    simp only [p, Finset.sum_mul, Finset.mul_sum, II_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · rw [show MvPolynomial.C (cf f (b i)) * b i * (MvPolynomial.C (cf f (b i)) * b i) = MvPolynomial.C (cf f (b i)) * (MvPolynomial.C (cf f (b i)) * (b i * b i)) by ring, II_smul, II_smul, ON_mul hb]
      simp; ring
    · intro j _ hj
      rw [show MvPolynomial.C (cf f (b j)) * b j * (MvPolynomial.C (cf f (b i)) * b i) = MvPolynomial.C (cf f (b j)) * (MvPolynomial.C (cf f (b i)) * (b j * b i)) by ring, II_smul, II_smul, ON_mul hb]
      simp [hj]
    · intro h; exact absurd hi h
  rw [h2, h3, h4] at h1
  linarith

lemma comb3 (F1 F2 F3 : Sphere 3 → ℝ) (h1 : Integrable F1 (surface 3)) (h2 : Integrable F2 (surface 3)) (h3 : Integrable F3 (surface 3)) (a b c : ℝ) :
    (∫ x, F2 x ∂(surface 3)) / a - ((∫ x, F3 x ∂(surface 3)) / b + (∫ x, F1 x ∂(surface 3)) / c)/2 = ∫ x, (F2 x / a - (F3 x / b + F1 x / c)/2) ∂(surface 3) := by
  have k1 : Integrable (fun x => F3 x / b + F1 x / c) (surface 3) := (h3.div_const _).add (h1.div_const _)
  have k2 : Integrable (fun x => (F3 x / b + F1 x / c)/2) (surface 3) := k1.div_const _
  rw [integral_sub (h2.div_const _) k2, integral_div, integral_div, integral_add (h3.div_const _) (h1.div_const _), integral_div, integral_div]

/-- the quadratic form as an iterated integral -/
lemma Q_eq {f} (hf : BM f) {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) {k : ℕ} {S : Finset ℕ}
    (hS : ∀ i, i ∈ S ↔ degree i = k) :
    (∀ x, cf f (ZZ k x) = value (∑ i ∈ S, MvPolynomial.C (cf f (b i)) * b i) x) ∧
    cf f (∑ i ∈ S, MvPolynomial.C (cf f (b i)) * b i) = ∑ i ∈ S, cf f (b i) ^ 2 := by
  constructor
  · intro x
    have : cf f (ZZ k x) = cf f (∑ i ∈ S, MvPolynomial.C (value (b i) x) * b i) := by
      unfold cf; congr 1; funext y; rw [addn hb hS, val_lincomb]
    rw [this, cf_sum hf, val_lincomb]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [cf_sum hf]; exact Finset.sum_congr rfl fun i _ => by ring

lemma Q_main {f} (hf : BM f) {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) (S : ℕ → Finset ℕ)
    (hS : ∀ k i, i ∈ S k ↔ degree i = k) (n : ℕ) (hn : 4 ≤ n) :
    ∑ i ∈ S (n+2), cf f (b i) ^ 2 ≤ 2 * ((n:ℝ)+3) * (∫ x, |f x| ∂(surface 3))^2 + 4/5 * ∫ x, f x * f x ∂(surface 3) := by
  set A := ∫ x, |f x| ∂(surface 3) with hA
  obtain ⟨p1, q1⟩ := Q_eq hf hb (hS n)
  obtain ⟨p2, q2⟩ := Q_eq hf hb (hS (n+2))
  obtain ⟨p3, q3⟩ := Q_eq hf hb (hS (n+4))
  set P1 := ∑ i ∈ S n, MvPolynomial.C (cf f (b i)) * b i
  set P2 := ∑ i ∈ S (n+2), MvPolynomial.C (cf f (b i)) * b i
  set P3 := ∑ i ∈ S (n+4), MvPolynomial.C (cf f (b i)) * b i
  have n0 : (0:ℝ) < n + 1 := by positivity
  have n1 : (0:ℝ) < n + 3 := by positivity
  have n2 : (0:ℝ) < n + 5 := by positivity
  -- pointwise bound on combination
  have key : ∀ x, |value P2 x / (n+3) - (value P3 x / (n+5) + value P1 x / (n+1))/2| ≤ 2 * A := by
    intro x
    rw [← p1, ← p2, ← p3]
    have e : cf f (ZZ (n+2) x) / (n+3) - (cf f (ZZ (n+4) x) / (n+5) + cf f (ZZ n x) / (n+1))/2
        = ∫ y, f y * (chU (dt x y) (n+2) - (chU (dt x y) (n+4) + chU (dt x y) n)/2) ∂(surface 3) := by
      unfold cf
      have i1 := (hf.mul (BM_val (ZZ n x))).int
      have i2 := (hf.mul (BM_val (ZZ (n+2) x))).int
      have i3 := (hf.mul (BM_val (ZZ (n+4) x))).int
      rw [comb3 _ _ _ i1 i2 i3]
      congr 1; funext y
      simp only [ZZ_val]; push_cast
      have m1 : (n:ℝ)+2+1 = n+3 := by ring
      have m2 : (n:ℝ)+4+1 = n+5 := by ring
      rw [m1, m2]
      field_simp
    rw [e, hA, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => abs_nonneg _) (hf.abs.int.const_mul 2) (Filter.Eventually.of_forall fun y => ?_)
    simp only [abs_mul]
    have := chU_comb (dt_bd x y).1 (dt_bd x y).2 n
    nlinarith [abs_nonneg (f y)]
  have key2 : cf f P2 / (n+3) - (cf f P3 / (n+5) + cf f P1 / (n+1))/2 ≤ 2 * A * A := by
    have e : cf f P2 / (n+3) - (cf f P3 / (n+5) + cf f P1 / (n+1))/2
        = ∫ x, f x * (value P2 x / (n+3) - (value P3 x / (n+5) + value P1 x / (n+1))/2) ∂(surface 3) := by
      unfold cf
      have i1 := (hf.mul (BM_val P1)).int
      have i2 := (hf.mul (BM_val P2)).int
      have i3 := (hf.mul (BM_val P3)).int
      rw [comb3 _ _ _ i1 i2 i3]
      congr 1; funext y; ring
    rw [e]
    refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
    have e2 : 2 * A * A = ∫ x, 2 * A * |f x| ∂(surface 3) := by rw [integral_const_mul]
    rw [e2]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => abs_nonneg _) (hf.abs.int.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
    simp only [abs_mul]
    nlinarith [abs_nonneg (f y), key y]
  have hdis : Disjoint (S n) (S (n+4)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [hS] at h1 h2; omega
  have hB := bessel_f hf hb.2.1 (S n ∪ S (n+4))
  rw [Finset.sum_union hdis, ← q1, ← q3] at hB
  rw [← q2]
  have c1 : 0 ≤ cf f P1 := by rw [q1]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have c3 : 0 ≤ cf f P3 := by rw [q3]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  generalize cf f P1 = a1 at *
  generalize cf f P2 = a2 at *
  generalize cf f P3 = a3 at *
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have r1 : a1 / (n+1) * (n+3) ≤ 7/5 * a1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ n0]; nlinarith
  have r3 : a3 / (n+5) * (n+3) ≤ 7/5 * a3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ n2]; nlinarith
  have r2 : a2 = a2 / (n+3) * (n+3) := by field_simp
  have := mul_le_mul_of_nonneg_right key2 n1.le
  nlinarith

lemma hn_eq (p : Poly 3) : harmonicNorm p 1 = ∫ x, |value p x| ∂(surface 3) := by
  unfold harmonicNorm
  rw [eLpNorm_one_eq_lintegral_enorm]
  have := integral_norm_eq_lintegral_enorm (μ := surface 3) (value_cont p).aestronglyMeasurable
  simp only [Real.norm_eq_abs] at this
  exact this.symm

lemma hn_nonneg (p : Poly 3) : 0 ≤ harmonicNorm p 1 := ENNReal.toReal_nonneg

/-- crude bound -/
lemma low_small (k : ℕ) (u : Poly 3) (hu : Harmonic k u) (h1 : II (u*u) = 1) :
    1 ≤ ((k:ℝ)+1)^2 * (∫ x, |value u x| ∂(surface 3))^2 := by
  set A := ∫ x, |value u x| ∂(surface 3) with hA
  have hp : ∀ x, |value u x| ≤ ((k:ℝ)+1)^2 * A := by
    intro x
    rw [← ZZ_rep hu x, hA, ← integral_const_mul]
    unfold II
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => abs_nonneg _) ((BM_val u).abs.int.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
    have e : value (ZZ k x * u) y = value (ZZ k x) y * value u y := by simp [value]
    simp only
    rw [e, abs_mul, ZZ_val, abs_mul]
    have h2 := chU_bd (dt_bd x y).1 (dt_bd x y).2 k
    have h3 : |(k:ℝ)+1| = k+1 := abs_of_pos (by positivity)
    rw [h3]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [sq]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : II (u*u) ≤ ((k:ℝ)+1)^2 * A * A := by
    have e2 : ((k:ℝ)+1)^2 * A * A = ∫ x, ((k:ℝ)+1)^2 * A * |value u x| ∂(surface 3) := by rw [integral_const_mul]
    rw [e2]; unfold II
    refine integral_mono (cont_int (value_cont _)) ((BM_val u).abs.int.const_mul _) fun y => ?_
    have e : value (u * u) y = |value u y| * |value u y| := by rw [abs_mul_abs_self]; simp [value]
    simp only
    rw [e]
    exact mul_le_mul_of_nonneg_right (hp y) (abs_nonneg _)
  rw [h1] at h4
  linarith

lemma low_big {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) (S : ℕ → Finset ℕ)
    (hS : ∀ k i, i ∈ S k ↔ degree i = k) (n : ℕ) (hn : 4 ≤ n) (j : ℕ) (hj : degree j = n+2) :
    1/100 ≤ Real.sqrt ((n:ℝ)+3) * ∫ x, |value (b j) x| ∂(surface 3) := by
  classical
  set u := b j with hu
  set r := Real.sqrt ((n:ℝ)+3) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r * r = (n:ℝ)+3 := Real.mul_self_sqrt (by positivity)
  let f : Sphere 3 → ℝ := fun x => if 10 * r < |value u x| then value u x else 0
  have hmeas : MeasurableSet {x | 10 * r < |value u x|} := measurableSet_lt measurable_const (value_cont u).measurable.abs
  have hf : BM f := by
    obtain ⟨m, M, hM⟩ := BM_val u
    refine ⟨Measurable.ite hmeas m measurable_const, M, fun x => ?_⟩
    simp only [f]; split_ifs
    · exact hM x
    · rw [abs_zero]; exact (abs_nonneg _).trans (hM x)
  set a := ∫ x, f x * f x ∂(surface 3) with ha
  have h1 : cf f u = a := by
    simp only [ha, cf]; congr 1; funext x; simp only [f]; split_ifs <;> simp
  have hQ := Q_main hf hb S hS n hn
  have h2 : a ^ 2 ≤ ∑ i ∈ S (n+2), cf f (b i) ^ 2 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => cf f (b i) ^ 2) (fun i _ => sq_nonneg _) ((hS _ _).2 hj)
  set A := ∫ x, |f x| ∂(surface 3) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  have h3 : 10 * r * A ≤ a := by
    rw [hA, ha, ← integral_const_mul]
    refine integral_mono (hf.abs.int.const_mul _) (hf.mul hf).int fun x => ?_
    simp only [f]; split_ifs with h
    · rw [← abs_mul_abs_self (value u x)]
      exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
    · simp
  have h4 : 100 * (((n:ℝ)+3) * A^2) ≤ a^2 := by
    have := mul_self_le_mul_self (by positivity) h3
    rw [← hr2]; nlinarith
  have ha0 : 0 ≤ a := integral_nonneg fun x => mul_self_nonneg _
  have h5 : a ≤ 5/6 := by
    by_contra hc; push Not at hc
    nlinarith
  have h6 : II (u*u) = 1 := by rw [ON_mul hb.2.1]; simp
  have h7 : II (u*u) ≤ a + 10 * r * ∫ x, |value u x| ∂(surface 3) := by
    rw [← integral_const_mul, ha, ← integral_add (hf.mul hf).int ((BM_val u).abs.int.const_mul _)]
    unfold II
    refine integral_mono (cont_int (value_cont _)) ((hf.mul hf).int.add ((BM_val u).abs.int.const_mul _)) fun x => ?_
    have e : value (u * u) x = value u x * value u x := by simp [value]
    simp only [f, e, Pi.add_apply]; split_ifs with h
    · have := mul_nonneg hr0.le (abs_nonneg (value u x)); linarith
    · push Not at h
      rw [← abs_mul_abs_self (value u x)]
      have := mul_le_mul_of_nonneg_right h (abs_nonneg (value u x)); linarith
  rw [h6] at h7
  linarith

lemma low_all {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) (j : ℕ) :
    1/100 ≤ Real.sqrt ((degree j:ℝ)+1) * harmonicNorm (b j) 1 := by
  obtain ⟨S, hS⟩ := lev_exists hb
  rw [hn_eq]
  by_cases h : 6 ≤ degree j
  · obtain ⟨n, hn⟩ : ∃ n, degree j = n + 2 := ⟨degree j - 2, by omega⟩
    have := low_big hb S hS n (by omega) j hn
    rw [hn]; push_cast
    rw [show (n:ℝ)+2+1 = n+3 by ring]; exact this
  · have h1 := low_small (degree j) (b j) (hb.2.2.1 j) (by rw [ON_mul hb.2.1]; simp)
    have h2 : (degree j : ℝ) ≤ 5 := by exact_mod_cast (by omega : degree j ≤ 5)
    have h3 : (0:ℝ) ≤ degree j := by positivity
    set A := ∫ x, |value (b j) x| ∂(surface 3)
    have hA : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
    have h4 : 1 ≤ Real.sqrt ((degree j:ℝ)+1) := by rw [Real.one_le_sqrt]; linarith
    have h5 : 1 ≤ 6 * A := by
      have : 1 ≤ (6 * A)^2 := by
        have h6 : ((degree j:ℝ)+1)^2 ≤ 36 := by nlinarith
        have := mul_le_mul_of_nonneg_right h6 (sq_nonneg A)
        nlinarith
      nlinarith
    nlinarith

/-- counting: the levels below the degree of j all precede j -/
lemma count_low {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) (j : ℕ) :
    (degree j : ℝ)^3 / 3 ≤ j := by
  obtain ⟨S, hS⟩ := lev_exists hb
  have h1 : ∀ D : ℕ, (D:ℝ)^3/3 ≤ ∑ k ∈ Finset.range D, ((k:ℝ)+1)^2 := by
    intro D
    induction D with
    | zero => simp
    | succ D ih => rw [Finset.sum_range_succ]; push_cast; nlinarith [show (0:ℝ) ≤ D by positivity]
  refine (h1 _).trans ?_
  have h2 : ((Finset.range (degree j)).biUnion S).card = ∑ k ∈ Finset.range (degree j), (S k).card := by
    apply Finset.card_biUnion
    intro x _ y _ hxy
    change Disjoint (S x) (S y)
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [hS] at h1 h2; exact hxy (h1.symm.trans h2)
  have h3 : (Finset.range (degree j)).biUnion S ⊆ Finset.range j := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_range, hS] at hi ⊢
    obtain ⟨k, hk, rfl⟩ := hi
    by_contra hc
    have := hb.1 (not_lt.mp hc); omega
  have h4 := Finset.card_le_card h3
  rw [h2, Finset.card_range] at h4
  have h5 : ((∑ k ∈ Finset.range (degree j), (S k).card : ℕ):ℝ) ≤ j := by exact_mod_cast h4
  push_cast at h5
  rwa [Finset.sum_congr rfl (fun k _ => lev_card hb (hS k))] at h5

lemma deg_le {degree : ℕ → ℕ} {b : ℕ → Poly 3} (hb : OrderedEigenbasis degree b) (j N : ℕ) (hN : 1 ≤ N) (hj : j < N) :
    (degree j : ℝ) + 1 ≤ 3 * (N:ℝ)^((1:ℝ)/3) := by
  have h := count_low hb j
  set t := (N:ℝ)^((1:ℝ)/3) with ht
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht1 : 1 ≤ t := Real.one_le_rpow hN' (by norm_num)
  have ht3 : t^3 = N := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj.le
  have h2 : (degree j : ℝ)^3 ≤ (2*t)^3 := by rw [mul_pow, ht3]; linarith
  have h3 : (degree j : ℝ) ≤ 2 * t := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2
  linarith

lemma lower_half (degree : ℕ → ℕ) (b : ℕ → Poly 3) (hb : OrderedEigenbasis degree b) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c*(N : ℝ)^((5 : ℝ)/6) ≤ cumulative b N := by
  refine ⟨1/200, by norm_num, fun N hN => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set s := (N:ℝ)^((1:ℝ)/6) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hN' _
  have hs2 : s * s = (N:ℝ)^((1:ℝ)/3) := by rw [hs, ← Real.rpow_add hN']; norm_num
  have h56 : (N:ℝ)^((5:ℝ)/6) * s = N := by rw [hs, ← Real.rpow_add hN']; norm_num
  have h1 : ∀ j ∈ Finset.range N, 1/200 / s ≤ harmonicNorm (b j) 1 := by
    intro j hj
    have h2 := deg_le hb j N hN (Finset.mem_range.mp hj)
    have h3 := low_all hb j
    have h4 : Real.sqrt ((degree j:ℝ)+1) ≤ 2 * s := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← hs2] at h2; nlinarith⟩
    rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_right h4 (hn_nonneg (b j))
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  unfold cumulative
  refine le_trans (le_of_eq ?_) h2
  field_simp
  linarith

/-! ## Upper bound: assembly from per-level families -/

lemma harm_smul {k : ℕ} {u : Poly 3} (a : ℝ) (hu : Harmonic k u) : Harmonic k (MvPolynomial.C a * u) := by
  constructor
  · have := (MvPolynomial.isHomogeneous_C (Fin (3+1)) a).mul hu.1
    rw [zero_add] at this; exact this
  · have h : Lap u = 0 := hu.2
    have : Lap (MvPolynomial.C a * u) = MvPolynomial.C a * Lap u := by
      simp only [Lap, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero, Finset.mul_sum]
    change Lap _ = 0
    rw [this, h, mul_zero]
lemma harm_sub {k : ℕ} {u v : Poly 3} (hu : Harmonic k u) (hv : Harmonic k v) : Harmonic k (u - v) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  change Lap _ = 0
  rw [Lap_sub, show Lap u = 0 from hu.2, show Lap v = 0 from hv.2, sub_zero]
lemma harm_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Poly 3) (h : ∀ i ∈ s, Harmonic k (f i)) : Harmonic k (∑ i ∈ s, f i) := by
  refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => (h i hi).1, ?_⟩
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => (h i hi).2

lemma hom_eval {k : ℕ} {p : Poly 3} (hp : p.IsHomogeneous k) (c : ℝ) (v : Fin (3+1) → ℝ) :
    MvPolynomial.eval (fun i => c * v i) p = c^k * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
  have h2 : ∑ i, d i = k := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, h2]; ring

lemma harm_zero {k : ℕ} {r : Poly 3} (hr : Harmonic k r) (h0 : II (r*r) = 0) : r = 0 := by
  have h1 : ∀ x : Sphere 3, value r x = 0 := by
    intro x
    have h2 : ∀ s : ℝ, 0 ≤ s^2 * ((k:ℝ)+1)^2 - 2 * s * value r x := by
      intro s
      have h3 := II_sq_nonneg (r - MvPolynomial.C s * ZZ k x)
      have e : (r - MvPolynomial.C s * ZZ k x) * (r - MvPolynomial.C s * ZZ k x) = r * r - MvPolynomial.C (2*s) * (ZZ k x * r) + MvPolynomial.C (s^2) * (ZZ k x * ZZ k x) := by
        rw [map_mul, map_pow, ← C2]; ring
      rw [e, II_add, II_sub, II_smul, II_smul, h0, ZZ_rep hr, ZZ_rep (ZZ_H k x), ZZ_diag] at h3
      linarith
    have h4 := h2 (value r x / ((k:ℝ)+1)^2)
    have h5 : (value r x / ((k:ℝ)+1)^2)^2 * ((k:ℝ)+1)^2 - 2 * (value r x / ((k:ℝ)+1)^2) * value r x = - ((value r x)^2 / ((k:ℝ)+1)^2) := by
      field_simp; ring
    rw [h5] at h4
    have h6 : (value r x)^2 / ((k:ℝ)+1)^2 ≤ 0 := by linarith
    have h7 : 0 ≤ (value r x)^2 / ((k:ℝ)+1)^2 := by positivity
    have h8 := le_antisymm h6 h7
    rw [div_eq_zero_iff] at h8
    rcases h8 with h8 | h8
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h8
    · exact absurd h8 (by positivity)
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  let y : Ambient 3 := WithLp.toLp 2 v
  obtain ⟨x, c, hxc⟩ : ∃ x : Sphere 3, ∃ c : ℝ, ∀ i, v i = c * x.1 i := by
    by_cases hy : y = 0
    · refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, 0, fun i => ?_⟩
      have := congrArg (fun z : Ambient 3 => z i) hy
      simpa [y] using this
    · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      refine ⟨⟨(‖y‖)⁻¹ • y, by simp [norm_smul, hn]⟩, ‖y‖, fun i => ?_⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have h2 := h1 x
  rw [show v = fun i => c * x.1 i from funext hxc, hom_eval hr.1 c]
  unfold value at h2
  rw [h2, mul_zero]

/-- offsets of the levels -/
def TT : ℕ → ℕ
  | 0 => 0
  | (k+1) => TT k + (k+1)^2
lemma TT_mono : StrictMono TT := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h : 0 < (k+1)^2 := by positivity
  show TT k < TT k + (k+1)^2
  omega
lemma lv_ex (n : ℕ) : ∃ k, TT k ≤ n ∧ n < TT (k+1) := by
  induction n with
  | zero => exact ⟨0, by simp [TT]⟩
  | succ n ih =>
    obtain ⟨k, h1, h2⟩ := ih
    by_cases h : n + 1 < TT (k+1)
    · exact ⟨k, by omega, h⟩
    · refine ⟨k+1, by omega, ?_⟩
      have := TT_mono (Nat.lt_succ_self (k+1))
      simp only [Nat.succ_eq_add_one] at this
      omega
noncomputable def lv (n : ℕ) : ℕ := (lv_ex n).choose
lemma lv_spec (n) : TT (lv n) ≤ n ∧ n < TT (lv n + 1) := (lv_ex n).choose_spec
lemma lv_uniq {n k : ℕ} (h1 : TT k ≤ n) (h2 : n < TT (k+1)) : lv n = k := by
  obtain ⟨h3, h4⟩ := lv_spec n
  have h5 : lv n < k + 1 := TT_mono.lt_iff_lt.mp (lt_of_le_of_lt h3 h2)
  have h6 : k < lv n + 1 := TT_mono.lt_iff_lt.mp (lt_of_le_of_lt h1 h4)
  omega

def LevelFam (w : ℕ → ℕ → Poly 3) : Prop := ∀ k, (∀ i < (k+1)^2, ∀ j < (k+1)^2, II (w k i * w k j) = if i = j then 1 else 0) ∧
  (∀ i < (k+1)^2, Harmonic k (w k i))

noncomputable def glue (w : ℕ → ℕ → Poly 3) (n : ℕ) : Poly 3 := w (lv n) (n - TT (lv n))
lemma glue_at (w) (k i : ℕ) (hi : i < (k+1)^2) : lv (TT k + i) = k ∧ glue w (TT k + i) = w k i := by
  have h : lv (TT k + i) = k := lv_uniq (by omega) (by simp only [TT]; omega)
  exact ⟨h, by unfold glue; rw [h]; congr 1; omega⟩
lemma idx_lt (n) : n - TT (lv n) < (lv n + 1)^2 := by
  obtain ⟨h3, h4⟩ := lv_spec n
  simp only [TT] at h4; omega

lemma II_comm (p q : Poly 3) : II (p*q) = II (q*p) := by rw [mul_comm]

lemma fam_span {k : ℕ} {f : ℕ → Poly 3} (h1 : ∀ i < (k+1)^2, ∀ j < (k+1)^2, II (f i * f j) = if i = j then 1 else 0)
    (h2 : ∀ i < (k+1)^2, Harmonic k (f i)) {p : Poly 3} (hp : Harmonic k p) :
    p = ∑ i ∈ Finset.range ((k+1)^2), MvPolynomial.C (II (p * f i)) * f i := by
  set M := (k+1)^2 with hM
  set r := p - ∑ i ∈ Finset.range M, MvPolynomial.C (II (p * f i)) * f i with hr
  have hrH : Harmonic k r := harm_sub hp (harm_sum _ _ fun i hi => harm_smul _ (h2 i (Finset.mem_range.mp hi)))
  have hro : ∀ j < M, II (r * f j) = 0 := by
    intro j hj
    rw [hr, sub_mul, II_sub, Finset.sum_mul, II_sum, Finset.sum_eq_single j]
    · rw [mul_assoc, II_smul, h1 j hj j hj]; simp
    · intro i hi hij; rw [mul_assoc, II_smul, h1 i (Finset.mem_range.mp hi) j hj]; simp [hij]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  by_cases h0 : II (r*r) = 0
  · exact sub_eq_zero.mp (harm_zero hrH h0)
  · exfalso
    have hpos : 0 < II (r*r) := lt_of_le_of_ne (II_sq_nonneg r) (Ne.symm h0)
    set c := (Real.sqrt (II (r*r)))⁻¹ with hc
    have hc2 : c * c * II (r*r) = 1 := by
      have := Real.mul_self_sqrt hpos.le
      have h3 : Real.sqrt (II (r*r)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [hc]; field_simp; rw [sq]; linarith
    let g : Fin (M+1) → Poly 3 := fun i => if i.1 < M then f i.1 else MvPolynomial.C c * r
    have hg : Orthonormal g := by
      constructor
      · intro i; rw [scalar_II]; simp only [g]; split_ifs with h
        · rw [h1 _ h _ h]; simp
        · rw [show MvPolynomial.C c * r * (MvPolynomial.C c * r) = MvPolynomial.C (c*c) * (r*r) by rw [map_mul]; ring, II_smul, hc2]
      · intro i j hij; rw [scalar_II]; simp only [g]; split_ifs with h h' h'
        · rw [h1 _ h _ h', if_neg (fun h => hij (Fin.ext h))]
        · rw [mul_comm, mul_assoc, II_smul, hro _ h, mul_zero]
        · rw [mul_assoc, II_smul, hro _ h', mul_zero]
        · exact absurd (Fin.ext (by omega)) hij
    have h5 := bessel_card hg k Finset.univ (fun i _ => by
      simp only [g]; split_ifs with h
      · exact h2 _ h
      · exact harm_smul _ hrH)
    simp only [Finset.card_univ, Fintype.card_fin, hM] at h5
    push_cast at h5; linarith

lemma glue_OEB {w} (hw : LevelFam w) : OrderedEigenbasis lv (glue w) := by
  have hH : ∀ n, Harmonic (lv n) (glue w n) := fun n => (hw _).2 _ (idx_lt n)
  refine ⟨?_, ⟨?_, ?_⟩, hH, ?_⟩
  · intro a b hab
    by_contra hc; push Not at hc
    have h1 := (lv_spec a).1
    have h2 := (lv_spec b).2
    have h3 := TT_mono.monotone (show lv b + 1 ≤ lv a by omega)
    omega
  · intro i; rw [scalar_II]; unfold glue; rw [(hw _).1 _ (idx_lt i) _ (idx_lt i)]; simp
  · intro i j hij; rw [scalar_II]
    rcases lt_trichotomy (lv i) (lv j) with h | h | h
    · exact orth_low _ _ h _ _ (hH j) (hH i).1
    · unfold glue
      have h1 := idx_lt i
      have h2 := idx_lt j
      have h3 := (lv_spec i).1
      have h4 := (lv_spec j).1
      rw [h] at h1 h3 ⊢
      rw [(hw _).1 _ h1 _ h2, if_neg]; omega
    · rw [II_comm]; exact orth_low _ _ h _ _ (hH i) (hH j).1
  · intro k p hp
    rw [fam_span (hw k).1 (hw k).2 hp]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨TT k + i, ?_⟩)
    exact glue_at w k i (Finset.mem_range.mp hi)

lemma upper_of_core (w : ℕ → ℕ → Poly 3) (hw : LevelFam w) (C : ℝ) (hC : 0 < C)
    (hs : ∀ k : ℕ, ∑ i ∈ Finset.range ((k+1)^2), harmonicNorm (w k i) 1 ≤ C * (((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1))) :
    ∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 3, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → cumulative b N ≤ C*(N : ℝ)^((5 : ℝ)/6) := by
  refine ⟨lv, glue w, glue_OEB hw, 18 * C, by positivity, fun N hN => ?_⟩
  have h1 : ∀ k : ℕ, cumulative (glue w) (TT k) ≤ C * ((k:ℝ)^2 * Real.sqrt k) := by
    intro k
    induction k with
    | zero => simp [cumulative, TT]
    | succ k ih =>
      have e : cumulative (glue w) (TT (k+1)) = cumulative (glue w) (TT k) + ∑ i ∈ Finset.range ((k+1)^2), harmonicNorm (w k i) 1 := by
        unfold cumulative
        rw [TT, Finset.sum_range_add]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by rw [(glue_at w k i (Finset.mem_range.mp hi)).2]
      rw [e]; push_cast
      have h2 : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
      have h3 : (0:ℝ) ≤ k := by positivity
      have h4 : (k:ℝ)^2 * Real.sqrt k + ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) ≤ ((k:ℝ)+1)^2 * Real.sqrt ((k:ℝ)+1) := by
        have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (k:ℝ))
        nlinarith [mul_nonneg h3 (Real.sqrt_nonneg ((k:ℝ)+1))]
      have := mul_le_mul_of_nonneg_left h4 hC.le
      linarith [hs k]
  obtain ⟨h2, h3⟩ := lv_spec (N-1)
  set D := lv (N-1)
  have h4 : cumulative (glue w) N ≤ cumulative (glue w) (TT (D+1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => hn_nonneg _
  have h5 := h1 (D+1)
  have h6 := deg_le (glue_OEB hw) (N-1) N hN (by omega)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set s := (N:ℝ)^((1:ℝ)/6) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hN' _
  have hs2 : (N:ℝ)^((1:ℝ)/3) = s^2 := by rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]; norm_num
  have hs5 : (N:ℝ)^((5:ℝ)/6) = s^5 := by rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]; norm_num
  rw [hs2] at h6
  rw [hs5]
  push_cast at h5
  have h7 : Real.sqrt ((D:ℝ)+1) ≤ 2 * s := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h8 : ((D:ℝ)+1)^2 ≤ (3 * s^2)^2 := pow_le_pow_left₀ (by positivity) h6 2
  have h9 : ((D:ℝ)+1)^2 * Real.sqrt ((D:ℝ)+1) ≤ (3*s^2)^2 * (2 * s) := mul_le_mul h8 h7 (Real.sqrt_nonneg _) (by positivity)
  have h10 := mul_le_mul_of_nonneg_left h9 hC.le
  calc _ ≤ _ := h4
    _ ≤ _ := h5
    _ ≤ _ := h10
    _ = _ := by ring

/-- A family of `(k+1)^2` harmonics representing the reproducing kernel is orthonormal. -/
lemma kernel_ON {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hc : Fintype.card ι = (k+1)^2) (f : ι → Poly 3)
    (hf : ∀ i, Harmonic k (f i))
    (hK : ∀ x y, ∑ i, value (f i) x * value (f i) y = value (ZZ k x) y) (i j : ι) :
    II (f i * f j) = if i = j then 1 else 0 := by
  have h1 : ∀ j x, value (f j) x = ∑ i, value (f i) x * II (f i * f j) := by
    intro j x
    rw [← ZZ_rep (hf j) x]
    have : II (ZZ k x * f j) = II (∑ i, MvPolynomial.C (value (f i) x) * (f i * f j)) := by
      apply II_congr; intro y
      have := hK x y
      simp only [value, map_mul, map_sum, MvPolynomial.eval_C] at this ⊢
      rw [← this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, II_sum]
    exact Finset.sum_congr rfl fun i _ => II_smul _ _
  have h2 : ∀ j, II (f j * f j) = ∑ i, II (f i * f j) ^ 2 := by
    intro j
    have : II (f j * f j) = II (∑ i, MvPolynomial.C (II (f i * f j)) * (f i * f j)) := by
      apply II_congr; intro y
      have := h1 j y
      have e : value (∑ i, MvPolynomial.C (II (f i * f j)) * (f i * f j)) y = (∑ i, value (f i) y * II (f i * f j)) * value (f j) y := by
        simp only [value, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, ← this]; simp [value]
    rw [this, II_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [II_smul]; ring
  have h3 : ∑ j, II (f j * f j) = ((k:ℝ)+1)^2 := by
    rw [← II_sum]
    have : II (∑ i, f i * f i) = II (MvPolynomial.C (((k:ℝ)+1)^2) * 1) := by
      apply II_congr; intro x
      have := hK x x
      rw [ZZ_diag] at this
      simp only [value, map_mul, map_sum, MvPolynomial.eval_C, map_one, mul_one] at this ⊢
      exact this
    rw [this, II_smul, II_one, mul_one]
  have h4 : ∀ j, II (f j * f j) ≤ 1 := by
    intro j
    have h5 : II (f j * f j) ^ 2 ≤ II (f j * f j) := by
      conv_rhs => rw [h2 j]
      exact Finset.single_le_sum (f := fun i => II (f i * f j) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    by_contra h; push Not at h; nlinarith
  have h5 : ∑ j : ι, (1 - II (f j * f j)) = 0 := by
    rw [Finset.sum_sub_distrib, h3]; simp [hc]
  have h6 : ∀ j, II (f j * f j) = 1 := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by linarith [h4 j])).mp h5 j (Finset.mem_univ j)
    linarith
  split_ifs with hij
  · rw [hij, h6]
  · have h7 := h2 j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h6] at h7
    have h8 : ∑ i ∈ Finset.univ.erase j, II (f i * f j) ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h8 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this

/-- change of basis by a real orthogonal matrix preserves the kernel identity -/
lemma kernel_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (O : ι → ι → ℝ)
    (hO : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) (d : ι → ι → Poly 3) (x y : Sphere 3) :
    ∑ p : ι × ι, value (∑ q : ι × ι, MvPolynomial.C (O p.1 q.1 * O p.2 q.2) * d q.1 q.2) x *
        value (∑ q : ι × ι, MvPolynomial.C (O p.1 q.1 * O p.2 q.2) * d q.1 q.2) y
      = ∑ q : ι × ι, value (d q.1 q.2) x * value (d q.1 q.2) y := by
  have e : ∀ (p : ι × ι) z, value (∑ q : ι × ι, MvPolynomial.C (O p.1 q.1 * O p.2 q.2) * d q.1 q.2) z = ∑ q : ι × ι, O p.1 q.1 * O p.2 q.2 * value (d q.1 q.2) z := by
    intro p z; simp [value]
  simp only [e, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ q' : ι × ι, ∑ p : ι × ι, O p.1 q.1 * O p.2 q.2 * value (d q.1 q.2) x * (O p.1 q'.1 * O p.2 q'.2 * value (d q'.1 q'.2) y)
      = (if q.1 = q'.1 then 1 else 0) * (if q.2 = q'.2 then 1 else 0) * (value (d q.1 q.2) x * value (d q'.1 q'.2) y) := by
    intro q'
    rw [← hO, ← hO, Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun q' _ => h q', Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    by_cases h1 : q.1 = q'.1
    · have h2 : q.2 ≠ q'.2 := fun h2 => hq' (Prod.ext h1.symm h2.symm)
      simp [h2]
    · simp [h1]
  · simp

/-- Reduction: kernel families with small total norm suffice. -/
lemma core_of_kernel (C : ℝ) (h : ∀ k : ℕ, ∃ f : Fin (k+1) × Fin (k+1) → Poly 3, (∀ i, Harmonic k (f i)) ∧
      (∀ x y, ∑ i, value (f i) x * value (f i) y = value (ZZ k x) y) ∧
      ∑ i, harmonicNorm (f i) 1 ≤ C * (((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1))) :
    ∃ w : ℕ → ℕ → Poly 3, LevelFam w ∧
      ∀ k : ℕ, ∑ i ∈ Finset.range ((k+1)^2), harmonicNorm (w k i) 1 ≤ C * (((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1)) := by
  choose f h1 h2 h3 using h
  have hc : ∀ k : ℕ, Fintype.card (Fin (k+1) × Fin (k+1)) = (k+1)^2 := fun k => by simp [sq]
  let e : ∀ k : ℕ, Fin ((k+1)^2) ≃ Fin (k+1) × Fin (k+1) := fun k => (Fintype.equivFinOfCardEq (hc k)).symm
  let w : ℕ → ℕ → Poly 3 := fun k i => if hi : i < (k+1)^2 then f k (e k ⟨i, hi⟩) else 0
  refine ⟨w, fun k => ⟨fun i hi j hj => ?_, fun i hi => ?_⟩, fun k => ?_⟩
  · simp only [w, dif_pos hi, dif_pos hj]
    rw [kernel_ON (hc k) (f k) (h1 k) (h2 k)]
    simp [Fin.ext_iff]
  · simp only [w, dif_pos hi]; exact h1 k _
  · rw [Finset.sum_range]
    refine le_trans (le_of_eq ?_) (h3 k)
    rw [← Equiv.sum_comp (e k)]
    exact Finset.sum_congr rfl fun i _ => by simp only [w, dif_pos i.2]

/-! ## Complex integration by parts and two exact integrals -/

abbrev CP := MvPolynomial (Fin (3+1)) ℂ
noncomputable def cval (p : CP) (x : Sphere 3) : ℂ := MvPolynomial.eval (fun i => ((x.1 i : ℝ) : ℂ)) p
noncomputable def IC (p : CP) : ℂ := ∫ x, cval p x ∂(surface 3)
noncomputable def up (p : Poly 3) : CP := MvPolynomial.map Complex.ofRealHom p

lemma cval_up (p : Poly 3) (x) : cval (up p) x = ((value p x : ℝ) : ℂ) := by
  unfold cval up value
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; push_cast; rfl
  | mul_X p n hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.eval_X]; push_cast; rfl

lemma cval_cont (p : CP) : Continuous (cval p) := by
  unfold cval
  have h : Continuous fun v : Fin (3+1) → ℂ => MvPolynomial.eval v p := MvPolynomial.continuous_eval p
  exact h.comp (by fun_prop)

lemma contC_int {f : Sphere 3 → ℂ} (hf : Continuous f) : Integrable f (surface 3) := by
  have := surf_prob
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma IC_add (p q : CP) : IC (p + q) = IC p + IC q := by
  unfold IC
  rw [← integral_add (contC_int (cval_cont p)) (contC_int (cval_cont q))]
  simp [cval]
lemma IC_smul (a : ℂ) (q : CP) : IC (MvPolynomial.C a * q) = a * IC q := by
  unfold IC
  rw [← integral_const_mul]
  simp [cval]
noncomputable def ICL : CP →ₗ[ℂ] ℂ := ⟨⟨IC, IC_add⟩, by intro r x; rw [MvPolynomial.smul_eq_C_mul]; exact IC_smul r x⟩
lemma IC_sub (p q : CP) : IC (p - q) = IC p - IC q := map_sub ICL p q
lemma IC_sum {ι : Type*} (s : Finset ι) (f : ι → CP) : IC (∑ i ∈ s, f i) = ∑ i ∈ s, IC (f i) := map_sum ICL f s
lemma IC_zero : IC 0 = 0 := map_zero ICL
lemma IC_congr {p q : CP} (h : ∀ x, cval p x = cval q x) : IC p = IC q := by
  unfold IC; congr 1; funext x; exact h x
lemma IC_one : IC 1 = 1 := by have := surf_prob; simp [IC, cval]
lemma IC_up (p : Poly 3) : IC (up p) = ((II p : ℝ) : ℂ) := by
  unfold IC II; simp only [cval_up]; exact integral_ofReal

lemma CP_split (p : CP) : ∃ a b : Poly 3, p = up a + MvPolynomial.C Complex.I * up b := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    refine ⟨MvPolynomial.C z.re, MvPolynomial.C z.im, ?_⟩
    simp only [up, MvPolynomial.map_C, ← map_mul, ← map_add]
    congr 1
    simp only [Complex.ofRealHom_eq_coe]
    rw [mul_comm]; exact (Complex.re_add_im z).symm
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨a', b', rfl⟩ := hq
    exact ⟨a + a', b + b', by simp only [up, map_add]; ring⟩
  | mul_X p n hp =>
    obtain ⟨a, b, rfl⟩ := hp
    exact ⟨a * MvPolynomial.X n, b * MvPolynomial.X n, by simp only [up, map_mul, MvPolynomial.map_X]; ring⟩

lemma rotC (i j : Fin (3+1)) (hij : i ≠ j) (q : CP) :
    IC (MvPolynomial.X i * MvPolynomial.pderiv j q - MvPolynomial.X j * MvPolynomial.pderiv i q) = 0 := by
  obtain ⟨a, b, rfl⟩ := CP_split q
  have e : ∀ c : Poly 3, MvPolynomial.X i * MvPolynomial.pderiv j (up c) - MvPolynomial.X j * MvPolynomial.pderiv i (up c)
      = up (MvPolynomial.X i * MvPolynomial.pderiv j c - MvPolynomial.X j * MvPolynomial.pderiv i c) := by
    intro c; simp only [up, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
  have e2 : ∀ c : Poly 3, IC (up (MvPolynomial.X i * MvPolynomial.pderiv j c - MvPolynomial.X j * MvPolynomial.pderiv i c)) = 0 := by
    intro c; rw [IC_up]
    have : II (MvPolynomial.X i * MvPolynomial.pderiv j c - MvPolynomial.X j * MvPolynomial.pderiv i c) = 0 := rot_deriv i j hij c
    rw [this]; simp
  have e3 : MvPolynomial.X i * MvPolynomial.pderiv j (up a + MvPolynomial.C Complex.I * up b) - MvPolynomial.X j * MvPolynomial.pderiv i (up a + MvPolynomial.C Complex.I * up b)
      = (MvPolynomial.X i * MvPolynomial.pderiv j (up a) - MvPolynomial.X j * MvPolynomial.pderiv i (up a))
        + MvPolynomial.C Complex.I * (MvPolynomial.X i * MvPolynomial.pderiv j (up b) - MvPolynomial.X j * MvPolynomial.pderiv i (up b)) := by
    simp only [map_add, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e3, IC_add, IC_smul, e, e, e2, e2]; simp

lemma ibpC_alg (v D : Fin (3+1) → ℂ) (q d : ℂ) (i : Fin (3+1)) (hs : ∑ j, v j ^ 2 = 1) (he : ∑ j, v j * D j = d * q) :
    (d+3) * (v i * q) - D i = ∑ j, (v i * (v j * D j + q * 1) - v j * (v j * D i + q * (if i = j then 1 else 0))) := by
  have e1 : ∑ j, (v i * (v j * D j + q * 1) - v j * (v j * D i + q * (if i = j then 1 else 0)))
      = v i * (∑ j, v j * D j) + 4 * (v i * q) - (∑ j, v j ^ 2) * D i - v i * q := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ j, v j * (v j * D i) = ∑ j, v j ^ 2 * D i := Finset.sum_congr rfl fun j _ => by ring
    rw [this]; push_cast; ring
  rw [e1, hs, he]; ring

lemma sph_sqC (x : Sphere 3) : ∑ i : Fin (3+1), ((x.1 i : ℝ) : ℂ) ^ 2 = 1 := by
  have := congrArg (fun r : ℝ => (r : ℂ)) (sph_sq x)
  push_cast at this; exact this

lemma ibpC (i : Fin (3+1)) (d : ℕ) (q : CP) (hq : q.IsHomogeneous d) :
    ((d:ℂ) + 3) * IC (MvPolynomial.X i * q) = IC (MvPolynomial.pderiv i q) := by
  have h1 : ∀ j, IC (MvPolynomial.X i * MvPolynomial.pderiv j (MvPolynomial.X j * q) - MvPolynomial.X j * MvPolynomial.pderiv i (MvPolynomial.X j * q)) = 0 := by
    intro j
    by_cases hij : i = j
    · subst hij; rw [sub_self, IC_zero]
    · exact rotC i j hij _
  have h2 := Finset.sum_eq_zero (fun j (_ : j ∈ Finset.univ) => h1 j)
  rw [← IC_sum] at h2
  have h3 : IC (MvPolynomial.C ((d:ℂ)+3) * (MvPolynomial.X i * q) - MvPolynomial.pderiv i q) = 0 := by
    rw [← h2]
    apply IC_congr
    intro x
    have he := congrArg (fun p => cval p x) hq.sum_X_mul_pderiv
    simp only [cval, map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at he
    have := ibpC_alg (fun j => ((x.1 j : ℝ) : ℂ)) (fun j => MvPolynomial.eval (fun i => ((x.1 i : ℝ) : ℂ)) (MvPolynomial.pderiv j q)) _ d i (sph_sqC x) he
    simp only [cval, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [this]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst hij
      simp [Derivation.leibniz]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, hij, hji]
  rw [IC_sub, IC_smul] at h3
  exact sub_eq_zero.mp h3

noncomputable def lf (l : Fin (3+1) → ℂ) : CP := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
lemma lf_hom (l) : (lf l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    have := (MvPolynomial.isHomogeneous_C (Fin (3+1)) (l i)).mul (MvPolynomial.isHomogeneous_X ℂ i)
    rw [zero_add] at this; exact this
lemma pd_lf (l) (i : Fin (3+1)) : MvPolynomial.pderiv i (lf l) = MvPolynomial.C (l i) := by
  simp only [lf, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_zero, add_zero, smul_eq_mul, mul_zero, Pi.single_apply, mul_ite, mul_one]
  rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

/-- `∫ λ^k μ^k = (l·r/2)^k/(k+1)` for an isotropic linear form `λ`. -/
lemma int_pow_lf (l r : Fin (3+1) → ℂ) (hl : ∑ i, l i * l i = 0) (k : ℕ) :
    ((k:ℂ)+1) * IC (lf l ^ k * lf r ^ k) = ((∑ i, l i * r i)/2)^k := by
  induction k with
  | zero => simp [IC_one]
  | succ k ih =>
    have hq : (lf l ^ k * lf r ^ (k+1)).IsHomogeneous (k + (k+1)) := by
      have := ((lf_hom l).pow k).mul ((lf_hom r).pow (k+1)); simpa using this
    have h1 : (((k + (k+1) : ℕ):ℂ) + 3) * IC (lf l ^ (k+1) * lf r ^ (k+1)) = IC (∑ i, MvPolynomial.C (l i) * MvPolynomial.pderiv i (lf l ^ k * lf r ^ (k+1))) := by
      rw [show lf l ^ (k+1) * lf r ^ (k+1) = ∑ i, MvPolynomial.C (l i) * (MvPolynomial.X i * (lf l ^ k * lf r ^ (k+1))) by
        rw [pow_succ (lf l), mul_comm (lf l ^ k), mul_assoc]
        conv_lhs => rw [show lf l * (lf l ^ k * lf r ^ (k+1)) = (∑ i, MvPolynomial.C (l i) * MvPolynomial.X i) * (lf l ^ k * lf r ^ (k+1)) from rfl]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring]
      rw [IC_sum, IC_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [IC_smul, IC_smul, ← ibpC i _ _ hq]; ring
    have h2 : ∑ i, MvPolynomial.C (l i) * MvPolynomial.pderiv i (lf l ^ k * lf r ^ (k+1))
        = MvPolynomial.C (((k:ℂ)+1) * ∑ i, l i * r i) * (lf l ^ k * lf r ^ k) := by
      have e : ∀ i, MvPolynomial.C (l i) * MvPolynomial.pderiv i (lf l ^ k * lf r ^ (k+1))
          = MvPolynomial.C (l i * r i) * (((k:CP)+1) * (lf l ^ k * lf r ^ k)) + MvPolynomial.C (l i * l i) * ((k:CP) * lf l ^ (k-1) * lf r ^ (k+1)) := by
        intro i
        simp only [Derivation.leibniz, Derivation.leibniz_pow, pd_lf, smul_eq_mul, nsmul_eq_mul, map_mul, Nat.add_sub_cancel]
        push_cast; ring
      simp only [e]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, hl]
      simp only [map_mul, map_add, map_natCast, map_one, map_zero]; ring
    rw [h2, IC_smul] at h1
    have h3 : (((k + (k+1) : ℕ):ℂ) + 3) = 2 * (((k+1:ℕ):ℂ)+1) := by push_cast; ring
    rw [h3] at h1
    have h4 : (((k+1:ℕ):ℂ)+1) * IC (lf l ^ (k+1) * lf r ^ (k+1)) = (∑ i, l i * r i)/2 * (((k:ℂ)+1) * IC (lf l ^ k * lf r ^ k)) := by
      linear_combination h1 / 2
    rw [h4, ih, pow_succ]; ring

noncomputable def nsqC : CP := ∑ i, MvPolynomial.X i * MvPolynomial.X i
lemma cval_nsqC (x) : cval nsqC x = 1 := by
  rw [← sph_sqC x]; simp [cval, nsqC, sq]

/-- moments of a quadratic form of character type are Chebyshev values -/
lemma int_pow_quad (c : ℝ) (G : CP) (hG : G.IsHomogeneous 2)
    (hL : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i G) = MvPolynomial.C (8 * (c:ℂ)))
    (hN : ∑ i, MvPolynomial.pderiv i G * MvPolynomial.pderiv i G = MvPolynomial.C (8 * (c:ℂ)) * G - MvPolynomial.C 4 * nsqC) :
    ∀ n : ℕ, ((n:ℂ)+1) * IC (G^n) = ((chU c n : ℝ) : ℂ) := by
  have hE := hG.sum_X_mul_pderiv
  have rec0 : ∀ n : ℕ, (4 * (n:ℂ) + 8) * IC (G^(n+1)) = 8 * c * IC (G^n) + n * (8 * c * IC (G^n) - 4 * IC (G^(n-1))) := by
    intro n
    have hh : ∀ i, (MvPolynomial.pderiv i G * G^n).IsHomogeneous (1 + 2 * n) := fun i => (hG.pderiv (i := i)).mul (hG.pow n)
    have h1 : (((1 + 2*n : ℕ):ℂ) + 3) * IC (∑ i, MvPolynomial.X i * (MvPolynomial.pderiv i G * G^n)) = IC (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i G * G^n)) := by
      rw [IC_sum, IC_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => ibpC i _ _ (hh i)
    have h2 : ∑ i, MvPolynomial.X i * (MvPolynomial.pderiv i G * G^n) = MvPolynomial.C 2 * G^(n+1) := by
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, hE, nsmul_eq_mul, pow_succ]
      rw [show ((2:ℕ):CP) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]; ring
    have h3 : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i G * G^n) = MvPolynomial.C (8 * (c:ℂ)) * G^n + MvPolynomial.C (n:ℂ) * (G^(n-1) * (MvPolynomial.C (8 * (c:ℂ)) * G - MvPolynomial.C 4 * nsqC)) := by
      rw [← hN, ← hL, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_natCast]; ring
    have h4 : IC (MvPolynomial.C (n:ℂ) * (G^(n-1) * (MvPolynomial.C (8 * (c:ℂ)) * G - MvPolynomial.C 4 * nsqC))) = n * (8 * c * IC (G^n) - 4 * IC (G^(n-1))) := by
      rw [IC_smul]
      cases n with
      | zero => simp
      | succ m =>
        congr 1
        rw [← IC_smul, ← IC_smul, ← IC_sub]
        apply IC_congr; intro x
        have := cval_nsqC x
        simp only [cval, map_sub, map_mul, map_pow, MvPolynomial.eval_C, Nat.add_sub_cancel] at this ⊢
        rw [this]; ring
    rw [h2, h3, IC_add, h4, IC_smul, IC_smul] at h1
    rw [← h1]; push_cast; ring
  have key : ∀ n : ℕ, ((n:ℂ)+1) * IC (G^n) = ((chU c n : ℝ) : ℂ) ∧ ((n:ℂ)+2) * IC (G^(n+1)) = ((chU c (n+1) : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      have h := rec0 0
      simp only [pow_zero, IC_one, Nat.cast_zero, zero_mul, add_zero, mul_zero, zero_add, mul_one] at h ⊢
      refine ⟨by simp [chU], ?_⟩
      simp only [chU]; push_cast; linear_combination h / 4
    | succ n ih =>
      refine ⟨by push_cast; linear_combination ih.2, ?_⟩
      have h := rec0 (n+1)
      simp only [Nat.add_sub_cancel] at h
      rw [show chU c (n+1+1) = 2 * (c * chU c (n+1)) - chU c n from rfl]
      push_cast at h ⊢
      rw [← ih.1, ← ih.2]
      linear_combination h / 4
  exact fun n => (key n).1

/-! ## SU(2) coordinates and the lifted family -/

noncomputable def z1 (x : Sphere 3) : ℂ := ((x.1 0 : ℝ) : ℂ) + Complex.I * ((x.1 1 : ℝ) : ℂ)
noncomputable def z2 (x : Sphere 3) : ℂ := ((x.1 2 : ℝ) : ℂ) + Complex.I * ((x.1 3 : ℝ) : ℂ)
/-- the two complex coordinates of `x⁻¹ h` -/
noncomputable def t1 (x h : Sphere 3) : ℂ := star (z1 x) * z1 h + star (z2 x) * z2 h
noncomputable def t2 (x h : Sphere 3) : ℂ := - z2 x * z1 h + z1 x * z2 h

lemma z1_cont : Continuous z1 := by unfold z1; fun_prop
lemma z2_cont : Continuous z2 := by unfold z2; fun_prop
lemma t1_cont : Continuous fun p : Sphere 3 × Sphere 3 => t1 p.1 p.2 := by
  have a := z1_cont; have b := z2_cont; unfold t1; fun_prop
lemma t2_cont : Continuous fun p : Sphere 3 × Sphere 3 => t2 p.1 p.2 := by
  have a := z1_cont; have b := z2_cont; unfold t2; fun_prop

noncomputable def PhiC {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a : Fin (k+1)) (u v : ℂ) : ℂ :=
  ∑ j : Fin (k+1), ((O a j * Real.sqrt (((k:ℝ)+1) * (k.choose j.1 : ℝ)) : ℝ) : ℂ) * (u ^ j.1 * v ^ (k - j.1))

lemma PhiC_cont {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a) : Continuous fun p : ℂ × ℂ => PhiC O a p.1 p.2 := by
  unfold PhiC; fun_prop

lemma PhiC_kernel {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ)
    (hO : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) (u v u' v' : ℂ) :
    ∑ a, PhiC O a u v * PhiC O a u' v' = ((k:ℂ)+1) * (u*u' + v*v')^k := by
  unfold PhiC
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ j : Fin (k+1), ∑ a, ∑ j', (((O a j * Real.sqrt (((k:ℝ)+1) * (k.choose j.1 : ℝ)) : ℝ) : ℂ) * (u ^ j.1 * v ^ (k - j.1))) *
      (((O a j' * Real.sqrt (((k:ℝ)+1) * (k.choose j'.1 : ℝ)) : ℝ) : ℂ) * (u' ^ j'.1 * v' ^ (k - j'.1)))
      = ((k:ℂ)+1) * ((u*u')^j.1 * (v*v')^(k-j.1) * (k.choose j.1 : ℂ)) := by
    intro j
    rw [Finset.sum_comm]
    have h2 : ∀ j', ∑ a, (((O a j * Real.sqrt (((k:ℝ)+1) * (k.choose j.1 : ℝ)) : ℝ) : ℂ) * (u ^ j.1 * v ^ (k - j.1))) *
      (((O a j' * Real.sqrt (((k:ℝ)+1) * (k.choose j'.1 : ℝ)) : ℝ) : ℂ) * (u' ^ j'.1 * v' ^ (k - j'.1)))
      = (((if j = j' then 1 else 0 : ℝ)) : ℂ) * ((Real.sqrt (((k:ℝ)+1) * (k.choose j.1 : ℝ)) * Real.sqrt (((k:ℝ)+1) * (k.choose j'.1 : ℝ)) : ℝ) * (u ^ j.1 * v ^ (k - j.1) * (u' ^ j'.1 * v' ^ (k - j'.1)))) := by
      intro j'
      rw [← hO j j']; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [h2]
    rw [Finset.sum_eq_single j]
    · rw [Real.mul_self_sqrt (by positivity)]
      simp only [if_true]; push_cast; rw [mul_pow, mul_pow]; ring
    · intro j' _ hj'; simp [Ne.symm hj']
    · simp
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.mul_sum, add_pow, Finset.sum_range]

lemma PhiC_star {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a) (u v : ℂ) : star (PhiC O a u v) = PhiC O a (star u) (star v) := by
  unfold PhiC
  simp [map_sum]

noncomputable def UU {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a b : Fin (k+1)) (x : Sphere 3) : ℂ :=
  ∫ h, PhiC O a (z1 h) (z2 h) * star (PhiC O b (t1 x h) (t2 x h)) ∂(surface 3)

lemma PhiC_comp {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a) {u v : Sphere 3 → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun h => PhiC O a (u h) (v h) := by
  unfold PhiC; fun_prop
lemma t1_c (x) : Continuous (t1 x) := by have a := z1_cont; have b := z2_cont; unfold t1; fun_prop
lemma t2_c (x) : Continuous (t2 x) := by have a := z1_cont; have b := z2_cont; unfold t2; fun_prop

lemma UU_int_cont {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a b : Fin (k+1)) (x : Sphere 3) :
    Continuous fun h => PhiC O a (z1 h) (z2 h) * star (PhiC O b (t1 x h) (t2 x h)) :=
  (PhiC_comp O a z1_cont z2_cont).mul (PhiC_comp O b (t1_c x) (t2_c x)).star

lemma sum_int_int {ι : Type*} [Fintype ι] (f g : ι → Sphere 3 → ℂ) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    ∑ i, (∫ h, f i h ∂(surface 3)) * (∫ h, g i h ∂(surface 3)) = ∫ h', ∫ h, ∑ i, f i h * g i h' ∂(surface 3) ∂(surface 3) := by
  have h1 : ∀ h', ∫ h, ∑ i, f i h * g i h' ∂(surface 3) = ∑ i, (∫ h, f i h ∂(surface 3)) * g i h' := by
    intro h'
    rw [integral_finset_sum _ fun i _ => (contC_int (hf i)).mul_const _]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  simp only [h1]
  rw [integral_finset_sum _ fun i _ => (contC_int (hg i)).const_mul _]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm

lemma UU_star {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a b x) :
    star (UU O a b x) = ∫ h, star (PhiC O a (z1 h) (z2 h)) * PhiC O b (t1 x h) (t2 x h) ∂(surface 3) := by
  unfold UU
  have := integral_conj (μ := surface 3) (f := fun h => PhiC O a (z1 h) (z2 h) * star (PhiC O b (t1 x h) (t2 x h)))
  rw [← starRingEnd_apply, ← this]
  congr 1; funext h; simp

/-- linear forms -/
noncomputable def l1 (h' : Sphere 3) : Fin (3+1) → ℂ := ![star (z1 h'), Complex.I * star (z1 h'), star (z2 h'), Complex.I * star (z2 h')]
noncomputable def l2 (p q : ℂ) : Fin (3+1) → ℂ := ![p, -Complex.I * p, q, -Complex.I * q]
lemma cval_l1 (h h') : cval (lf (l1 h')) h = z1 h * star (z1 h') + z2 h * star (z2 h') := by
  simp [cval, lf, l1, Fin.sum_univ_four, z1, z2]; ring
lemma cval_l2 (p q h) : cval (lf (l2 p q)) h = p * star (z1 h) + q * star (z2 h) := by
  simp [cval, lf, l2, Fin.sum_univ_four, z1, z2]; ring
lemma sum4 (f : Fin (3+1) → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
lemma l1_iso (h') : ∑ i, l1 h' i * l1 h' i = 0 := by
  rw [sum4]
  show star (z1 h') * star (z1 h') + Complex.I * star (z1 h') * (Complex.I * star (z1 h')) + star (z2 h') * star (z2 h') + Complex.I * star (z2 h') * (Complex.I * star (z2 h')) = 0
  linear_combination (star (z1 h')^2 + star (z2 h')^2) * Complex.I_sq
lemma l1_l2 (h' p q) : (∑ i, l1 h' i * l2 p q i)/2 = star (z1 h') * p + star (z2 h') * q := by
  rw [sum4]
  show (star (z1 h') * p + Complex.I * star (z1 h') * (-Complex.I * p) + star (z2 h') * q + Complex.I * star (z2 h') * (-Complex.I * q))/2 = _
  linear_combination (-(star (z1 h') * p + star (z2 h') * q)/2) * Complex.I_sq

lemma inner_step (k : ℕ) (x y h' : Sphere 3) :
    ((k:ℂ)+1) * ∫ h, (z1 h * star (z1 h') + z2 h * star (z2 h'))^k * (star (t1 x h) * t1 y h' + star (t2 x h) * t2 y h')^k ∂(surface 3)
      = (star (t1 x h') * t1 y h' + star (t2 x h') * t2 y h')^k := by
  have h := int_pow_lf (l1 h') (l2 (z1 x * t1 y h' - star (z2 x) * t2 y h') (z2 x * t1 y h' + star (z1 x) * t2 y h')) (l1_iso h') k
  rw [l1_l2] at h
  have e : IC (lf (l1 h') ^ k * lf (l2 (z1 x * t1 y h' - star (z2 x) * t2 y h') (z2 x * t1 y h' + star (z1 x) * t2 y h')) ^ k)
      = ∫ h, (z1 h * star (z1 h') + z2 h * star (z2 h'))^k * (star (t1 x h) * t1 y h' + star (t2 x h) * t2 y h')^k ∂(surface 3) := by
    unfold IC; congr 1; funext h
    have a1 := cval_l1 h h'
    have a2 := cval_l2 (z1 x * t1 y h' - star (z2 x) * t2 y h') (z2 x * t1 y h' + star (z1 x) * t2 y h') h
    unfold cval at a1 a2 ⊢
    rw [map_mul, map_pow, map_pow, a1, a2]
    congr 2
    simp [t1, t2]; ring
  rw [e] at h
  rw [h]
  congr 1
  simp [t1, t2]; ring

lemma sphC (x : Sphere 3) : z1 x * star (z1 x) + z2 x * star (z2 x) = 1 := by
  have h := sph_sqC x
  rw [sum4] at h
  simp [z1, z2]
  linear_combination h - (((x.1 1 : ℝ) : ℂ)^2 + ((x.1 3 : ℝ) : ℂ)^2) * Complex.I_sq

/-- first kernel identity (before the character integral) -/
lemma UU_kernel1 {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ)
    (hO : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) (x y : Sphere 3) :
    ∑ p : Fin (k+1) × Fin (k+1), UU O p.1 p.2 x * star (UU O p.1 p.2 y)
      = ((k:ℂ)+1) * ∫ h', (star (t1 x h') * t1 y h' + star (t2 x h') * t2 y h')^k ∂(surface 3) := by
  have e := sum_int_int (fun p : Fin (k+1) × Fin (k+1) => fun h => PhiC O p.1 (z1 h) (z2 h) * star (PhiC O p.2 (t1 x h) (t2 x h)))
    (fun p h => star (PhiC O p.1 (z1 h) (z2 h)) * PhiC O p.2 (t1 y h) (t2 y h)) (fun p => UU_int_cont O p.1 p.2 x)
    (fun p => by
      have := (UU_int_cont O p.1 p.2 y).star
      refine this.congr fun h => ?_
      simp)
  simp only [UU_star]
  unfold UU
  rw [e, ← integral_const_mul]
  congr 1; funext h'
  rw [← inner_step k x y h', ← mul_assoc, ← integral_const_mul]
  congr 1; funext h
  rw [Fintype.sum_prod_type]
  have k1 := PhiC_kernel O hO (z1 h) (z2 h) (star (z1 h')) (star (z2 h'))
  have k2 := PhiC_kernel O hO (star (t1 x h)) (star (t2 x h)) (t1 y h') (t2 y h')
  have : ∑ a, ∑ b, PhiC O a (z1 h) (z2 h) * star (PhiC O b (t1 x h) (t2 x h)) * (star (PhiC O a (z1 h') (z2 h')) * PhiC O b (t1 y h') (t2 y h'))
      = (∑ a, PhiC O a (z1 h) (z2 h) * PhiC O a (star (z1 h')) (star (z2 h'))) * (∑ b, PhiC O b (star (t1 x h)) (star (t2 x h)) * PhiC O b (t1 y h') (t2 y h')) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [PhiC_star, PhiC_star]; ring
  rw [this, k1, k2]; ring

noncomputable def l3 (p q : ℂ) : Fin (3+1) → ℂ := ![p, Complex.I * p, q, Complex.I * q]
lemma l3l3 (p q) : ∑ i, l3 p q i * l3 p q i = 0 := by
  rw [sum4]; show p*p + Complex.I*p*(Complex.I*p) + q*q + Complex.I*q*(Complex.I*q) = 0
  linear_combination (p^2+q^2) * Complex.I_sq
lemma l3l3' (p q r s) : ∑ i, l3 p q i * l3 r s i = 0 := by
  rw [sum4]; show p*r + Complex.I*p*(Complex.I*r) + q*s + Complex.I*q*(Complex.I*s) = 0
  linear_combination (p*r+q*s) * Complex.I_sq
lemma l2l2' (p q r s) : ∑ i, l2 p q i * l2 r s i = 0 := by
  rw [sum4]; show p*r + -Complex.I*p*(-Complex.I*r) + q*s + -Complex.I*q*(-Complex.I*s) = 0
  linear_combination (p*r+q*s) * Complex.I_sq
lemma l2l3 (p q r s) : ∑ i, l2 p q i * l3 r s i = 2 * (p*r+q*s) := by
  rw [sum4]; show p*r + -Complex.I*p*(Complex.I*r) + q*s + -Complex.I*q*(Complex.I*s) = _
  linear_combination -(p*r+q*s) * Complex.I_sq
lemma cval_l3 (p q h) : cval (lf (l3 p q)) h = p * z1 h + q * z2 h := by
  simp [cval, lf, l3, Fin.sum_univ_four, z1, z2]; ring

lemma sum4P (f : Fin (3+1) → CP) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
lemma lf3 (p q) : lf (l3 p q) = MvPolynomial.C p * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) + MvPolynomial.C q * (MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3) := by
  unfold lf; rw [sum4P]
  show MvPolynomial.C p * _ + MvPolynomial.C (Complex.I * p) * _ + MvPolynomial.C q * _ + MvPolynomial.C (Complex.I * q) * _ = _
  simp only [map_mul]; ring
lemma lf2 (p q) : lf (l2 p q) = MvPolynomial.C p * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) + MvPolynomial.C q * (MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3) := by
  unfold lf; rw [sum4P]
  show MvPolynomial.C p * _ + MvPolynomial.C (-Complex.I * p) * _ + MvPolynomial.C q * _ + MvPolynomial.C (-Complex.I * q) * _ = _
  simp only [map_mul, map_neg]; ring

lemma quad_grad (a b c d : Fin (3+1) → ℂ) (A B E D : CP) :
    ∑ i, (MvPolynomial.C (a i) * B + A * MvPolynomial.C (b i) + (MvPolynomial.C (c i) * D + E * MvPolynomial.C (d i))) *
      (MvPolynomial.C (a i) * B + A * MvPolynomial.C (b i) + (MvPolynomial.C (c i) * D + E * MvPolynomial.C (d i)))
    = MvPolynomial.C (∑ i, a i * a i) * B^2 + MvPolynomial.C (∑ i, b i * b i) * A^2 + MvPolynomial.C (∑ i, c i * c i) * D^2 + MvPolynomial.C (∑ i, d i * d i) * E^2
      + 2 * (MvPolynomial.C (∑ i, a i * b i) * (A*B) + MvPolynomial.C (∑ i, c i * d i) * (E*D) + MvPolynomial.C (∑ i, a i * c i) * (B*D)
        + MvPolynomial.C (∑ i, a i * d i) * (B*E) + MvPolynomial.C (∑ i, c i * b i) * (A*D) + MvPolynomial.C (∑ i, b i * d i) * (A*E)) := by
  simp only [sum4, sum4P, map_add, map_mul]; ring

noncomputable def GG (p1 p2 p1' p2' q1 q2 q1' q2' : ℂ) : CP :=
  lf (l2 p1 p2) * lf (l3 q1' q2') + lf (l2 (-p2') p1') * lf (l3 (-q2) q1)

lemma GG_grad (p1 p2 p1' p2' q1 q2 q1' q2') (i) : MvPolynomial.pderiv i (GG p1 p2 p1' p2' q1 q2 q1' q2') =
    MvPolynomial.C (l2 p1 p2 i) * lf (l3 q1' q2') + lf (l2 p1 p2) * MvPolynomial.C (l3 q1' q2' i) +
    (MvPolynomial.C (l2 (-p2') p1' i) * lf (l3 (-q2) q1) + lf (l2 (-p2') p1') * MvPolynomial.C (l3 (-q2) q1 i)) := by
  simp only [GG, map_add, Derivation.leibniz, pd_lf, smul_eq_mul]; ring

lemma char_int (k : ℕ) (x y : Sphere 3) :
    ((k:ℂ)+1) * ∫ h', (star (t1 x h') * t1 y h' + star (t2 x h') * t2 y h')^k ∂(surface 3) = ((chU (dt x y) k : ℝ) : ℂ) := by
  have hx := sphC x
  have hy := sphC y
  have hc : (z1 x * star (z1 y) + z2 x * star (z2 y)) + (star (z1 x) * z1 y + star (z2 x) * z2 y) = 2 * ((dt x y : ℝ) : ℂ) := by
    have : dt x y = x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 + x.1 3 * y.1 3 := Fin.sum_univ_four _
    rw [this]; simp [z1, z2]
    linear_combination (-2 * ((x.1 1 : ℝ) : ℂ) * ((y.1 1 : ℝ) : ℂ) - 2 * ((x.1 3 : ℝ) : ℂ) * ((y.1 3 : ℝ) : ℂ)) * Complex.I_sq
  have h := int_pow_quad (dt x y) (GG (z1 x) (z2 x) (star (z1 x)) (star (z2 x)) (z1 y) (z2 y) (star (z1 y)) (star (z2 y)))
    (((lf_hom _).mul (lf_hom _)).add ((lf_hom _).mul (lf_hom _))) (by
      simp only [GG_grad, map_add, Derivation.leibniz, pd_lf, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero, zero_add]
      have e : ∀ i, MvPolynomial.C (l2 (z1 x) (z2 x) i) * MvPolynomial.C (l3 (star (z1 y)) (star (z2 y)) i) + MvPolynomial.C (l3 (star (z1 y)) (star (z2 y)) i) * MvPolynomial.C (l2 (z1 x) (z2 x) i) +
          (MvPolynomial.C (l2 (-star (z2 x)) (star (z1 x)) i) * MvPolynomial.C (l3 (-z2 y) (z1 y) i) + MvPolynomial.C (l3 (-z2 y) (z1 y) i) * MvPolynomial.C (l2 (-star (z2 x)) (star (z1 x)) i))
          = (MvPolynomial.C (2 * (l2 (z1 x) (z2 x) i * l3 (star (z1 y)) (star (z2 y)) i) + 2 * (l2 (-star (z2 x)) (star (z1 x)) i * l3 (-z2 y) (z1 y) i)) : CP) := by
        intro i
        simp only [← map_mul, ← map_add]; congr 1; ring
      rw [Finset.sum_congr rfl fun i _ => e i, ← map_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l2l3, l2l3]
      congr 1; linear_combination 4 * hc) (by
      simp only [GG_grad]
      rw [quad_grad, l2l2', l3l3', l2l2', l3l3', l2l3, l2l3, l2l2', l2l3, l2l3, l3l3']
      have hc2 := congrArg (MvPolynomial.C (σ := Fin (3+1))) hc
      have hx2 := congrArg (MvPolynomial.C (σ := Fin (3+1))) hx
      have hy2 := congrArg (MvPolynomial.C (σ := Fin (3+1))) hy
      have hI := congrArg (MvPolynomial.C (σ := Fin (3+1))) Complex.I_mul_I
      have h8 : (MvPolynomial.C (8 * ((dt x y : ℝ) : ℂ)) : CP) = 4 * MvPolynomial.C (2 * ((dt x y : ℝ) : ℂ)) := by
        rw [show (4:CP) = MvPolynomial.C 4 from (map_ofNat MvPolynomial.C 4).symm, ← map_mul]; congr 1; ring
      have h4 : (MvPolynomial.C (4:ℂ) : CP) = 4 := map_ofNat MvPolynomial.C 4
      have h2 : (MvPolynomial.C (2:ℂ) : CP) = 2 := map_ofNat MvPolynomial.C 2
      have hn : nsqC = (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) + (MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3) * (MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3) := by
        unfold nsqC; rw [sum4P]
        simp only [map_mul, map_neg, map_one] at hI
        linear_combination (MvPolynomial.X 1 ^2 + MvPolynomial.X 3 ^ 2) * hI
      rw [h8, ← hc2, h4, hn]
      simp only [GG, lf2, lf3, map_mul, map_add, map_neg, map_zero, map_one, h2] at hx2 hy2 ⊢
      generalize (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 : CP) = w1 at *
      generalize (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1 : CP) = w1' at *
      generalize (MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3 : CP) = w2 at *
      generalize (MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3 : CP) = w2' at *
      generalize (MvPolynomial.C (z1 x) : CP) = a1 at *
      generalize (MvPolynomial.C (z2 x) : CP) = a2 at *
      generalize (MvPolynomial.C (star (z1 x)) : CP) = a1' at *
      generalize (MvPolynomial.C (star (z2 x)) : CP) = a2' at *
      generalize (MvPolynomial.C (z1 y) : CP) = b1 at *
      generalize (MvPolynomial.C (z2 y) : CP) = b2 at *
      generalize (MvPolynomial.C (star (z1 y)) : CP) = b1' at *
      generalize (MvPolynomial.C (star (z2 y)) : CP) = b2' at *
      linear_combination (-4 * (w1 * w1' + w2 * w2')) * hx2 + (-4 * (w1 * w1' + w2 * w2') * (a1 * a1' + a2 * a2')) * hy2) k
  rw [← h]
  congr 1
  unfold IC; congr 1; funext h'
  have a1 := cval_l2 (z1 x) (z2 x) h'
  have a2 := cval_l3 (star (z1 y)) (star (z2 y)) h'
  have a3 := cval_l2 (-star (z2 x)) (star (z1 x)) h'
  have a4 := cval_l3 (-z2 y) (z1 y) h'
  unfold cval at a1 a2 a3 a4 ⊢
  rw [GG, map_pow, map_add, map_mul, map_mul, a1, a2, a3, a4]
  congr 1
  simp [t1, t2]

lemma UU_kernel {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ)
    (hO : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) (x y : Sphere 3) :
    ∑ p : Fin (k+1) × Fin (k+1), UU O p.1 p.2 x * star (UU O p.1 p.2 y) = ((chU (dt x y) k : ℝ) : ℂ) := by
  rw [UU_kernel1 O hO, char_int]

/-- complex change of variables by a coordinate isometry -/
lemma surf_invC (T : Sphere 3 → Sphere 3) (R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (hT : ∀ x, (T x).1 = R x.1)
    (f : Sphere 3 → ℂ) (hf : Continuous f) : ∫ x, f (T x) ∂(surface 3) = ∫ x, f x ∂(surface 3) := by
  have hTe : T = fun x => ⟨R x.1, by simp⟩ := funext fun x => Subtype.ext (hT x)
  have hTc : Continuous T := by rw [hTe]; fun_prop
  have h1 := surf_inv R (fun x => (f x).re) (Complex.continuous_re.comp hf)
  have h2 := surf_inv R (fun x => (f x).im) (Complex.continuous_im.comp hf)
  have e1 := integral_re_add_im (𝕜 := ℂ) (contC_int hf)
  have e2 := integral_re_add_im (𝕜 := ℂ) (contC_int (hf.comp hTc))
  rw [← e1]
  refine e2.symm.trans ?_
  rw [hTe]
  congr 2
  exact congrArg _ h2

lemma iso_of_norm (L : Ambient 3 →ₗ[ℝ] Ambient 3) (hL : ∀ x, ∑ i : Fin (3+1), (L x) i ^ 2 = ∑ i : Fin (3+1), x i ^ 2) :
    ∃ R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3, ∀ x, R x = L x := by
  have h : ∀ x, ‖L x‖ = ‖x‖ := by
    intro x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]; exact hL x
  let LI : Ambient 3 →ₗᵢ[ℝ] Ambient 3 := ⟨L, h⟩
  exact ⟨LI.toLinearIsometryEquiv rfl, fun x => rfl⟩

/-! ## reality, L¹ lift, polynomial representatives -/

lemma surf_invR (T : Sphere 3 → Sphere 3) (R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (hT : ∀ x, (T x).1 = R x.1)
    (f : Sphere 3 → ℝ) (hf : Continuous f) : ∫ x, f (T x) ∂(surface 3) = ∫ x, f x ∂(surface 3) := by
  have hTe : T = fun x => ⟨R x.1, by simp⟩ := funext fun x => Subtype.ext (hT x)
  rw [hTe]; exact surf_inv R f hf

lemma param_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Sphere 3 → Sphere 3 → E)
    (hF : Continuous fun p : Sphere 3 × Sphere 3 => F p.1 p.2) : Continuous fun x => ∫ h, F x h ∂(surface 3) := by
  have := surf_prob
  have h := continuous_parametric_integral_of_continuous (μ := surface 3) (f := F) hF isCompact_univ
  simpa only [Measure.restrict_univ] using h

lemma JJ_exists : ∃ T : Sphere 3 → Sphere 3, ∃ R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3, (∀ x, (T x).1 = R x.1) ∧
    ∀ h, z1 (T h) = - star (z2 h) ∧ z2 (T h) = star (z1 h) := by
  let L : Ambient 3 →ₗ[ℝ] Ambient 3 :=
    { toFun := fun x => WithLp.toLp 2 ![-x 2, x 3, x 0, -x 1]
      map_add' := by intro x y; ext l; fin_cases l <;> simp <;> ring
      map_smul' := by intro r x; ext l; fin_cases l <;> simp }
  obtain ⟨R, hR⟩ := iso_of_norm L (by
    intro x
    have s4 : ∀ f : Fin (3+1) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
    rw [s4, s4]
    show (-x 2)^2 + (x 3)^2 + (x 0)^2 + (-x 1)^2 = _
    ring)
  refine ⟨fun x => ⟨R x.1, by simp⟩, R, fun x => rfl, fun h => ?_⟩
  have e0 : (R h.1) 0 = - h.1 2 := by rw [hR]; rfl
  have e1 : (R h.1) 1 = h.1 3 := by rw [hR]; rfl
  have e2 : (R h.1) 2 = h.1 0 := by rw [hR]; rfl
  have e3 : (R h.1) 3 = - h.1 1 := by rw [hR]; rfl
  constructor
  · simp only [z1, z2, e0, e1]; simp; ring
  · simp only [z1, z2, e2, e3]; simp

lemma UU_real {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ)
    (hO : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) (x y : Sphere 3) :
    star (∑ p : Fin (k+1) × Fin (k+1), UU O p.1 p.2 x * UU O p.1 p.2 y) = ∑ p : Fin (k+1) × Fin (k+1), UU O p.1 p.2 x * UU O p.1 p.2 y := by
  obtain ⟨T, R, hT, hz⟩ := JJ_exists
  let Psi : Sphere 3 → Sphere 3 → ℂ := fun h' h => ((k:ℂ)+1) * (z1 h * z1 h' + z2 h * z2 h')^k * (((k:ℂ)+1) * (star (t1 x h) * star (t1 y h') + star (t2 x h) * star (t2 y h'))^k)
  have hPc : Continuous fun p : Sphere 3 × Sphere 3 => Psi p.1 p.2 := by
    have a := z1_cont; have b := z2_cont; have c := t1_c x; have d := t2_c x; have e := t1_c y; have f := t2_c y
    simp only [Psi]; fun_prop
  have e : ∑ p : Fin (k+1) × Fin (k+1), UU O p.1 p.2 x * UU O p.1 p.2 y = ∫ h', ∫ h, Psi h' h ∂(surface 3) ∂(surface 3) := by
    unfold UU
    rw [sum_int_int (fun p : Fin (k+1) × Fin (k+1) => fun h => PhiC O p.1 (z1 h) (z2 h) * star (PhiC O p.2 (t1 x h) (t2 x h)))
      (fun p h => PhiC O p.1 (z1 h) (z2 h) * star (PhiC O p.2 (t1 y h) (t2 y h))) (fun p => UU_int_cont O p.1 p.2 x) (fun p => UU_int_cont O p.1 p.2 y)]
    congr 1; funext h'; congr 1; funext h
    simp only [Psi]
    rw [← PhiC_kernel O hO, ← PhiC_kernel O hO, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [PhiC_star, PhiC_star]; ring
  have hsym : ∀ h' h, Psi (T h') (T h) = star (Psi h' h) := by
    intro h' h
    have q1 : ∀ x h, t1 x (T h) = - star (t2 x h) := by intro x h; simp only [t1, t2, (hz h).1, (hz h).2]; simp
    have q2 : ∀ x h, t2 x (T h) = star (t1 x h) := by intro x h; simp only [t1, t2, (hz h).1, (hz h).2]; simp; ring
    simp only [Psi, q1, q2, (hz h).1, (hz h).2, (hz h').1, (hz h').2]
    simp only [star_mul', star_add, star_pow, star_neg, star_star, star_natCast, star_one]
    congr 1
    · ring
    · ring
  have hTh : Continuous fun h' => ∫ h, Psi h' h ∂(surface 3) := param_cont Psi hPc
  rw [e]
  have h1 := surf_invC T R hT _ hTh
  have hin : ∀ h', Continuous (Psi h') := by
    intro h'
    have a := z1_cont; have b := z2_cont; have c := t1_c x; have d := t2_c x
    simp only [Psi]; fun_prop
  have h2 : ∀ h', ∫ h, Psi (T h') h ∂(surface 3) = star (∫ h, Psi h' h ∂(surface 3)) := by
    intro h'
    rw [← surf_invC T R hT _ (hin (T h'))]
    simp only [hsym]
    exact integral_conj
  simp only [h2] at h1
  rw [← h1]
  have h3 : ∫ h', star (∫ h, Psi h' h ∂(surface 3)) ∂(surface 3) = star (∫ h', ∫ h, Psi h' h ∂(surface 3) ∂(surface 3)) := integral_conj
  rw [h3, star_star, ← h3, h1]

lemma TL_exists (h : Sphere 3) : ∃ T : Sphere 3 → Sphere 3, ∃ R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3, (∀ x, (T x).1 = R x.1) ∧
    ∀ x, z1 (T x) = t1 x h ∧ z2 (T x) = t2 x h := by
  let c := h.1
  let L : Ambient 3 →ₗ[ℝ] Ambient 3 :=
    { toFun := fun x => WithLp.toLp 2 ![x 0 * c 0 + x 1 * c 1 + x 2 * c 2 + x 3 * c 3, x 0 * c 1 - x 1 * c 0 + x 2 * c 3 - x 3 * c 2,
        -x 2 * c 0 + x 3 * c 1 + x 0 * c 2 - x 1 * c 3, -x 2 * c 1 - x 3 * c 0 + x 0 * c 3 + x 1 * c 2]
      map_add' := by intro x y; ext l; fin_cases l <;> simp <;> ring
      map_smul' := by intro r x; ext l; fin_cases l <;> simp <;> ring }
  have s4 : ∀ f : Fin (3+1) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  have hc : c 0 ^2 + c 1 ^2 + c 2 ^2 + c 3 ^2 = 1 := by rw [← s4 fun i => c i ^ 2]; exact sph_sq h
  obtain ⟨R, hR⟩ := iso_of_norm L (by
    intro x
    rw [s4, s4]
    show (x 0 * c 0 + x 1 * c 1 + x 2 * c 2 + x 3 * c 3)^2 + (x 0 * c 1 - x 1 * c 0 + x 2 * c 3 - x 3 * c 2)^2 +
        (-x 2 * c 0 + x 3 * c 1 + x 0 * c 2 - x 1 * c 3)^2 + (-x 2 * c 1 - x 3 * c 0 + x 0 * c 3 + x 1 * c 2)^2 = _
    linear_combination (x 0 ^2 + x 1 ^2 + x 2 ^2 + x 3 ^2) * hc)
  refine ⟨fun x => ⟨R x.1, by simp⟩, R, fun x => rfl, fun x => ?_⟩
  have e0 : (R x.1) 0 = x.1 0 * h.1 0 + x.1 1 * h.1 1 + x.1 2 * h.1 2 + x.1 3 * h.1 3 := by rw [hR]; rfl
  have e1 : (R x.1) 1 = x.1 0 * h.1 1 - x.1 1 * h.1 0 + x.1 2 * h.1 3 - x.1 3 * h.1 2 := by rw [hR]; rfl
  have e2 : (R x.1) 2 = -x.1 2 * h.1 0 + x.1 3 * h.1 1 + x.1 0 * h.1 2 - x.1 1 * h.1 3 := by rw [hR]; rfl
  have e3 : (R x.1) 3 = -x.1 2 * h.1 1 - x.1 3 * h.1 0 + x.1 0 * h.1 3 + x.1 1 * h.1 2 := by rw [hR]; rfl
  constructor
  · simp only [z1, t1, z2, e0, e1]; simp
    linear_combination (((x.1 1 : ℝ) : ℂ) * ((h.1 1 : ℝ) : ℂ) + ((x.1 3 : ℝ) : ℂ) * ((h.1 3 : ℝ) : ℂ)) * Complex.I_sq
  · simp only [z1, t2, z2, e2, e3]; simp
    linear_combination (((x.1 3 : ℝ) : ℂ) * ((h.1 1 : ℝ) : ℂ) - ((x.1 1 : ℝ) : ℂ) * ((h.1 3 : ℝ) : ℂ)) * Complex.I_sq

noncomputable def NN {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a : Fin (k+1)) : ℝ := ∫ h, ‖PhiC O a (z1 h) (z2 h)‖ ∂(surface 3)

lemma UU_L1 {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a b : Fin (k+1)) (hUc : Continuous (UU O a b)) :
    ∫ x, ‖UU O a b x‖ ∂(surface 3) ≤ NN O a * NN O b := by
  have := surf_prob
  have hjc : Continuous fun p : Sphere 3 × Sphere 3 => ‖PhiC O a (z1 p.2) (z2 p.2)‖ * ‖PhiC O b (t1 p.1 p.2) (t2 p.1 p.2)‖ := by
    have c := z1_cont; have d := z2_cont; have e := t1_cont; have f := t2_cont
    unfold PhiC; fun_prop
  have h1 : ∀ x, ‖UU O a b x‖ ≤ ∫ h, ‖PhiC O a (z1 h) (z2 h)‖ * ‖PhiC O b (t1 x h) (t2 x h)‖ ∂(surface 3) := by
    intro x
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext h; rw [norm_mul, norm_star]
  have hc2 : Continuous fun x => ∫ h, ‖PhiC O a (z1 h) (z2 h)‖ * ‖PhiC O b (t1 x h) (t2 x h)‖ ∂(surface 3) :=
    param_cont (fun x h => ‖PhiC O a (z1 h) (z2 h)‖ * ‖PhiC O b (t1 x h) (t2 x h)‖) hjc
  refine (integral_mono (cont_int hUc.norm) (cont_int hc2) h1).trans (le_of_eq ?_)
  rw [integral_integral_swap_of_hasCompactSupport hjc (HasCompactSupport.of_compactSpace _)]
  unfold NN
  rw [← integral_mul_const]
  congr 1; funext h
  rw [integral_const_mul]
  congr 1
  obtain ⟨T, R, hT, hz⟩ := TL_exists h
  rw [← surf_invR T R hT _ (PhiC_comp O b z1_cont z2_cont).norm]
  congr 1; funext x; rw [(hz x).1, (hz x).2]

lemma UU_cont {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a b : Fin (k+1)) : Continuous (UU O a b) := by
  have := surf_prob
  have hjc : Continuous fun p : Sphere 3 × Sphere 3 => PhiC O a (z1 p.2) (z2 p.2) * star (PhiC O b (t1 p.1 p.2) (t2 p.1 p.2)) := by
    have c := z1_cont; have d := z2_cont; have e := t1_cont; have f := t2_cont
    unfold PhiC; fun_prop
  exact param_cont (fun x h => PhiC O a (z1 h) (z2 h) * star (PhiC O b (t1 x h) (t2 x h))) hjc

/-- finite orthonormal bases of the harmonic spaces -/
lemma onb_exists (k : ℕ) : ∃ n : ℕ, ∃ e : ℕ → Poly 3, (∀ i < n, Harmonic k (e i)) ∧
    ∀ p, Harmonic k p → p = ∑ i ∈ Finset.range n, MvPolynomial.C (II (p * e i)) * e i := by
  classical
  let P : ℕ → Prop := fun n => ∃ e : ℕ → Poly 3, (∀ i < n, Harmonic k (e i)) ∧ ∀ i < n, ∀ j < n, II (e i * e j) = if i = j then 1 else 0
  have hb : ∀ n, P n → n ≤ (k+1)^2 := by
    rintro n ⟨e, h1, h2⟩
    have h := bessel_card (b := fun i : Fin n => e i.1) ⟨fun i => by rw [scalar_II, h2 _ i.2 _ i.2]; simp,
      fun i j hij => by rw [scalar_II, h2 _ i.2 _ j.2, if_neg (fun h => hij (Fin.ext h))]⟩ k Finset.univ (fun i _ => h1 _ i.2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have h0 : P 0 := ⟨fun _ => 0, by simp, by simp⟩
  have hs := Nat.findGreatest_spec (P := P) (Nat.zero_le ((k+1)^2)) h0
  set n := Nat.findGreatest P ((k+1)^2) with hn
  obtain ⟨f, h2, h1⟩ := hs
  refine ⟨n, f, h2, fun p hp => ?_⟩
  set r := p - ∑ i ∈ Finset.range n, MvPolynomial.C (II (p * f i)) * f i with hr
  have hrH : Harmonic k r := harm_sub hp (harm_sum _ _ fun i hi => harm_smul _ (h2 i (Finset.mem_range.mp hi)))
  have hro : ∀ j < n, II (r * f j) = 0 := by
    intro j hj
    rw [hr, sub_mul, II_sub, Finset.sum_mul, II_sum, Finset.sum_eq_single j]
    · rw [mul_assoc, II_smul, h1 j hj j hj]; simp
    · intro i hi hij; rw [mul_assoc, II_smul, h1 i (Finset.mem_range.mp hi) j hj]; simp [hij]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  by_cases h0 : II (r*r) = 0
  · exact sub_eq_zero.mp (harm_zero hrH h0)
  · exfalso
    have hpos : 0 < II (r*r) := lt_of_le_of_ne (II_sq_nonneg r) (Ne.symm h0)
    set c := (Real.sqrt (II (r*r)))⁻¹ with hc
    have hc2 : c * c * II (r*r) = 1 := by
      have := Real.mul_self_sqrt hpos.le
      have h3 : Real.sqrt (II (r*r)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [hc]; field_simp; rw [sq]; linarith
    have hP : P (n+1) := by
      refine ⟨fun i => if i < n then f i else MvPolynomial.C c * r, fun i _ => ?_, fun i hi j hj => ?_⟩
      · simp only; split_ifs with h
        · exact h2 _ h
        · exact harm_smul _ hrH
      · by_cases h : i < n
        · by_cases h' : j < n
          · simp only [if_pos h, if_pos h']; exact h1 i h j h'
          · simp only [if_pos h, if_neg h']; rw [if_neg (by omega), mul_comm, mul_assoc, II_smul, hro _ h, mul_zero]
        · by_cases h' : j < n
          · simp only [if_neg h, if_pos h']; rw [if_neg (by omega), mul_assoc, II_smul, hro _ h', mul_zero]
          · simp only [if_neg h, if_neg h']
            rw [if_pos (by omega), show MvPolynomial.C c * r * (MvPolynomial.C c * r) = MvPolynomial.C (c*c) * (r*r) by rw [map_mul]; ring, II_smul, hc2]
    have h5 := Nat.le_findGreatest (hb _ hP) hP
    omega

lemma param_poly {k : ℕ} (F : Sphere 3 → Sphere 3 → ℝ) (hF : Continuous fun p : Sphere 3 × Sphere 3 => F p.1 p.2)
    (h : ∀ g, ∃ p : Poly 3, Harmonic k p ∧ ∀ x, value p x = F g x) :
    ∃ p : Poly 3, Harmonic k p ∧ ∀ x, value p x = ∫ g, F g x ∂(surface 3) := by
  choose R h1 h2 using h
  obtain ⟨n, e, he, hs⟩ := onb_exists k
  have hc : ∀ i, Continuous fun g => II (R g * e i) := by
    intro i
    have : (fun g => II (R g * e i)) = fun g => ∫ x, F g x * value (e i) x ∂(surface 3) := by
      funext g; unfold II; congr 1; funext x; rw [← h2]; simp [value]
    rw [this]
    have a := value_cont (e i)
    exact param_cont (fun g x => F g x * value (e i) x) (hF.mul (a.comp continuous_snd))
  refine ⟨∑ i ∈ Finset.range n, MvPolynomial.C (∫ g, II (R g * e i) ∂(surface 3)) * e i,
    harm_sum _ _ fun i hi => harm_smul _ (he i (Finset.mem_range.mp hi)), fun x => ?_⟩
  have h3 : (fun g => F g x) = fun g => ∑ i ∈ Finset.range n, II (R g * e i) * value (e i) x := by
    funext g
    rw [← h2, ← val_lincomb]; exact congrArg (fun p => value p x) (hs _ (h1 g))
  rw [h3, integral_finset_sum _ fun i _ => (cont_int (hc i)).mul_const _, val_lincomb]
  exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm

lemma split_zero {a b : Poly 3} (h : up a + MvPolynomial.C Complex.I * up b = 0) : a = 0 ∧ b = 0 := by
  have h1 : ∀ d, a.coeff d = 0 ∧ b.coeff d = 0 := by
    intro d
    have := congrArg (MvPolynomial.coeff d) h
    simp only [up, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Complex.ofRealHom_eq_coe] at this
    exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
  exact ⟨MvPolynomial.ext _ _ fun d => by simpa using (h1 d).1, MvPolynomial.ext _ _ fun d => by simpa using (h1 d).2⟩

/-- real part plus imaginary part of a complex harmonic polynomial -/
lemma cas_poly {k : ℕ} (q : CP) (hq : q.IsHomogeneous k) (hL : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i q) = 0) :
    ∃ p : Poly 3, Harmonic k p ∧ ∀ x, value p x = (cval q x).re + (cval q x).im := by
  obtain ⟨a, b, rfl⟩ := CP_split q
  have hhom : ∀ d, (a.coeff d ≠ 0 ∨ b.coeff d ≠ 0) → Finsupp.weight 1 d = k := by
    intro d hd
    apply hq
    intro h
    simp only [up, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe] at h
    have h1 : a.coeff d = 0 := by simpa using congrArg Complex.re h
    have h2 : b.coeff d = 0 := by simpa using congrArg Complex.im h
    rcases hd with hd | hd
    · exact hd h1
    · exact hd h2
  have hLap : Lap a = 0 ∧ Lap b = 0 := by
    apply split_zero
    rw [← hL]
    simp only [up, Lap, map_sum, map_add, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero, MvPolynomial.pderiv_map, Finset.sum_add_distrib, Finset.mul_sum]
  have ha : Harmonic k a := ⟨fun d hd => hhom d (Or.inl hd), hLap.1⟩
  have hb : Harmonic k b := ⟨fun d hd => hhom d (Or.inr hd), hLap.2⟩
  refine ⟨a + b, ?_, fun x => ?_⟩
  · have := harm_sub ha (harm_smul (-1) hb)
    rwa [show a - MvPolynomial.C (-1) * b = a + b by rw [map_neg, map_one]; ring] at this
  · have e : cval (up a + MvPolynomial.C Complex.I * up b) x = ((value a x : ℝ) : ℂ) + Complex.I * ((value b x : ℝ) : ℂ) := by
      rw [← cval_up, ← cval_up]; simp [cval]
    rw [e]; simp [value]

lemma pow_pow_harm (a b : Fin (3+1) → ℂ) (haa : ∑ i, a i * a i = 0) (hbb : ∑ i, b i * b i = 0) (hab : ∑ i, a i * b i = 0) (m n : ℕ) :
    ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i (lf a ^ m * lf b ^ n)) = 0 := by
  have e : ∀ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i (lf a ^ m * lf b ^ n))
      = MvPolynomial.C (a i * a i) * ((m:CP) * ((m-1:ℕ):CP) * lf a ^ (m-1-1) * lf b ^ n)
      + MvPolynomial.C (b i * b i) * ((n:CP) * ((n-1:ℕ):CP) * lf b ^ (n-1-1) * lf a ^ m)
      + MvPolynomial.C (a i * b i) * (2 * (m:CP) * (n:CP) * lf a ^ (m-1) * lf b ^ (n-1)) := by
    intro i
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pd_lf, smul_eq_mul, nsmul_eq_mul, map_mul, map_add, MvPolynomial.pderiv_C, Derivation.map_natCast, mul_zero, add_zero]
    ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, ← map_sum, haa, hbb, hab]
  simp

lemma UU_poly {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a b : Fin (k+1)) :
    ∃ p : Poly 3, Harmonic k p ∧ ∀ x, value p x = (UU O a b x).re + (UU O a b x).im := by
  let W : Sphere 3 → Sphere 3 → ℂ := fun h x => PhiC O a (z1 h) (z2 h) * star (PhiC O b (t1 x h) (t2 x h))
  have hW : Continuous fun p : Sphere 3 × Sphere 3 => W p.1 p.2 := by
    have c := z1_cont; have d := z2_cont
    simp only [W]; unfold PhiC t1 t2; fun_prop
  obtain ⟨p, hp, hv⟩ := param_poly (k := k) (fun h x => (W h x).re + (W h x).im)
    ((Complex.continuous_re.comp hW).add (Complex.continuous_im.comp hW)) (by
      intro h
      let c : Fin (k+1) → ℂ := fun j => ((O b j * Real.sqrt (((k:ℝ)+1) * (k.choose j.1 : ℝ)) : ℝ) : ℂ)
      let A := lf (l3 (star (z1 h)) (star (z2 h)))
      let B := lf (l2 (star (z2 h)) (-star (z1 h)))
      obtain ⟨p, hp, hv⟩ := cas_poly (k := k) (∑ j : Fin (k+1), MvPolynomial.C (PhiC O a (z1 h) (z2 h) * c j) * (A ^ j.1 * B ^ (k - j.1)))
        (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
          have := (MvPolynomial.isHomogeneous_C (Fin (3+1)) (PhiC O a (z1 h) (z2 h) * c j)).mul (((lf_hom (l3 (star (z1 h)) (star (z2 h)))).pow j.1).mul ((lf_hom (l2 (star (z2 h)) (-star (z1 h)))).pow (k - j.1)))
          rwa [show 0 + (1 * j.1 + 1 * (k - j.1)) = k by omega] at this)
        (by
          simp only [map_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have := pow_pow_harm (l3 (star (z1 h)) (star (z2 h))) (l2 (star (z2 h)) (-star (z1 h))) (l3l3 _ _) (l2l2' _ _ _ _)
            (by rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, l2l3]; ring) j.1 (k - j.1)
          have h2 := congrArg (fun q => MvPolynomial.C (PhiC O a (z1 h) (z2 h) * c j) * q) this
          simp only [Finset.mul_sum, mul_zero] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul])
      refine ⟨p, hp, fun x => ?_⟩
      have key : cval (∑ j : Fin (k+1), MvPolynomial.C (PhiC O a (z1 h) (z2 h) * c j) * (A ^ j.1 * B ^ (k - j.1))) x = W h x := by
        have e1 := cval_l3 (star (z1 h)) (star (z2 h)) x
        have e2 := cval_l2 (star (z2 h)) (-star (z1 h)) x
        have f1 : star (z1 h) * z1 x + star (z2 h) * z2 x = star (t1 x h) := by simp [t1]; ring
        have f2 : star (z2 h) * star (z1 x) + -star (z1 h) * star (z2 x) = star (t2 x h) := by simp [t2]; ring
        rw [f1] at e1; rw [f2] at e2
        simp only [W]; rw [PhiC_star]
        unfold cval at e1 e2 ⊢
        simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, A, B, e1, e2]
        unfold PhiC; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [c]; ring
      rw [hv, key])
  refine ⟨p, hp, fun x => ?_⟩
  rw [hv]
  have hi : Integrable (fun h => W h x) (surface 3) := contC_int (UU_int_cont O a b x)
  have r1 : ∫ h, (W h x).re ∂(surface 3) = (UU O a b x).re := integral_re hi
  have r2 : ∫ h, (W h x).im ∂(surface 3) = (UU O a b x).im := integral_im hi
  exact (integral_add hi.re hi.im).trans (congrArg₂ _ r1 r2)

lemma NN_nonneg {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a) : 0 ≤ NN O a := integral_nonneg fun _ => norm_nonneg _

/-- the core follows from good orthogonal matrices (packets) on the holomorphic space -/
lemma core_of_packets (C : ℝ) (hC : 0 < C) (h : ∀ k : ℕ, ∃ O : Fin (k+1) → Fin (k+1) → ℝ,
      (∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) ∧ ∑ a, NN O a ≤ C * Real.sqrt ((k:ℝ)+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ f : Fin (k+1) × Fin (k+1) → Poly 3, (∀ i, Harmonic k (f i)) ∧
      (∀ x y, ∑ i, value (f i) x * value (f i) y = value (ZZ k x) y) ∧
      ∑ i, harmonicNorm (f i) 1 ≤ C * (((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1)) := by
  refine ⟨2 * C^2, by positivity, fun k => ?_⟩
  obtain ⟨O, hO, hs⟩ := h k
  choose q h1 h2 using fun p : Fin (k+1) × Fin (k+1) => UU_poly O p.1 p.2
  set r := Real.sqrt ((k:ℝ)+1) with hr
  have hr2 : r * r = (k:ℝ)+1 := Real.mul_self_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hv : ∀ p x, value (MvPolynomial.C r * q p) x = r * ((UU O p.1 p.2 x).re + (UU O p.1 p.2 x).im) := by
    intro p x; rw [← h2]; simp [value]
  refine ⟨fun p => MvPolynomial.C r * q p, fun p => harm_smul _ (h1 p), fun x y => ?_, ?_⟩
  · simp only [hv]
    have k1 := congrArg Complex.re (UU_kernel O hO x y)
    have k2 := congrArg Complex.im (UU_real O hO x y)
    rw [Complex.star_def, Complex.conj_im] at k2
    have k3 : (∑ p : Fin (k+1) × Fin (k+1), UU O p.1 p.2 x * UU O p.1 p.2 y).im = 0 := by linarith
    rw [Complex.re_sum, Complex.ofReal_re] at k1
    rw [Complex.im_sum] at k3
    rw [ZZ_val, ← k1, ← hr2]
    have : ∑ p : Fin (k+1) × Fin (k+1), r * ((UU O p.1 p.2 x).re + (UU O p.1 p.2 x).im) * (r * ((UU O p.1 p.2 y).re + (UU O p.1 p.2 y).im))
        = r * r * (∑ p : Fin (k+1) × Fin (k+1), (UU O p.1 p.2 x * star (UU O p.1 p.2 y)).re + ∑ p : Fin (k+1) × Fin (k+1), (UU O p.1 p.2 x * UU O p.1 p.2 y).im) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [this, k3, add_zero]
  · have hb : ∀ p : Fin (k+1) × Fin (k+1), harmonicNorm (MvPolynomial.C r * q p) 1 ≤ 2 * r * (NN O p.1 * NN O p.2) := by
      intro p
      rw [hn_eq]
      have hc := UU_cont O p.1 p.2
      have e : 2 * r * ∫ x, ‖UU O p.1 p.2 x‖ ∂(surface 3) = ∫ x, 2 * r * ‖UU O p.1 p.2 x‖ ∂(surface 3) := (integral_const_mul _ _).symm
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (UU_L1 O p.1 p.2 hc) (by positivity : 0 ≤ 2 * r))
      rw [e]
      refine integral_mono (cont_int (value_cont _).abs) (cont_int (hc.norm.const_mul (2*r))) fun x => ?_
      simp only
      rw [hv, abs_mul, abs_of_nonneg hr0]
      have a1 := Complex.abs_re_le_norm (UU O p.1 p.2 x)
      have a2 := Complex.abs_im_le_norm (UU O p.1 p.2 x)
      have a3 := abs_add_le (UU O p.1 p.2 x).re (UU O p.1 p.2 x).im
      have := mul_le_mul_of_nonneg_left (show |(UU O p.1 p.2 x).re + (UU O p.1 p.2 x).im| ≤ 2 * ‖UU O p.1 p.2 x‖ by linarith) hr0
      linarith
    refine (Finset.sum_le_sum fun p _ => hb p).trans ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have : ∑ a, ∑ b, NN O a * NN O b = (∑ a, NN O a) * ∑ b, NN O b := by rw [Finset.sum_mul_sum]
    simp only [this]
    have hn : 0 ≤ ∑ a, NN O a := Finset.sum_nonneg fun a _ => NN_nonneg O a
    have h5 := mul_self_le_mul_self hn hs
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * r)
    refine h6.trans (le_of_eq ?_)
    rw [← hr2]; ring

/-! ## Ingredients for the packets -/

/-- moments: `∫ |z1|^{2a} |z2|^{2b} = a! b!/(a+b+1)!` -/
lemma int_mono (a b : ℕ) : ((a+b+1).factorial : ℂ) * IC ((lf (l3 1 0) * lf (l2 1 0))^a * (lf (l3 0 1) * lf (l2 0 1))^b) = (a.factorial : ℂ) * (b.factorial : ℂ) := by
  have hb : ∀ b : ℕ, ((b:ℂ)+1) * IC ((lf (l3 0 1) * lf (l2 0 1))^b) = 1 := by
    intro b
    have := int_pow_lf (l3 0 1) (l2 0 1) (l3l3 _ _) b
    rw [mul_pow, this, Finset.sum_congr rfl fun i _ => mul_comm (l3 0 1 i) _, l2l3]; norm_num
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    linear_combination (b.factorial : ℂ) * hb b
  | succ a ih =>
    set P := lf (l3 1 0) with hP
    set Q := lf (l2 1 0) with hQ
    set R := lf (l3 0 1) with hR
    set T := lf (l2 0 1) with hT
    let q : CP := P^a * Q^(a+1) * (R^b * T^b)
    have hq : q.IsHomogeneous (2*a+1+2*b) := by
      have := (((lf_hom (l3 1 0)).pow a).mul ((lf_hom (l2 1 0)).pow (a+1))).mul (((lf_hom (l3 0 1)).pow b).mul ((lf_hom (l2 0 1)).pow b))
      rwa [show 1 * a + 1 * (a+1) + (1*b+1*b) = 2*a+1+2*b by ring] at this
    have h1 : (((2*a+1+2*b : ℕ):ℂ)+3) * IC (P * q) = IC (∑ i, MvPolynomial.C (l3 1 0 i) * MvPolynomial.pderiv i q) := by
      have e : P * q = ∑ i, MvPolynomial.C (l3 1 0 i) * (MvPolynomial.X i * q) := by
        rw [hP]; conv_lhs => rw [show lf (l3 1 0) = ∑ i, MvPolynomial.C (l3 1 0 i) * MvPolynomial.X i from rfl]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, IC_sum, IC_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [IC_smul, IC_smul, ← ibpC i _ _ hq]; ring
    have h2 : ∑ i, MvPolynomial.C (l3 1 0 i) * MvPolynomial.pderiv i q = MvPolynomial.C (2 * ((a:ℂ)+1)) * ((P*Q)^a * (R*T)^b) := by
      have e : ∀ i, MvPolynomial.C (l3 1 0 i) * MvPolynomial.pderiv i q
          = MvPolynomial.C (l3 1 0 i * l3 1 0 i) * ((a:CP) * P^(a-1) * Q^(a+1) * (R^b*T^b))
          + MvPolynomial.C (l2 1 0 i * l3 1 0 i) * (((a:CP)+1) * (P^a * Q^a) * (R^b*T^b))
          + MvPolynomial.C (l3 1 0 i * l3 0 1 i) * ((b:CP) * R^(b-1) * T^b * (P^a*Q^(a+1)))
          + MvPolynomial.C (l2 0 1 i * l3 1 0 i) * ((b:CP) * T^(b-1) * R^b * (P^a*Q^(a+1))) := by
        intro i
        simp only [q, hP, hQ, hR, hT, Derivation.leibniz, Derivation.leibniz_pow, pd_lf, smul_eq_mul, nsmul_eq_mul, map_mul, Nat.add_sub_cancel]
        push_cast; ring
      simp only [e]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        ← map_sum, ← map_sum, ← map_sum, ← map_sum, l3l3, l2l3, l3l3', l2l3]
      simp only [map_mul, map_add, map_natCast, map_one, map_zero, mul_zero, mul_one, zero_mul, add_zero, zero_add]
      ring
    rw [h2, IC_smul] at h1
    have h3 : P * q = (P*Q)^(a+1) * (R*T)^b := by simp only [q]; ring
    rw [h3] at h1
    have h4 := ih b
    rw [show a+1+b+1 = (a+b+1)+1 by ring, Nat.factorial_succ (a+b+1), Nat.factorial_succ a]
    push_cast at h1 h4 ⊢
    linear_combination ((a+b+1).factorial : ℂ) / 2 * h1 + ((a:ℂ)+1) * h4

/-- each normalized monomial has unit second moment, so its `L¹` norm is at most one -/
lemma cval_mono (a b : ℕ) (h : Sphere 3) :
    cval ((lf (l3 1 0) * lf (l2 1 0))^a * (lf (l3 0 1) * lf (l2 0 1))^b) h = (((‖z1 h‖^2)^a * (‖z2 h‖^2)^b : ℝ) : ℂ) := by
  have e1 := cval_l3 1 0 h
  have e2 := cval_l2 1 0 h
  have e3 := cval_l3 0 1 h
  have e4 := cval_l2 0 1 h
  unfold cval at e1 e2 e3 e4 ⊢
  simp only [map_mul, map_pow, e1, e2, e3, e4]
  have n1 : z1 h * star (z1 h) = ((‖z1 h‖^2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have n2 : z2 h * star (z2 h) = ((‖z2 h‖^2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_pow (‖z1 h‖^2) a, Complex.ofReal_pow (‖z2 h‖^2) b, ← n1, ← n2]
  ring

lemma int_monoR (a b : ℕ) : ((a+b+1).factorial : ℝ) * ∫ h, (‖z1 h‖^2)^a * (‖z2 h‖^2)^b ∂(surface 3) = (a.factorial : ℝ) * (b.factorial : ℝ) := by
  have h := int_mono a b
  unfold IC at h
  simp only [cval_mono] at h
  have h2 : ∫ h, (((‖z1 h‖^2)^a * (‖z2 h‖^2)^b : ℝ) : ℂ) ∂(surface 3) = ((∫ h, (‖z1 h‖^2)^a * (‖z2 h‖^2)^b ∂(surface 3) : ℝ) : ℂ) := integral_ofReal
  have h3 := (congrArg (fun z => ((a+b+1).factorial : ℂ) * z) h2).symm.trans h
  exact_mod_cast h3

/-- squared normalized amplitudes have unit integral -/
lemma amp_sq_int (k j : ℕ) (hj : j ≤ k) :
    ∫ h, ((k:ℝ)+1) * (k.choose j : ℝ) * ((‖z1 h‖^2)^j * (‖z2 h‖^2)^(k-j)) ∂(surface 3) = 1 := by
  rw [integral_const_mul]
  have h := int_monoR j (k-j)
  rw [show j + (k-j) + 1 = k+1 by omega, Nat.factorial_succ] at h
  have h2 : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k-j).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h3 : ((j.factorial : ℝ) * ((k-j).factorial : ℝ)) ≠ 0 := by positivity
  push_cast at h
  have h4 : (0:ℝ) < (k.factorial : ℝ) := by positivity
  apply mul_left_cancel₀ h4.ne'
  linear_combination (k.choose j : ℝ) * h + h2

lemma cos_tel (B : ℕ) (θ : ℝ) : 2 * Real.sin (θ/2) * ∑ r ∈ Finset.range B, Real.cos (((r:ℝ)+1/2) * θ) = Real.sin (B * θ) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : Real.sin (((B+1:ℕ):ℝ) * θ) = Real.sin (((B:ℝ)+1/2)*θ + θ/2) := by congr 1; push_cast; ring
    have h2 : Real.sin ((B:ℝ) * θ) = Real.sin (((B:ℝ)+1/2)*θ - θ/2) := by congr 1; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

lemma cos_sum_zero (B n : ℕ) (hn : 0 < n) (hn2 : n < 2 * B) :
    ∑ r ∈ Finset.range B, Real.cos (((r:ℝ)+1/2) * (Real.pi * n / B)) = 0 := by
  have hB : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have h := cos_tel B (Real.pi * n / B)
  rw [show (B:ℝ) * (Real.pi * n / B) = n * Real.pi by field_simp, Real.sin_nat_mul_pi] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn2' : (n:ℝ) < 2 * B := by exact_mod_cast hn2
  have hpos : 0 < Real.sin (Real.pi * n / B / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [div_div, div_lt_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_left hn2' Real.pi_pos
      linarith
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- orthogonality of the block cosine transform -/
lemma dct_orth (B l l' : ℕ) (hl : l < B) (hl' : l' < B) :
    ∑ r ∈ Finset.range B, Real.cos (((r:ℝ)+1/2) * (Real.pi * ((l:ℝ)+1/2) / B)) * Real.cos (((r:ℝ)+1/2) * (Real.pi * ((l':ℝ)+1/2) / B))
      = if l = l' then (B:ℝ)/2 else 0 := by
  have hs : ∀ n n' : ℕ, n' ≤ n → n < B → ∑ r ∈ Finset.range B, Real.cos (((r:ℝ)+1/2) * (Real.pi * ((n:ℝ)+1/2) / B)) * Real.cos (((r:ℝ)+1/2) * (Real.pi * ((n':ℝ)+1/2) / B))
      = if n = n' then (B:ℝ)/2 else 0 := by
    intro n n' hle hlt
    have e : ∀ r : ℕ, Real.cos (((r:ℝ)+1/2) * (Real.pi * ((n:ℝ)+1/2) / B)) * Real.cos (((r:ℝ)+1/2) * (Real.pi * ((n':ℝ)+1/2) / B))
        = (Real.cos (((r:ℝ)+1/2) * (Real.pi * ((n-n':ℕ):ℝ) / B)) + Real.cos (((r:ℝ)+1/2) * (Real.pi * ((n+n'+1:ℕ):ℝ) / B)))/2 := by
      intro r
      have e1 : ((r:ℝ)+1/2) * (Real.pi * ((n-n':ℕ):ℝ) / B) = ((r:ℝ)+1/2) * (Real.pi * ((n:ℝ)+1/2) / B) - ((r:ℝ)+1/2) * (Real.pi * ((n':ℝ)+1/2) / B) := by
        rw [Nat.cast_sub hle]; ring
      have e2 : ((r:ℝ)+1/2) * (Real.pi * ((n+n'+1:ℕ):ℝ) / B) = ((r:ℝ)+1/2) * (Real.pi * ((n:ℝ)+1/2) / B) + ((r:ℝ)+1/2) * (Real.pi * ((n':ℝ)+1/2) / B) := by
        push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
    rw [Finset.sum_congr rfl fun r _ => e r, ← Finset.sum_div, Finset.sum_add_distrib, cos_sum_zero B (n+n'+1) (by omega) (by omega)]
    split_ifs with h
    · subst h; simp
    · rw [cos_sum_zero B (n-n') (by omega) (by omega)]; simp
  rcases le_total l' l with h | h
  · exact hs l l' h hl
  · have := hs l' l h hl'
    simp only [eq_comm (a := l')] at this
    rw [← this]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- the circle action on the first complex coordinate is an isometry -/
lemma rot_z1 (α : ℝ) : ∃ T : Sphere 3 → Sphere 3, ∃ R : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3, (∀ x, (T x).1 = R x.1) ∧
    ∀ h, z1 (T h) = Complex.exp (α * Complex.I) * z1 h ∧ z2 (T h) = z2 h := by
  obtain ⟨R, hR⟩ := rot_exists 0 1 (by decide) α
  refine ⟨fun x => ⟨R x.1, by simp⟩, R, fun x => rfl, fun h => ?_⟩
  have e0 : (R h.1) 0 = Real.cos α * h.1 0 - Real.sin α * h.1 1 := by rw [hR]; rfl
  have e1 : (R h.1) 1 = Real.sin α * h.1 0 + Real.cos α * h.1 1 := by rw [hR]; rfl
  have e2 : (R h.1) 2 = h.1 2 := by rw [hR]; rfl
  have e3 : (R h.1) 3 = h.1 3 := by rw [hR]; rfl
  constructor
  · simp only [z1, e0, e1]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    linear_combination (-(Complex.sin α) * ((h.1 1 : ℝ) : ℂ)) * Complex.I_sq
  · simp only [z2, e2, e3]

/-- invariance of integrals under the circle action -/
lemma int_rot (G : ℂ → ℂ → ℝ) (hG : Continuous fun h : Sphere 3 => G (z1 h) (z2 h)) (α : ℝ) :
    ∫ h, G (Complex.exp (α * Complex.I) * z1 h) (z2 h) ∂(surface 3) = ∫ h, G (z1 h) (z2 h) ∂(surface 3) := by
  obtain ⟨T, R, hT, hz⟩ := rot_z1 α
  rw [← surf_invR T R hT _ hG]
  congr 1; funext h; rw [(hz h).1, (hz h).2]

lemma exp_int (n : ℤ) (hn : n ≠ 0) : ∫ α in (0:ℝ)..(2*Real.pi), Complex.exp (((n:ℂ) * Complex.I) * α) = 0 := by
  have hc : (n:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.exp ((n:ℂ) * Complex.I * ((2*Real.pi : ℝ):ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
  rw [h1]; simp

/-- Parseval for finite trigonometric sums -/
lemma parseval (n : ℕ) (b : ℕ → ℂ) :
    ∫ α in (0:ℝ)..(2*Real.pi), ((‖∑ j ∈ Finset.range n, b j * Complex.exp (((j:ℂ) * Complex.I) * α)‖^2 : ℝ) : ℂ)
      = ((2*Real.pi * ∑ j ∈ Finset.range n, ‖b j‖^2 : ℝ) : ℂ) := by
  have e : ∀ α : ℝ, ((‖∑ j ∈ Finset.range n, b j * Complex.exp (((j:ℂ) * Complex.I) * α)‖^2 : ℝ) : ℂ)
      = ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, (b j * star (b l)) * Complex.exp ((((j:ℤ)-(l:ℤ) : ℤ) : ℂ) * Complex.I * α) := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 : Complex.exp ((((j:ℤ)-(l:ℤ) : ℤ) : ℂ) * Complex.I * α) = Complex.exp ((j:ℂ) * Complex.I * α) * Complex.exp (-((l:ℂ) * Complex.I * α)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : (starRingEnd ℂ) (Complex.exp ((l:ℂ) * Complex.I * α)) = Complex.exp (-((l:ℂ) * Complex.I * α)) := by
      rw [← Complex.exp_conj]; congr 1; simp
    rw [map_mul, h2, h1, Complex.star_def]; ring
  simp only [e]
  have hi : ∀ (c : ℂ) (m : ℤ), IntervalIntegrable (fun α : ℝ => c * Complex.exp ((m:ℂ) * Complex.I * α)) volume 0 (2*Real.pi) :=
    fun c m => (by fun_prop : Continuous fun α : ℝ => c * Complex.exp ((m:ℂ) * Complex.I * α)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finset_sum fun j _ => (by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop)]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [intervalIntegral.integral_finset_sum fun l _ => hi _ _, Finset.sum_eq_single j]
  · have h3 : b j * star (b j) = ((‖b j‖ : ℝ) : ℂ)^2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, h3]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; ring
  · intro l _ hl
    rw [intervalIntegral.integral_const_mul, exp_int _ (by omega), mul_zero]
  · intro h; exact absurd hj h

/-- squared normalized amplitude `A_j(t)^2`, `t = |z1|^2` -/
noncomputable def amp (k j : ℕ) (h : Sphere 3) : ℝ := ((k:ℝ)+1) * (k.choose j : ℝ) * ((‖z1 h‖^2)^j * (‖z2 h‖^2)^(k-j))
lemma amp_int (k j : ℕ) (hj : j ≤ k) : ∫ h, amp k j h ∂(surface 3) = 1 := amp_sq_int k j hj
lemma amp_cont (k j : ℕ) : Continuous (amp k j) := by
  have a := z1_cont; have b := z2_cont; unfold amp; fun_prop
lemma amp_shift (k j : ℕ) (h) : amp k j h * ‖z1 h‖^2 = ((j:ℝ)+1)/((k:ℝ)+2) * amp (k+1) (j+1) h := by
  unfold amp
  have h1 : ((k:ℝ)+1) * (k.choose j : ℝ) = ((k+1).choose (j+1) : ℝ) * ((j:ℝ)+1) := by exact_mod_cast Nat.add_one_mul_choose_eq k j
  have h2 : (k:ℝ)+2 ≠ 0 := by positivity
  rw [h1, show k+1-(j+1) = k-j by omega]
  push_cast
  field_simp
  ring

/-- the first two moments of `t` against `A_j^2` -/
lemma amp_m1 (k j : ℕ) (hj : j ≤ k) : ∫ h, amp k j h * ‖z1 h‖^2 ∂(surface 3) = ((j:ℝ)+1)/((k:ℝ)+2) := by
  simp only [amp_shift]
  rw [integral_const_mul, amp_int _ _ (by omega), mul_one]
lemma amp_m2 (k j : ℕ) (hj : j ≤ k) : ∫ h, amp k j h * ‖z1 h‖^2 * ‖z1 h‖^2 ∂(surface 3) = ((j:ℝ)+1)/((k:ℝ)+2) * (((j:ℝ)+2)/((k:ℝ)+3)) := by
  simp only [amp_shift, mul_assoc]
  rw [integral_const_mul, integral_const_mul, amp_int _ _ (by omega), mul_one]
  push_cast; ring

/-- products of matrices with orthonormal columns have orthonormal columns -/
lemma orth_mul {n : ℕ} (P Q : Fin n → Fin n → ℝ) (hP : ∀ j j', ∑ a, P a j * P a j' = if j = j' then 1 else 0)
    (hQ : ∀ j j', ∑ a, Q a j * Q a j' = if j = j' then 1 else 0) (j j' : Fin n) :
    ∑ a, (∑ i, P a i * Q i j) * (∑ i, P a i * Q i j') = if j = j' then 1 else 0 := by
  rw [← hQ j j']
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ i', ∑ a, P a i * Q i j * (P a i' * Q i' j') = (if i = i' then 1 else 0) * (Q i j * Q i' j') := by
    intro i'
    rw [← hP i i', Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h]
  simp

/-- variance of `t` against `A_j^2` -/
lemma amp_var (k j : ℕ) (hj : j ≤ k) :
    ∫ h, amp k j h * (‖z1 h‖^2 - ((j:ℝ)+1)/((k:ℝ)+2))^2 ∂(surface 3) = ((j:ℝ)+1)/((k:ℝ)+2) * (((j:ℝ)+2)/((k:ℝ)+3)) - (((j:ℝ)+1)/((k:ℝ)+2))^2 := by
  have a := z1_cont
  have b := amp_cont k j
  set c := ((j:ℝ)+1)/((k:ℝ)+2) with hc
  have e : (fun h => amp k j h * (‖z1 h‖^2 - c)^2) = fun h => (amp k j h * ‖z1 h‖^2 * ‖z1 h‖^2 - 2 * c * (amp k j h * ‖z1 h‖^2)) + c^2 * amp k j h := by
    funext h; ring
  have i1 : Integrable (fun h => amp k j h * ‖z1 h‖^2 * ‖z1 h‖^2) (surface 3) := cont_int (by fun_prop)
  have i2 : Integrable (fun h => 2 * c * (amp k j h * ‖z1 h‖^2)) (surface 3) := cont_int (by fun_prop)
  have i3 : Integrable (fun h => c^2 * amp k j h) (surface 3) := cont_int (by fun_prop)
  have i12 : Integrable (fun h => amp k j h * ‖z1 h‖^2 * ‖z1 h‖^2 - 2 * c * (amp k j h * ‖z1 h‖^2)) (surface 3) := i1.sub i2
  rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, amp_int k j hj, amp_m1 k j hj, amp_m2 k j hj]
  ring

/-! ## The packet estimate -/

lemma lor (L c a b : ℝ) (hL : 0 < L) : ∫ x in a..b, 1/(1+L^2*(x-c)^2) ≤ Real.pi/L := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => Real.arctan (L*(x-c))/L) (1/(1+L^2*(x-c)^2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => L*(x-c)) L x := by
      simpa using ((hasDerivAt_id x).sub_const c).const_mul L
    have h2 := (h1.arctan).div_const L
    have e : 1 / (1 + (L * (x - c)) ^ 2) * L / L = 1/(1+L^2*(x-c)^2) := by
      rw [mul_div_assoc, div_self hL.ne', mul_one, mul_pow]
    rw [e] at h2
    exact h2
  have hc : Continuous fun x : ℝ => 1/(1+L^2*(x-c)^2) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), ← sub_div]
  have := Real.arctan_lt_pi_div_two (L*(b-c))
  have := Real.neg_pi_div_two_lt_arctan (L*(a-c))
  gcongr; linarith

lemma expd (α β : ℝ) : ‖Complex.exp (α*Complex.I) - Complex.exp (β*Complex.I)‖^2 = 4 * Real.sin ((α-β)/2)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h1 : Real.cos (α-β) = 1 - 2 * Real.sin ((α-β)/2)^2 := by
    rw [← Real.cos_sq_add_sin_sq ((α-β)/2)]
    have := Real.cos_two_mul' ((α-β)/2)
    rw [show 2*((α-β)/2) = α-β by ring] at this
    linarith
  rw [Real.cos_sub] at h1
  nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]

lemma lor_circ (L : ℝ) (hL : 0 < L) (η : ℂ) (hη : ‖η‖ = 1) :
    ∫ α in (0:ℝ)..(2*Real.pi), 1/(1+L^2*‖Complex.exp (α*Complex.I) - η‖^2) ≤ Real.pi^2/(2*L) := by
  have hp := Real.pi_pos
  obtain ⟨β, rfl⟩ : ∃ β : ℝ, η = Complex.exp (β*Complex.I) := ⟨Complex.arg η, by
    have := Complex.norm_mul_exp_arg_mul_I η
    rw [hη] at this; simpa using this.symm⟩
  have hc : Continuous fun α : ℝ => 1/(1+L^2*‖Complex.exp (α*Complex.I) - Complex.exp (β*Complex.I)‖^2) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  have hper : Function.Periodic (fun α : ℝ => 1/(1+L^2*‖Complex.exp (α*Complex.I) - Complex.exp (β*Complex.I)‖^2)) (2*Real.pi) := by
    intro α
    have : Complex.exp (((α+2*Real.pi : ℝ):ℂ)*Complex.I) = Complex.exp (α*Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [this]
  have h := hper.intervalIntegral_add_eq 0 (β-Real.pi)
  rw [zero_add] at h
  rw [h]
  have h2 := lor (2*L/Real.pi) β (β-Real.pi) (β-Real.pi+2*Real.pi) (by positivity)
  rw [show Real.pi/(2*L/Real.pi) = Real.pi^2/(2*L) by field_simp] at h2
  refine le_trans (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _) ?_ ?_) h2
  · refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  · intro x hx
    rw [expd]
    have h3 : |(x-β)/2| ≤ Real.pi/2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h4 := Real.mul_abs_le_abs_sin h3
    have h5 : (2/Real.pi*|(x-β)/2|)^2 ≤ Real.sin ((x-β)/2)^2 := by
      rw [← sq_abs (Real.sin _)]; gcongr
    have h6 : (2*L/Real.pi)^2*(x-β)^2 = L^2 * (4 * (2/Real.pi*|(x-β)/2|)^2) := by
      rw [mul_pow (2/Real.pi), sq_abs]; ring
    rw [h6]
    gcongr

lemma t_le (h : Sphere 3) : ‖z1 h‖^2 + ‖z2 h‖^2 = 1 := by
  have e := h.2
  rw [mem_sphere_zero_iff_norm] at e
  have e2 : ‖h.1‖^2 = 1 := by rw [e]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at e2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [z1, z2]
  linarith

lemma mom0 (a : ℕ) : ∫ h, (‖z1 h‖^2)^a ∂(surface 3) = 1/((a:ℝ)+1) := by
  have h := int_monoR a 0
  simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one] at h
  rw [Nat.factorial_succ] at h
  push_cast at h
  have h2 : (0:ℝ) < a.factorial := by positivity
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ h2.ne'
  linarith

lemma t_cts {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun h => f (‖z1 h‖^2)) (surface 3) := by
  have a := z1_cont
  exact cont_int (by fun_prop)

lemma t_poly (p : Polynomial ℝ) : ∫ h, p.eval (‖z1 h‖^2) ∂(surface 3) = ∫ t in (0:ℝ)..1, p.eval t := by
  have a := z1_cont
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (t_cts p.continuous) (t_cts q.continuous), hp, hq]
    exact (intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)).symm
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, mom0, intervalIntegral.integral_const_mul, integral_pow]; simp

/-- `|z1|^2` is uniform on `[0,1]` -/
lemma t_unif (f : ℝ → ℝ) (hf : Continuous f) : ∫ h, f (‖z1 h‖^2) ∂(surface 3) = ∫ t in (0:ℝ)..1, f t := by
  have := surf_prob
  have a := z1_cont
  have key : ∀ ε > 0, |(∫ h, f (‖z1 h‖^2) ∂(surface 3)) - (∫ t in (0:ℝ)..1, f t)| ≤ 2*ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε hε
    have ht : ∀ h : Sphere 3, ‖z1 h‖^2 ∈ Set.Icc (0:ℝ) 1 := fun h => ⟨by positivity, by
      have := t_le h; nlinarith [sq_nonneg ‖z2 h‖]⟩
    have h1 : |(∫ h, p.eval (‖z1 h‖^2) ∂(surface 3)) - (∫ h, f (‖z1 h‖^2) ∂(surface 3))| ≤ ε := by
      rw [← integral_sub (t_cts p.continuous) (t_cts hf)]
      have := norm_integral_le_of_norm_le_const (μ := surface 3) (C := ε) (f := fun h => p.eval (‖z1 h‖^2) - f (‖z1 h‖^2))
        (Filter.Eventually.of_forall fun h => (hp _ (ht h)).le)
      simpa using this
    have h2 : |(∫ t in (0:ℝ)..1, p.eval t) - (∫ t in (0:ℝ)..1, f t)| ≤ ε := by
      have e := intervalIntegral.integral_sub (p.continuous.intervalIntegrable (μ := volume) 0 1) (hf.intervalIntegrable 0 1)
      rw [← e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε) (f := fun t => p.eval t - f t)
        (fun t ht => (hp t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩)).le)
      simpa using this
    rw [t_poly] at h1
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 : |(∫ h, f (‖z1 h‖^2) ∂(surface 3)) - (∫ t in (0:ℝ)..1, f t)| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have := key (ε/2) (by positivity)
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

lemma avg_rot (G : ℂ → ℂ → ℝ) (hG : Continuous fun p : ℂ × ℂ => G p.1 p.2) :
    2*Real.pi * ∫ h, G (z1 h) (z2 h) ∂(surface 3) = ∫ h, (∫ α in (0:ℝ)..(2*Real.pi), G (Complex.exp (α * Complex.I) * z1 h) (z2 h)) ∂(surface 3) := by
  have := surf_prob
  have a := z1_cont
  have b := z2_cont
  have hp := Real.pi_pos
  have h1 : ∫ α in (0:ℝ)..(2*Real.pi), ∫ h, G (Complex.exp (α * Complex.I) * z1 h) (z2 h) ∂(surface 3) = 2*Real.pi * ∫ h, G (z1 h) (z2 h) ∂(surface 3) := by
    simp only [int_rot G (hG.comp (by fun_prop : Continuous fun h => (z1 h, z2 h)))]
    simp
  rw [← h1]
  apply intervalIntegral_integral_swap
  rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  have hc : Continuous (Function.uncurry fun (α:ℝ) (h : Sphere 3) => G (Complex.exp (α * Complex.I) * z1 h) (z2 h)) :=
    hG.comp (by fun_prop : Continuous fun p : ℝ × Sphere 3 => (Complex.exp (p.1 * Complex.I) * z1 p.2, z2 p.2))
  have h2 : IntegrableOn (Function.uncurry fun (α:ℝ) (h : Sphere 3) => G (Complex.exp (α * Complex.I) * z1 h) (z2 h)) (Set.Icc 0 (2*Real.pi) ×ˢ Set.univ) ((volume : Measure ℝ).prod (surface 3)) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have h3 := h2.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (le_refl _))
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h3
  exact h3

/-- fourth central moment against `A_j^2` -/
lemma amp_m4 (k j : ℕ) (hj : j ≤ k) :
    ∫ h, amp k j h * (‖z1 h‖^2 - ((j:ℝ)+1)/((k:ℝ)+2))^4 ∂(surface 3) =
      3*((j:ℝ)+1)*((k:ℝ)+1-j)*(2*((k:ℝ)+2)^2 - 6*(((j:ℝ)+1)*((k:ℝ)+1-j)) + ((j:ℝ)+1)*((k:ℝ)+1-j)*((k:ℝ)+2)) / (((k:ℝ)+2)^4*((k:ℝ)+3)*((k:ℝ)+4)*((k:ℝ)+5)) := by
  have a := z1_cont
  have b := amp_cont k j
  have b1 := amp_cont (k+1) (j+1)
  have b2 := amp_cont (k+1+1) (j+1+1)
  have b3 := amp_cont (k+1+1+1) (j+1+1+1)
  have b4 := amp_cont (k+1+1+1+1) (j+1+1+1+1)
  set c := ((j:ℝ)+1)/((k:ℝ)+2) with hc
  have e : ∀ h, amp k j h * (‖z1 h‖^2 - c)^4 = c * (((j+1:ℕ):ℝ)+1)/(((k+1:ℕ):ℝ)+2) * ((((j+1+1:ℕ):ℝ)+1)/(((k+1+1:ℕ):ℝ)+2)) * ((((j+1+1+1:ℕ):ℝ)+1)/(((k+1+1+1:ℕ):ℝ)+2)) * amp (k+1+1+1+1) (j+1+1+1+1) h
      + (-4*c) * (c * (((j+1:ℕ):ℝ)+1)/(((k+1:ℕ):ℝ)+2) * ((((j+1+1:ℕ):ℝ)+1)/(((k+1+1:ℕ):ℝ)+2))) * amp (k+1+1+1) (j+1+1+1) h
      + (6*c^2) * (c * (((j+1:ℕ):ℝ)+1)/(((k+1:ℕ):ℝ)+2)) * amp (k+1+1) (j+1+1) h
      + (-4*c^3) * c * amp (k+1) (j+1) h + c^4 * amp k j h := by
    intro h
    have e1 := amp_shift k j h
    have e2 := amp_shift (k+1) (j+1) h
    have e3 := amp_shift (k+1+1) (j+1+1) h
    have e4 := amp_shift (k+1+1+1) (j+1+1+1) h
    rw [← hc] at e1
    generalize amp k j h = A0 at *
    generalize amp (k+1) (j+1) h = A1 at *
    generalize amp (k+1+1) (j+1+1) h = A2 at *
    generalize amp (k+1+1+1) (j+1+1+1) h = A3 at *
    generalize amp (k+1+1+1+1) (j+1+1+1+1) h = A4 at *
    generalize ‖z1 h‖^2 = t at *
    rw [mul_div_assoc]
    generalize (((j+1:ℕ):ℝ)+1)/(((k+1:ℕ):ℝ)+2) = c1 at *
    generalize (((j+1+1:ℕ):ℝ)+1)/(((k+1+1:ℕ):ℝ)+2) = c2 at *
    generalize (((j+1+1+1:ℕ):ℝ)+1)/(((k+1+1+1:ℕ):ℝ)+2) = c3 at *
    linear_combination (t^3 - 4*c*t^2 + 6*c^2*t - 4*c^3) * e1 + c*(t^2-4*c*t+6*c^2) * e2 + c*c1*(t-4*c)*e3 + c*c1*c2*e4
  simp only [e]
  rw [integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
    integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop))]
  simp only [integral_const_mul]
  rw [amp_int _ _ (by omega), amp_int _ _ (by omega), amp_int _ _ (by omega), amp_int _ _ (by omega), amp_int _ _ hj, hc]
  push_cast
  have h1 : (k:ℝ)+1+2 = k+3 := by ring
  have h2 : (k:ℝ)+1+1+2 = k+4 := by ring
  have h3 : (k:ℝ)+1+1+1+2 = k+5 := by ring
  rw [h1, h2, h3]
  field_simp
  ring

/-- pointwise bound of the amplitude difference -/
lemma dA_pt (k j : ℕ) (hj : j ≤ k) (μ : ℝ) (hμ : 0 < μ) (h1 : μ ≤ (j:ℝ)+1) (h2 : μ ≤ (k:ℝ)+1-j) (h : Sphere 3) :
    (Real.sqrt (amp (k+1) j h) - Real.sqrt (amp (k+1) (j+1) h))^2 ≤
      ((k:ℝ)+2)^3/(((k:ℝ)+1-j)*((j:ℝ)+1)*μ) * (amp k j h * (‖z1 h‖^2 - ((j:ℝ)+1)/((k:ℝ)+2))^2) := by
  have ts := t_le h
  have hkj : (0:ℝ) < (k:ℝ)+1-j := lt_of_lt_of_le hμ h2
  have hA : amp (k+1) j h = ((k:ℝ)+2)/((k:ℝ)+1-j) * amp k j h * ‖z2 h‖^2 := by
    unfold amp
    have c1 : ((k+1).choose j : ℝ) * ((k:ℝ)+1-j) = (k.choose j : ℝ) * ((k:ℝ)+1) := by
      have := Nat.choose_mul_succ_eq k j
      have h3 : ((k+1-j:ℕ):ℝ) = (k:ℝ)+1-j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h3]; exact_mod_cast this.symm
    rw [show k+1-j = (k-j)+1 by omega, pow_succ (‖z2 h‖^2)]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hkj.ne']
    linear_combination ((k:ℝ)+1+1) * ((‖z1 h‖^2)^j * ((‖z2 h‖^2)^(k-j) * ‖z2 h‖^2)) * c1
  have hB : amp (k+1) (j+1) h = ((k:ℝ)+2)/((j:ℝ)+1) * amp k j h * ‖z1 h‖^2 := by
    rw [mul_assoc, amp_shift]; field_simp
  have hq : 0 ≤ amp k j h := by unfold amp; positivity
  set q := amp k j h
  set t := ‖z1 h‖^2
  have ht : 0 ≤ t := by positivity
  have hs : ‖z2 h‖^2 = 1 - t := by linarith
  have hs0 : 0 ≤ 1 - t := by rw [← hs]; positivity
  rw [hs] at hA
  have hA0 : 0 ≤ amp (k+1) j h := by rw [hA]; positivity
  have hB0 : 0 ≤ amp (k+1) (j+1) h := by rw [hB]; positivity
  set x := Real.sqrt (amp (k+1) j h)
  set y := Real.sqrt (amp (k+1) (j+1) h)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x^2 = ((k:ℝ)+2)/((k:ℝ)+1-j) * q * (1-t) := by rw [← hA]; exact Real.sq_sqrt hA0
  have hy2 : y^2 = ((k:ℝ)+2)/((j:ℝ)+1) * q * t := by rw [← hB]; exact Real.sq_sqrt hB0
  have h5 : (x-y)^2 * (x^2+y^2) ≤ (x^2-y^2)^2 := by
    have : (x^2-y^2)^2 - (x-y)^2*(x^2+y^2) = (x-y)^2*(2*x*y) := by ring
    have : 0 ≤ (x-y)^2*(2*x*y) := by positivity
    linarith
  set ab := ((k:ℝ)+1-j)*((j:ℝ)+1) with hab
  have hab0 : 0 < ab := by positivity
  have e1 : x^2 + y^2 = ((k:ℝ)+2)*q/ab * (((j:ℝ)+1)*(1-t) + ((k:ℝ)+1-j)*t) := by
    rw [hx2, hy2, hab]; field_simp
  have e2 : x^2 - y^2 = -(((k:ℝ)+2)*q/ab * (((k:ℝ)+2)*(t - ((j:ℝ)+1)/((k:ℝ)+2)))) := by
    rw [hx2, hy2, hab]; field_simp; ring
  have e3 : μ ≤ ((j:ℝ)+1)*(1-t) + ((k:ℝ)+1-j)*t := by nlinarith
  rcases hq.eq_or_lt with hq0 | hq0
  · rw [← hq0] at hx2 hy2 ⊢
    simp at hx2 hy2
    simp [hx2, hy2]
  · set d := t - ((j:ℝ)+1)/((k:ℝ)+2)
    have hP : 0 < ((k:ℝ)+2)*q/ab := by positivity
    rw [e2] at h5
    have h6 : (x-y)^2 * (((k:ℝ)+2)*q/ab * μ) ≤ (x-y)^2 * (x^2+y^2) := by
      rw [e1]; gcongr
    have h7 := h6.trans h5
    have h8 : (x-y)^2 * μ ≤ ((k:ℝ)+2)*q/ab * (((k:ℝ)+2)*d)^2 := by
      apply le_of_mul_le_mul_left _ hP
      linarith
    rw [← le_div_iff₀ hμ] at h8
    refine h8.trans (le_of_eq ?_)
    field_simp

/-- angular estimate: weighted AM-GM plus Parseval -/
lemma carl (n : ℕ) (c : ℕ → ℂ) (h0 : c 0 = 0) (hn : c n = 0) (η : ℂ) (hη : ‖η‖ = 1) (L : ℝ) (hL : 0 < L) (l : ℝ) (hl : 0 < l) :
    ∫ α in (0:ℝ)..(2*Real.pi), ‖∑ j ∈ Finset.range n, c j * Complex.exp (((j:ℂ) * Complex.I) * α)‖
      ≤ l * Real.pi^2/(4*L) + Real.pi/l * (∑ j ∈ Finset.range n, ‖c j‖^2 + L^2 * ∑ j ∈ Finset.range n, ‖c j - η * c (j+1)‖^2) := by
  have hlor := lor_circ L hL η hη
  have hp := Real.pi_pos
  set P : ℝ → ℂ := fun α => ∑ j ∈ Finset.range n, c j * Complex.exp (((j:ℂ) * Complex.I) * α) with hP
  set R : ℝ → ℂ := fun α => ∑ j ∈ Finset.range n, (c j - η * c (j+1)) * Complex.exp (((j:ℂ) * Complex.I) * α) with hR
  have cP : Continuous P := by rw [hP]; fun_prop
  have cR : Continuous R := by rw [hR]; fun_prop
  have key : ∀ α : ℝ, ‖Complex.exp (α*Complex.I) - η‖ * ‖P α‖ = ‖R α‖ := by
    intro α
    have e1 : P α = Complex.exp (α*Complex.I) * ∑ j ∈ Finset.range n, c (j+1) * Complex.exp (((j:ℂ) * Complex.I) * α) := by
      have a1 := Finset.sum_range_succ (fun j => c j * Complex.exp (((j:ℂ) * Complex.I) * α)) n
      have a2 := Finset.sum_range_succ' (fun j => c j * Complex.exp (((j:ℂ) * Complex.I) * α)) n
      simp only [hn, h0, zero_mul, add_zero] at a1 a2
      simp only [hP]
      rw [← a1, a2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((j+1:ℕ):ℂ) * Complex.I * α = α * Complex.I + (j:ℂ) * Complex.I * α by push_cast; ring, Complex.exp_add]; ring
    have e2 : Complex.exp (α*Complex.I) * R α = (Complex.exp (α*Complex.I) - η) * P α := by
      rw [sub_mul]; nth_rewrite 2 [e1]
      simp only [hR, hP, sub_mul, Finset.sum_sub_distrib, mul_sub]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← norm_mul, ← e2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have p1 : ∫ α in (0:ℝ)..(2*Real.pi), ‖P α‖^2 = 2*Real.pi * ∑ j ∈ Finset.range n, ‖c j‖^2 := by
    have := parseval n c
    rw [intervalIntegral.integral_ofReal] at this
    exact_mod_cast this
  have p2 : ∫ α in (0:ℝ)..(2*Real.pi), ‖R α‖^2 = 2*Real.pi * ∑ j ∈ Finset.range n, ‖c j - η * c (j+1)‖^2 := by
    have := parseval n (fun j => c j - η * c (j+1))
    rw [intervalIntegral.integral_ofReal] at this
    exact_mod_cast this
  have hc : Continuous fun α : ℝ => 1/(1+L^2*‖Complex.exp (α*Complex.I) - η‖^2) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  have hm : ∫ α in (0:ℝ)..(2*Real.pi), ‖P α‖ ≤ ∫ α in (0:ℝ)..(2*Real.pi), ((l/2) * (1/(1+L^2*‖Complex.exp (α*Complex.I) - η‖^2)) + ((1/(2*l)) * ‖P α‖^2 + (L^2/(2*l)) * ‖R α‖^2)) := by
    refine intervalIntegral.integral_mono_on (by positivity) (cP.norm.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) fun α _ => ?_
    rw [← key α]
    set p := ‖P α‖
    set w := 1+L^2*‖Complex.exp (α*Complex.I) - η‖^2 with hw
    have hw0 : 0 < w := by positivity
    have e : l/2*(1/w) + (1/(2*l)*p^2 + L^2/(2*l)*(‖Complex.exp (α*Complex.I) - η‖*p)^2) - p = (l - w*p)^2/(2*l*w) := by
      field_simp; rw [hw]; ring
    have : 0 ≤ (l - w*p)^2/(2*l*w) := by positivity
    linarith
  refine hm.trans ?_
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [p1, p2]
  have := mul_le_mul_of_nonneg_left hlor (by positivity : 0 ≤ l/2)
  refine (add_le_add_left this _).trans (le_of_eq ?_)
  field_simp
  ring

/-- rotating the columns in mirror pairs preserves orthonormality -/
lemma orth_rot {n : ℕ} (D : Fin n → Fin n → ℝ) (hD : ∀ j j', ∑ a, D a j * D a j' = if j = j' then 1 else 0)
    (σ : Fin n → Fin n) (hσ : ∀ j, σ (σ j) = j) (c e : Fin n → ℝ) (hc : ∀ j, c (σ j) = c j) (he : ∀ j, e (σ j) = - e j)
    (h1 : ∀ j, c j^2 + e j^2 = 1) (j j' : Fin n) :
    ∑ a, (c j * D a j + e j * D a (σ j)) * (c j' * D a j' + e j' * D a (σ j')) = if j = j' then 1 else 0 := by
  have e1 : ∑ a, (c j * D a j + e j * D a (σ j)) * (c j' * D a j' + e j' * D a (σ j'))
     = c j * c j' * (∑ a, D a j * D a j') + c j * e j' * (∑ a, D a j * D a (σ j')) + e j * c j' * (∑ a, D a (σ j) * D a j') + e j * e j' * (∑ a, D a (σ j) * D a (σ j')) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, hD, hD, hD, hD]
  have inj : σ j = σ j' ↔ j = j' := ⟨fun h => by rw [← hσ j, h, hσ], fun h => by rw [h]⟩
  have s2 : σ j = j' ↔ j = σ j' := ⟨fun h => by rw [← h, hσ], fun h => by rw [h, hσ]⟩
  simp only [inj, s2]
  by_cases h : j = j'
  · subst h
    by_cases h' : j = σ j
    · have h2 := he j
      rw [← h'] at h2
      have h0 : e j = 0 := by linarith
      have h3 := h1 j
      rw [h0] at h3
      rw [h0]
      simp only [if_true]
      linarith
    · simp only [if_true, if_neg h']
      linarith [h1 j]
  · simp only [if_neg h]
    by_cases h' : j = σ j'
    · simp only [if_pos h']
      rw [h', hc, he]; ring
    · simp [h']

/-- rows of an orthogonal matrix are unit vectors -/
lemma row_unit {n : ℕ} (O : Fin n → Fin n → ℝ) (hO : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) (a : Fin n) :
    ∑ j, O a j^2 = 1 := by
  have h : (Matrix.of O).transpose * Matrix.of O = 1 := by
    ext j j'
    simp [Matrix.mul_apply, hO, Matrix.one_apply]
  have h2 := mul_eq_one_comm.mp h
  have h3 := congrFun (congrFun h2 a) a
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma amp_nonneg (k j : ℕ) (h) : 0 ≤ amp k j h := by unfold amp; positivity
lemma rt_cont (k j : ℕ) : Continuous fun h => Real.sqrt (amp k j h) := Real.continuous_sqrt.comp (amp_cont k j)

/-- weight -/
noncomputable def rho (k : ℕ) (t0 : ℝ) (h : Sphere 3) : ℝ := 1 + ((k:ℝ)+2) * (‖z1 h‖^2 - t0)^2
lemma rho_cont (k t0) : Continuous (rho k t0) := by have a := z1_cont; unfold rho; fun_prop
lemma rho_pos (k t0 h) : 0 < rho k t0 h := by unfold rho; positivity

lemma rho_le (k : ℕ) (t0 τ K : ℝ) (hK : ((k:ℝ)+2)*(t0 - τ)^2 ≤ K) (h) :
    rho k t0 h ≤ (1+2*K) + 2*((k:ℝ)+2) * (‖z1 h‖^2 - τ)^2 := by
  unfold rho
  have : (‖z1 h‖^2 - t0)^2 ≤ 2*(‖z1 h‖^2 - τ)^2 + 2*(t0-τ)^2 := by nlinarith [sq_nonneg ((‖z1 h‖^2 - τ) + (t0-τ))]
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (k:ℝ)+2)
  linarith

lemma mom_a (k j : ℕ) (hj : j ≤ k+1) (t0 K : ℝ) (hK : ((k:ℝ)+2)*(t0 - ((j:ℝ)+1)/((k:ℝ)+3))^2 ≤ K) :
    ∫ h, rho k t0 h * amp (k+1) j h ∂(surface 3) ≤ 3 + 2*K := by
  have a := z1_cont
  have b := amp_cont (k+1) j
  have r := rho_cont k t0
  have hv := amp_var (k+1) j hj
  have hjk : (j:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hj
  push_cast at hv
  rw [show (k:ℝ)+1+2 = k+3 by ring, show (k:ℝ)+1+3 = k+4 by ring] at hv
  have h1 : ∫ h, rho k t0 h * amp (k+1) j h ∂(surface 3) ≤ ∫ h, ((1+2*K) * amp (k+1) j h + 2*((k:ℝ)+2) * (amp (k+1) j h * (‖z1 h‖^2 - ((j:ℝ)+1)/((k:ℝ)+3))^2)) ∂(surface 3) := by
    refine integral_mono (cont_int (by fun_prop)) (cont_int (by fun_prop)) fun h => ?_
    have := mul_le_mul_of_nonneg_right (rho_le k t0 _ K hK h) (amp_nonneg (k+1) j h)
    simp only
    linarith
  refine h1.trans ?_
  rw [integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_const_mul, integral_const_mul, hv, amp_int _ _ hj]
  have h2 : ((j:ℝ)+1)/((k:ℝ)+3) * (((j:ℝ)+2)/((k:ℝ)+4)) - (((j:ℝ)+1)/((k:ℝ)+3))^2 = ((j:ℝ)+1)*((k:ℝ)+2-j)/(((k:ℝ)+3)^2*((k:ℝ)+4)) := by
    field_simp; ring
  rw [h2]
  have h3 : ((k:ℝ)+2) * (((j:ℝ)+1)*((k:ℝ)+2-j)/(((k:ℝ)+3)^2*((k:ℝ)+4))) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    have : ((j:ℝ)+1)*((k:ℝ)+2-j) ≤ ((k:ℝ)+3)^2 := by nlinarith [sq_nonneg ((j:ℝ)+1), sq_nonneg ((k:ℝ)+2-j)]
    nlinarith [sq_nonneg ((k:ℝ)+3)]
  linarith

lemma mom_b (k j : ℕ) (hj : j ≤ k) (t0 K μ : ℝ) (hK : ((k:ℝ)+2)*(t0 - ((j:ℝ)+1)/((k:ℝ)+2))^2 ≤ K)
    (hμ : 0 < μ) (h1 : μ ≤ (j:ℝ)+1) (h2 : μ ≤ (k:ℝ)+1-j) :
    ∫ h, rho k t0 h * (Real.sqrt (amp (k+1) j h) - Real.sqrt (amp (k+1) (j+1) h))^2 ∂(surface 3) ≤ (13 + 2*K)/μ := by
  have a := z1_cont
  have b := amp_cont k j
  have r := rho_cont k t0
  have q1 := rt_cont (k+1) j
  have q2 := rt_cont (k+1) (j+1)
  have hv := amp_var k j hj
  have h4 := amp_m4 k j hj
  have hkj : (0:ℝ) < (k:ℝ)+1-j := lt_of_lt_of_le hμ h2
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  set N : ℝ := (k:ℝ)+2 with hN
  have hN0 : 0 < N := by positivity
  set c := ((j:ℝ)+1)/N with hc
  set ab := ((k:ℝ)+1-j)*((j:ℝ)+1) with hab
  have hab0 : 0 < ab := by positivity
  have hs : ∫ h, rho k t0 h * (Real.sqrt (amp (k+1) j h) - Real.sqrt (amp (k+1) (j+1) h))^2 ∂(surface 3)
      ≤ ∫ h, N^3/(ab*μ) * ((1+2*K) * (amp k j h * (‖z1 h‖^2 - c)^2) + 2*N*(amp k j h * (‖z1 h‖^2 - c)^4)) ∂(surface 3) := by
    refine integral_mono (cont_int (by fun_prop)) (cont_int (by fun_prop)) fun h => ?_
    have a1 := dA_pt k j hj μ hμ h1 h2 h
    have a2 := rho_le k t0 c K hK h
    have a3 := amp_nonneg k j h
    simp only
    calc _ ≤ ((1+2*K) + 2*N * (‖z1 h‖^2 - c)^2) * (N^3/(ab*μ) * (amp k j h * (‖z1 h‖^2 - c)^2)) := by
            exact mul_le_mul a2 a1 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  refine hs.trans ?_
  rw [integral_const_mul, integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_const_mul, integral_const_mul, hv, h4]
  have e1 : c * (((j:ℝ)+2)/((k:ℝ)+3)) - c^2 = ab/(N^2*((k:ℝ)+3)) := by
    rw [hc, hab]; field_simp; rw [hN]; ring
  have b1 : ab/(N^2*((k:ℝ)+3)) ≤ ab/N^3 := by
    apply div_le_div_of_nonneg_left hab0.le (by positivity)
    rw [pow_succ N 2]; gcongr; rw [hN]; linarith
  have hab2 : ab ≤ N^2 := by
    rw [hab, hN]; nlinarith [sq_nonneg ((j:ℝ)+1), sq_nonneg ((k:ℝ)+1-j)]
  have b2 : 3*((j:ℝ)+1)*((k:ℝ)+1-j)*(2*N^2 - 6*(((j:ℝ)+1)*((k:ℝ)+1-j)) + ((j:ℝ)+1)*((k:ℝ)+1-j)*N) / (N^4*((k:ℝ)+3)*((k:ℝ)+4)*((k:ℝ)+5)) ≤ 6*ab/N^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : 3*((j:ℝ)+1)*((k:ℝ)+1-j)*(2*N^2 - 6*(((j:ℝ)+1)*((k:ℝ)+1-j)) + ((j:ℝ)+1)*((k:ℝ)+1-j)*N) = 3*ab*(2*N^2-6*ab+ab*N) := by rw [hab]; ring
    rw [e]
    have e2 : (k:ℝ)+3 = N+1 := by rw [hN]; ring
    have e3 : (k:ℝ)+4 = N+2 := by rw [hN]; ring
    have e4 : (k:ℝ)+5 = N+3 := by rw [hN]; ring
    rw [e2, e3, e4]
    have g : 2*N^2-6*ab+ab*N ≤ 2*((N+1)*(N+2)*(N+3)) := by
      have := mul_le_mul_of_nonneg_right hab2 hN0.le
      nlinarith [pow_pos hN0 3, pow_pos hN0 2]
    have := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 3*ab*N^4)
    linarith
  rw [e1]
  calc _ ≤ N^3/(ab*μ) * ((1+2*K)*(ab/N^3) + 2*N*(6*ab/N^4)) := by gcongr
    _ = _ := by field_simp; ring

/-- a modulated packet -/
noncomputable def pkc (k : ℕ) (V : ℕ → ℝ) (ω : ℝ) (j : ℕ) (u v : ℂ) : ℂ :=
  ((V j : ℝ) : ℂ) * Complex.exp (((ω * j : ℝ) : ℂ) * Complex.I) * ((Real.sqrt (((k:ℝ)+1) * (k.choose j : ℝ)) : ℝ) : ℂ) * (u^j * v^(k-j))
noncomputable def pkF (k : ℕ) (V : ℕ → ℝ) (ω : ℝ) (u v : ℂ) : ℂ := ∑ j ∈ Finset.range (k+1), pkc k V ω j u v

lemma pkF_cont (k V ω) : Continuous fun p : ℂ × ℂ => pkF k V ω p.1 p.2 := by unfold pkF pkc; fun_prop

lemma unit_ex (z : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ z = ((‖z‖ : ℝ) : ℂ) * ζ :=
  ⟨Complex.exp (Complex.arg z * Complex.I), Complex.norm_exp_ofReal_mul_I _, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

lemma pkc_rot (k V ω j) (u v : ℂ) (α : ℝ) : pkc k V ω j (Complex.exp (α * Complex.I) * u) v = pkc k V ω j u v * Complex.exp (((j:ℂ) * Complex.I) * α) := by
  unfold pkc
  rw [mul_pow, ← Complex.exp_nat_mul, show (j:ℂ) * (α * Complex.I) = (j:ℂ) * Complex.I * α by ring]; ring

lemma rt_eq (k j : ℕ) (h) : Real.sqrt (amp k j h) = Real.sqrt (((k:ℝ)+1) * (k.choose j : ℝ)) * (‖z1 h‖^j * ‖z2 h‖^(k-j)) := by
  unfold amp
  rw [Real.sqrt_mul (by positivity), ← pow_mul, ← pow_mul, mul_comm 2 j, mul_comm 2 (k-j), pow_mul, pow_mul, ← mul_pow, Real.sqrt_sq (by positivity)]

lemma pkc_norm (k V ω j) (h) : ‖pkc k V ω j (z1 h) (z2 h)‖^2 = V j^2 * amp k j h := by
  have : ‖pkc k V ω j (z1 h) (z2 h)‖ = |V j| * Real.sqrt (amp k j h) := by
    unfold pkc
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, rt_eq, norm_mul, norm_pow, norm_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [this, mul_pow, sq_abs, Real.sq_sqrt (amp_nonneg _ _ _)]

lemma pkc_diff (k V ω) (h) : ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ j < k, ‖pkc k V ω j (z1 h) (z2 h) - η * pkc k V ω (j+1) (z1 h) (z2 h)‖^2
    = (V j * Real.sqrt (amp k j h) - V (j+1) * Real.sqrt (amp k (j+1) h))^2 := by
  obtain ⟨a, ha, ea⟩ := unit_ex (z1 h)
  obtain ⟨b, hb, eb⟩ := unit_ex (z2 h)
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
  refine ⟨Complex.exp (((-ω : ℝ) : ℂ) * Complex.I) * b / a, by rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, ha, hb]; norm_num, fun j hj => ?_⟩
  have e : pkc k V ω j (z1 h) (z2 h) - Complex.exp (((-ω : ℝ) : ℂ) * Complex.I) * b / a * pkc k V ω (j+1) (z1 h) (z2 h)
      = ((V j * Real.sqrt (amp k j h) - V (j+1) * Real.sqrt (amp k (j+1) h) : ℝ) : ℂ) * (Complex.exp (((ω * j : ℝ) : ℂ) * Complex.I) * (a^j * b^(k-j))) := by
    have hx : Complex.exp (((ω * j : ℝ) : ℂ) * Complex.I) = Complex.exp (((-ω : ℝ) : ℂ) * Complex.I) * Complex.exp (((ω * (j+1:ℕ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hk : k - j = (k-(j+1)) + 1 := by omega
    rw [rt_eq, rt_eq]
    unfold pkc
    rw [hx]
    generalize Complex.exp (((-ω : ℝ) : ℂ) * Complex.I) = E1
    generalize Complex.exp (((ω * (j+1:ℕ) : ℝ) : ℂ) * Complex.I) = E2
    generalize ‖z1 h‖ = r at *
    generalize ‖z2 h‖ = s at *
    rw [ea, eb, hk]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, ha, hb, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]
  simp

/-- averaged pointwise bound -/
lemma pkF_avg (k : ℕ) (V : ℕ → ℝ) (ω : ℝ) (h0 : V 0 = 0) (hk : V k = 0) (h : Sphere 3) (L l : ℝ) (hL : 0 < L) (hl : 0 < l) :
    ∫ α in (0:ℝ)..(2*Real.pi), ‖pkF k V ω (Complex.exp (α * Complex.I) * z1 h) (z2 h)‖ ≤
      l * Real.pi^2/(4*L) + Real.pi/l * ∑ j ∈ Finset.range k, (V j^2 * amp k j h + L^2 * (V j * Real.sqrt (amp k j h) - V (j+1) * Real.sqrt (amp k (j+1) h))^2) := by
  obtain ⟨η, hη, hd⟩ := pkc_diff k V ω h
  have ck : pkc k V ω k (z1 h) (z2 h) = 0 := by unfold pkc; rw [hk]; simp
  have c0 : pkc k V ω 0 (z1 h) (z2 h) = 0 := by unfold pkc; rw [h0]; simp
  have := carl k (fun j => pkc k V ω j (z1 h) (z2 h)) c0 ck η hη L hL l hl
  simp only [pkF, pkc_rot, Finset.sum_range_succ _ k, ck, zero_mul, add_zero]
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 3
  · exact Finset.sum_congr rfl fun j _ => pkc_norm k V ω j h
  · exact Finset.sum_congr rfl fun j hj => by rw [hd j (Finset.mem_range.mp hj)]

lemma pi_sq16 : Real.pi^2 ≤ 16 := by
  have h1 := Real.pi_le_four
  have h2 := Real.pi_pos
  calc Real.pi^2 ≤ 4^2 := by gcongr
    _ = 16 := by norm_num

set_option maxHeartbeats 2000000 in
/-- the packet estimate -/
lemma pack (k : ℕ) (V : ℕ → ℝ) (ω t0 K K' δ μ s : ℝ) (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ k) (h0 : V 0 = 0) (hk : V (k+1) = 0)
    (h1 : ∀ j, |V j| ≤ 1) (hδ : ∀ j, |V j - V (j+1)| ≤ δ) (hδ' : ((k:ℝ)+2)*δ^2 ≤ K')
    (hsupp : ∀ j, j ∉ S → V j = 0 ∧ V (j+1) = 0) (hμ : 0 < μ) (hμN : μ ≤ (k:ℝ)+2)
    (hm : ∀ j ∈ S, μ ≤ (j:ℝ)+1 ∧ μ ≤ (k:ℝ)+1-j)
    (ht : ∀ j ∈ S, ((k:ℝ)+2)*(t0 - ((j:ℝ)+1)/((k:ℝ)+2))^2 ≤ K ∧ ((k:ℝ)+2)*(t0 - ((j:ℝ)+1)/((k:ℝ)+3))^2 ≤ K ∧ ((k:ℝ)+2)*(t0 - ((j:ℝ)+2)/((k:ℝ)+3))^2 ≤ K)
    (hs : (S.card : ℝ) ≤ s) (hs0 : 0 < s) (hK0 : 0 ≤ K) :
    ∫ h, ‖pkF (k+1) V ω (z1 h) (z2 h)‖ ∂(surface 3) ≤ (2 + ((3+2*K)*(1+2*K') + 2*(13+2*K))/2) * Real.sqrt (s/μ) := by
  have hp := Real.pi_pos
  have r := rho_cont k t0
  have rp := rho_pos k t0
  have a := z1_cont
  have am := fun j => amp_cont (k+1) j
  have rt := fun j => rt_cont (k+1) j
  have hK' : 0 ≤ K' := le_trans (by positivity) hδ'
  set N : ℝ := (k:ℝ)+2 with hN
  have hN0 : 0 < N := by positivity
  set Q := (3+2*K)*(1+2*K') + 2*(13+2*K) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set x := Real.sqrt (s/μ) with hx
  have hx0 : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx2 : x^2 = s/μ := Real.sq_sqrt (by positivity)
  set L := Real.sqrt N with hL
  have hL0 : 0 < L := Real.sqrt_pos.mpr hN0
  have hL2 : L^2 = N := Real.sq_sqrt hN0.le
  set T : ℕ → Sphere 3 → ℝ := fun j h => rho k t0 h * (V j^2 * amp (k+1) j h + N * (V j * Real.sqrt (amp (k+1) j h) - V (j+1) * Real.sqrt (amp (k+1) (j+1) h))^2) with hT
  have cT : ∀ j, Continuous (T j) := by
    intro j
    have := am j; have := rt j; have := rt (j+1)
    simp only [hT]; fun_prop
  have bT : ∀ j ∈ S, ∫ h, T j h ∂(surface 3) ≤ N/μ*Q := by
    intro j hj
    obtain ⟨t1, t2, t3⟩ := ht j hj
    obtain ⟨m1, m2⟩ := hm j hj
    have hjk := hS j hj
    have A1 := mom_a k j (by omega) t0 K t2
    have A2 := mom_a k (j+1) (by omega) t0 K (by push_cast; rw [show (j:ℝ)+1+1 = j+2 by ring]; exact t3)
    have A3 := mom_b k j hjk t0 K μ t1 hμ m1 m2
    have c1 := am j; have c2 := rt j; have c3 := rt (j+1); have c4 := am (j+1)
    have hle : ∫ h, T j h ∂(surface 3) ≤ ∫ h, (rho k t0 h * amp (k+1) j h + ((2*K') * (rho k t0 h * amp (k+1) (j+1) h)
        + (2*N) * (rho k t0 h * (Real.sqrt (amp (k+1) j h) - Real.sqrt (amp (k+1) (j+1) h))^2))) ∂(surface 3) := by
      refine integral_mono (cont_int (cT j)) (cont_int (by fun_prop)) fun h => ?_
      simp only [hT]
      have q1 := Real.sq_sqrt (amp_nonneg (k+1) (j+1) h)
      have q0 := amp_nonneg (k+1) j h
      have q2 := amp_nonneg (k+1) (j+1) h
      set u := Real.sqrt (amp (k+1) j h)
      set w := Real.sqrt (amp (k+1) (j+1) h)
      have v1 : V j^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h1 j)
      have v2 : (V j - V (j+1))^2 ≤ δ^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ j) 2
      have v3 : N * (V j - V (j+1))^2 ≤ K' := (mul_le_mul_of_nonneg_left v2 hN0.le).trans hδ'
      have v4 : (V j * u - V (j+1) * w)^2 ≤ 2*(V j^2*(u-w)^2) + 2*((V j - V (j+1))^2*w^2) := by
        nlinarith [sq_nonneg (V j*(u-w) - (V j - V (j+1))*w)]
      have v5 : V j^2*(u-w)^2 ≤ (u-w)^2 := mul_le_of_le_one_left (sq_nonneg _) v1
      have v6 : V j^2 * amp (k+1) j h ≤ amp (k+1) j h := mul_le_of_le_one_left q0 v1
      have v7 := mul_le_mul_of_nonneg_right v3 q2
      have v8 : N * (V j * u - V (j+1) * w)^2 ≤ 2*N*(u-w)^2 + 2*(K' * amp (k+1) (j+1) h) := by
        have := mul_le_mul_of_nonneg_left (v4.trans (by linarith : _ ≤ 2*(u-w)^2 + 2*((V j - V (j+1))^2*w^2))) hN0.le
        rw [q1] at this
        linarith
      have := mul_le_mul_of_nonneg_left (add_le_add v6 v8) (rp h).le
      linarith
    refine hle.trans ?_
    rw [integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_const_mul, integral_const_mul]
    have g1 : 1 ≤ N/μ := by rw [le_div_iff₀ hμ]; linarith
    have g2 := mul_le_mul_of_nonneg_left A2 (by positivity : 0 ≤ 2*K')
    have g3 := mul_le_mul_of_nonneg_left A3 (by positivity : 0 ≤ 2*N)
    have g4 := mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ (3+2*K)*(1+2*K'))
    have g5 : 2*N*((13+2*K)/μ) = N/μ*(2*(13+2*K)) := by ring
    rw [hQ, mul_add (N/μ)]
    linarith
  have zT : ∀ j, j ∉ S → ∀ h, T j h = 0 := by
    intro j hj h
    obtain ⟨a1, a2⟩ := hsupp j hj
    simp only [hT, a1, a2]; ring
  have sT : ∫ h, ∑ j ∈ Finset.range (k+1), T j h ∂(surface 3) ≤ s * (N/μ*Q) := by
    rw [integral_finset_sum _ fun j _ => cont_int (cT j)]
    have hsub : S ⊆ Finset.range (k+1) := fun j hj => Finset.mem_range.mpr (by have := hS j hj; omega)
    rw [← Finset.sum_subset hsub fun j _ hj => by simp [zT j hj]]
    refine (Finset.sum_le_card_nsmul S _ _ bT).trans ?_
    rw [nsmul_eq_mul]; gcongr
  have ir : ∫ h, 1/rho k t0 h ∂(surface 3) ≤ Real.pi/L := by
    have := t_unif (fun t => 1/(1+L^2*(t-t0)^2)) (by
      refine Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity)
    rw [hL2] at this
    have h2 := lor L t0 0 1 hL0
    rw [hL2] at h2
    unfold rho
    rw [← hN, this]; exact h2
  have cir : Continuous fun h => 1/rho k t0 h := Continuous.div (by fun_prop) (by fun_prop) fun h => (rp h).ne'
  have main := avg_rot (fun u v => ‖pkF (k+1) V ω u v‖) (pkF_cont (k+1) V ω).norm
  have ub : ∫ h, (∫ α in (0:ℝ)..(2*Real.pi), ‖pkF (k+1) V ω (Complex.exp (α * Complex.I) * z1 h) (z2 h)‖) ∂(surface 3)
      ≤ ∫ h, ((N*x*Real.pi^2/(4*L)) * (1/rho k t0 h) + (Real.pi/(N*x)) * ∑ j ∈ Finset.range (k+1), T j h) ∂(surface 3) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => ?_) (cont_int (by fun_prop)) (Filter.Eventually.of_forall fun h => ?_)
    · exact intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
    · have := pkF_avg (k+1) V ω h0 hk h L (N*x/rho k t0 h) hL0 (by have := rp h; positivity)
      refine this.trans (le_of_eq ?_)
      simp only [hT, ← Finset.mul_sum, hL2]
      have := (rp h).ne'
      field_simp
  rw [← main, integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_const_mul, integral_const_mul] at ub
  have u1 := mul_le_mul_of_nonneg_left ir (by positivity : 0 ≤ N*x*Real.pi^2/(4*L))
  have u2 := mul_le_mul_of_nonneg_left sT (by positivity : 0 ≤ Real.pi/(N*x))
  have w1 : N*x*Real.pi^2/(4*L) * (Real.pi/L) = Real.pi * (x * Real.pi^2/4) := by
    rw [← hL2]; field_simp
  have w2 : Real.pi/(N*x) * (s*(N/μ*Q)) = Real.pi * (x*Q) := by
    have : s*(N/μ*Q) = N*Q*x^2 := by rw [hx2]; ring
    rw [this]; field_simp
  rw [w1] at u1
  rw [w2] at u2
  set I := ∫ h, ‖pkF (k+1) V ω (z1 h) (z2 h)‖ ∂(surface 3)
  have f1 : Real.pi * (2*I) ≤ Real.pi * (x*Real.pi^2/4 + x*Q) := by linarith
  have f2 := le_of_mul_le_mul_left f1 hp
  have f3 := pi_sq16
  have f4 := mul_le_mul_of_nonneg_left f3 hx0.le
  linarith

/-! ## The orthogonal matrix -/
lemma sum_blocks (H B : ℕ) (f : ℕ → ℝ) : ∑ a ∈ Finset.range (H*B), f a = ∑ h ∈ Finset.range H, ∑ l ∈ Finset.range B, f (h*B+l) := by
  induction H with
  | zero => simp
  | succ H ih => rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

lemma dm (h l B : ℕ) (hl : l < B) : (h*B+l)/B = h ∧ (h*B+l)%B = l := by
  have hB : 0 < B := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hl, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

noncomputable def bD (M H a j : ℕ) : ℝ :=
  if a < H*(2*M) then (if a/(2*M) = j/(2*M) then Real.sqrt (2/((2*M:ℕ):ℝ)) * Real.cos ((((a%(2*M):ℕ):ℝ)+1/2) * (Real.pi * (((j%(2*M):ℕ):ℝ)+1/2) / ((2*M:ℕ):ℝ))) else 0)
  else (if a = j then 1 else 0)

lemma bD_block (M H h l j : ℕ) (hh : h < H) (hl : l < 2*M) :
    bD M H (h*(2*M)+l) j = if h = j/(2*M) then Real.sqrt (2/((2*M:ℕ):ℝ)) * Real.cos (((l:ℝ)+1/2) * (Real.pi * (((j%(2*M):ℕ):ℝ)+1/2) / ((2*M:ℕ):ℝ))) else 0 := by
  obtain ⟨e1, e2⟩ := dm h l (2*M) hl
  have : h*(2*M)+l < H*(2*M) := by
    have := Nat.mul_le_mul_right (2*M) (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at this; omega
  unfold bD
  rw [if_pos this, e1, e2]

lemma bD_orth (M H n : ℕ) (hM : 0 < M) (hn : H*(2*M) ≤ n) (j j' : ℕ) (hj : j < n) :
    ∑ a ∈ Finset.range n, bD M H a j * bD M H a j' = if j = j' then 1 else 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hB : 0 < 2*M := by omega
  rw [Finset.sum_range_add, sum_blocks]
  have e1 : ∑ h ∈ Finset.range H, ∑ l ∈ Finset.range (2*M), bD M H (h*(2*M)+l) j * bD M H (h*(2*M)+l) j' = if j < H*(2*M) ∧ j = j' then 1 else 0 := by
    have e2 : ∀ h ∈ Finset.range H, ∑ l ∈ Finset.range (2*M), bD M H (h*(2*M)+l) j * bD M H (h*(2*M)+l) j' = if h = j/(2*M) then (if j = j' then 1 else 0) else 0 := by
      intro h hh
      rw [Finset.mem_range] at hh
      rw [Finset.sum_congr rfl fun l hl => by rw [bD_block M H h l j hh (Finset.mem_range.mp hl), bD_block M H h l j' hh (Finset.mem_range.mp hl)]]
      by_cases h1 : h = j/(2*M)
      · by_cases h2 : h = j'/(2*M)
        · simp only [if_pos h1, if_pos h2]
          have := dct_orth (2*M) (j%(2*M)) (j'%(2*M)) (Nat.mod_lt _ hB) (Nat.mod_lt _ hB)
          have hs : Real.sqrt (2/((2*M:ℕ):ℝ)) * Real.sqrt (2/((2*M:ℕ):ℝ)) = 2/((2*M:ℕ):ℝ) := Real.mul_self_sqrt (by positivity)
          have hBr : (0:ℝ) < ((2*M:ℕ):ℝ) := by exact_mod_cast hB
          have g : ∀ s a b t : ℝ, s*s = t → s*a*(s*b) = t*(a*b) := by intro s a b t h; rw [← h]; ring
          have e3 : (j%(2*M) = j'%(2*M)) ↔ j = j' := ⟨fun h => by rw [← Nat.div_add_mod j (2*M), ← Nat.div_add_mod j' (2*M), h, ← h1, ← h2], fun h => by rw [h]⟩
          simp only [e3] at this
          have this2 : ∑ l ∈ Finset.range (2*M), Real.cos (((l:ℝ)+1/2) * (Real.pi * (((j%(2*M):ℕ):ℝ)+1/2) / ((2*M:ℕ):ℝ))) * Real.cos (((l:ℝ)+1/2) * (Real.pi * (((j'%(2*M):ℕ):ℝ)+1/2) / ((2*M:ℕ):ℝ))) = if j = j' then ((2*M:ℕ):ℝ)/2 else 0 := this
          rw [Finset.sum_congr rfl fun l _ => g _ _ _ _ hs, ← Finset.mul_sum, this2]
          split_ifs
          · field_simp
          · simp
        · have : j ≠ j' := fun h => h2 (by rw [← h]; exact h1)
          simp [h2, this]
      · simp [h1]
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq' (Finset.range H) (j/(2*M)) (fun _ => if j = j' then (1:ℝ) else 0)]
    simp only [Finset.mem_range, Nat.div_lt_iff_lt_mul hB]
    by_cases h1 : j < H*(2*M) <;> by_cases h2 : j = j' <;> simp [h1, h2]
  have e3 : ∑ x ∈ Finset.range r, bD M H (H*(2*M)+x) j * bD M H (H*(2*M)+x) j' = if H*(2*M) ≤ j ∧ j = j' then 1 else 0 := by
    have e4 : ∀ x ∈ Finset.range r, bD M H (H*(2*M)+x) j * bD M H (H*(2*M)+x) j' = if H*(2*M)+x = j ∧ j = j' then 1 else 0 := by
      intro x _
      unfold bD
      rw [if_neg (show ¬ (H*(2*M)+x < H*(2*M)) by omega), if_neg (show ¬ (H*(2*M)+x < H*(2*M)) by omega)]
      by_cases h1 : H*(2*M)+x = j
      · by_cases h2 : j = j'
        · rw [if_pos h1, if_pos (h1.trans h2), if_pos ⟨h1, h2⟩]; norm_num
        · rw [if_pos h1, if_neg (by rw [h1]; exact h2), if_neg (fun h => h2 h.2)]; norm_num
      · rw [if_neg h1, if_neg (show ¬ (H*(2*M)+x = j ∧ j = j') from fun h => h1 h.1)]; ring
    rw [Finset.sum_congr rfl e4]
    by_cases h1 : H*(2*M) ≤ j ∧ j = j'
    · rw [if_pos h1, Finset.sum_eq_single (j - H*(2*M))]
      · rw [if_pos ⟨by omega, h1.2⟩]
      · intro b _ hb; rw [if_neg]; omega
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun x _ => if_neg ?_
      omega
  rw [e1, e3]
  by_cases h1 : j < H*(2*M) <;> by_cases h2 : j = j'
  · have : ¬ (H*(2*M) ≤ j ∧ j = j') := by omega
    rw [if_pos ⟨h1, h2⟩, if_neg this, if_pos h2, add_zero]
  · simp [h2]
  · have : (H*(2*M) ≤ j ∧ j = j') := by omega
    have h3 : ¬ (j < H*(2*M) ∧ j = j') := by omega
    rw [if_neg h3, if_pos this, if_pos h2, zero_add]
  · simp [h2]

/-- mirror map at the interior block boundaries -/
def sg (M H j : ℕ) : ℕ := if j%(2*M) < M then (if 1 ≤ j/(2*M) ∧ j/(2*M) < H then j/(2*M)*(2*M)-1-j%(2*M) else j)
  else (if j/(2*M)+1 < H then (j/(2*M)+1)*(2*M)+(2*M-1-j%(2*M)) else j)
noncomputable def th (M r : ℕ) : ℝ := Real.pi/4*(1-((r:ℝ)+1/2)/M)
noncomputable def cw (M H j : ℕ) : ℝ := if j%(2*M) < M then (if 1 ≤ j/(2*M) ∧ j/(2*M) < H then Real.cos (th M (j%(2*M))) else 1)
  else (if j/(2*M)+1 < H then Real.cos (th M (2*M-1-j%(2*M))) else 1)
noncomputable def sw (M H j : ℕ) : ℝ := if j%(2*M) < M then (if 1 ≤ j/(2*M) ∧ j/(2*M) < H then -Real.sin (th M (j%(2*M))) else 0)
  else (if j/(2*M)+1 < H then Real.sin (th M (2*M-1-j%(2*M))) else 0)

lemma sg_R (M H q r : ℕ) (hq : q+1 < H) (hr : r < M) :
    sg M H ((q+1)*(2*M)+r) = q*(2*M)+(2*M-1-r) ∧ cw M H ((q+1)*(2*M)+r) = Real.cos (th M r) ∧ sw M H ((q+1)*(2*M)+r) = - Real.sin (th M r) := by
  obtain ⟨e1, e2⟩ := dm (q+1) r (2*M) (by omega)
  unfold sg cw sw
  rw [e1, e2]
  have h : 1 ≤ q+1 ∧ q+1 < H := by omega
  simp only [if_pos hr, if_pos h]
  refine ⟨?_, trivial, trivial⟩
  rw [Nat.succ_mul]; omega
lemma sg_L (M H q r : ℕ) (hq : q+1 < H) (hr : r < M) :
    sg M H (q*(2*M)+(2*M-1-r)) = (q+1)*(2*M)+r ∧ cw M H (q*(2*M)+(2*M-1-r)) = Real.cos (th M r) ∧ sw M H (q*(2*M)+(2*M-1-r)) = Real.sin (th M r) := by
  obtain ⟨e1, e2⟩ := dm q (2*M-1-r) (2*M) (by omega)
  unfold sg cw sw
  rw [e1, e2]
  have h : ¬ (2*M-1-r < M) := by omega
  have h2 : 2*M-1-(2*M-1-r) = r := by omega
  simp only [if_neg h, if_pos hq, h2]
  exact ⟨trivial, trivial, trivial⟩

lemma sg_cases (M H j : ℕ) (hM : 0 < M) :
    (sg M H j = j ∧ cw M H j = 1 ∧ sw M H j = 0 ∧ (j < M ∨ (H*(2*M) ≤ j + M)))
    ∨ (∃ q r, q+1 < H ∧ r < M ∧ j = (q+1)*(2*M)+r) ∨ (∃ q r, q+1 < H ∧ r < M ∧ j = q*(2*M)+(2*M-1-r)) := by
  have hd := Nat.div_add_mod j (2*M)
  have hl := Nat.mod_lt j (by omega : 0 < 2*M)
  rw [mul_comm] at hd
  by_cases h1 : j%(2*M) < M
  · by_cases h2 : 1 ≤ j/(2*M) ∧ j/(2*M) < H
    · right; left
      exact ⟨j/(2*M)-1, j%(2*M), by omega, h1, by rw [Nat.sub_add_cancel h2.1]; omega⟩
    · left
      refine ⟨by unfold sg; rw [if_pos h1, if_neg h2], by unfold cw; rw [if_pos h1, if_neg h2], by unfold sw; rw [if_pos h1, if_neg h2], ?_⟩
      by_cases h3 : 1 ≤ j/(2*M)
      · right
        have : H ≤ j/(2*M) := by omega
        have := Nat.mul_le_mul_right (2*M) this
        omega
      · left
        have : j/(2*M) = 0 := Nat.lt_one_iff.mp (not_le.mp h3)
        rw [this, Nat.zero_mul] at hd; omega
  · by_cases h2 : j/(2*M)+1 < H
    · right; right
      exact ⟨j/(2*M), 2*M-1-j%(2*M), h2, by omega, by omega⟩
    · left
      refine ⟨by unfold sg; rw [if_neg h1, if_neg h2], by unfold cw; rw [if_neg h1, if_neg h2], by unfold sw; rw [if_neg h1, if_neg h2], Or.inr ?_⟩
      have := Nat.mul_le_mul_right (2*M) (not_lt.mp h2)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega

lemma sg_props (M H j : ℕ) (hM : 0 < M) :
    sg M H (sg M H j) = j ∧ cw M H (sg M H j) = cw M H j ∧ sw M H (sg M H j) = - sw M H j ∧ cw M H j^2 + sw M H j^2 = 1 ∧ (∀ n, H*(2*M) ≤ n → j < n → sg M H j < n) := by
  rcases sg_cases M H j hM with ⟨h1, h2, h3, _⟩ | ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩
  · rw [h1, h1, h2, h3]; simp
  · obtain ⟨a1, a2, a3⟩ := sg_R M H q r hq hr
    obtain ⟨b1, b2, b3⟩ := sg_L M H q r hq hr
    rw [a1, a2, a3, b1, b2, b3]
    refine ⟨rfl, rfl, by ring, by rw [neg_sq]; exact Real.cos_sq_add_sin_sq _, fun n h1 h2 => ?_⟩
    rw [Nat.succ_mul] at h2; omega
  · obtain ⟨a1, a2, a3⟩ := sg_R M H q r hq hr
    obtain ⟨b1, b2, b3⟩ := sg_L M H q r hq hr
    rw [b1, a1, a2, a3, b2, b3]
    refine ⟨rfl, rfl, rfl, Real.cos_sq_add_sin_sq _, fun n h1 h2 => ?_⟩
    have := Nat.mul_le_mul_right (2*M) (by omega : q+1+1 ≤ H)
    rw [Nat.succ_mul] at this; omega

/-! ## Windows and packets -/
noncomputable def Vw (M h j : ℕ) : ℝ := Real.sin (Real.pi/4 * max 0 (2 - |((j:ℝ)+1/2-(2*h+1)*M)/M|))

lemma Vw_val (M h j : ℕ) (x : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (hu : |(j:ℝ)+1/2-(2*h+1)*M| = (2-x)*M) : Vw M h j = Real.sin (Real.pi/4*x) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  unfold Vw
  rw [abs_div, abs_of_pos hMr, hu, mul_div_assoc, div_self hMr.ne', mul_one, show 2-(2-x) = x by ring, max_eq_right hx]

lemma Vw_zero (M h j : ℕ) (hM : 0 < M) (hu : j + M < 2*h*M ∨ (2*h+3)*M ≤ j) : Vw M h j = 0 := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have : (2:ℝ)*M ≤ |(j:ℝ)+1/2-(2*h+1)*M| := by
    rcases hu with hu | hu
    · have h1 : (j:ℝ)+1+M ≤ 2*h*M := by exact_mod_cast (by omega : j+1+M ≤ 2*h*M)
      exact le_trans (by linarith) (neg_le_abs _)
    · have h1 : (2*(h:ℝ)+3)*M ≤ j := by exact_mod_cast hu
      exact le_trans (by linarith) (le_abs_self _)
  unfold Vw
  rw [abs_div, abs_of_pos hMr, max_eq_left, mul_zero, Real.sin_zero]
  have := (le_div_iff₀ hMr).mpr this
  linarith

lemma Vw_le (M h j : ℕ) : |Vw M h j| ≤ 1 := Real.abs_sin_le_one _

lemma Vw_lip (M h j : ℕ) (hM : 0 < M) : |Vw M h j - Vw M h (j+1)| ≤ 1/M := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hp := Real.pi_pos
  unfold Vw
  have l1 : ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ |x-y| := fun x y => by
    have := Real.lipschitzWith_sin.dist_le_mul x y
    simpa [Real.dist_eq] using this
  refine (l1 _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi/4)]
  have l2 : ∀ x y : ℝ, |max 0 (2-|x|) - max 0 (2-|y|)| ≤ |x-y| := fun x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ?_
    rw [show 2-|x|-(2-|y|) = |y|-|x| by ring, abs_sub_comm x y]
    exact abs_abs_sub_abs_le _ _
  have l3 := l2 (((j:ℝ)+1/2-(2*h+1)*M)/M) ((((j+1:ℕ):ℝ)+1/2-(2*h+1)*M)/M)
  have e : ((j:ℝ)+1/2-(2*h+1)*M)/M - (((j+1:ℕ):ℝ)+1/2-(2*h+1)*M)/M = -(1/M) := by
    push_cast; field_simp; ring
  have e2 : |(1:ℝ)/M| = 1/M := abs_of_pos (by positivity)
  rw [e, abs_neg, e2] at l3
  have h4 : Real.pi/4 ≤ 1 := by linarith [Real.pi_le_four]
  calc _ ≤ 1 * (1/(M:ℝ)) := mul_le_mul h4 l3 (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _

lemma cos_anti (l B : ℕ) (hB : 0 < B) (x : ℝ) : Real.cos (((l:ℝ)+1/2) * (Real.pi * ((B:ℝ)+x) / B)) = - Real.cos (((l:ℝ)+1/2) * (Real.pi * ((B:ℝ)-x) / B)) := by
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have e1 : ((l:ℝ)+1/2) * (Real.pi * ((B:ℝ)+x) / B) = (l*Real.pi + Real.pi/2) + ((l:ℝ)+1/2) * (Real.pi * x / B) := by
    field_simp; try ring
  have e2 : ((l:ℝ)+1/2) * (Real.pi * ((B:ℝ)-x) / B) = (l*Real.pi + Real.pi/2) - ((l:ℝ)+1/2) * (Real.pi * x / B) := by
    field_simp; try ring
  have e3 : Real.cos (l*Real.pi + Real.pi/2) = 0 := by rw [Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  rw [e1, e2, Real.cos_add, Real.cos_sub, e3]; ring

/-- the rotated block rows are windowed cosines -/
lemma entry (M H h l j : ℕ) (hM : 0 < M) (h1 : 1 ≤ h) (h2 : h+1 < H) (hl : l < 2*M) :
    cw M H j * bD M H (h*(2*M)+l) j + sw M H j * bD M H (h*(2*M)+l) (sg M H j)
      = Real.sqrt (2/((2*M:ℕ):ℝ)) * (Vw M h j * Real.cos (((l:ℝ)+1/2) * (Real.pi * ((j:ℝ)-h*(2*M)+1/2) / ((2*M:ℕ):ℝ)))) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hh : h < H := by omega
  have hB : 0 < 2*M := by omega
  have hm1 : 2*M ≤ h*(2*M) := by simpa using Nat.mul_le_mul_right (2*M) h1
  have hm2 : h*(2*M)+2*(2*M) ≤ H*(2*M) := by
    have := Nat.mul_le_mul_right (2*M) (by omega : h+2 ≤ H)
    rwa [Nat.add_mul] at this
  rcases sg_cases M H j hM with ⟨g1, g2, g3, g4⟩ | ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩
  · have a1 : h ≠ j/(2*M) := by
      intro e
      have d := Nat.div_add_mod j (2*M)
      have d2 := Nat.mod_lt j hB
      rw [← e, mul_comm] at d
      omega
    have a2 : Vw M h j = 0 := by
      apply Vw_zero _ _ _ hM
      have e1 : 2*h*M = h*(2*M) := by ring
      have e2 : (2*h+3)*M = h*(2*M)+3*M := by ring
      rw [e1, e2]; omega
    rw [g1, g2, g3, a2, bD_block M H h l j hh hl, if_neg a1]; ring
  · obtain ⟨g1, g2, g3⟩ := sg_R M H q r hq hr
    have hrr : (r:ℝ)+1 ≤ M := by exact_mod_cast hr
    have hx0 : ((r:ℝ)+1/2)/M ≤ 1 := by rw [div_le_one hMr]; linarith
    have hxx : ((r:ℝ)+1/2)/M*M = r+1/2 := div_mul_cancel₀ _ hMr.ne'
    have hx1 : 0 ≤ ((r:ℝ)+1/2)/M := by positivity
    rw [g1, g2, g3, bD_block M H h l _ hh hl, bD_block M H h l _ hh hl, (dm (q+1) r (2*M) (by omega)).1, (dm (q+1) r (2*M) (by omega)).2,
      (dm q (2*M-1-r) (2*M) (by omega)).1, (dm q (2*M-1-r) (2*M) (by omega)).2]
    by_cases a1 : h = q+1
    · subst a1
      rw [if_pos rfl, if_neg (by omega), Vw_val M (q+1) _ (1+((r:ℝ)+1/2)/M) hM (by positivity) (by
        rw [abs_of_nonpos] <;> push_cast <;> nlinarith)]
      have : Real.sin (Real.pi/4*(1+((r:ℝ)+1/2)/M)) = Real.cos (th M r) := by
        rw [← Real.cos_pi_div_two_sub]; congr 1; unfold th; ring
      rw [this]
      have e : (((q+1)*(2*M)+r:ℕ):ℝ) - ((q+1:ℕ):ℝ)*(2*M)+1/2 = (r:ℝ)+1/2 := by push_cast; ring
      rw [e]; ring
    · by_cases a2 : h = q
      · subst a2
        rw [if_neg (by omega), if_pos rfl, Vw_val M h _ (1-((r:ℝ)+1/2)/M) hM (by linarith) (by
          rw [abs_of_nonneg] <;> push_cast <;> nlinarith)]
        have e : (((h+1)*(2*M)+r:ℕ):ℝ) - (h:ℝ)*(2*M)+1/2 = ((2*M:ℕ):ℝ) + ((r:ℝ)+1/2) := by push_cast; ring
        have e' : ((2*M-1-r:ℕ):ℝ)+1/2 = ((2*M:ℕ):ℝ) - ((r:ℝ)+1/2) := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
        rw [e, e', cos_anti l (2*M) hB]
        unfold th; ring
      · rw [if_neg a1, if_neg a2, Vw_zero _ _ _ hM]
        · ring
        · have e1 : 2*h*M = h*(2*M) := by ring
          have e2 : (2*h+3)*M = h*(2*M)+3*M := by ring
          rw [e1, e2]
          rcases lt_or_gt_of_ne a2 with a3 | a3
          · right
            have := Nat.mul_le_mul_right (2*M) (by omega : h+1+1 ≤ q+1)
            rw [Nat.add_mul, Nat.add_mul] at this; omega
          · left
            have := Nat.mul_le_mul_right (2*M) (by omega : q+1+1 ≤ h)
            rw [Nat.add_mul (q+1)] at this; omega
  · obtain ⟨g1, g2, g3⟩ := sg_L M H q r hq hr
    have hrr : (r:ℝ)+1 ≤ M := by exact_mod_cast hr
    have hx0 : ((r:ℝ)+1/2)/M ≤ 1 := by rw [div_le_one hMr]; linarith
    have hxx : ((r:ℝ)+1/2)/M*M = r+1/2 := div_mul_cancel₀ _ hMr.ne'
    have hx1 : 0 ≤ ((r:ℝ)+1/2)/M := by positivity
    have e' : ((2*M-1-r:ℕ):ℝ) = 2*M - 1 - r := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [g1, g2, g3, bD_block M H h l _ hh hl, bD_block M H h l _ hh hl, (dm (q+1) r (2*M) (by omega)).1, (dm (q+1) r (2*M) (by omega)).2,
      (dm q (2*M-1-r) (2*M) (by omega)).1, (dm q (2*M-1-r) (2*M) (by omega)).2]
    by_cases a1 : h = q
    · subst a1
      rw [if_pos rfl, if_neg (by omega), Vw_val M h _ (1+((r:ℝ)+1/2)/M) hM (by positivity) (by
        rw [Nat.cast_add, e', abs_of_nonneg] <;> push_cast <;> nlinarith)]
      have : Real.sin (Real.pi/4*(1+((r:ℝ)+1/2)/M)) = Real.cos (th M r) := by
        rw [← Real.cos_pi_div_two_sub]; congr 1; unfold th; ring
      rw [this]
      have e : ((h*(2*M)+(2*M-1-r):ℕ):ℝ) - (h:ℝ)*(2*M)+1/2 = ((2*M-1-r:ℕ):ℝ)+1/2 := by rw [Nat.cast_add]; push_cast; ring
      rw [e]; ring
    · by_cases a2 : h = q+1
      · subst a2
        rw [if_neg (by omega), if_pos rfl, Vw_val M (q+1) _ (1-((r:ℝ)+1/2)/M) hM (by linarith) (by
          rw [Nat.cast_add, e', abs_of_nonpos] <;> push_cast <;> nlinarith)]
        have e : ((q*(2*M)+(2*M-1-r):ℕ):ℝ) - ((q+1:ℕ):ℝ)*(2*M)+1/2 = -((r:ℝ)+1/2) := by rw [Nat.cast_add, e']; push_cast; ring
        have e3 : ((l:ℝ)+1/2) * (Real.pi * (-((r:ℝ)+1/2)) / ((2*M:ℕ):ℝ)) = -(((l:ℝ)+1/2) * (Real.pi * ((r:ℝ)+1/2) / ((2*M:ℕ):ℝ))) := by ring
        rw [e, e3, Real.cos_neg]
        unfold th; ring
      · rw [if_neg a1, if_neg a2, Vw_zero _ _ _ hM]
        · ring
        · have e1 : 2*h*M = h*(2*M) := by ring
          have e2 : (2*h+3)*M = h*(2*M)+3*M := by ring
          rw [e1, e2]
          rcases lt_or_gt_of_ne a1 with a3 | a3
          · right
            have := Nat.mul_le_mul_right (2*M) (by omega : h+1 ≤ q)
            rw [Nat.add_mul] at this; omega
          · left
            have := Nat.mul_le_mul_right (2*M) (by omega : q+1+1 ≤ h)
            rw [Nat.add_mul (q+1), Nat.add_mul] at this; omega

lemma pk_bound (k M H h p : ℕ) (hM : 0 < M) (hn1 : H*(2*M) ≤ k+2) (hn2 : k+2 < (M+1)*(M+1)) (hn3 : M*M ≤ k+2)
    (hp : 0 < p) (h1 : p ≤ h) (h2 : h+p+1 ≤ H) (ω : ℝ) :
    ∫ x, ‖pkF (k+1) (Vw M h) ω (z1 x) (z2 x)‖ ∂(surface 3) ≤ 205 * Real.sqrt (5/p) := by
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hm1 : p*(2*M) ≤ h*(2*M) := Nat.mul_le_mul_right (2*M) h1
  have hm2 : h*(2*M)+p*(2*M)+2*M ≤ H*(2*M) := by
    have := Nat.mul_le_mul_right (2*M) h2
    rw [Nat.add_mul, Nat.add_mul] at this; omega
  have hpM : M ≤ p*M := Nat.le_mul_of_pos_left _ hp
  have e0 : p*(2*M) = 2*(p*M) := by ring
  have e1 : 2*h*M = h*(2*M) := by ring
  have e2 : (2*h+3)*M = h*(2*M)+3*M := by ring
  have hN : (0:ℝ) < (k:ℝ)+2 := by positivity
  have hN1 : (M:ℝ)*M ≤ (k:ℝ)+2 := by exact_mod_cast hn3
  have hN2 : (k:ℝ)+2 ≤ 4*(M*M) := by
    have : (k:ℝ)+2 < (M+1)*(M+1) := by exact_mod_cast hn2
    nlinarith
  have key := pack k (Vw M h) ω (((2*h+1)*M)/((k:ℝ)+2)) 16 4 (1/M) (p*M) (5*M) (Finset.Ico (h*(2*M)-M-1) (h*(2*M)+3*M)) (by
      intro j hj; rw [Finset.mem_Ico] at hj; omega)
    (Vw_zero _ _ _ hM (by rw [e1, e2]; omega)) (Vw_zero _ _ _ hM (by rw [e1, e2]; omega)) (Vw_le M h) (fun j => Vw_lip M h j hM)
    (by rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith)
    (by
      intro j hj
      rw [Finset.mem_Ico] at hj
      constructor <;> apply Vw_zero _ _ _ hM <;> rw [e1, e2] <;> omega)
    (by positivity) (by exact_mod_cast (by omega : p*M ≤ k+2))
    (by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have a1 : p*M ≤ j+1 := by omega
      have a2 : p*M + j ≤ k+1 := by omega
      have b1 : (p:ℝ)*M ≤ j+1 := by exact_mod_cast a1
      have b2 : (p:ℝ)*M+j ≤ k+1 := by exact_mod_cast a2
      exact ⟨b1, by linarith⟩)
    (by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have a1 : h*(2*M) ≤ j+1+M := by omega
      have a2 : j+1 ≤ h*(2*M)+3*M := by omega
      have a3 : j+1 ≤ k+2 := by omega
      have b1 : (h:ℝ)*(2*M) ≤ j+1+M := by exact_mod_cast a1
      have b2 : (j:ℝ)+1 ≤ h*(2*M)+3*M := by exact_mod_cast a2
      have b3 : (j:ℝ)+1 ≤ k+2 := by exact_mod_cast a3
      have gen : ∀ x : ℝ, |x| ≤ 3*M → ((k:ℝ)+2)*(x/((k:ℝ)+2))^2 ≤ 16 := by
        intro x hx
        have : x^2 ≤ (3*M)^2 := by rw [← sq_abs x]; gcongr
        have e : ((k:ℝ)+2)*(x/((k:ℝ)+2))^2 = x^2/((k:ℝ)+2) := by field_simp
        rw [e, div_le_iff₀ hN]; nlinarith
      have c1 : 0 ≤ ((j:ℝ)+1)/((k:ℝ)+3) := by positivity
      have c2 : ((j:ℝ)+1)/((k:ℝ)+3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have d1 : ((2*h+1)*M)/((k:ℝ)+2) - ((j:ℝ)+1)/((k:ℝ)+2) = ((2*h+1)*M-(j+1))/((k:ℝ)+2) := by ring
      have d2 : ((2*h+1)*M)/((k:ℝ)+2) - ((j:ℝ)+1)/((k:ℝ)+3) = ((2*h+1)*M-(j+1) + ((j:ℝ)+1)/((k:ℝ)+3))/((k:ℝ)+2) := by
        field_simp; ring
      have d3 : ((2*h+1)*M)/((k:ℝ)+2) - ((j:ℝ)+2)/((k:ℝ)+3) = ((2*h+1)*M-(j+1) + (((j:ℝ)+1)/((k:ℝ)+3) - ((k:ℝ)+2)/((k:ℝ)+3)))/((k:ℝ)+2) := by
        field_simp; ring
      have c3 : 0 ≤ ((k:ℝ)+2)/((k:ℝ)+3) := by positivity
      have c4 : ((k:ℝ)+2)/((k:ℝ)+3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      rw [d1, d2, d3]
      refine ⟨gen _ ?_, gen _ ?_, gen _ ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : h*(2*M)+3*M - (h*(2*M)-M-1) ≤ 5*M)) (by positivity) (by norm_num)
  refine key.trans ?_
  have e3 : (5*(M:ℝ))/(p*M) = 5/p := by field_simp
  rw [e3]
  gcongr
  norm_num

lemma pkS_cont (k V ω) : Continuous fun h : Sphere 3 => pkF k V ω (z1 h) (z2 h) := by
  have a := z1_cont
  have b := z2_cont
  unfold pkF pkc; fun_prop

lemma pkF_one (k : ℕ) (V : ℕ → ℝ) (hV : ∑ j ∈ Finset.range (k+1), V j^2 = 1) : ∫ h, ‖pkF k V 0 (z1 h) (z2 h)‖ ∂(surface 3) ≤ 1 := by
  have := surf_prob
  have hp := Real.pi_pos
  have hc2 := pkS_cont k V 0
  have e2 : ∀ h, ∫ α in (0:ℝ)..(2*Real.pi), ‖pkF k V 0 (Complex.exp (α * Complex.I) * z1 h) (z2 h)‖^2 = 2*Real.pi * ∑ j ∈ Finset.range (k+1), V j^2 * amp k j h := by
    intro h
    have p := parseval (k+1) (fun j => pkc k V 0 j (z1 h) (z2 h))
    rw [intervalIntegral.integral_ofReal] at p
    have p2 := Complex.ofReal_injective p
    simp only [pkF, pkc_rot, p2, pkc_norm]
  have main := avg_rot (fun u v => ‖pkF k V 0 u v‖^2) ((pkF_cont k V 0).norm.pow 2)
  simp only [e2] at main
  have am := fun j => amp_cont k j
  rw [integral_const_mul, integral_finset_sum _ fun j _ => cont_int (by have := am j; fun_prop)] at main
  have main2 := mul_left_cancel₀ (by positivity) main
  have e3 : ∑ j ∈ Finset.range (k+1), ∫ h, V j^2 * amp k j h ∂(surface 3) = 1 := by
    rw [← hV]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [integral_const_mul, amp_int _ _ (by omega), mul_one]
  rw [e3] at main2
  have : ∫ h, ‖pkF k V 0 (z1 h) (z2 h)‖ ∂(surface 3) ≤ ∫ h, (1/2 + (1/2) * ‖pkF k V 0 (z1 h) (z2 h)‖^2) ∂(surface 3) := by
    refine integral_mono (cont_int hc2.norm) (cont_int (by fun_prop)) fun h => ?_
    simp only
    nlinarith [sq_nonneg (‖pkF k V 0 (z1 h) (z2 h)‖ - 1)]
  refine this.trans ?_
  rw [integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), integral_const_mul, main2]
  simp
  norm_num

lemma NN_one {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (hO : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) (a : Fin (k+1)) : NN O a ≤ 1 := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, ∀ j : Fin (k+1), V j.1 = O a j :=
    ⟨fun j => if h : j < k+1 then O a ⟨j, h⟩ else 0, fun j => by simp only [dif_pos j.2]⟩
  have e1 : ∀ u v, PhiC O a u v = pkF k V 0 u v := by
    intro u v
    unfold PhiC pkF
    rw [← Fin.sum_univ_eq_sum_range (fun j => pkc k V 0 j u v)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pkc
    rw [hV]
    push_cast
    simp
  unfold NN
  simp only [e1]
  apply pkF_one
  rw [← row_unit O hO a, ← Fin.sum_univ_eq_sum_range (fun j => V j^2)]
  exact Finset.sum_congr rfl fun j _ => by rw [hV]

lemma row_pack {k : ℕ} (O : Fin (k+1) → Fin (k+1) → ℝ) (a : Fin (k+1)) (V : ℕ → ℝ) (ω β s C : ℝ) (hs : 0 ≤ s)
    (hO : ∀ j : Fin (k+1), O a j = s * (V j * Real.cos (ω * (j:ℕ) + β)))
    (hC : ∀ ω, ∫ h, ‖pkF k V ω (z1 h) (z2 h)‖ ∂(surface 3) ≤ C) : NN O a ≤ s * C := by
  have c1 := pkS_cont k V ω
  have c2 := pkS_cont k V (-ω)
  have e1 : ∀ u v, PhiC O a u v = ((s/2:ℝ):ℂ) * (Complex.exp ((β:ℂ)*Complex.I) * pkF k V ω u v + Complex.exp (((-β:ℝ):ℂ)*Complex.I) * pkF k V (-ω) u v) := by
    intro u v
    unfold PhiC pkF
    rw [← Fin.sum_univ_eq_sum_range (fun j => pkc k V ω j u v), ← Fin.sum_univ_eq_sum_range (fun j => pkc k V (-ω) j u v), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pkc
    rw [hO]
    have e2 : ((Real.cos (ω * (j:ℕ) + β) : ℝ) : ℂ) = (Complex.exp ((β:ℂ)*Complex.I) * Complex.exp (((ω * (j:ℕ) : ℝ) : ℂ) * Complex.I) + Complex.exp (((-β:ℝ):ℂ)*Complex.I) * Complex.exp (((-ω * (j:ℕ) : ℝ) : ℂ) * Complex.I))/2 := by
      rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_cos, Complex.cos]
      congr 3 <;> push_cast <;> ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, e2]
    push_cast
    ring
  unfold NN
  have : ∫ h, ‖PhiC O a (z1 h) (z2 h)‖ ∂(surface 3) ≤ ∫ h, (s/2) * (‖pkF k V ω (z1 h) (z2 h)‖ + ‖pkF k V (-ω) (z1 h) (z2 h)‖) ∂(surface 3) := by
    simp only [e1]
    refine integral_mono (cont_int (by fun_prop)) (cont_int (by fun_prop)) fun h => ?_
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  refine this.trans ?_
  rw [integral_const_mul, integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop))]
  have := mul_le_mul_of_nonneg_left (add_le_add (hC ω) (hC (-ω))) (by positivity : 0 ≤ s/2)
  linarith

lemma sum_inv (H : ℕ) : ∑ h ∈ Finset.range H, 1/Real.sqrt h ≤ 2*Real.sqrt H := by
  have : ∀ H : ℕ, ∑ h ∈ Finset.range (H+1), 1/Real.sqrt h ≤ 2*Real.sqrt H := by
    intro H
    induction H with
    | zero => simp
    | succ H ih =>
      rw [Finset.sum_range_succ]
      have a0 : (0:ℝ) < ((H+1:ℕ):ℝ) := by positivity
      have a1 := Real.sqrt_pos.mpr a0
      have a2 := Real.sqrt_nonneg (H:ℝ)
      have a3 := Real.sq_sqrt a0.le
      have a4 := Real.sq_sqrt (Nat.cast_nonneg H : (0:ℝ) ≤ H)
      set x := Real.sqrt ((H+1:ℕ):ℝ)
      set y := Real.sqrt (H:ℝ)
      have a5 : 1/x ≤ 2*x-2*y := by
        rw [div_le_iff₀ a1]
        push_cast at a3
        nlinarith [sq_nonneg (x-y)]
      linarith
  cases H with
  | zero => simp
  | succ H =>
    refine (this H).trans ?_
    gcongr
    simp

lemma sum_rows (M H r : ℕ) (f : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (hM : 0 < M) (hr : r ≤ 2*M) (h1 : ∀ a < H*(2*M)+r, f a ≤ 1)
    (h2 : ∀ h l, 1 ≤ h → h+1 < H → l < 2*M → f (h*(2*M)+l) ≤ D/Real.sqrt M * (1/Real.sqrt (h:ℕ) + 1/Real.sqrt ((H-1-h:ℕ):ℝ))) :
    ∑ a ∈ Finset.range (H*(2*M)+r), f a ≤ 6*M + 8*D*(Real.sqrt M*Real.sqrt H) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hs := Real.sqrt_pos.mpr hMr
  have hs2 := Real.sq_sqrt hMr.le
  rw [Finset.sum_range_add, sum_blocks]
  have b1 : ∑ x ∈ Finset.range r, f (H*(2*M)+x) ≤ 2*M := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun x hx => h1 _ (by rw [Finset.mem_range] at hx; omega)).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, mul_one]; exact_mod_cast hr
  have b2 : ∀ h ∈ Finset.range H, ∑ l ∈ Finset.range (2*M), f (h*(2*M)+l) ≤ 2*M*(((if h = 0 then 1 else 0) + (if h = H-1 then 1 else 0)) + D/Real.sqrt M * (1/Real.sqrt (h:ℕ) + 1/Real.sqrt ((H-1-h:ℕ):ℝ))) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have b3 : ∀ l ∈ Finset.range (2*M), f (h*(2*M)+l) ≤ (((if h = 0 then 1 else 0) + (if h = H-1 then 1 else 0)) + D/Real.sqrt M * (1/Real.sqrt (h:ℕ) + 1/Real.sqrt ((H-1-h:ℕ):ℝ))) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have pos : 0 ≤ D/Real.sqrt M * (1/Real.sqrt (h:ℕ) + 1/Real.sqrt ((H-1-h:ℕ):ℝ)) := by positivity
      have q : f (h*(2*M)+l) ≤ 1 := h1 _ (by
        have := Nat.mul_le_mul_right (2*M) (Nat.succ_le_of_lt hh)
        rw [Nat.succ_mul] at this; omega)
      by_cases c1 : h = 0
      · rw [if_pos c1]; split_ifs <;> linarith
      · by_cases c2 : h = H-1
        · rw [if_neg c1, if_pos c2]; linarith
        · rw [if_neg c1, if_neg c2]
          have := h2 h l (by omega) (by omega) hl
          linarith
    refine (Finset.sum_le_card_nsmul _ _ _ b3).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have b4 := Finset.sum_le_sum b2
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun h => 1/Real.sqrt ((h:ℕ):ℝ)) H] at b4
  have c1 : ∑ h ∈ Finset.range H, (if h = 0 then (1:ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have c2 : ∑ h ∈ Finset.range H, (if h = H-1 then (1:ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have c3 := sum_inv H
  have c4 : D/Real.sqrt M * (∑ h ∈ Finset.range H, 1/Real.sqrt h + ∑ h ∈ Finset.range H, 1/Real.sqrt h) ≤ D/Real.sqrt M * (4*Real.sqrt H) := by
    gcongr; linarith
  have c5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add c1 c2) c4) (by positivity : 0 ≤ 2*(M:ℝ))
  have c6 : 2*(M:ℝ)*(D/Real.sqrt M*(4*Real.sqrt H)) = 8*D*(Real.sqrt M*Real.sqrt H) := by
    have : (M:ℝ)/Real.sqrt M = Real.sqrt M := by rw [div_eq_iff hs.ne']; linarith
    calc _ = 8*D*((M:ℝ)/Real.sqrt M*Real.sqrt H) := by ring
      _ = _ := by rw [this]
  linarith

/-- orthogonal packets with small mean `L¹` norm on the holomorphic space. -/
lemma packets : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ O : Fin (k+1) → Fin (k+1) → ℝ,
      (∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0) ∧ ∑ a, NN O a ≤ C * Real.sqrt ((k:ℝ)+1) := by
  refine ⟨6+8*615, by norm_num, fun k => ?_⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = Nat.sqrt (k+1) := ⟨_, rfl⟩
  have hn3 : M*M ≤ k+1 := by rw [hMd]; exact Nat.sqrt_le _
  have hn2 : k+1 < (M+1)*(M+1) := by rw [hMd]; exact Nat.lt_succ_sqrt _
  have hM : 0 < M := by rw [hMd]; exact Nat.sqrt_pos.mpr (by omega)
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨H, hHd⟩ : ∃ H, H = (k+1)/(2*M) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (k+1)%(2*M) := ⟨_, rfl⟩
  have hnr : k+1 = H*(2*M)+r := by rw [hHd, hr]; exact (Nat.div_add_mod' _ _).symm
  have hr2 : r ≤ 2*M := by rw [hr]; exact (Nat.mod_lt _ (by omega)).le
  have hn1 : H*(2*M) ≤ k+1 := by omega
  have sp := fun j => sg_props M H j hM
  set D : Fin (k+1) → Fin (k+1) → ℝ := fun a j => bD M H a j with hD
  have hDo : ∀ j j', ∑ a, D a j * D a j' = if j = j' then 1 else 0 := by
    intro j j'
    have := bD_orth M H (k+1) hM hn1 j j' j.2
    rw [← Fin.sum_univ_eq_sum_range (fun a => bD M H a j * bD M H a j')] at this
    simp only [Fin.ext_iff]
    exact this
  set σ : Fin (k+1) → Fin (k+1) := fun j => ⟨sg M H j, (sp j).2.2.2.2 _ hn1 j.2⟩ with hσ
  set O : Fin (k+1) → Fin (k+1) → ℝ := fun a j => cw M H j * D a j + sw M H j * D a (σ j) with hO
  have hOo : ∀ j j', ∑ a, O a j * O a j' = if j = j' then 1 else 0 :=
    orth_rot D hDo σ (fun j => Fin.ext (sp j).1) (fun j => cw M H j) (fun j => sw M H j) (fun j => (sp j).2.1) (fun j => (sp j).2.2.1) (fun j => (sp j).2.2.2.1)
  refine ⟨O, hOo, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ a : Fin (k+1), f a.1 = NN O a :=
    ⟨fun j => if h : j < k+1 then NN O ⟨j, h⟩ else 0, fun j => by simp only [dif_pos j.2]⟩
  have key := sum_rows M H r f 615 (by norm_num) hM hr2 (fun a ha => by
      rw [← hnr] at ha
      have := hf ⟨a, ha⟩
      simp only at this
      rw [this]; exact NN_one O hOo _) (by
      intro h l h1 h2 hl
      have ha : h*(2*M)+l < k+1 := by
        have := Nat.mul_le_mul_right (2*M) (by omega : h+1 ≤ H)
        rw [Nat.succ_mul] at this; omega
      have e := hf ⟨h*(2*M)+l, ha⟩
      simp only at e
      rw [e]
      obtain ⟨p, hp⟩ : ∃ p, p = min h (H-1-h) := ⟨_, rfl⟩
      have hp0 : 0 < p := by omega
      have hpr : (0:ℝ) < p := by exact_mod_cast hp0
      have hk : ∃ k', k = k'+1 := by
        have := Nat.mul_le_mul_right (2*M) (by omega : 3 ≤ H)
        exact ⟨k-1, by omega⟩
      have hpk : ∀ ω, ∫ x, ‖pkF k (Vw M h) ω (z1 x) (z2 x)‖ ∂(surface 3) ≤ 205 * Real.sqrt (5/p) := by
        clear_value O σ D
        obtain ⟨k', rfl⟩ := hk
        exact pk_bound k' M H h p hM hn1 hn2 hn3 hp0 (by omega) (by omega)
      have := row_pack O ⟨h*(2*M)+l, ha⟩ (Vw M h) (((l:ℝ)+1/2)*Real.pi/((2*M:ℕ):ℝ)) (((l:ℝ)+1/2)*Real.pi/((2*M:ℕ):ℝ)*(1/2-h*(2*M))) (Real.sqrt (2/((2*M:ℕ):ℝ))) _ (Real.sqrt_nonneg _) (by
        intro j
        have := entry M H h l j hM h1 h2 hl
        simp only [hO, hD, hσ]
        rw [this]
        congr 3; ring) hpk
      refine this.trans ?_
      have e1 : (2:ℝ)/((2*M:ℕ):ℝ) = 1/M := by push_cast; field_simp
      rw [e1, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
      have s5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have q1 : 1/Real.sqrt p ≤ 1/Real.sqrt (h:ℕ) + 1/Real.sqrt ((H-1-h:ℕ):ℝ) := by
        have n1 : 0 ≤ 1/Real.sqrt (h:ℕ) := by positivity
        have n2 : 0 ≤ 1/Real.sqrt ((H-1-h:ℕ):ℝ) := by positivity
        rcases min_choice h (H-1-h) with c | c <;> rw [hp, c] <;> linarith
      calc 1/Real.sqrt M * (205 * (Real.sqrt 5/Real.sqrt p)) = 205*Real.sqrt 5/Real.sqrt M * (1/Real.sqrt p) := by ring
        _ ≤ 615/Real.sqrt M * (1/Real.sqrt (h:ℕ) + 1/Real.sqrt ((H-1-h:ℕ):ℝ)) := by
          gcongr
          linarith)
  rw [← hnr, ← Fin.sum_univ_eq_sum_range] at key
  simp only [hf] at key
  refine key.trans ?_
  have t1 : (M:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]; exact_mod_cast hn3
  have t2 : Real.sqrt M * Real.sqrt H ≤ Real.sqrt ((k:ℝ)+1) := by
    rw [← Real.sqrt_mul hMr.le]
    apply Real.sqrt_le_sqrt
    have : (H:ℝ)*(2*M) ≤ k+1 := by exact_mod_cast hn1
    have : 0 ≤ (H:ℝ)*M := by positivity
    linarith
  linarith

end Prove2MeSteinerbergerSmallAverageNorm.Proof_optimal_cumulative_bound

open Prove2MeSteinerbergerSmallAverageNorm.Proof_optimal_cumulative_bound

theorem Prove2MeSteinerbergerSmallAverageNorm.optimal_cumulative_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 3, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((5 : ℝ)/6)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 3, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((5 : ℝ)/6) ≤ cumulative b N) := by
  obtain ⟨C₀, hC₀, h₀⟩ := packets
  obtain ⟨C, hC, h⟩ := core_of_packets C₀ hC₀ h₀
  obtain ⟨w, hw, hs⟩ := core_of_kernel C h
  exact ⟨upper_of_core w hw C hC hs, lower_half⟩
