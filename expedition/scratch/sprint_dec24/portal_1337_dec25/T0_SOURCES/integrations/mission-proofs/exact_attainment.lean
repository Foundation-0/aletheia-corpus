-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSteinerbergerFlatTorusLength.Proof_exact_attainment.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

namespace Prove2MeSteinerbergerFlatTorusLength.Proof_exact_attainment

noncomputable def tp {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i => ((x i : ℝ) : UnitAddCircle)

noncomputable def avg {d : ℕ} (F : UnitAddTorus (Fin d) → ℂ) (v : Fin d → ℤ)
    (X : UnitAddTorus (Fin d)) : ℂ :=
  ∫ t in (0:ℝ)..1, F (X + tp (fun i => t * (v i : ℝ)))

theorem tp_cont {d : ℕ} : Continuous (tp : (Fin d → ℝ) → UnitAddTorus (Fin d)) := by
  unfold tp
  refine continuous_pi fun i => ?_
  exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

theorem tp_quot {d : ℕ} :
    IsOpenQuotientMap (tp : (Fin d → ℝ) → UnitAddTorus (Fin d)) := by
  have h := IsOpenQuotientMap.piMap (ι := Fin d) (A := fun _ => ℝ) (B := fun _ => UnitAddCircle)
    (f := fun _ => (QuotientAddGroup.mk : ℝ → UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  exact h

theorem line_cont {d : ℕ} (v : Fin d → ℤ) :
    Continuous (fun p : UnitAddTorus (Fin d) × ℝ => p.1 + tp (fun i => p.2 * (v i : ℝ))) := by
  refine continuous_fst.add (tp_cont.comp ?_)
  exact continuous_pi fun i => continuous_snd.mul continuous_const

theorem avg_cont {d : ℕ} {F : UnitAddTorus (Fin d) → ℂ} (hF : Continuous F) (v : Fin d → ℤ) :
    Continuous (avg F v) := by
  unfold avg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hF.comp (line_cont v)

theorem avg_int {d : ℕ} {F : UnitAddTorus (Fin d) → ℂ} (hF : Continuous F) (v : Fin d → ℤ)
    (X : UnitAddTorus (Fin d)) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => F (X + tp (fun i => t * (v i : ℝ)))) MeasureTheory.volume a b := by
  apply Continuous.intervalIntegrable
  exact hF.comp ((line_cont v).comp (continuous_const.prodMk continuous_id))

theorem avg_le {d : ℕ} {F : UnitAddTorus (Fin d) → ℂ} {C : ℝ} (hF : ∀ X, ‖F X‖ ≤ C)
    (v : Fin d → ℤ) (X : UnitAddTorus (Fin d)) : ‖avg F v X‖ ≤ C := by
  unfold avg
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := C)
    (f := fun t : ℝ => F (X + tp (fun i => t * (v i : ℝ)))) (fun t _ => hF _)
  simpa using this

theorem avg_add {d : ℕ} {F G : UnitAddTorus (Fin d) → ℂ} (hF : Continuous F) (hG : Continuous G)
    (v : Fin d → ℤ) : avg (F + G) v = avg F v + avg G v := by
  funext X
  exact intervalIntegral.integral_add (avg_int hF v X 0 1) (avg_int hG v X 0 1)

theorem avg_sub {d : ℕ} {F G : UnitAddTorus (Fin d) → ℂ} (hF : Continuous F) (hG : Continuous G)
    (v : Fin d → ℤ) : avg (F - G) v = avg F v - avg G v := by
  funext X
  exact intervalIntegral.integral_sub (avg_int hF v X 0 1) (avg_int hG v X 0 1)

theorem avg_smul {d : ℕ} (c : ℂ) (F : UnitAddTorus (Fin d) → ℂ)
    (v : Fin d → ℤ) : avg (c • F) v = c • avg F v := by
  funext X
  exact intervalIntegral.integral_smul c _

theorem avg_zero {d : ℕ} (v : Fin d → ℤ) : avg (0 : UnitAddTorus (Fin d) → ℂ) v = 0 := by
  funext X
  simp [avg]

theorem mF_line {d : ℕ} (k v : Fin d → ℤ) (X : UnitAddTorus (Fin d)) (t : ℝ) :
    UnitAddTorus.mFourier k (X + tp (fun i => t * (v i : ℝ))) =
      UnitAddTorus.mFourier k X *
        Complex.exp ((((∑ i, k i * v i : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * t) := by
  have h1 : ∀ i, fourier (k i) ((X + tp (fun i => t * (v i : ℝ))) i) =
      fourier (k i) (X i) * Complex.exp (((k i * v i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) * t) := by
    intro i
    have h2 : fourier (k i) (tp (fun i => t * (v i : ℝ)) i) =
        Complex.exp (((k i * v i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) * t) := by
      unfold tp
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [← h2, Pi.add_apply]
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  change ∏ i, fourier (k i) ((X + tp (fun i => t * (v i : ℝ))) i) = (∏ i, fourier (k i) (X i)) * _
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]

theorem avg_mF_zero {d : ℕ} (k v : Fin d → ℤ) (h : ∑ i, k i * v i = 0) :
    avg (UnitAddTorus.mFourier k) v = UnitAddTorus.mFourier k := by
  funext X
  unfold avg
  simp only [mF_line, h]
  simp

theorem avg_mF_ne {d : ℕ} (k v : Fin d → ℤ) (h : ∑ i, k i * v i ≠ 0) :
    avg (UnitAddTorus.mFourier k) v = 0 := by
  funext X
  unfold avg
  simp only [mF_line]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex]
  · have := Complex.exp_int_mul_two_pi_mul_I (∑ i, k i * v i)
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, this]
    simp
  · exact mul_ne_zero (Int.cast_ne_zero.2 h) Complex.two_pi_I_ne_zero

theorem exists_w {d : ℕ} (U : Ultrafilter ℕ) (v : ℕ → Fin d → ℤ) :
    ∃ m, ∀ k : Fin d → ℤ, (∀ᶠ n in (U : Filter ℕ), ∑ i, k i * v n i = 0) →
      ∑ i, k i * v m i = 0 := by
  let L : Submodule ℤ (Fin d → ℤ) :=
    { carrier := {k | ∀ᶠ n in (U : Filter ℕ), ∑ i, k i * v n i = 0}
      add_mem' := by
        intro a b ha hb
        filter_upwards [ha, hb] with n h1 h2
        simp [add_mul, Finset.sum_add_distrib, h1, h2]
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        filter_upwards [ha] with n h1
        simp [mul_assoc, ← Finset.mul_sum, h1] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian L
  have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ S, ∑ i, k i * v n i = 0 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have : k ∈ L := hS ▸ Submodule.subset_span hk
    exact this
  obtain ⟨m, hm⟩ := h1.exists
  refine ⟨m, fun k hk => ?_⟩
  have hk' : k ∈ Submodule.span ℤ (S : Set (Fin d → ℤ)) := by
    rw [hS]; exact hk
  induction hk' using Submodule.span_induction with
  | mem x hx => exact hm x hx
  | zero => simp
  | add x y hx hy h1 h2 =>
    have h1 := h1 (by rw [hS] at hx; exact hx)
    have h2 := h2 (by rw [hS] at hy; exact hy)
    simp [add_mul, Finset.sum_add_distrib, h1, h2]
  | smul a x hx h1 =>
    have h1 := h1 (by rw [hS] at hx; exact hx)
    simp [mul_assoc, ← Finset.mul_sum, h1]

theorem trig_key {d : ℕ} (U : Ultrafilter ℕ) (v : ℕ → Fin d → ℤ) (w : Fin d → ℤ)
    (hw : ∀ k : Fin d → ℤ, (∀ᶠ n in (U : Filter ℕ), ∑ i, k i * v n i = 0) →
      ∑ i, k i * w i = 0) (p : C(UnitAddTorus (Fin d), ℂ))
    (hp : p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))) :
    ∀ᶠ n in (U : Filter ℕ), avg (avg p w) (v n) = avg p (v n) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    by_cases hk : ∀ᶠ n in (U : Filter ℕ), ∑ i, k i * v n i = 0
    · exact Filter.Eventually.of_forall fun n => by rw [avg_mF_zero k w (hw k hk)]
    · rw [← Ultrafilter.eventually_not] at hk
      filter_upwards [hk] with n hn
      by_cases h : ∑ i, k i * w i = 0
      · rw [avg_mF_zero k w h]
      · rw [avg_mF_ne k w h, avg_mF_ne k _ hn, avg_zero]
  | zero =>
    refine Filter.Eventually.of_forall fun n => ?_
    rw [ContinuousMap.coe_zero, avg_zero]
  | add x y hx hy h1 h2 =>
    filter_upwards [h1, h2] with n h1 h2
    rw [ContinuousMap.coe_add, avg_add x.continuous y.continuous,
      avg_add (avg_cont x.continuous _) (avg_cont y.continuous _),
      avg_add x.continuous y.continuous, h1, h2]
  | smul a x hx h1 =>
    filter_upwards [h1] with n h1
    rw [ContinuousMap.coe_smul, avg_smul, avg_smul, avg_smul, h1]

theorem gen_key {d : ℕ} (U : Ultrafilter ℕ) (v : ℕ → Fin d → ℤ) (w : Fin d → ℤ)
    (hw : ∀ k : Fin d → ℤ, (∀ᶠ n in (U : Filter ℕ), ∑ i, k i * v n i = 0) →
      ∑ i, k i * w i = 0) (F : C(UnitAddTorus (Fin d), ℂ)) (C : ℝ)
    (hC : ∀ X, ‖avg F w X‖ ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (U : Filter ℕ), ∀ X, ‖avg F (v n) X‖ ≤ C + 2 * ε := by
  have hF : F ∈ (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  have hF' : F ∈ closure ((Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d))) : Submodule ℂ _) : Set C(UnitAddTorus (Fin d), ℂ)) := hF
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 hF' ε hε
  have hFp : ∀ X, ‖((F : UnitAddTorus (Fin d) → ℂ) - p) X‖ ≤ ε := by
    intro X
    have := ContinuousMap.dist_apply_le_dist (f := F) (g := p) X
    rw [dist_eq_norm] at this
    exact this.trans hd.le
  filter_upwards [trig_key U v w hw p hp] with n hn X
  have e1 := avg_le hFp (v n) X
  have e2 := avg_le (avg_le hFp w) (v n) X
  rw [avg_sub F.continuous p.continuous] at e1 e2
  rw [avg_sub (avg_cont F.continuous _) (avg_cont p.continuous _), hn] at e2
  have e3 := avg_le hC (v n) X
  simp only [Pi.sub_apply] at e1 e2
  have : avg F (v n) X = (avg F (v n) X - avg p (v n) X)
     - (avg (avg F w) (v n) X - avg p (v n) X) + avg (avg F w) (v n) X := by ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (avg F (v n) X - avg p (v n) X) (avg (avg F w) (v n) X - avg p (v n) X)
  linarith

theorem lift_f {d : ℕ} (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f) :
    ∃ F : C(UnitAddTorus (Fin d), ℂ), ∀ x, F (tp x) = (f x : ℂ) := by
  let g : C(Fin d → ℝ, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  let q : C(Fin d → ℝ, UnitAddTorus (Fin d)) := ⟨tp, tp_cont⟩
  have hq : Topology.IsQuotientMap q := tp_quot.isQuotientMap
  have hfac : Function.FactorsThrough g q := by
    intro x y hxy
    have h1 : ∀ i, ∃ n : ℤ, y i = x i + n := by
      intro i
      have h2 : ((x i : ℝ) : UnitAddCircle) = ((y i : ℝ) : UnitAddCircle) := congrFun hxy i
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h2)
      refine ⟨n, ?_⟩
      simp at hn
      linarith
    choose n hn using h1
    have : y = fun i => x i + (n i : ℝ) := funext hn
    change (f x : ℂ) = (f y : ℂ)
    rw [this, hP x n]
  refine ⟨hq.lift g hfac, fun x => ?_⟩
  exact congrArg (fun h : C(Fin d → ℝ, ℂ) => h x) (hq.lift_comp g hfac)

theorem avg_eq {d : ℕ} (f : Coordinates d → ℝ) (F : C(UnitAddTorus (Fin d), ℂ))
    (hF : ∀ x, F (tp x) = (f x : ℂ)) (x : Coordinates d) (v : Direction d) :
    avg F v (tp x) = (average f x v : ℂ) := by
  unfold avg average
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change F _ = _
  rw [← hF]
  congr 1

theorem average_mul {d : ℕ} (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f)
    (x : Coordinates d) (u : Direction d) (g : ℤ) (hg : g ≠ 0) :
    average f x (fun i => g * u i) = average f x u := by
  have hg' : (g : ℝ) ≠ 0 := Int.cast_ne_zero.2 hg
  let h : ℝ → ℝ := fun t => f (fun i => x i + t * (u i : ℝ))
  have hh : Continuous h := hf.comp (continuous_pi fun i => by fun_prop)
  have hper : Function.Periodic h 1 := by
    intro t
    change f _ = f _
    rw [← hP (fun i => x i + t * (u i : ℝ)) u]
    congr 1
    funext i
    ring
  have h1 : average f x (fun i => g * u i) = ∫ t in (0:ℝ)..1, h (t * g) := by
    unfold average
    refine intervalIntegral.integral_congr fun t _ => ?_
    change f _ = f _
    congr 1
    funext i
    push_cast
    ring
  rw [h1, intervalIntegral.integral_comp_mul_right _ hg']
  have h2 := hper.intervalIntegral_add_zsmul_eq g 0 (fun a b => hh.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, mul_one] at h2
  rw [zero_mul, one_mul, h2, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hg', one_mul]
  rfl

theorem exists_prim {d : ℕ} (w : Direction d) (hw : w ≠ 0) :
    ∃ (g : ℤ) (u : Direction d), g ≠ 0 ∧ Primitive u ∧ w = fun i => g * u i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  obtain ⟨u, hu, hu1⟩ := Finset.extract_gcd (s := Finset.univ) w ⟨j, Finset.mem_univ j⟩
  refine ⟨Finset.univ.gcd w, u, ?_, ⟨?_, ?_⟩, funext fun i => hu i (Finset.mem_univ i)⟩
  · intro h
    apply hj
    rw [hu j (Finset.mem_univ j), h]; simp
  · rintro rfl
    apply hj
    rw [hu j (Finset.mem_univ j)]; simp
  · intro g hg
    have : g ∣ Finset.univ.gcd u := Finset.dvd_gcd fun i _ => hg i
    rw [hu1] at this
    exact Int.isUnit_iff.1 (isUnit_of_dvd_one this)

end Prove2MeSteinerbergerFlatTorusLength.Proof_exact_attainment

open Prove2MeSteinerbergerFlatTorusLength.Proof_exact_attainment

theorem Prove2MeSteinerbergerFlatTorusLength.exact_attainment (d : ℕ) (hd : 1 ≤ d) (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f) :
    ∃ x : Coordinates d, ∃ v : Direction d, Primitive v ∧ Maximizes f x v := by
  obtain ⟨F, hF⟩ := lift_f f hf hP
  have hnorm : ∀ x v, ‖avg F v (tp x)‖ = |average f x v| := by
    intro x v
    rw [avg_eq f F hF, Complex.norm_real, Real.norm_eq_abs]
  let S : Set ℝ := {r | ∃ x : Coordinates d, ∃ v : Direction d, v ≠ 0 ∧ r = |average f x v|}
  have hne : S.Nonempty := by
    refine ⟨_, 0, fun _ => 1, ?_, rfl⟩
    intro h
    have := congrFun h ⟨0, hd⟩
    simp at this
  have hbdd : BddAbove S := by
    refine ⟨‖F‖, ?_⟩
    rintro r ⟨x, v, -, rfl⟩
    rw [← hnorm]
    exact avg_le (fun X => F.norm_coe_le_norm X) v _
  obtain ⟨r, -, hr, hrS⟩ := exists_seq_tendsto_sSup hne hbdd
  choose x v hv hrv using hrS
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  obtain ⟨m, hm⟩ := exists_w U v
  obtain ⟨X0, -, hX0⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty)
    ((avg_cont F.continuous (v m)).norm.continuousOn)
  obtain ⟨x0, rfl⟩ := tp_quot.surjective X0
  have hmax : ∀ X, ‖avg F (v m) X‖ ≤ |average f x0 (v m)| := by
    intro X
    rw [← hnorm]
    exact hX0 (Set.mem_univ X)
  have hsup : sSup S ≤ |average f x0 (v m)| := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := gen_key U v (v m) hm F _ hmax (ε / 2) (by positivity)
    refine le_of_tendsto (hr.mono_left hU) ?_
    filter_upwards [h1] with n hn
    rw [hrv n, ← hnorm]
    have := hn (tp (x n))
    linarith
  obtain ⟨g, u, hg, hu, hwu⟩ := exists_prim (v m) (hv m)
  refine ⟨x0, u, hu, hu.1, fun y w hw => ?_⟩
  rw [← average_mul f hf hP x0 u g hg, ← hwu]
  exact (le_csSup hbdd ⟨y, w, hw, rfl⟩).trans hsup
