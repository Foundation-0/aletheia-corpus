-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeProjectiveRigidity.Proof_projective_equivalence.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeProjectiveRigidity

open Prove2MeProjectiveRigidity

open scoped BigOperators

namespace Prove2MeProjectiveRigidity.Proof_projective_equivalence

theorem mulVec_liftPoint (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Point)
    (i : Fin 3) : (A.mulVec (liftPoint p)) i = A i 0 * p 0 + A i 1 * p 1 + A i 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, liftPoint]

theorem project_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Point) :
    (project A p) 0 = (A.mulVec (liftPoint p)) 0 / (A.mulVec (liftPoint p)) 2 ∧
    (project A p) 1 = (A.mulVec (liftPoint p)) 1 / (A.mulVec (liftPoint p)) 2 := by
  simp [project]

theorem measurable_project (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable (project A) := by
  have hv : ∀ i, Measurable (fun p : Point => (A.mulVec (liftPoint p)) i) := fun i => by
    simp only [mulVec_liftPoint]
    fun_prop
  unfold project
  refine measurable_pi_lambda _ (fun j => ?_)
  fin_cases j
  · have := hv 0; have := hv 2; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; fun_prop
  · have := hv 1; have := hv 2; simp; fun_prop

theorem measurable_orientation :
    Measurable (fun x : Point × Point × Point => orientation x.1 x.2.1 x.2.2) := by
  have hg : Measurable (fun d : ℝ => if 0 < d then (1:ℤ) else if d < 0 then -1 else 0) := by
    refine Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hd : Measurable (fun x : Point × Point × Point =>
      (x.2.1 0 - x.1 0)*(x.2.2 1 - x.1 1) - (x.2.1 1 - x.1 1)*(x.2.2 0 - x.1 0)) := by
    fun_prop
  exact hg.comp hd

theorem measurable_chirotope (n : ℕ) :
    Measurable (fun p : Fin n → Point => fun (x : Fin n × Fin n × Fin n) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) := by
  refine measurable_pi_lambda _ (fun x => ?_)
  have h2 : Measurable (fun p : Fin n → Point => (p x.1, p x.2.1, p x.2.2)) := by
    fun_prop
  exact measurable_orientation.comp h2

/-- equal orientation laws give equal probabilities of every chirotope event. -/
theorem chirotope_event_eq (μ ν : MeasureTheory.Measure Point) (n : ℕ)
    (h : orientationLaw μ n = orientationLaw ν n) (S : Set (Fin n × Fin n × Fin n → ℤ)) :
    MeasureTheory.Measure.pi (fun _ : Fin n => μ) {p | (fun (x : Fin n × Fin n × Fin n) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) ∈ S} =
    MeasureTheory.Measure.pi (fun _ : Fin n => ν) {p | (fun (x : Fin n × Fin n × Fin n) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) ∈ S} := by
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  unfold orientationLaw at h
  have := congrArg (fun m => m S) h
  simp only at this
  rw [MeasureTheory.Measure.map_apply (measurable_chirotope n) hS,
    MeasureTheory.Measure.map_apply (measurable_chirotope n) hS] at this
  exact this

theorem dimH_line_le (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    dimH {p : Point | a*p 0 + b*p 1 = c} ≤ 1 := by
  have hs : a^2 + b^2 ≠ 0 := by
    rcases hab with h | h <;> positivity
  let f : ℝ → Point := fun t => ![a*c/(a^2+b^2) - t*b, b*c/(a^2+b^2) + t*a]
  have hf : ContDiff ℝ 1 f := by
    refine contDiff_pi.2 (fun i => ?_)
    fin_cases i
    · simp [f]; fun_prop
    · simp [f]; fun_prop
  have hsub : {p : Point | a*p 0 + b*p 1 = c} ⊆ Set.range f := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    refine ⟨(a * p 1 - b * p 0)/(a^2+b^2), ?_⟩
    ext i
    fin_cases i
    · simp [f]; rw [← hp]; field_simp; ring
    · simp [f]; rw [← hp]; field_simp; ring
  calc dimH {p : Point | a*p 0 + b*p 1 = c} ≤ dimH (Set.range f) := dimH_mono hsub
    _ ≤ (Module.finrank ℝ ℝ : ENNReal) := hf.dimH_range_le
    _ = 1 := by simp

theorem support_eq (μ : MeasureTheory.Measure Point) :
    support μ = μ.support := by
  ext x
  rw [MeasureTheory.Measure.mem_support_iff_forall]
  constructor
  · intro h U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 (h r hr)) (MeasureTheory.measure_mono hsub)
  · intro h r hr
    exact (h _ (Metric.ball_mem_nhds x hr)).ne'

theorem measure_compl_support (μ : MeasureTheory.Measure Point) :
    μ (support μ)ᶜ = 0 := by
  rw [support_eq]; exact MeasureTheory.Measure.measure_compl_support

theorem orientation_eq_sign (a b c : Point) : orientation a b c =
    ((SignType.sign ((b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)) : SignType) : ℤ) := by
  unfold orientation
  simp only
  rcases lt_trichotomy ((b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)) 0 with h | h | h
  · rw [sign_neg h, if_neg (not_lt.2 h.le), if_pos h]; rfl
  · rw [h, sign_zero]; simp
  · rw [sign_pos h, if_pos h]; rfl

/-- equal orientation laws give equal chirotope-event probabilities for any finite index type. -/
theorem chirotope_event_eq' {ι : Type} [Fintype ι]
    (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n) (S : Set (ι × ι × ι → ℤ)) :
    MeasureTheory.Measure.pi (fun _ : ι => μ) {p | (fun (x : ι × ι × ι) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) ∈ S} =
    MeasureTheory.Measure.pi (fun _ : ι => ν) {p | (fun (x : ι × ι × ι) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) ∈ S} := by
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hμ := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι => μ) f
  have hν := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι => ν) f
  let S' : Set (Fin (Fintype.card ι) × Fin (Fintype.card ι) × Fin (Fintype.card ι) → ℤ) :=
    {c | (fun x : ι × ι × ι => c (f.symm x.1, f.symm x.2.1, f.symm x.2.2)) ∈ S}
  have hE : MeasurableSet {p : ι → Point | (fun (x : ι × ι × ι) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) ∈ S} := by
    have hm : Measurable (fun p : ι → Point => fun (x : ι × ι × ι) =>
        orientation (p x.1) (p x.2.1) (p x.2.2)) := by
      refine measurable_pi_lambda _ (fun x => ?_)
      have h2 : Measurable (fun p : ι → Point => (p x.1, p x.2.1, p x.2.2)) := by fun_prop
      exact measurable_orientation.comp h2
    exact hm MeasurableSet.of_discrete
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ => Point) f) ⁻¹'
      {p : ι → Point | (fun (x : ι × ι × ι) => orientation (p x.1) (p x.2.1) (p x.2.2)) ∈ S} =
      {p | (fun (x : Fin (Fintype.card ι) × Fin (Fintype.card ι) × Fin (Fintype.card ι)) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) ∈ S'} := by
    ext p
    simp [S', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hμ.measure_preimage hE.nullMeasurableSet, ← hν.measure_preimage hE.nullMeasurableSet, hpre]
  exact chirotope_event_eq μ ν _ (horder _) S'

theorem map_eq_of_preimage (μ ν : MeasureTheory.Measure Point)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ s, MeasurableSet s → μ (project A ⁻¹' s) = ν s) :
    MeasureTheory.Measure.map (project A) μ = ν := by
  ext s hs
  rw [MeasureTheory.Measure.map_apply (measurable_project A) hs, h s hs]

/-- the line at infinity of an invertible A is μ-null for a line-null μ. -/
theorem null_line_at_infinity (μ : MeasureTheory.Measure Point)
    (hμ : LineNull μ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.det ≠ 0) : μ {p | (A.mulVec (liftPoint p)) 2 = 0} = 0 := by
  simp only [mulVec_liftPoint]
  by_cases h : A 2 0 ≠ 0 ∨ A 2 1 ≠ 0
  · have := hμ (A 2 0) (A 2 1) (-(A 2 2)) h
    convert this using 2
    ext p; simp only [Set.mem_ofPred_eq]; constructor <;> intro hp <;> linarith
  · push Not at h
    have h22 : A 2 2 ≠ 0 := by
      intro h22
      apply hA
      rw [Matrix.det_fin_three, h.1, h.2, h22]; ring
    have : {p : Point | A 2 0 * p 0 + A 2 1 * p 1 + A 2 2 = 0} = ∅ := by
      ext p; simp [h.1, h.2, h22]
    rw [this, MeasureTheory.measure_empty]

theorem chiMap_eq {ι : Type} [Fintype ι]
    (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n) :
    MeasureTheory.Measure.map (fun p : ι → Point => fun (x : ι × ι × ι) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) (MeasureTheory.Measure.pi (fun _ : ι => μ)) =
    MeasureTheory.Measure.map (fun p : ι → Point => fun (x : ι × ι × ι) =>
      orientation (p x.1) (p x.2.1) (p x.2.2)) (MeasureTheory.Measure.pi (fun _ : ι => ν)) := by
  have hchi : Measurable (fun p : ι → Point => fun (x : ι × ι × ι) =>
        orientation (p x.1) (p x.2.1) (p x.2.2)) := by
    refine measurable_pi_lambda _ (fun x => ?_)
    have h2 : Measurable (fun p : ι → Point => (p x.1, p x.2.1, p x.2.2)) := by fun_prop
    exact measurable_orientation.comp h2
  ext S hS
  rw [MeasureTheory.Measure.map_apply hchi hS, MeasureTheory.Measure.map_apply hchi hS]
  exact chirotope_event_eq' μ ν horder S

/-- laws of the infinite chirotope of iid samples agree (step (a) of the plan). -/
theorem infinite_chirotope_law_eq (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n) :
    MeasureTheory.Measure.map (fun X : ℕ → Point => fun x : ℕ × ℕ × ℕ =>
      orientation (X x.1) (X x.2.1) (X x.2.2)) (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)) =
    MeasureTheory.Measure.map (fun X : ℕ → Point => fun x : ℕ × ℕ × ℕ =>
      orientation (X x.1) (X x.2.1) (X x.2.2)) (MeasureTheory.Measure.infinitePi (fun _ : ℕ => ν)) := by
  set chi := (fun X : ℕ → Point => fun x : ℕ × ℕ × ℕ =>
      orientation (X x.1) (X x.2.1) (X x.2.2)) with hchi_def
  have hchi : Measurable chi := by
    refine measurable_pi_lambda _ (fun x => ?_)
    have h2 : Measurable (fun p : ℕ → Point => (p x.1, p x.2.1, p x.2.2)) := by fun_prop
    exact measurable_orientation.comp h2
  have key : ∀ J : Finset (ℕ × ℕ × ℕ),
      MeasureTheory.Measure.map J.restrict
        (MeasureTheory.Measure.map chi (MeasureTheory.Measure.infinitePi (fun _ : ℕ => ν))) =
      MeasureTheory.Measure.map J.restrict
        (MeasureTheory.Measure.map chi (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ))) := by
    intro J
    let I : Finset ℕ := J.image (·.1) ∪ J.image (·.2.1) ∪ J.image (·.2.2)
    have h1 : ∀ j ∈ J, j.1 ∈ I := fun j hj => by
      simp only [I, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
    have h2 : ∀ j ∈ J, j.2.1 ∈ I := fun j hj => by
      simp only [I, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
    have h3 : ∀ j ∈ J, j.2.2 ∈ I := fun j hj => by
      simp only [I, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨j, hj, rfl⟩
    let G : (I × I × I → ℤ) → (J → ℤ) := fun c j =>
      c (⟨j.1.1, h1 _ j.2⟩, ⟨j.1.2.1, h2 _ j.2⟩, ⟨j.1.2.2, h3 _ j.2⟩)
    have hG : Measurable G := measurable_of_countable _
    let chiI := (fun p : I → Point => fun (x : I × I × I) =>
      orientation (p x.1) (p x.2.1) (p x.2.2))
    have hchiI : Measurable chiI := by
      refine measurable_pi_lambda _ (fun x => ?_)
      have h2 : Measurable (fun p : I → Point => (p x.1, p x.2.1, p x.2.2)) := by fun_prop
      exact measurable_orientation.comp h2
    have hfac : J.restrict ∘ chi = (G ∘ chiI) ∘ I.restrict := by
      funext X j; rfl
    have hres : Measurable (J.restrict : ((ℕ × ℕ × ℕ) → ℤ) → (J → ℤ)) :=
      Finset.measurable_restrict _
    have hresI : Measurable (I.restrict : (ℕ → Point) → (I → Point)) :=
      Finset.measurable_restrict _
    rw [MeasureTheory.Measure.map_map hres hchi, MeasureTheory.Measure.map_map hres hchi, hfac,
      ← MeasureTheory.Measure.map_map (hG.comp hchiI) hresI,
      ← MeasureTheory.Measure.map_map (hG.comp hchiI) hresI,
      MeasureTheory.Measure.infinitePi_map_restrict, MeasureTheory.Measure.infinitePi_map_restrict,
      ← MeasureTheory.Measure.map_map hG hchiI, ← MeasureTheory.Measure.map_map hG hchiI,
      chiMap_eq (ι := I) μ ν horder]
  exact MeasureTheory.IsProjectiveLimit.unique (P := fun J => MeasureTheory.Measure.map J.restrict
    (MeasureTheory.Measure.map chi (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ))))
    (fun J => rfl) key

/-- an iid sample a.s. leaves any set of measure < 1. -/
theorem sample_avoids_null (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ]
    (V : Set Point) (hV : MeasurableSet V) (h : μ V < 1) :
    MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) {X | ∀ n, X n ∈ V} = 0 := by
  have hle : ∀ N : ℕ, MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) {X | ∀ n, X n ∈ V}
      ≤ μ V ^ N := by
    intro N
    calc MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) {X | ∀ n, X n ∈ V}
        ≤ MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)
            ((↑(Finset.range N) : Set ℕ).pi (fun _ => V)) := by
          apply MeasureTheory.measure_mono
          intro X hX i _
          exact hX i
      _ = μ V ^ N := by
          rw [MeasureTheory.Measure.infinitePi_pi _ (fun i _ => hV)]
          simp
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h) hle) bot_le

/-- an iid sample a.s. never hits a μ-null set. -/
theorem sample_misses_null (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (V : Set Point) (hV : μ V = 0) :
    MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) {X | ∃ n, X n ∈ V} = 0 := by
  have : {X : ℕ → Point | ∃ n, X n ∈ V} = ⋃ n, (fun X : ℕ → Point => X n) ⁻¹' V := by
    ext X; simp
  rw [this, MeasureTheory.measure_iUnion_null_iff]
  intro n
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).preimage_null hV

/-- an iid sample is a.s. dense in the support. -/
theorem sample_dense (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)
      {X | ¬ ∀ x ∈ support μ, ∀ r > 0, ∃ n, dist (X n) x < r} = 0 := by
  let D := TopologicalSpace.denseSeq Point
  let B : ℕ × ℕ → Set Point := fun p => Metric.ball (D p.1) (1 / ((p.2 : ℝ) + 1))
  have hsub : {X : ℕ → Point | ¬ ∀ x ∈ support μ, ∀ r > 0, ∃ n, dist (X n) x < r} ⊆
      ⋃ p : ℕ × ℕ, ⋃ (_ : 0 < μ (B p)), {X | ∀ n, X n ∈ (B p)ᶜ} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at hX
    obtain ⟨x, hx, r, hr, hn⟩ := hX
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
    have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq Point).exists_dist_lt x hm0
    simp only [Set.mem_iUnion]
    refine ⟨(k, m), ?_, ?_⟩
    · have hxB : x ∈ B (k, m) := by
        simp only [B, Metric.mem_ball]; exact hk
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball x hxB
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hx ε hε)) (MeasureTheory.measure_mono hεsub)
    · intro n hnB
      simp only [B, Metric.mem_ball] at hnB
      have := dist_triangle (X n) (D k) x
      have := hn n
      rw [dist_comm] at hk
      linarith
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_iUnion_null_iff]
  intro p
  rw [MeasureTheory.measure_iUnion_null_iff]
  intro hp
  apply sample_avoids_null μ _ (Metric.isOpen_ball.measurableSet.compl)
  rw [MeasureTheory.prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'

/-- strong law: empirical frequency of a measurable set converges a.s. -/
theorem sample_freq_tendsto (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (s : Set Point) (hs : MeasurableSet s) :
    ∀ᵐ X ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)),
      Filter.Tendsto (fun n => (∑ i ∈ Finset.range n, s.indicator (fun _ => (1:ℝ)) (X i)) / n)
        Filter.atTop (nhds (μ.real s)) := by
  have hf : Measurable (s.indicator (fun _ : Point => (1:ℝ))) := measurable_const.indicator hs
  have hev : ∀ j, Measurable (fun X : ℕ → Point => X j) := fun j => measurable_pi_apply j
  have hind := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => μ)
    (X := fun _ : ℕ => s.indicator (fun _ : Point => (1:ℝ))) (fun _ => hf)
  have hmap : ∀ j, MeasureTheory.Measure.map
      (fun X : ℕ → Point => s.indicator (fun _ => (1:ℝ)) (X j))
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)) =
      MeasureTheory.Measure.map (s.indicator (fun _ => (1:ℝ))) μ := by
    intro j
    have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).map_eq
    conv_rhs => rw [← h1]
    rw [MeasureTheory.Measure.map_map hf (hev j)]
    rfl
  have hid : ∀ i, ProbabilityTheory.IdentDistrib
      (fun X : ℕ → Point => s.indicator (fun _ => (1:ℝ)) (X i))
      (fun X : ℕ → Point => s.indicator (fun _ => (1:ℝ)) (X 0))
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ))
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)) := by
    intro i
    refine ⟨(hf.comp (hev i)).aemeasurable, (hf.comp (hev 0)).aemeasurable, ?_⟩
    rw [hmap i, hmap 0]
  have hint : MeasureTheory.Integrable (fun X : ℕ → Point => s.indicator (fun _ => (1:ℝ)) (X 0))
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)) := by
    refine MeasureTheory.Integrable.of_bound (C := 1) (hf.comp (hev 0)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun X => ?_)
    by_cases h : X 0 ∈ s <;> simp [h]
  have hpair : Pairwise (Function.onFun (fun x1 x2 => ProbabilityTheory.IndepFun x1 x2
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)))
      (fun i (X : ℕ → Point) => s.indicator (fun _ => (1:ℝ)) (X i))) :=
    fun i j hij => hind.indepFun hij
  have := ProbabilityTheory.strong_law_ae_real _ hint hpair hid
  have hI : ∫ X, s.indicator (fun _ => (1:ℝ)) (X 0)
      ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)) = μ.real s := by
    have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).map_eq
    have := MeasureTheory.integral_map (μ := MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ))
      (hev 0).aemeasurable (f := s.indicator (fun _ => (1:ℝ))) hf.aestronglyMeasurable
    rw [← this]
    erw [h1]
    exact MeasureTheory.integral_indicator_one hs
  rw [hI] at this
  exact this

/-- coupling: full-measure sets of samples for μ and ν contain samples with equal chirotopes. -/
theorem coupling_same_chirotope (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n)
    (Gμ Gν : Set (ℕ → Point)) (hGμ : MeasurableSet Gμ) (hGν : MeasurableSet Gν)
    (h1 : MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) Gμᶜ = 0)
    (h2 : MeasureTheory.Measure.infinitePi (fun _ : ℕ => ν) Gνᶜ = 0) :
    ∃ X ∈ Gμ, ∃ Y ∈ Gν, ∀ x : ℕ × ℕ × ℕ,
      orientation (X x.1) (X x.2.1) (X x.2.2) = orientation (Y x.1) (Y x.2.1) (Y x.2.2) := by
  set chi := (fun X : ℕ → Point => fun x : ℕ × ℕ × ℕ =>
      orientation (X x.1) (X x.2.1) (X x.2.2)) with hchi_def
  have hchi : Measurable chi := by
    refine measurable_pi_lambda _ (fun x => ?_)
    have h2 : Measurable (fun p : ℕ → Point => (p x.1, p x.2.1, p x.2.2)) := by fun_prop
    exact measurable_orientation.comp h2
  by_contra hcon
  have hdisj : Disjoint (chi '' Gμ) (chi '' Gν) := by
    rw [Set.disjoint_left]
    rintro c ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    exact hcon ⟨X, hX, Y, hY, fun x => (congrFun hXY x).symm⟩
  obtain ⟨B, hB1, hB2, hBm⟩ := MeasureTheory.AnalyticSet.measurablySeparable
    (hGμ.analyticSet_image hchi) (hGν.analyticSet_image hchi) hdisj
  have hL := infinite_chirotope_law_eq μ ν horder
  have e := congrArg (fun m => m B) hL
  rw [MeasureTheory.Measure.map_apply hchi hBm, MeasureTheory.Measure.map_apply hchi hBm] at e
  have a1 : MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) (chi ⁻¹' B)ᶜ = 0 := by
    refine MeasureTheory.measure_mono_null ?_ h1
    intro X hX hXG
    exact hX (hB1 ⟨X, hXG, rfl⟩)
  have a2 : MeasureTheory.Measure.infinitePi (fun _ : ℕ => ν) (chi ⁻¹' B) = 0 := by
    refine MeasureTheory.measure_mono_null ?_ h2
    intro Y hY hYG
    exact Set.disjoint_left.1 hB2 ⟨Y, hYG, rfl⟩ hY
  rw [MeasureTheory.prob_compl_eq_zero_iff (hchi hBm)] at a1
  rw [a1, a2] at e
  exact one_ne_zero e

theorem lineNull_singleton (μ : MeasureTheory.Measure Point)
    (hμ : LineNull μ) (x : Point) : μ {x} = 0 := by
  refine MeasureTheory.measure_mono_null ?_ (hμ 1 0 (x 0) (Or.inl one_ne_zero))
  intro p hp
  rw [Set.mem_singleton_iff] at hp
  subst hp
  simp

/-- two sample points a.s. differ. -/
theorem sample_distinct (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) (i j : ℕ) (hij : i ≠ j) :
    MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) {X | X i = X j} = 0 := by
  have hm : Measurable (fun X : ℕ → Point => (X i, X j)) := by fun_prop
  have hd : MeasurableSet {z : Point × Point | z.1 = z.2} := measurableSet_diagonal
  have : {X : ℕ → Point | X i = X j} =
      (fun X : ℕ → Point => (X i, X j)) ⁻¹' {z | z.1 = z.2} := rfl
  rw [this, ← MeasureTheory.Measure.map_apply hm hd,
    MeasureTheory.Measure.infinitePi_map_eval_prod hij,
    MeasureTheory.Measure.measure_prod_null hd]
  refine Filter.Eventually.of_forall (fun x => ?_)
  have e : Prod.mk x ⁻¹' {z : Point × Point | z.1 = z.2} = {x} := by
    ext y; simp [eq_comm]
  simp only [Pi.zero_apply]
  rw [e]
  exact lineNull_singleton μ hμ x

/-- joint law of three distinct sample coordinates. -/
theorem infinitePi_map_triple (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (i j k : ℕ) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    MeasureTheory.Measure.map (fun X : ℕ → Point => ((X i, X j), X k))
      (MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)) = (μ.prod μ).prod μ := by
  have hev : ∀ j, Measurable (fun X : ℕ → Point => X j) := fun j => measurable_pi_apply j
  have hind := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => μ)
    (X := fun _ : ℕ => (id : Point → Point)) (fun _ => measurable_id)
  have h := hind.indepFun_prodMk (fun n => measurable_id.comp (hev n)) i j k hik hjk
  simp only [id] at h
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    ((hev i).prodMk (hev j)).aemeasurable (hev k).aemeasurable] at h
  rw [h, MeasureTheory.Measure.infinitePi_map_eval_prod hij,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).map_eq]

/-- three distinct sample points are a.s. not collinear. -/
theorem sample_not_collinear (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) (i j k : ℕ) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ) {X | (X j 0 - X i 0) * (X k 1 - X i 1) -
      (X j 1 - X i 1) * (X k 0 - X i 0) = 0} = 0 := by
  open MeasureTheory in
  have hm : Measurable (fun X : ℕ → Point => ((X i, X j), X k)) := by fun_prop
  set C : Set ((Point × Point) × Point) := {z | (z.1.2 0 - z.1.1 0) * (z.2 1 - z.1.1 1) -
    (z.1.2 1 - z.1.1 1) * (z.2 0 - z.1.1 0) = 0} with hC
  have hCm : MeasurableSet C := measurableSet_eq_fun (by fun_prop) measurable_const
  have : {X : ℕ → Point | (X j 0 - X i 0) * (X k 1 - X i 1) - (X j 1 - X i 1) *
      (X k 0 - X i 0) = 0} = (fun X : ℕ → Point => ((X i, X j), X k)) ⁻¹' C := rfl
  rw [this, ← MeasureTheory.Measure.map_apply hm hCm, infinitePi_map_triple μ i j k hij hik hjk,
    MeasureTheory.Measure.measure_prod_null hCm]
  have hd : (μ.prod μ) {z : Point × Point | z.1 = z.2} = 0 := by
    have := sample_distinct μ hμ i j hij
    have hdm : MeasurableSet {z : Point × Point | z.1 = z.2} := measurableSet_diagonal
    rw [← MeasureTheory.Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => μ) hij,
      MeasureTheory.Measure.map_apply
        (by fun_prop : Measurable (fun ω : ℕ → Point => (ω i, ω j))) hdm]
    exact this
  refine MeasureTheory.measure_mono_null (fun z hz => ?_) hd
  simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hz ⊢
  by_contra hne
  apply hz
  have hab : -(z.2 1 - z.1 1) ≠ 0 ∨ (z.2 0 - z.1 0) ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hne
    ext t; fin_cases t <;> simp <;> linarith [hh.1, hh.2]
  refine MeasureTheory.measure_mono_null (fun c hc => ?_)
    (hμ _ _ ((z.2 0 - z.1 0) * z.1 1 - (z.2 1 - z.1 1) * z.1 0) hab)
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, C] at hc ⊢
  linarith

/-- an iid sample is a.s. in general position (no three distinct indices collinear). -/
theorem sample_general_position (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) :
    ∀ᵐ X ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)), ∀ i j k : ℕ, i ≠ j → i ≠ k →
      j ≠ k → (X j 0 - X i 0) * (X k 1 - X i 1) - (X j 1 - X i 1) * (X k 0 - X i 0) ≠ 0 := by
  refine MeasureTheory.ae_all_iff.2 (fun i => MeasureTheory.ae_all_iff.2
    (fun j => MeasureTheory.ae_all_iff.2 (fun k => ?_)))
  by_cases hij : i ≠ j
  · by_cases hik : i ≠ k
    · by_cases hjk : j ≠ k
      · have := sample_not_collinear μ hμ i j k hij hik hjk
        rw [MeasureTheory.ae_iff]
        refine MeasureTheory.measure_mono_null (fun X hX => ?_) this
        simp only [Set.mem_ofPred_eq, not_forall, not_not] at hX ⊢
        obtain ⟨_, _, _, h⟩ := hX
        exact h
      · exact Filter.Eventually.of_forall (fun X _ _ h => absurd h hjk)
    · exact Filter.Eventually.of_forall (fun X _ h => absurd h hik)
  · exact Filter.Eventually.of_forall (fun X h => absurd h hij)

/-- an iid sample a.s. lies in the support. -/
theorem sample_in_support (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ X ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)), ∀ n, X n ∈ support μ := by
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun X hX => ?_)
    (sample_misses_null μ _ (measure_compl_support μ))
  simp only [Set.mem_ofPred_eq, not_forall] at hX ⊢
  exact hX

/-- an a.e. property holds on a measurable full-measure set. -/
theorem exists_measurable_good {α : Type*} [MeasurableSpace α]
    (m : MeasureTheory.Measure α) (P : α → Prop) (h : ∀ᵐ x ∂m, P x) :
    ∃ G : Set α, MeasurableSet G ∧ G ⊆ {x | P x} ∧ m Gᶜ = 0 := by
  refine ⟨(MeasureTheory.toMeasurable m {x | P x}ᶜ)ᶜ,
    (MeasureTheory.measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · intro x hx
    by_contra hP
    exact hx (MeasureTheory.subset_toMeasurable _ _ hP)
  · rw [compl_compl, MeasureTheory.measure_toMeasurable]
    exact MeasureTheory.ae_iff.1 h

/-- rational polygons (finite intersections of rational closed half-planes). -/
def fam (l : List (ℚ × ℚ × ℚ)) : Set Point :=
  {p | ∀ t ∈ l, (t.1 : ℝ) * p 0 + (t.2.1 : ℝ) * p 1 ≤ (t.2.2 : ℝ)}

theorem fam_meas (l : List (ℚ × ℚ × ℚ)) : MeasurableSet (fam l) := by
  have : fam l = ⋂ t ∈ l, {p : Point | (t.1 : ℝ) * p 0 + (t.2.1 : ℝ) * p 1 ≤ (t.2.2 : ℝ)} := by
    ext p; simp [fam]
  rw [this]
  refine MeasurableSet.biInter (Set.to_countable _) (fun t _ => ?_)
  exact measurableSet_le (by fun_prop) measurable_const

/-- empirical frequencies of all rational polygons converge. -/
def FreqConv (μ : MeasureTheory.Measure Point) (X : ℕ → Point) :
    Prop :=
  ∀ l, Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (fam l).indicator (fun _ => (1:ℝ)) (X i)) / n)
    Filter.atTop (nhds (μ.real (fam l)))

def GenPos (X : ℕ → Point) : Prop :=
  ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k →
    (X j 0 - X i 0) * (X k 1 - X i 1) - (X j 1 - X i 1) * (X k 0 - X i 0) ≠ 0

def DenseSupp (μ : MeasureTheory.Measure Point) (X : ℕ → Point) :
    Prop :=
  (∀ n, X n ∈ support μ) ∧ ∀ x ∈ support μ, ∀ r > 0, ∃ n, dist (X n) x < r

theorem sample_freqConv (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] :
    ∀ᵐ X ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)), FreqConv μ X :=
  MeasureTheory.ae_all_iff.2 (fun l => sample_freq_tendsto μ (fam l) (fam_meas l))

theorem sample_good (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) :
    ∀ᵐ X ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)),
      FreqConv μ X ∧ GenPos X ∧ DenseSupp μ X := by
  have hd : ∀ᵐ X ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => μ)),
      ∀ x ∈ support μ, ∀ r > 0, ∃ n, dist (X n) x < r :=
    MeasureTheory.ae_iff.2 (sample_dense μ)
  filter_upwards [sample_freqConv μ, sample_general_position μ hμ, sample_in_support μ, hd]
    with X h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- real polygons. -/
def rpoly (l : List (ℝ × ℝ × ℝ)) : Set Point :=
  {p | ∀ t ∈ l, t.1 * p 0 + t.2.1 * p 1 ≤ t.2.2}

theorem fam_isPiSystem : IsPiSystem (Set.range fam) := by
  rintro _ ⟨l1, rfl⟩ _ ⟨l2, rfl⟩ _
  refine ⟨l1 ++ l2, ?_⟩
  ext p
  simp only [fam, List.mem_append, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h; exact ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩
  · rintro ⟨h1, h2⟩ t (ht | ht)
    · exact h1 t ht
    · exact h2 t ht

theorem fam_generate :
    (inferInstance : MeasurableSpace Point) = MeasurableSpace.generateFrom (Set.range fam) := by
  apply le_antisymm
  · let m := MeasurableSpace.generateFrom (Set.range fam)
    have e : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iic (a:ℝ)}) := by
      rw [← Real.borel_eq_generateFrom_Iic_rat]; exact BorelSpace.measurable_eq
    have hcoord : ∀ i : Fin 2, @Measurable Point ℝ m _ (fun p => p i) := by
      intro i
      suffices hh : @Measurable Point ℝ m (MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iic (a:ℝ)}))
          (fun p => p i) by
        rw [← e] at hh; exact hh
      refine @measurable_generateFrom Point ℝ m _ _ ?_
      intro t ht
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at ht
      obtain ⟨a, rfl⟩ := ht
      apply MeasurableSpace.measurableSet_generateFrom
      fin_cases i
      · exact ⟨[(1,0,a)], by ext p; simp [fam]⟩
      · exact ⟨[(0,1,a)], by ext p; simp [fam]⟩
    have h := (@measurable_pi_iff Point (Fin 2) (fun _ => ℝ) m _ id).2 hcoord
    have := h.comap_le
    rwa [MeasurableSpace.comap_id] at this
  · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨l, rfl⟩; exact fam_meas l)

/-- approximability of a set by rational polygons (inner, outer modulo a box). -/
def Approx (μ : MeasureTheory.Measure Point) (P : Set Point) : Prop :=
  ∀ ε > 0, ∃ l1 l2 l3 : List (ℚ × ℚ × ℚ), fam l1 ⊆ P ∧ P ⊆ fam l2 ∪ (fam l3)ᶜ ∧
    fam l1 ⊆ fam l2 ∩ fam l3 ∧ μ.real (fam l2) + μ.real (fam l3)ᶜ - μ.real (fam l1) ≤ ε

theorem squeeze (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (X : ℕ → Point)
    (hXf : FreqConv μ X) (P : Set Point) (hA : Approx μ P) :
    Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, P.indicator (fun _ => (1:ℝ)) (X i)) / n)
      Filter.atTop (nhds (μ.real P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨l1, l2, l3, h1, h2, h3, h4⟩ := hA (ε/2) (by linarith)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hXf l1) (ε/2) (by linarith)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (hXf l2) (ε/4) (by linarith)
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.1 (hXf l3) (ε/4) (by linarith)
  refine ⟨max (max N1 N2) (max N3 1), fun n hn => ?_⟩
  have a1 := hN1 n (by omega)
  have a2 := hN2 n (by omega)
  have a3 := hN3 n (by omega)
  rw [Real.dist_eq, abs_lt] at a1 a2 a3 ⊢
  have hpos : (0:ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have low : (∑ i ∈ Finset.range n, (fam l1).indicator (fun _ => (1:ℝ)) (X i)) / n ≤
      (∑ i ∈ Finset.range n, P.indicator (fun _ => (1:ℝ)) (X i)) / n := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ?_)) hpos.le
    exact Set.indicator_le_indicator_of_subset h1 (fun _ => zero_le_one) _
  have up : (∑ i ∈ Finset.range n, P.indicator (fun _ => (1:ℝ)) (X i)) / n ≤
      (∑ i ∈ Finset.range n, (fam l2).indicator (fun _ => (1:ℝ)) (X i)) / n + 1 -
      (∑ i ∈ Finset.range n, (fam l3).indicator (fun _ => (1:ℝ)) (X i)) / n := by
    have hs : (∑ i ∈ Finset.range n, P.indicator (fun _ => (1:ℝ)) (X i)) ≤
        ∑ i ∈ Finset.range n, ((fam l2).indicator (fun _ => (1:ℝ)) (X i) + 1 -
          (fam l3).indicator (fun _ => (1:ℝ)) (X i)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have b2 : 0 ≤ (fam l2).indicator (fun _ => (1:ℝ)) (X i) :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have b3 : (fam l3).indicator (fun _ => (1:ℝ)) (X i) ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => zero_le_one) _
      by_cases hP : X i ∈ P
      · have := h2 hP
        by_cases h3' : X i ∈ fam l3
        · have : X i ∈ fam l2 := by
            rcases this with h | h
            · exact h
            · exact absurd h3' h
          simp [Set.indicator_of_mem hP, Set.indicator_of_mem this, Set.indicator_of_mem h3']
        · rw [Set.indicator_of_mem hP, Set.indicator_of_notMem h3']
          linarith
      · rw [Set.indicator_of_notMem hP]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    rw [div_add_one hpos.ne', div_sub_div_same, div_le_div_iff_of_pos_right hpos]
    exact hs
  have m1 : μ.real (fam l1) ≤ μ.real P := MeasureTheory.measureReal_mono h1
  have m2 : μ.real P ≤ μ.real (fam l2) + μ.real (fam l3)ᶜ :=
    (MeasureTheory.measureReal_mono h2).trans (MeasureTheory.measureReal_union_le _ _)
  have m3 : μ.real (fam l3)ᶜ = 1 - μ.real (fam l3) :=
    MeasureTheory.probReal_compl_eq_one_sub (fam_meas l3)
  constructor <;> linarith

theorem fam_append (l1 l2 : List (ℚ × ℚ × ℚ)) :
    fam (l1 ++ l2) = fam l1 ∩ fam l2 := by
  ext p
  simp only [fam, List.mem_append, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h; exact ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩
  · rintro ⟨h1, h2⟩ t (ht | ht)
    · exact h1 t ht
    · exact h2 t ht

theorem approx_univ (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] : Approx μ Set.univ := by
  intro ε hε
  refine ⟨[], [], [], Set.subset_univ _, ?_, ?_, ?_⟩
  · intro p _; left; simp [fam]
  · intro p _; simp [fam]
  · have : fam [] = Set.univ := by ext p; simp [fam]
    rw [this]; simp; linarith

theorem approx_inter (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (P Q : Set Point) (hP : Approx μ P)
    (hQ : Approx μ Q) : Approx μ (P ∩ Q) := by
  intro ε hε
  obtain ⟨l1, l2, l3, h1, h2, h3, h4⟩ := hP (ε/2) (by linarith)
  obtain ⟨k1, k2, k3, g1, g2, g3, g4⟩ := hQ (ε/2) (by linarith)
  refine ⟨l1 ++ k1, l2 ++ k2, l3 ++ k3, ?_, ?_, ?_, ?_⟩
  · rw [fam_append]; exact Set.inter_subset_inter h1 g1
  · rw [fam_append, fam_append]
    intro p ⟨hp, hq⟩
    rcases h2 hp with a | a
    · rcases g2 hq with b | b
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr (fun h => b h.2)
    · exact Or.inr (fun h => a h.1)
  · rw [fam_append, fam_append, fam_append]
    intro p ⟨hp, hq⟩
    exact ⟨⟨(h3 hp).1, (g3 hq).1⟩, (h3 hp).2, (g3 hq).2⟩
  · rw [fam_append, fam_append, fam_append]
    have s1 : fam l2 ∩ fam k2 ⊆ (fam l1 ∩ fam k1) ∪ (fam l2 \ fam l1) ∪ (fam k2 \ fam k1) := by
      intro p ⟨a, b⟩
      by_cases c : p ∈ fam l1
      · by_cases d : p ∈ fam k1
        · exact Or.inl (Or.inl ⟨c, d⟩)
        · exact Or.inr ⟨b, d⟩
      · exact Or.inl (Or.inr ⟨a, c⟩)
    have e1 := (MeasureTheory.measureReal_mono (μ := μ) s1).trans
      ((MeasureTheory.measureReal_union_le _ _).trans (add_le_add_left
        (MeasureTheory.measureReal_union_le _ _) _))
    rw [MeasureTheory.measureReal_sdiff (fun p hp => (h3 hp).1) (fam_meas l1),
      MeasureTheory.measureReal_sdiff (fun p hp => (g3 hp).1) (fam_meas k1)] at e1
    have e2 : μ.real (fam l3 ∩ fam k3)ᶜ ≤ μ.real (fam l3)ᶜ + μ.real (fam k3)ᶜ := by
      rw [Set.compl_inter]; exact MeasureTheory.measureReal_union_le _ _
    have e3 : μ.real (fam l1 ∩ fam k1) ≤ μ.real (fam l1) := MeasureTheory.measureReal_mono
      Set.inter_subset_left
    have e4 : μ.real (fam l1 ∩ fam k1) ≤ μ.real (fam k1) := MeasureTheory.measureReal_mono
      Set.inter_subset_right
    linarith

theorem antitone_small (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (s : ℕ → Set Point) (hs : ∀ k, MeasurableSet (s k))
    (ha : Antitone s) (h0 : μ (⋂ k, s k) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ k, μ.real (s k) ≤ ε := by
  have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (hs k).nullMeasurableSet) ha ⟨0, MeasureTheory.measure_ne_top _ _⟩
  rw [h0] at ht
  have hev := (ENNReal.tendsto_nhds_zero.1 ht) (ENNReal.ofReal ε) (by simpa using hε)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 hev
  exact ⟨k, ENNReal.toReal_le_of_le_ofReal hε.le (hk k le_rfl)⟩

def boxL (R : ℕ) : List (ℚ × ℚ × ℚ) :=
  [(1, 0, R), (-1, 0, R), (0, 1, R), (0, -1, R)]

theorem mem_box (R : ℕ) (p : Point) :
    p ∈ fam (boxL R) ↔ |p 0| ≤ R ∧ |p 1| ≤ R := by
  simp only [fam, boxL, List.mem_cons, List.not_mem_nil, Set.mem_ofPred_eq, forall_eq_or_imp,
    abs_le]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by simp⟩

theorem box_small (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, μ.real (fam (boxL R))ᶜ ≤ ε := by
  refine antitone_small μ _ (fun k => (fam_meas _).compl) ?_ ?_ ε hε
  · intro m n hmn p hp hq
    apply hp
    rw [mem_box] at hq ⊢
    have : (m:ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨hq.1.trans this, hq.2.trans this⟩
  · have : (⋂ k, (fam (boxL k))ᶜ) = ∅ := by
      ext p
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_forall, not_not]
      obtain ⟨n, hn⟩ := exists_nat_ge (max |p 0| |p 1|)
      exact ⟨n, (mem_box n p).2 ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩⟩
    rw [this, MeasureTheory.measure_empty]

theorem strip_small (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, μ.real {p | |a * p 0 + b * p 1 - c| ≤ 1 / ((k:ℝ) + 1)} ≤ ε := by
  refine antitone_small μ _ (fun k => measurableSet_le (by fun_prop) measurable_const) ?_ ?_ ε hε
  · intro m n hmn p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    refine hp.trans ?_
    have : (m:ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  · refine MeasureTheory.measure_mono_null (fun p hp => ?_) (hμ a b c hab)
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hp ⊢
    have h0 : |a * p 0 + b * p 1 - c| ≤ 0 := by
      refine le_of_forall_pos_le_add (fun e he => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
      linarith [hp n]
    have := abs_nonpos_iff.1 h0
    linarith

theorem approx_halfplane (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) (a b c : ℝ) :
    Approx μ {p | a * p 0 + b * p 1 ≤ c} := by
  have single : ∀ (t : ℚ × ℚ × ℚ) (p : Point),
      p ∈ fam [t] ↔ (t.1:ℝ) * p 0 + (t.2.1:ℝ) * p 1 ≤ t.2.2 := by
    intro t p; simp [fam]
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · intro ε hε
    obtain ⟨R, hR⟩ := box_small μ (ε/4) (by linarith)
    obtain ⟨k, hk⟩ := strip_small μ hμ a b c hab (ε/4) (by linarith)
    set d : ℚ := 1 / (4 * ((k:ℚ) + 1)) with hd
    have hdR : (d:ℝ) = 1 / (4 * ((k:ℝ) + 1)) := by rw [hd]; push_cast; ring
    have hdpos : (0:ℝ) < d := by rw [hdR]; positivity
    set τ : ℝ := (d:ℝ) / (2 * (2 * R + 1)) with hτ
    have hτpos : 0 < τ := by positivity
    obtain ⟨qa, hqa1, hqa2⟩ := exists_rat_btwn (show a - τ < a + τ by linarith)
    obtain ⟨qb, hqb1, hqb2⟩ := exists_rat_btwn (show b - τ < b + τ by linarith)
    obtain ⟨qc, hqc1, hqc2⟩ := exists_rat_btwn (show c - τ < c + τ by linarith)
    have err : ∀ p : Point, p ∈ fam (boxL R) →
        |((qa:ℝ) * p 0 + (qb:ℝ) * p 1 - qc) - (a * p 0 + b * p 1 - c)| ≤ (d:ℝ) / 2 := by
      intro p hp
      rw [mem_box] at hp
      have e1 : |((qa:ℝ) - a) * p 0| ≤ τ * R := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hp.1 (abs_nonneg _) hτpos.le
      have e2 : |((qb:ℝ) - b) * p 1| ≤ τ * R := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hp.2 (abs_nonneg _) hτpos.le
      have e3 : |(qc:ℝ) - c| ≤ τ := abs_le.2 ⟨by linarith, by linarith⟩
      have : ((qa:ℝ) * p 0 + (qb:ℝ) * p 1 - qc) - (a * p 0 + b * p 1 - c) =
          ((qa:ℝ) - a) * p 0 + ((qb:ℝ) - b) * p 1 - ((qc:ℝ) - c) := by ring
      rw [this]
      have hτd : τ * (2 * R + 1) = (d:ℝ) / 2 := by
        rw [hτ]; field_simp
      calc _ ≤ |((qa:ℝ) - a) * p 0| + |((qb:ℝ) - b) * p 1| + |(qc:ℝ) - c| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_add_le _ _
        _ ≤ τ * R + τ * R + τ := by linarith
        _ = (d:ℝ) / 2 := by rw [← hτd]; ring
    refine ⟨boxL R ++ [(qa, qb, qc - d)], [(qa, qb, qc + d)], boxL R, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [fam_append] at hp
      have h1 := (single _ p).1 hp.2
      push_cast at h1
      have := abs_le.1 (err p hp.1)
      simp only [Set.mem_ofPred_eq]
      linarith [this.1, this.2]
    · intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      by_cases hb : p ∈ fam (boxL R)
      · left
        rw [single]
        push_cast
        have := abs_le.1 (err p hb)
        linarith [this.1, this.2]
      · exact Or.inr hb
    · intro p hp
      rw [fam_append] at hp
      refine ⟨?_, hp.1⟩
      have h1 := (single _ p).1 hp.2
      rw [single]
      push_cast at h1 ⊢
      linarith
    · have sub : fam [(qa, qb, qc + d)] ⊆ (fam (boxL R ++ [(qa, qb, qc - d)]) ∪ (fam (boxL R))ᶜ) ∪
          {p | |a * p 0 + b * p 1 - c| ≤ 1 / ((k:ℝ) + 1)} := by
        intro p hp
        have h1 := (single _ p).1 hp
        push_cast at h1
        by_cases hb : p ∈ fam (boxL R)
        · by_cases hin : (qa:ℝ) * p 0 + (qb:ℝ) * p 1 ≤ qc - d
          · left; left
            rw [fam_append]
            refine ⟨hb, ?_⟩
            rw [single]; push_cast; exact hin
          · right
            simp only [Set.mem_ofPred_eq]
            have := abs_le.1 (err p hb)
            have hk1 : (d:ℝ) + d / 2 ≤ 1 / ((k:ℝ) + 1) := by
              rw [hdR]
              have e : 1 / (4 * ((k:ℝ) + 1)) = (1 / ((k:ℝ) + 1)) / 4 := by
                rw [div_div, mul_comm]
              have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
              rw [e]; linarith
            push Not at hin
            rw [abs_le]
            constructor <;> linarith [this.1, this.2]
        · left; right; exact hb
      have m1 := (MeasureTheory.measureReal_mono (μ := μ) sub).trans
        ((MeasureTheory.measureReal_union_le _ _).trans (add_le_add_left
          (MeasureTheory.measureReal_union_le _ _) _))
      linarith
  · push Not at hab
    by_cases hc : 0 ≤ c
    · have : {p : Point | a * p 0 + b * p 1 ≤ c} = Set.univ := by
        ext p; simp [hab.1, hab.2, hc]
      rw [this]; exact approx_univ μ
    · have : {p : Point | a * p 0 + b * p 1 ≤ c} = ∅ := by
        ext p; simp [hab.1, hab.2]; linarith
      have he : fam [((0:ℚ), (0:ℚ), (-1:ℚ))] = ∅ := by
        ext p; rw [single]; simp
      intro ε hε
      refine ⟨[((0:ℚ), (0:ℚ), (-1:ℚ))], [((0:ℚ), (0:ℚ), (-1:ℚ))], [], ?_, ?_, ?_, ?_⟩
      · rw [he]; exact Set.empty_subset _
      · rw [this]; exact Set.empty_subset _
      · rw [he]; exact Set.empty_subset _
      · have hu : fam [] = Set.univ := by ext p; simp [fam]
        rw [he, hu]; simp; linarith

theorem approx_rpoly (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) (l : List (ℝ × ℝ × ℝ)) :
    Approx μ (rpoly l) := by
  induction l with
  | nil =>
    have : rpoly [] = Set.univ := by ext p; simp [rpoly]
    rw [this]; exact approx_univ μ
  | cons t l ih =>
    have : rpoly (t :: l) = {p | t.1 * p 0 + t.2.1 * p 1 ≤ t.2.2} ∩ rpoly l := by
      ext p; simp [rpoly]
    rw [this]
    exact approx_inter μ _ _ (approx_halfplane μ hμ _ _ _) ih

/-- deterministic: rational-polygon frequency convergence extends to real polygons. -/
theorem freq_rpoly (μ : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : LineNull μ) (X : ℕ → Point)
    (hXf : FreqConv μ X) (l : List (ℝ × ℝ × ℝ)) :
    Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (rpoly l).indicator (fun _ => (1:ℝ)) (X i)) / n)
      Filter.atTop (nhds (μ.real (rpoly l))) :=
  squeeze μ X hXf _ (approx_rpoly μ hμ l)

/-- pullback list of a rational polygon under project A (including w ≥ 0). -/
noncomputable def pbList (A : Matrix (Fin 3) (Fin 3) ℝ)
    (l : List (ℚ × ℚ × ℚ)) : List (ℝ × ℝ × ℝ) :=
  (-A 2 0, -A 2 1, A 2 2) :: l.map (fun t => ((t.1:ℝ) * A 0 0 + (t.2.1:ℝ) * A 1 0 - (t.2.2:ℝ) * A 2 0,
    (t.1:ℝ) * A 0 1 + (t.2.1:ℝ) * A 1 1 - (t.2.2:ℝ) * A 2 1,
    -((t.1:ℝ) * A 0 2 + (t.2.1:ℝ) * A 1 2 - (t.2.2:ℝ) * A 2 2)))

theorem mem_pb (A : Matrix (Fin 3) (Fin 3) ℝ) (l : List (ℚ × ℚ × ℚ))
    (p : Point) (hw : 0 < (A.mulVec (liftPoint p)) 2) :
    project A p ∈ fam l ↔ p ∈ rpoly (pbList A l) := by
  have hw' := hw
  rw [mulVec_liftPoint] at hw'
  have key : ∀ t : ℚ × ℚ × ℚ, ((t.1 : ℝ) * (project A p) 0 + (t.2.1 : ℝ) * (project A p) 1
      ≤ (t.2.2 : ℝ)) ↔
      ((t.1:ℝ) * A 0 0 + (t.2.1:ℝ) * A 1 0 - (t.2.2:ℝ) * A 2 0) * p 0 +
      ((t.1:ℝ) * A 0 1 + (t.2.1:ℝ) * A 1 1 - (t.2.2:ℝ) * A 2 1) * p 1 ≤
      -((t.1:ℝ) * A 0 2 + (t.2.1:ℝ) * A 1 2 - (t.2.2:ℝ) * A 2 2) := by
    intro t
    rw [(project_apply A p).1, (project_apply A p).2, mulVec_liftPoint, mulVec_liftPoint,
      mulVec_liftPoint]
    set W := A 2 0 * p 0 + A 2 1 * p 1 + A 2 2 with hW
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hw']
    constructor <;> intro h <;> nlinarith
  simp only [fam, rpoly, pbList, Set.mem_ofPred_eq, List.mem_cons, List.mem_map]
  constructor
  · intro h t ht
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · simp only; linarith
    · exact (key s).1 (h s hs)
  · intro h t ht
    exact (key t).2 (h _ (Or.inr ⟨t, ht, rfl⟩))

/-- STEP (d): transfer of frequencies through the projective map. -/
theorem transfer (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν) (X Y : ℕ → Point)
    (hXf : FreqConv μ X) (hXd : DenseSupp μ X) (hYf : FreqConv ν Y)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0)
    (hw : ∀ n, 0 < (A.mulVec (liftPoint (X n))) 2) (hY : ∀ n, Y n = project A (X n)) :
    ∀ s, MeasurableSet s → μ (project A ⁻¹' s) = ν s := by
  set w : Point → ℝ := fun p => (A.mulVec (liftPoint p)) 2 with hwdef
  have hwc : Continuous w := by
    simp only [hwdef, mulVec_liftPoint]; fun_prop
  have hneg : μ {p | w p < 0} = 0 := by
    refine MeasureTheory.measure_mono_null (fun x hx => ?_) (measure_compl_support μ)
    intro hxs
    simp only [Set.mem_ofPred_eq] at hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hwc continuous_const) x hx
    obtain ⟨n, hn⟩ := hXd.2 x hxs r hr
    have := hball (Metric.mem_ball.2 hn)
    simp only [Set.mem_ofPred_eq] at this
    linarith [hw n]
  have hzero := null_line_at_infinity μ hμ A hA
  have hle : μ {p | w p ≤ 0} = 0 := by
    refine MeasureTheory.measure_mono_null (fun p hp => ?_)
      (MeasureTheory.measure_union_null hneg hzero)
    simp only [Set.mem_ofPred_eq] at hp
    rcases hp.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hae : ∀ᵐ p ∂μ, 0 < w p := by
    rw [MeasureTheory.ae_iff]; simpa using hle
  have hpre : ∀ l, μ (project A ⁻¹' fam l) = μ (rpoly (pbList A l)) := by
    intro l
    apply MeasureTheory.measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hae] with p hp
    exact mem_pb A l p hp
  have hfin : ∀ l, ν (fam l) = μ (project A ⁻¹' fam l) := by
    intro l
    have h1 := hYf l
    have h2 := freq_rpoly μ hμ X hXf (pbList A l)
    have heq : (fun n : ℕ => (∑ i ∈ Finset.range n, (fam l).indicator (fun _ => (1:ℝ)) (Y i)) / n)
        = (fun n : ℕ => (∑ i ∈ Finset.range n,
          (rpoly (pbList A l)).indicator (fun _ => (1:ℝ)) (X i)) / n) := by
      funext n
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hY i]
      by_cases h : X i ∈ rpoly (pbList A l)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((mem_pb A l (X i) (hw i)).2 h)]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun h' => h ((mem_pb A l (X i) (hw i)).1 h'))]
    rw [heq] at h1
    have := tendsto_nhds_unique h1 h2
    rw [hpre l]
    exact (MeasureTheory.measureReal_eq_measureReal_iff).1 this
  have hmap : MeasureTheory.Measure.map (project A) μ = ν := by
    haveI : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.map (project A) μ) :=
      MeasureTheory.Measure.isProbabilityMeasure_map (measurable_project A).aemeasurable
    refine MeasureTheory.ext_of_generate_finite _ fam_generate fam_isPiSystem ?_ ?_
    · rintro _ ⟨l, rfl⟩
      rw [MeasureTheory.Measure.map_apply (measurable_project A) (fam_meas l), hfin l]
    · simp
  intro s hs
  rw [← hmap, MeasureTheory.Measure.map_apply (measurable_project A) hs]

theorem lift_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : Point) (c : ℝ)
    (hc : 0 < c) (h : A.mulVec (liftPoint x) = c • liftPoint y) :
    0 < (A.mulVec (liftPoint x)) 2 ∧ project A x = y := by
  have h2 : (A.mulVec (liftPoint x)) 2 = c := by rw [h]; simp [liftPoint]
  refine ⟨h2 ▸ hc, ?_⟩
  ext i
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, (project_apply A x).1, h]
    simp [liftPoint, hc.ne']
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, (project_apply A x).2, h]
    simp [liftPoint, hc.ne']

def Dt (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem orient_prod_pos (a b c a' b' c' : Point)
    (h : orientation a b c = orientation a' b' c') (hD : Dt a b c ≠ 0) :
    0 < Dt a b c * Dt a' b' c' := by
  rw [orientation_eq_sign, orientation_eq_sign] at h
  change ((SignType.sign (Dt a b c) : SignType) : ℤ) = ((SignType.sign (Dt a' b' c') : SignType) : ℤ)
    at h
  rcases lt_or_gt_of_ne hD with hn | hp
  · rw [sign_neg hn] at h
    rcases lt_trichotomy (Dt a' b' c') 0 with h2 | h2 | h2
    · nlinarith
    · rw [h2, sign_zero] at h; simp at h
    · rw [sign_pos h2] at h; simp at h
  · rw [sign_pos hp] at h
    rcases lt_trichotomy (Dt a' b' c') 0 with h2 | h2 | h2
    · rw [sign_neg h2] at h; simp at h
    · rw [h2, sign_zero] at h; simp at h
    · positivity

/-- explicit projective frame map: A (lift x_j) = c_j • lift y_j with c_j > 0 for j = 0..3. -/
theorem frame (x0 x1 x2 x3 y0 y1 y2 y3 : Point)
    (hx : Dt x0 x1 x2 ≠ 0) (hx0 : Dt x3 x1 x2 ≠ 0) (hx1 : Dt x0 x3 x2 ≠ 0) (hx2 : Dt x0 x1 x3 ≠ 0)
    (o : orientation x0 x1 x2 = orientation y0 y1 y2)
    (o0 : orientation x3 x1 x2 = orientation y3 y1 y2)
    (o1 : orientation x0 x3 x2 = orientation y0 y3 y2)
    (o2 : orientation x0 x1 x3 = orientation y0 y1 y3) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      (∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint x0) = c • liftPoint y0) ∧
      (∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint x1) = c • liftPoint y1) ∧
      (∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint x2) = c • liftPoint y2) ∧
      (∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint x3) = c • liftPoint y3) := by
  have p := orient_prod_pos _ _ _ _ _ _ o hx
  have p0 := orient_prod_pos _ _ _ _ _ _ o0 hx0
  have p1 := orient_prod_pos _ _ _ _ _ _ o1 hx1
  have p2 := orient_prod_pos _ _ _ _ _ _ o2 hx2
  have hy : Dt y0 y1 y2 ≠ 0 := fun h => by rw [h, mul_zero] at p; exact lt_irrefl _ p
  have hy0 : Dt y3 y1 y2 ≠ 0 := fun h => by rw [h, mul_zero] at p0; exact lt_irrefl _ p0
  have hy1 : Dt y0 y3 y2 ≠ 0 := fun h => by rw [h, mul_zero] at p1; exact lt_irrefl _ p1
  have hy2 : Dt y0 y1 y3 ≠ 0 := fun h => by rw [h, mul_zero] at p2; exact lt_irrefl _ p2
  set k0 := Dt y3 y1 y2 / (Dt y0 y1 y2 * Dt x3 x1 x2) with hk0
  set k1 := Dt y0 y3 y2 / (Dt y0 y1 y2 * Dt x0 x3 x2) with hk1
  set k2 := Dt y0 y1 y3 / (Dt y0 y1 y2 * Dt x0 x1 x3) with hk2
  let U : Matrix (Fin 3) (Fin 3) ℝ := !![y0 0, y1 0, y2 0; y0 1, y1 1, y2 1; 1, 1, 1]
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    !![x1 1 - x2 1, x2 0 - x1 0, x1 0 * x2 1 - x1 1 * x2 0;
       x2 1 - x0 1, x0 0 - x2 0, x2 0 * x0 1 - x2 1 * x0 0;
       x0 1 - x1 1, x1 0 - x0 0, x0 0 * x1 1 - x0 1 * x1 0]
  have hU : ∀ a b c : ℝ, U.mulVec ![a, b, c] =
      ![a * y0 0 + b * y1 0 + c * y2 0, a * y0 1 + b * y1 1 + c * y2 1, a + b + c] := by
    intro a b c
    ext r; fin_cases r <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hD : ∀ a b c : ℝ, (Matrix.diagonal ![k0, k1, k2]).mulVec ![a, b, c] =
      ![k0 * a, k1 * b, k2 * c] := by
    intro a b c
    ext r; fin_cases r <;> simp [Matrix.mulVec_diagonal]
  have hdetU : U.det = Dt y0 y1 y2 := by
    simp only [U, Matrix.det_fin_three, Dt]
    simp
    ring
  have hdetN : N.det = Dt x0 x1 x2 ^ 2 := by
    simp only [N, Matrix.det_fin_three, Dt]
    simp
    ring
  have hk0n : k0 ≠ 0 := by rw [hk0]; exact div_ne_zero hy0 (mul_ne_zero hy hx0)
  have hk1n : k1 ≠ 0 := by rw [hk1]; exact div_ne_zero hy1 (mul_ne_zero hy hx1)
  have hk2n : k2 ≠ 0 := by rw [hk2]; exact div_ne_zero hy2 (mul_ne_zero hy hx2)
  have hN : ∀ z : Point, N.mulVec (liftPoint z) = ![Dt z x1 x2, Dt x0 z x2, Dt x0 x1 z] := by
    intro z
    ext r; fin_cases r <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, liftPoint, Dt] <;>
      ring
  refine ⟨U * Matrix.diagonal ![k0, k1, k2] * N, ?_, ⟨k0 * Dt x0 x1 x2, ?_, ?_⟩,
    ⟨k1 * Dt x0 x1 x2, ?_, ?_⟩, ⟨k2 * Dt x0 x1 x2, ?_, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdetU, hdetN, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact mul_ne_zero (mul_ne_zero hy (mul_ne_zero (mul_ne_zero hk0n hk1n) hk2n)) (pow_ne_zero 2 hx)
  · have : k0 * Dt x0 x1 x2 = (Dt y3 y1 y2 * Dt x3 x1 x2) * (Dt x0 x1 x2 * Dt y0 y1 y2) /
        (Dt y0 y1 y2 * Dt x3 x1 x2) ^ 2 := by rw [hk0]; field_simp
    rw [this]; exact div_pos (mul_pos (by rwa [mul_comm] at p0) p) (by positivity)
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN x0, hD, hU]
    ext r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, liftPoint, Dt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · have : k1 * Dt x0 x1 x2 = (Dt y0 y3 y2 * Dt x0 x3 x2) * (Dt x0 x1 x2 * Dt y0 y1 y2) /
        (Dt y0 y1 y2 * Dt x0 x3 x2) ^ 2 := by rw [hk1]; field_simp
    rw [this]; exact div_pos (mul_pos (by rwa [mul_comm] at p1) p) (by positivity)
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN x1, hD, hU]
    ext r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, liftPoint, Dt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · have : k2 * Dt x0 x1 x2 = (Dt y0 y1 y3 * Dt x0 x1 x3) * (Dt x0 x1 x2 * Dt y0 y1 y2) /
        (Dt y0 y1 y2 * Dt x0 x1 x3) ^ 2 := by rw [hk2]; field_simp
    rw [this]; exact div_pos (mul_pos (by rwa [mul_comm] at p2) p) (by positivity)
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN x2, hD, hU]
    ext r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, liftPoint, Dt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN x3, hD, hU]
    ext r; fin_cases r <;> simp [liftPoint, hk0, hk1, hk2] <;> field_simp <;> simp only [Dt] <;> ring

theorem det_pos_of_frame (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x0 x1 x2 y0 y1 y2 : Point) (c0 c1 c2 : ℝ) (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h0 : A.mulVec (liftPoint x0) = c0 • liftPoint y0)
    (h1 : A.mulVec (liftPoint x1) = c1 • liftPoint y1)
    (h2 : A.mulVec (liftPoint x2) = c2 • liftPoint y2)
    (o : orientation x0 x1 x2 = orientation y0 y1 y2) (hx : Dt x0 x1 x2 ≠ 0) :
    0 < A.det := by
  have p := orient_prod_pos _ _ _ _ _ _ o hx
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![x0 0, x1 0, x2 0; x0 1, x1 1, x2 1; 1, 1, 1]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![c0 * y0 0, c1 * y1 0, c2 * y2 0; c0 * y0 1, c1 * y1 1, c2 * y2 1; c0, c1, c2]
  have col : ∀ (z : Point) (r : Fin 3), (A.mulVec (liftPoint z)) r =
      A r 0 * z 0 + A r 1 * z 1 + A r 2 := fun z r => mulVec_liftPoint A z r
  have hAM : A * M = B := by
    ext r j
    have e0 := congrFun h0 r
    have e1 := congrFun h1 r
    have e2 := congrFun h2 r
    rw [col] at e0 e1 e2
    fin_cases r <;> fin_cases j <;>
      simp [M, B, Matrix.mul_apply, Fin.sum_univ_three, liftPoint] at e0 e1 e2 ⊢ <;> linarith
  have hM : M.det = Dt x0 x1 x2 := by
    simp only [M, Matrix.det_fin_three, Dt]; simp; ring
  have hB : B.det = c0 * c1 * c2 * Dt y0 y1 y2 := by
    simp only [B, Matrix.det_fin_three, Dt]; simp; ring
  have := congrArg Matrix.det hAM
  rw [Matrix.det_mul, hM, hB] at this
  have hc : 0 < c0 * c1 * c2 := by positivity
  by_contra hneg
  push Not at hneg
  have : A.det * Dt x0 x1 x2 * Dt y0 y1 y2 = c0 * c1 * c2 * (Dt y0 y1 y2 * Dt y0 y1 y2) := by
    rw [this]; ring
  have hy : Dt y0 y1 y2 ≠ 0 := fun h => by rw [h, mul_zero] at p; exact lt_irrefl _ p
  have h1 : 0 < Dt y0 y1 y2 * Dt y0 y1 y2 := mul_self_pos.2 hy
  have h3 : A.det * Dt x0 x1 x2 * Dt y0 y1 y2 = A.det * (Dt x0 x1 x2 * Dt y0 y1 y2) := by ring
  rcases hneg.lt_or_eq with hl | he
  · nlinarith
  · rw [he] at this; nlinarith

/-- vector determinant of lifted images = det A * Dt. -/
theorem vec_det_lift (A : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Point) :
    (Matrix.of ![A.mulVec (liftPoint a), A.mulVec (liftPoint b), A.mulVec (liftPoint c)]).det
      = A.det * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) := by
  have h : ∀ (p : Point) (i : Fin 3),
      (A.mulVec (liftPoint p)) i = A i 0 * p 0 + A i 1 * p 1 + A i 2 := by
    intro p i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, liftPoint]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, h]
  ring

/-- with det A > 0, lifted images have the same vector chirotope as the lifts of Y. -/
theorem vec_chiro_pos (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : 0 < A.det)
    (X Y : ℕ → Point)
    (hchi : ∀ x : ℕ × ℕ × ℕ,
      orientation (X x.1) (X x.2.1) (X x.2.2) = orientation (Y x.1) (Y x.2.1) (Y x.2.2))
    (hXg : GenPos X) (i j k : ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < (Matrix.of ![A.mulVec (liftPoint (X i)), A.mulVec (liftPoint (X j)),
      A.mulVec (liftPoint (X k))]).det * Dt (Y i) (Y j) (Y k) := by
  rw [vec_det_lift]
  have h := orient_prod_pos (X i) (X j) (X k) (Y i) (Y j) (Y k) (hchi (i, j, k))
    (hXg i j k hij hik hjk)
  have e : A.det * ((X j 0 - X i 0) * (X k 1 - X i 1) - (X j 1 - X i 1) * (X k 0 - X i 0)) *
      Dt (Y i) (Y j) (Y k) = A.det * (Dt (X i) (X j) (X k) * Dt (Y i) (Y j) (Y k)) := by
    unfold Dt; ring
  rw [e]
  exact mul_pos hA h

theorem support_ball_not_sub_lines (μ : MeasureTheory.Measure Point)
    (hμ : LineNull μ) (p : Point) (hp : p ∈ support μ) (r : ℝ) (hr : 0 < r)
    (L : ℕ → ℝ × ℝ × ℝ) (hL : ∀ n, (L n).1 ≠ 0 ∨ (L n).2.1 ≠ 0) :
    ¬ (support μ ∩ Metric.ball p r ⊆ ⋃ n, {q : Point | (L n).1 * q 0 + (L n).2.1 * q 1 = (L n).2.2}) := by
  intro h
  apply hp r hr
  have h1 : μ (⋃ n, {q : Point | (L n).1 * q 0 + (L n).2.1 * q 1 = (L n).2.2}) = 0 :=
    MeasureTheory.measure_iUnion_null (fun n => hμ _ _ _ (hL n))
  have h2 : Metric.ball p r ⊆ (⋃ n, {q : Point | (L n).1 * q 0 + (L n).2.1 * q 1 = (L n).2.2}) ∪ (support μ)ᶜ := by
    intro q hq
    by_cases hs : q ∈ support μ
    · exact Or.inl (h ⟨hs, hq⟩)
    · exact Or.inr hs
  exact MeasureTheory.measure_mono_null h2 (MeasureTheory.measure_union_null h1 (measure_compl_support μ))

theorem dimH_le_one_of_cone (K : Set Point) (w0 w1 C : ℝ)
    (hw : w0 ≠ 0 ∨ w1 ≠ 0) (hC : 0 ≤ C)
    (h : ∀ a ∈ K, ∀ b ∈ K, |w0*(b 0 - a 0) + w1*(b 1 - a 1)| ≤ C * |w0*(b 1 - a 1) - w1*(b 0 - a 0)|) :
    dimH K ≤ 1 := by
  set π : Point → ℝ := fun p => w0 * p 1 - w1 * p 0 with hπ
  have hW : 0 < w0^2 + w1^2 := by
    rcases hw with hw | hw
    · have := pow_pos (abs_pos.2 hw) 2; rw [sq_abs] at this; nlinarith
    · have := pow_pos (abs_pos.2 hw) 2; rw [sq_abs] at this; nlinarith
  set L : ℝ := ((|w0| + |w1|) * (C + 1)) / (w0^2 + w1^2) with hL
  have hL0 : 0 ≤ L := by positivity
  have key : ∀ a ∈ K, ∀ b ∈ K, dist b a ≤ L * |π b - π a| := by
    intro a ha b hb
    have hT := h a ha b hb
    set P := w0*(b 1 - a 1) - w1*(b 0 - a 0) with hP
    set T := w0*(b 0 - a 0) + w1*(b 1 - a 1) with hT'
    have hPe : π b - π a = P := by simp only [hπ, hP]; ring
    rw [hPe]
    have e0 : (w0^2 + w1^2) * (b 0 - a 0) = w0 * T - w1 * P := by simp only [hP, hT']; ring
    have e1 : (w0^2 + w1^2) * (b 1 - a 1) = w1 * T + w0 * P := by simp only [hP, hT']; ring
    have hb0 : |w0 * T - w1 * P| ≤ (|w0| + |w1|) * (C + 1) * |P| := by
      calc |w0 * T - w1 * P| ≤ |w0| * |T| + |w1| * |P| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ |w0| * (C * |P|) + |w1| * |P| := by gcongr
        _ ≤ (|w0| + |w1|) * (C + 1) * |P| := by
            nlinarith [mul_nonneg (abs_nonneg w0) (abs_nonneg P),
              mul_nonneg (mul_nonneg (abs_nonneg w1) hC) (abs_nonneg P)]
    have hb1 : |w1 * T + w0 * P| ≤ (|w0| + |w1|) * (C + 1) * |P| := by
      calc |w1 * T + w0 * P| ≤ |w1| * |T| + |w0| * |P| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |w1| * (C * |P|) + |w0| * |P| := by gcongr
        _ ≤ (|w0| + |w1|) * (C + 1) * |P| := by
            nlinarith [mul_nonneg (abs_nonneg w1) (abs_nonneg P),
              mul_nonneg (mul_nonneg (abs_nonneg w0) hC) (abs_nonneg P)]
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    fin_cases i
    · show |b 0 - a 0| ≤ L * |P|
      rw [hL, div_mul_eq_mul_div, le_div_iff₀ hW, mul_comm, ← abs_of_pos hW, ← abs_mul, e0]
      exact hb0
    · show |b 1 - a 1| ≤ L * |P|
      rw [hL, div_mul_eq_mul_div, le_div_iff₀ hW, mul_comm, ← abs_of_pos hW, ← abs_mul, e1]
      exact hb1
  have hinj : Set.InjOn π K := by
    intro a ha b hb hab
    have := key a ha b hb
    rw [hab, sub_self, abs_zero, mul_zero] at this
    exact (dist_le_zero.1 this).symm
  set g := Function.invFunOn π K
  have hKg : K ⊆ g '' (π '' K) := by
    intro a ha
    refine ⟨π a, ⟨a, ha, rfl⟩, ?_⟩
    exact hinj (Function.invFunOn_mem ⟨a, ha, rfl⟩) ha (Function.invFunOn_eq ⟨a, ha, rfl⟩)
  have hlip : LipschitzOnWith (Real.toNNReal L) g (π '' K) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have m1 : g (π x) ∈ K := Function.invFunOn_mem ⟨x, hx, rfl⟩
    have m2 : g (π y) ∈ K := Function.invFunOn_mem ⟨y, hy, rfl⟩
    have e1 : π (g (π x)) = π x := Function.invFunOn_eq ⟨x, hx, rfl⟩
    have e2 : π (g (π y)) = π y := Function.invFunOn_eq ⟨y, hy, rfl⟩
    have := key _ m2 _ m1
    rw [e1, e2] at this
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq]
    exact this
  calc dimH K ≤ dimH (g '' (π '' K)) := dimH_mono hKg
    _ ≤ dimH (π '' K) := hlip.dimH_image_le
    _ ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
    _ = 1 := Real.dimH_univ

theorem exists_core (S : Set Point) (hS : 1 < dimH S) :
    ∃ z ∈ S, ∀ r : ℝ, 0 < r → 1 < dimH (S ∩ Metric.ball z r) := by
  by_contra hcon
  push Not at hcon
  choose! R hR0 hR using hcon
  obtain ⟨T, hTS, hTc, hTeq⟩ := TopologicalSpace.isOpen_biUnion_countable S
    (fun z => Metric.ball z (R z)) (fun z _ => Metric.isOpen_ball)
  have hsub : S ⊆ ⋃ z ∈ T, (S ∩ Metric.ball z (R z)) := by
    intro p hp
    have : p ∈ ⋃ z ∈ S, Metric.ball z (R z) :=
      Set.mem_biUnion hp (Metric.mem_ball_self (hR0 p hp))
    rw [← hTeq] at this
    obtain ⟨z, hz, hpz⟩ := Set.mem_iUnion₂.1 this
    exact Set.mem_iUnion₂.2 ⟨z, hz, hp, hpz⟩
  have : dimH S ≤ 1 := by
    calc dimH S ≤ dimH (⋃ z ∈ T, (S ∩ Metric.ball z (R z))) := dimH_mono hsub
      _ = ⨆ z ∈ T, dimH (S ∩ Metric.ball z (R z)) := dimH_bUnion hTc _
      _ ≤ 1 := iSup₂_le (fun z hz => hR z (hTS hz))
  exact absurd hS (not_lt.2 this)

/-- pair directions of a set of dimension > 1 are dense: some pair is within the cone
|P| < |T|/C around direction w. -/
theorem dir_dense (K : Set Point) (hK : 1 < dimH K) (w0 w1 C : ℝ)
    (hw : w0 ≠ 0 ∨ w1 ≠ 0) (hC : 0 ≤ C) :
    ∃ a ∈ K, ∃ b ∈ K,
      C * |w0*(b 1 - a 1) - w1*(b 0 - a 0)| < |w0*(b 0 - a 0) + w1*(b 1 - a 1)| := by
  by_contra hcon
  push Not at hcon
  exact absurd hK (not_lt.2 (dimH_le_one_of_cone K w0 w1 C hw hC hcon))

theorem dt_cone_aux (w0 w1 d0 d1 q0 q1 e : ℝ)
    (he : (w0*d0 + w1*d1) * e = w0*d1 - w1*d0) :
    (w0^2+w1^2) * (d0*q1 - d1*q0) = (w0*d0 + w1*d1) * ((w0 - e*w1)*q1 - (w1 + e*w0)*q0) := by
  linear_combination (w1*q1 + w0*q0) * he

/-- near a core point z off line(P,x), some pair of points of S spans a line strictly
separating P and x. -/
theorem sep_core (S : Set Point) (z : Point)
    (hz : ∀ r : ℝ, 0 < r → 1 < dimH (S ∩ Metric.ball z r)) (P x : Point) (hzL : Dt P x z ≠ 0) :
    ∃ a ∈ S, ∃ b ∈ S, Dt a b P * Dt a b x < 0 := by
  set w0 := (P 0 + x 0) / 2 - z 0 with hw0
  set w1 := (P 1 + x 1) / 2 - z 1 with hw1
  have hw : w0 ≠ 0 ∨ w1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hzL
    unfold Dt
    have h0 : z 0 = (P 0 + x 0) / 2 := by linarith [hc.1]
    have h1 : z 1 = (P 1 + x 1) / 2 := by linarith [hc.2]
    rw [h0, h1]; ring
  let F : ℝ × Point → ℝ := fun q =>
    ((w0 - q.1 * w1) * (P 1 - q.2 1) - (w1 + q.1 * w0) * (P 0 - q.2 0)) *
    ((w0 - q.1 * w1) * (x 1 - q.2 1) - (w1 + q.1 * w0) * (x 0 - q.2 0))
  have hFc : Continuous F := by fun_prop
  have hF0 : F (0, z) < 0 := by
    have e : F (0, z) = -(1/4) * (Dt P x z)^2 := by
      simp only [F, hw0, hw1, Dt]; ring
    rw [e]
    have := pow_pos (abs_pos.2 hzL) 2
    rw [sq_abs] at this
    linarith
  clear_value w0 w1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hFc continuous_const) (0, z) hF0
  obtain ⟨a, ⟨haS, haz⟩, b, ⟨hbS, -⟩, hab⟩ :=
    dir_dense (S ∩ Metric.ball z δ) (hz δ hδ) w0 w1 (1/δ) hw (by positivity)
  set Pp := w0 * (b 1 - a 1) - w1 * (b 0 - a 0) with hPp
  set T := w0 * (b 0 - a 0) + w1 * (b 1 - a 1) with hT
  have hT0 : T ≠ 0 := by
    intro h; rw [h, abs_zero] at hab
    have : 0 ≤ 1 / δ * |Pp| := by positivity
    linarith
  have hTpos : 0 < |T| := abs_pos.2 hT0
  have hε : |Pp / T| < δ := by
    rw [abs_div, div_lt_iff₀ hTpos]
    have : 1 / δ * |Pp| * δ = |Pp| := by field_simp
    nlinarith
  have hFneg : F (Pp / T, a) < 0 := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ haz
    rw [Real.dist_eq, sub_zero]; exact hε
  have he : T * (Pp / T) = Pp := by field_simp
  have k1 := dt_cone_aux w0 w1 (b 0 - a 0) (b 1 - a 1) (P 0 - a 0) (P 1 - a 1) (Pp / T) he
  have k2 := dt_cone_aux w0 w1 (b 0 - a 0) (b 1 - a 1) (x 0 - a 0) (x 1 - a 1) (Pp / T) he
  have key : Dt a b P * Dt a b x * (w0^2 + w1^2)^2 = T^2 * F (Pp / T, a) := by
    have e1 : Dt a b P * Dt a b x * (w0^2 + w1^2)^2 =
        ((w0^2+w1^2) * Dt a b P) * ((w0^2+w1^2) * Dt a b x) := by ring
    rw [e1]
    unfold Dt
    rw [k1, k2]
    simp only [F]
    ring
  refine ⟨a, haS, b, hbS, ?_⟩
  have h2 : T^2 * F (Pp / T, a) < 0 := mul_neg_of_pos_of_neg (by positivity) hFneg
  rw [← key] at h2
  by_contra hc
  push Not at hc
  have : 0 ≤ Dt a b P * Dt a b x * (w0^2 + w1^2)^2 := by positivity
  linarith

/-- if dimH S > 1, any two distinct points are strictly separated by a line through two
points of S. -/
theorem sep_dim (S : Set Point) (hS : 1 < dimH S) (P x : Point)
    (hPx : P ≠ x) :
    ∃ a ∈ S, ∃ b ∈ S, Dt a b P * Dt a b x < 0 := by
  have hab : (-(x 1 - P 1)) ≠ 0 ∨ (x 0 - P 0) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hPx
    funext i; fin_cases i <;> simp <;> linarith [hc.1, hc.2]
  set L : Set Point := {p | (-(x 1 - P 1)) * p 0 + (x 0 - P 0) * p 1 =
      (-(x 1 - P 1)) * P 0 + (x 0 - P 0) * P 1} with hL
  have hLd : dimH L ≤ 1 := dimH_line_le _ _ _ hab
  have hS' : 1 < dimH (S \ L) := by
    by_contra hc
    push Not at hc
    have : dimH S ≤ 1 := by
      calc dimH S ≤ dimH ((S \ L) ∪ L) := dimH_mono (fun p hp => by
              by_cases h : p ∈ L
              · exact Or.inr h
              · exact Or.inl ⟨hp, h⟩)
        _ = max (dimH (S \ L)) (dimH L) := dimH_union _ _
        _ ≤ 1 := max_le hc hLd
    exact absurd hS (not_lt.2 this)
  obtain ⟨z, ⟨hzS, hzL⟩, hz⟩ := exists_core (S \ L) hS'
  have hzD : Dt P x z ≠ 0 := by
    intro h; apply hzL
    simp only [hL, Set.mem_ofPred_eq]
    unfold Dt at h
    linarith
  exact sep_core S z (fun r hr => lt_of_lt_of_le (hz r hr)
    (dimH_mono (Set.inter_subset_inter_left _ Set.sdiff_subset))) P x hzD

/-- separation of P from the point at infinity in direction e, near a core point. -/
theorem sep_core_inf (S : Set Point) (z : Point)
    (hz : ∀ r : ℝ, 0 < r → 1 < dimH (S ∩ Metric.ball z r)) (P : Point) (e0 e1 : ℝ)
    (hzL : e0 * (z 1 - P 1) - e1 * (z 0 - P 0) ≠ 0) :
    ∃ a ∈ S, ∃ b ∈ S, Dt a b P * ((b 0 - a 0) * e1 - (b 1 - a 1) * e0) < 0 := by
  set w0 := P 0 - z 0 + e0 with hw0
  set w1 := P 1 - z 1 + e1 with hw1
  have hw : w0 ≠ 0 ∨ w1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hzL
    have h0 : e0 = z 0 - P 0 := by linarith [hc.1]
    have h1 : e1 = z 1 - P 1 := by linarith [hc.2]
    rw [h0, h1]; ring
  let F : ℝ × Point → ℝ := fun q =>
    ((w0 - q.1 * w1) * (P 1 - q.2 1) - (w1 + q.1 * w0) * (P 0 - q.2 0)) *
    ((w0 - q.1 * w1) * e1 - (w1 + q.1 * w0) * e0)
  have hFc : Continuous F := by fun_prop
  have hF0 : F (0, z) < 0 := by
    have e : F (0, z) = -(e0 * (z 1 - P 1) - e1 * (z 0 - P 0))^2 := by
      simp only [F, hw0, hw1]; ring
    rw [e]
    have := pow_pos (abs_pos.2 hzL) 2
    rw [sq_abs] at this
    linarith
  clear_value w0 w1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hFc continuous_const) (0, z) hF0
  obtain ⟨a, ⟨haS, haz⟩, b, ⟨hbS, -⟩, hab⟩ :=
    dir_dense (S ∩ Metric.ball z δ) (hz δ hδ) w0 w1 (1/δ) hw (by positivity)
  set Pp := w0 * (b 1 - a 1) - w1 * (b 0 - a 0) with hPp
  set T := w0 * (b 0 - a 0) + w1 * (b 1 - a 1) with hT
  have hT0 : T ≠ 0 := by
    intro h; rw [h, abs_zero] at hab
    have : 0 ≤ 1 / δ * |Pp| := by positivity
    linarith
  have hTpos : 0 < |T| := abs_pos.2 hT0
  have hε : |Pp / T| < δ := by
    rw [abs_div, div_lt_iff₀ hTpos]
    have : 1 / δ * |Pp| * δ = |Pp| := by field_simp
    nlinarith
  have hFneg : F (Pp / T, a) < 0 := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ haz
    rw [Real.dist_eq, sub_zero]; exact hε
  have he : T * (Pp / T) = Pp := by field_simp
  have k1 := dt_cone_aux w0 w1 (b 0 - a 0) (b 1 - a 1) (P 0 - a 0) (P 1 - a 1) (Pp / T) he
  have k2 := dt_cone_aux w0 w1 (b 0 - a 0) (b 1 - a 1) e0 e1 (Pp / T) he
  have key : Dt a b P * ((b 0 - a 0) * e1 - (b 1 - a 1) * e0) * (w0^2 + w1^2)^2
      = T^2 * F (Pp / T, a) := by
    have e1' : Dt a b P * ((b 0 - a 0) * e1 - (b 1 - a 1) * e0) * (w0^2 + w1^2)^2 =
        ((w0^2+w1^2) * Dt a b P) * ((w0^2+w1^2) * ((b 0 - a 0) * e1 - (b 1 - a 1) * e0)) := by
      ring
    rw [e1']
    unfold Dt
    rw [k1, k2]
    simp only [F]
    ring
  refine ⟨a, haS, b, hbS, ?_⟩
  have h2 : T^2 * F (Pp / T, a) < 0 := mul_neg_of_pos_of_neg (by positivity) hFneg
  rw [← key] at h2
  by_contra hc
  push Not at hc
  have : 0 ≤ Dt a b P * ((b 0 - a 0) * e1 - (b 1 - a 1) * e0) * (w0^2 + w1^2)^2 := by
    positivity
  linarith

theorem sep_dim_inf (S : Set Point) (hS : 1 < dimH S) (P : Point)
    (e0 e1 : ℝ) (he : e0 ≠ 0 ∨ e1 ≠ 0) :
    ∃ a ∈ S, ∃ b ∈ S, Dt a b P * ((b 0 - a 0) * e1 - (b 1 - a 1) * e0) < 0 := by
  have hab : (-e1) ≠ 0 ∨ e0 ≠ 0 := by
    rcases he with h | h
    · exact Or.inr h
    · exact Or.inl (neg_ne_zero.2 h)
  set L : Set Point := {p | (-e1) * p 0 + e0 * p 1 = (-e1) * P 0 + e0 * P 1} with hL
  have hLd : dimH L ≤ 1 := dimH_line_le _ _ _ hab
  have hS' : 1 < dimH (S \ L) := by
    by_contra hc
    push Not at hc
    have : dimH S ≤ 1 := by
      calc dimH S ≤ dimH ((S \ L) ∪ L) := dimH_mono (fun p hp => by
              by_cases h : p ∈ L
              · exact Or.inr h
              · exact Or.inl ⟨hp, h⟩)
        _ = max (dimH (S \ L)) (dimH L) := dimH_union _ _
        _ ≤ 1 := max_le hc hLd
    exact absurd hS (not_lt.2 this)
  obtain ⟨z, ⟨hzS, hzL⟩, hz⟩ := exists_core (S \ L) hS'
  have hzD : e0 * (z 1 - P 1) - e1 * (z 0 - P 0) ≠ 0 := by
    intro h; apply hzL
    simp only [hL, Set.mem_ofPred_eq]
    linarith
  exact sep_core_inf S z (fun r hr => lt_of_lt_of_le (hz r hr)
    (dimH_mono (Set.inter_subset_inter_left _ Set.sdiff_subset))) P e0 e1 hzD

theorem same_core (S : Set Point) (z : Point)
    (hz : ∀ r : ℝ, 0 < r → 1 < dimH (S ∩ Metric.ball z r)) (P x : Point) (w0 w1 : ℝ)
    (hw : w0 ≠ 0 ∨ w1 ≠ 0)
    (h0 : 0 < (w0 * (P 1 - z 1) - w1 * (P 0 - z 0)) * (w0 * (x 1 - z 1) - w1 * (x 0 - z 0))) :
    ∃ a ∈ S, ∃ b ∈ S, 0 < Dt a b P * Dt a b x := by
  let F : ℝ × Point → ℝ := fun q =>
    ((w0 - q.1 * w1) * (P 1 - q.2 1) - (w1 + q.1 * w0) * (P 0 - q.2 0)) *
    ((w0 - q.1 * w1) * (x 1 - q.2 1) - (w1 + q.1 * w0) * (x 0 - q.2 0))
  have hFc : Continuous F := by fun_prop
  have hF0 : 0 < F (0, z) := by simpa [F] using h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hFc) (0, z) hF0
  obtain ⟨a, ⟨haS, haz⟩, b, ⟨hbS, -⟩, hab⟩ :=
    dir_dense (S ∩ Metric.ball z δ) (hz δ hδ) w0 w1 (1/δ) hw (by positivity)
  set Pp := w0 * (b 1 - a 1) - w1 * (b 0 - a 0) with hPp
  set T := w0 * (b 0 - a 0) + w1 * (b 1 - a 1) with hT
  have hT0 : T ≠ 0 := by
    intro h; rw [h, abs_zero] at hab
    have : 0 ≤ 1 / δ * |Pp| := by positivity
    linarith
  have hTpos : 0 < |T| := abs_pos.2 hT0
  have hε : |Pp / T| < δ := by
    rw [abs_div, div_lt_iff₀ hTpos]
    have : 1 / δ * |Pp| * δ = |Pp| := by field_simp
    nlinarith
  have hFpos : 0 < F (Pp / T, a) := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ haz
    rw [Real.dist_eq, sub_zero]; exact hε
  have he : T * (Pp / T) = Pp := by field_simp
  have k1 := dt_cone_aux w0 w1 (b 0 - a 0) (b 1 - a 1) (P 0 - a 0) (P 1 - a 1) (Pp / T) he
  have k2 := dt_cone_aux w0 w1 (b 0 - a 0) (b 1 - a 1) (x 0 - a 0) (x 1 - a 1) (Pp / T) he
  have key : Dt a b P * Dt a b x * (w0^2 + w1^2)^2 = T^2 * F (Pp / T, a) := by
    have e1 : Dt a b P * Dt a b x * (w0^2 + w1^2)^2 =
        ((w0^2+w1^2) * Dt a b P) * ((w0^2+w1^2) * Dt a b x) := by ring
    rw [e1]
    unfold Dt
    rw [k1, k2]
    simp only [F]
    ring
  refine ⟨a, haS, b, hbS, ?_⟩
  have h2 : 0 < T^2 * F (Pp / T, a) := mul_pos (by positivity) hFpos
  rw [← key] at h2
  by_contra hc
  push Not at hc
  have : Dt a b P * Dt a b x * (w0^2 + w1^2)^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
  linarith

theorem same_dim (K : Set Point) (hK : 1 < dimH K) (P p : Point)
    (d0 d1 : ℝ) (hd : d0 ≠ 0 ∨ d1 ≠ 0) (hpar : d0 * (p 1 - P 1) - d1 * (p 0 - P 0) = 0) :
    ∃ a ∈ K, ∃ b ∈ K, 0 < Dt a b P * Dt a b p := by
  have hab : (-d1) ≠ 0 ∨ d0 ≠ 0 := by
    rcases hd with h | h
    · exact Or.inr h
    · exact Or.inl (neg_ne_zero.2 h)
  set L : Set Point := {q | (-d1) * q 0 + d0 * q 1 = (-d1) * P 0 + d0 * P 1} with hL
  have hLd : dimH L ≤ 1 := dimH_line_le _ _ _ hab
  have hS' : 1 < dimH (K \ L) := by
    by_contra hc
    push Not at hc
    have : dimH K ≤ 1 := by
      calc dimH K ≤ dimH ((K \ L) ∪ L) := dimH_mono (fun q hq => by
              by_cases h : q ∈ L
              · exact Or.inr h
              · exact Or.inl ⟨hq, h⟩)
        _ = max (dimH (K \ L)) (dimH L) := dimH_union _ _
        _ ≤ 1 := max_le hc hLd
    exact absurd hK (not_lt.2 this)
  obtain ⟨z, ⟨hzS, hzL⟩, hz⟩ := exists_core (K \ L) hS'
  have hc : d0 * (P 1 - z 1) - d1 * (P 0 - z 0) ≠ 0 := by
    intro h; apply hzL
    simp only [hL, Set.mem_ofPred_eq]
    linarith
  have e : d0 * (p 1 - z 1) - d1 * (p 0 - z 0) = d0 * (P 1 - z 1) - d1 * (P 0 - z 0) := by
    linear_combination hpar
  refine same_core K z (fun r hr => lt_of_lt_of_le (hz r hr)
    (dimH_mono (Set.inter_subset_inter_left _ Set.sdiff_subset))) P p d0 d1 hd ?_
  rw [e]; exact mul_self_pos.2 hc

theorem add_mono_lin (M : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm : ∀ x y, |x| ≤ c → |y| ≤ c → x ≤ y → M x ≤ M y)
    (ha : ∀ x y, |x| ≤ c → |y| ≤ c → |x + y| ≤ c → M (x + y) = M x + M y) :
    ∀ x, |x| ≤ c → M x = x / c * M c := by
  have h0 : M 0 = 0 := by
    have := ha 0 0 (by simpa using hc.le) (by simpa using hc.le) (by simpa using hc.le)
    simp at this; exact this
  have hmul : ∀ (n : ℕ) (y : ℝ), 0 ≤ y → n * y ≤ c → M (n * y) = n * M y := by
    intro n y hy
    induction n with
    | zero => intro _; simp [h0]
    | succ n ih =>
      intro h
      push_cast at h ⊢
      have h1 : (n:ℝ) * y ≤ c := by nlinarith
      have h2 : 0 ≤ (n:ℝ) * y := by positivity
      have h3 : y ≤ c := by nlinarith
      have e : ((n:ℝ) + 1) * y = n * y + y := by ring
      rw [e, ha _ _ (by rw [abs_of_nonneg h2]; exact h1) (by rw [abs_of_nonneg hy]; exact h3)
        (by rw [abs_of_nonneg (by linarith)]; linarith), ih h1]
      ring
  have hMc : 0 ≤ M c := by
    rw [← h0]; exact hm 0 c (by simpa using hc.le) (by rw [abs_of_pos hc]) hc.le
  have hpos : ∀ x, 0 ≤ x → x ≤ c → M x = x / c * M c := by
    intro x hx hxc
    have key : ∀ N : ℕ, 0 < N → |M x - x / c * M c| ≤ M c / N := by
      intro N hN
      have hN' : (0:ℝ) < N := by exact_mod_cast hN
      set k := ⌊x * N / c⌋₊ with hk
      have k1 : (k:ℝ) ≤ x * N / c := Nat.floor_le (by positivity)
      have k2 : x * N / c < k + 1 := Nat.lt_floor_add_one _
      have hMN : M c = N * M (c / N) := by
        rw [← hmul N (c / N) (by positivity) (by field_simp; exact le_refl _)]
        congr 1; field_simp
      have k1' : (k:ℝ) * (c / N) ≤ x := by
        rw [le_div_iff₀ hc] at k1
        rw [← mul_div_assoc, div_le_iff₀ hN']; exact k1
      have k2' : x ≤ ((k:ℝ) + 1) * (c / N) := by
        rw [div_lt_iff₀ hc] at k2
        rw [← mul_div_assoc, le_div_iff₀ hN']; exact k2.le
      have hd : 0 ≤ c / N := by positivity
      have hd0 : 0 ≤ M (c / N) := by
        rw [hMN] at hMc
        exact nonneg_of_mul_nonneg_right (by linarith) hN'
      have lo : k * M (c / N) ≤ M x := by
        rw [← hmul k (c / N) hd (by linarith)]
        exact hm _ _ (by rw [abs_of_nonneg (by positivity)]; linarith) (by rw [abs_of_nonneg hx]; exact hxc) k1'
      have hi : M x ≤ (k + 1) * M (c / N) := by
        by_cases hkN : ((k:ℝ) + 1) * (c / N) ≤ c
        · have := hmul (k+1) (c / N) hd (by push_cast; exact hkN)
          push_cast at this
          rw [← this]
          exact hm _ _ (by rw [abs_of_nonneg hx]; exact hxc) (by rw [abs_of_nonneg (by positivity)]; exact hkN) k2'
        · have : (N:ℝ) ≤ k + 1 := by
            by_contra hcon
            push Not at hcon hkN
            have : ((k:ℝ) + 1) * (c / N) ≤ N * (c / N) := by gcongr
            have e : (N:ℝ) * (c / N) = c := by field_simp
            linarith
          have h5 : M x ≤ M c := hm _ _ (by rw [abs_of_nonneg hx]; exact hxc) (by rw [abs_of_pos hc]) hxc
          rw [hMN] at h5
          nlinarith
      have e1 : x / c * M c = (x * N / c) * M (c / N) := by rw [hMN]; ring
      have e2 : M c / N = M (c / N) := by rw [hMN]; field_simp
      rw [e1, e2, abs_le]
      constructor <;> nlinarith
    by_contra hne
    have hp : 0 < |M x - x / c * M c| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (M c / |M x - x / c * M c|)
    have hN0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have := key N (by exact_mod_cast hN0)
    rw [div_lt_iff₀ hp] at hN
    rw [le_div_iff₀ hN0] at this
    linarith
  intro x hx
  rcases le_total 0 x with h | h
  · exact hpos x h (by rwa [abs_of_nonneg h] at hx)
  · have hx' : |-x| ≤ c := by rwa [abs_neg]
    have h1 := ha x (-x) hx hx' (by simpa using hc.le)
    rw [add_neg_cancel, h0, hpos (-x) (by linarith) (by rwa [abs_of_nonneg (by linarith)] at hx')] at h1
    linear_combination -h1

theorem lin_of_leftLim (f : ℝ → ℝ) (mf : Monotone f) (A m c : ℝ) (hc : 0 < c) (hm : 0 ≤ m)
    (hf : ∀ x, |x| < c → Function.leftLim f x = A + m * x) (h0 : f 0 = 0) :
    A = 0 ∧ ∀ x, |x| < c → f x = m * x := by
  have key : ∀ x, |x| < c → f x = A + m * x := by
    intro x hx
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      have hx2 := abs_lt.mp hx
      have hmin : 0 < min ((c - x) / 2) (ε / (m + 1)) := lt_min (by linarith) (by positivity)
      set d := min ((c - x) / 2) (ε / (m + 1)) with hd
      have d1 : d ≤ (c - x) / 2 := min_le_left _ _
      have d2 : d ≤ ε / (m + 1) := min_le_right _ _
      have h1 : f x ≤ Function.leftLim f (x + d) := mf.le_leftLim (by linarith)
      rw [hf (x + d) (by rw [abs_lt]; constructor <;> linarith)] at h1
      rw [le_div_iff₀ (by linarith)] at d2
      nlinarith
    · rw [← hf x hx]; exact mf.leftLim_le le_rfl
  have hA : A = 0 := by
    have := key 0 (by simpa using hc)
    rw [h0] at this; linarith
  exact ⟨hA, fun x hx => by rw [key x hx, hA, zero_add]⟩

theorem tendsto_left_shift (f : ℝ → ℝ) (mf : Monotone f) (x k : ℝ) (hk : 0 < k) :
    Filter.Tendsto (fun ε => f (x - k * ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Function.leftLim f x)) := by
  refine (mf.tendsto_leftLim x).comp ?_
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Filter.Tendsto (fun ε : ℝ => x - k * ε) (nhds 0) (nhds (x - k * 0)) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [mul_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have : 0 < k * ε := mul_pos hk hε
    simp only [Set.mem_Iio]; linarith

theorem tri_lin (α β a' b' : ℝ) (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) (ha' : 0 < a')
    (hb' : 0 < b') (F G K : ℝ → ℝ) (mF : Monotone F) (mG : Monotone G) (mK : Monotone K)
    (up : ∀ u w h, |u| ≤ 1 → |w| ≤ 1 → |h| < 1 → h < α*u+β*w → K h ≤ a'*F u + b'*G w)
    (dn : ∀ u w h, |u| ≤ 1 → |w| ≤ 1 → |h| < 1 → α*u+β*w < h → a'*F u + b'*G w ≤ K h)
    (zF : F 0 = 0) (zG : G 0 = 0) (zK : K 0 = 0)
    (nz : F 1 ≠ 0 ∨ F (-1) ≠ 0 ∨ G 1 ≠ 0 ∨ G (-1) ≠ 0) :
    ∃ m0 m3 c, 0 < c ∧ 0 < m0 ∧ 0 < m3 ∧ (∀ u, |u| < c → F u = m0*u) ∧
      (∀ u, |u| < c → G u = m3*u) ∧ a'*m0*β = b'*m3*α := by
  have hcv : ∀ u w, |u| < 1 → |w| < 1 → |α*u+β*w| < 1 := by
    intro u w hu hw
    rw [abs_lt] at *
    constructor <;> nlinarith
  have eq : ∀ u w, |u| < 1 → |w| < 1 → Function.leftLim K (α*u+β*w) =
      a' * Function.leftLim F u + b' * Function.leftLim G w := by
    intro u w hu hw
    have hh := hcv u w hu hw
    have tF := tendsto_left_shift F mF u 1 one_pos
    have tG := tendsto_left_shift G mG w 1 one_pos
    have tFG := (tF.const_mul a').add (tG.const_mul b')
    have tK1 := tendsto_left_shift K mK (α*u+β*w) 2 two_pos
    have tK2 := tendsto_left_shift K mK (α*u+β*w) (1/2) (by norm_num)
    have ev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε ∧ |u - 1*ε| ≤ 1 ∧ |w - 1*ε| ≤ 1 ∧
        |α*u+β*w - 2*ε| < 1 ∧ |α*u+β*w - 1/2*ε| < 1 := by
      have hm : 0 < min (1 - |u|) (min (1 - |w|) ((1 - |α*u+β*w|)/2)) :=
        lt_min (by linarith) (lt_min (by linarith) (by linarith))
      filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
      obtain ⟨e0, e1⟩ := hε
      rw [lt_min_iff, lt_min_iff] at e1
      obtain ⟨e1, e2, e3⟩ := e1
      have a1 := neg_abs_le u
      have a2 := le_abs_self u
      have a3 := neg_abs_le w
      have a4 := le_abs_self w
      have a5 := neg_abs_le (α*u+β*w)
      have a6 := le_abs_self (α*u+β*w)
      refine ⟨e0, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hs : ∀ ε, α*(u-1*ε)+β*(w-1*ε) = α*u+β*w - ε := by
      intro ε; linear_combination (-ε) * hab
    apply le_antisymm
    · refine le_of_tendsto_of_tendsto tK1 tFG ?_
      filter_upwards [ev] with ε hε
      exact up _ _ _ hε.2.1 hε.2.2.1 hε.2.2.2.1 (by rw [hs]; linarith [hε.1])
    · refine le_of_tendsto_of_tendsto tFG tK2 ?_
      filter_upwards [ev] with ε hε
      exact dn _ _ _ hε.2.1 hε.2.2.1 hε.2.2.2.2 (by rw [hs]; linarith [hε.1])
  set LK := Function.leftLim K with hLK
  set LF := Function.leftLim F with hLF
  set LG := Function.leftLim G with hLG
  have e00 := eq 0 0 (by simp) (by simp)
  simp only [mul_zero, add_zero] at e00
  set M : ℝ → ℝ := fun x => LK x - LK 0 with hM
  have eF : ∀ u, |u| < 1 → a' * (LF u - LF 0) = M (α*u) := by
    intro u hu
    have := eq u 0 hu (by simp)
    simp only [mul_zero, add_zero] at this
    simp only [hM]; rw [this, e00]; ring
  have eG : ∀ u, |u| < 1 → b' * (LG u - LG 0) = M (β*u) := by
    intro u hu
    have := eq 0 u (by simp) hu
    simp only [mul_zero, zero_add] at this
    simp only [hM]; rw [this, e00]; ring
  have madd : ∀ x y, |x| < α → |y| < β → M (x + y) = M x + M y := by
    intro x y hx hy
    have hx' : |x/α| < 1 := by rw [abs_div, abs_of_pos hα, div_lt_one hα]; exact hx
    have hy' : |y/β| < 1 := by rw [abs_div, abs_of_pos hβ, div_lt_one hβ]; exact hy
    have e1 := eq _ _ hx' hy'
    have e2 := eF _ hx'
    have e3 := eG _ hy'
    rw [mul_div_cancel₀ _ hα.ne'] at e1 e2
    rw [mul_div_cancel₀ _ hβ.ne'] at e1 e3
    rw [← e2, ← e3]
    simp only [hM]; rw [e1, e00]; ring
  set c0 := min α β / 2 with hc0
  have c0pos : 0 < c0 := by have := lt_min hα hβ; positivity
  have c0a : c0 < α := by have := min_le_left α β; have := lt_min hα hβ; linarith
  have c0b : c0 < β := by have := min_le_right α β; have := lt_min hα hβ; linarith
  have mLK : Monotone LK := fun x y h => by
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (mK.leftLim_le le_rfl).trans (mK.le_leftLim h)
  have mlin := add_mono_lin M c0 c0pos (fun x y _ _ h => by simp only [hM]; linarith [mLK h])
    (fun x y hx hy _ => madd x y (by linarith) (by linarith))
  have hMc0 : 0 ≤ M c0 := by simp only [hM]; linarith [mLK c0pos.le]
  set m := M c0 / c0 with hm
  have hm0 : 0 ≤ m := by positivity
  have mlin' : ∀ x, |x| ≤ c0 → M x = m * x := fun x hx => by rw [mlin x hx, hm]; ring
  have sF := lin_of_leftLim F mF (LF 0) (m*α/a') c0 c0pos (by positivity) (by
    intro x hx
    have h1 : |x| < 1 := by linarith
    have h2 := eF x h1
    rw [mlin' (α*x) (by rw [abs_mul, abs_of_pos hα]; nlinarith [abs_nonneg x])] at h2
    show LF x = _
    field_simp
    linarith) zF
  have sG := lin_of_leftLim G mG (LG 0) (m*β/b') c0 c0pos (by positivity) (by
    intro x hx
    have h1 : |x| < 1 := by linarith
    have h2 := eG x h1
    rw [mlin' (β*x) (by rw [abs_mul, abs_of_pos hβ]; nlinarith [abs_nonneg x])] at h2
    show LG x = _
    field_simp
    linarith) zG
  have hmpos : 0 < m := by
    by_contra hcon
    have hm00 : m = 0 := le_antisymm (not_lt.mp hcon) hm0
    have tel : ∀ r, 0 < r → (∀ x y, |x| < r → |y| ≤ c0 → M (x + y) = M x + M y) →
        ∀ x, |x| < r → M x = 0 := by
      intro r hr hadd x hx
      have h1 : ∀ n : ℕ, ∀ y, |y| ≤ c0 → |n * y| < r → M (n * y) = 0 := by
        intro n y hy
        induction n with
        | zero => intro _; simp [hM]
        | succ n ih =>
          intro h
          push_cast at h ⊢
          have h2 : |(n:ℝ) * y| < r := by
            refine lt_of_le_of_lt ?_ h
            rw [abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg y)
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith
          rw [add_mul, one_mul, hadd _ _ h2 hy, ih h2, mlin' y hy, hm00]; ring
      obtain ⟨n, hn⟩ := exists_nat_gt (|x| / c0)
      have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
      have e : (n:ℝ) * (x / n) = x := by field_simp
      have := h1 n (x / n) (by
        rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
        rw [div_lt_iff₀ c0pos] at hn; linarith) (by rw [e]; exact hx)
      rwa [e] at this
    have tA := tel α hα (fun x y hx hy => madd x y hx (by linarith))
    have tB := tel β hβ (fun x y hx hy => by
      rw [add_comm x y, madd y x (by linarith) hx, add_comm])
    have F0 : ∀ u, |u| < 1 → F u = 0 := by
      have := (lin_of_leftLim F mF (LF 0) 0 1 one_pos le_rfl (by
        intro x hx
        have h2 := eF x hx
        rw [tA (α*x) (by rw [abs_mul, abs_of_pos hα]; nlinarith)] at h2
        have := (mul_eq_zero.mp h2).resolve_left ha'.ne'
        show LF x = _; linarith) zF).2
      intro u hu; rw [this u hu, zero_mul]
    have G0 : ∀ u, |u| < 1 → G u = 0 := by
      have := (lin_of_leftLim G mG (LG 0) 0 1 one_pos le_rfl (by
        intro x hx
        have h2 := eG x hx
        rw [tB (β*x) (by rw [abs_mul, abs_of_pos hβ]; nlinarith)] at h2
        have := (mul_eq_zero.mp h2).resolve_left hb'.ne'
        show LG x = _; linarith) zG).2
      intro u hu; rw [this u hu, zero_mul]
    have K0 : ∀ u, |u| < 1 → K u = 0 := by
      have := (lin_of_leftLim K mK (LK 0) 0 1 one_pos le_rfl (by
        intro x hx
        have h2 := madd (α*x) (β*x) (by rw [abs_mul, abs_of_pos hα]; nlinarith)
          (by rw [abs_mul, abs_of_pos hβ]; nlinarith)
        rw [tA (α*x) (by rw [abs_mul, abs_of_pos hα]; nlinarith),
          tB (β*x) (by rw [abs_mul, abs_of_pos hβ]; nlinarith), ← add_mul, hab, one_mul] at h2
        simp only [hM] at h2
        show LK x = _; linarith) zK).2
      intro u hu; rw [this u hu, zero_mul]
    have g1 : |(1:ℝ)/2| < 1 := by rw [abs_lt]; constructor <;> norm_num
    have g2 : |-(1:ℝ)/2| < 1 := by rw [abs_lt]; constructor <;> norm_num
    have g3 : |(1:ℝ)| ≤ 1 := by simp
    have g4 : |(-1:ℝ)| ≤ 1 := by simp
    have f1 : F 1 = 0 := by
      apply le_antisymm
      · have hh : |(α - β/2 + 1)/2| < 1 := by rw [abs_lt]; constructor <;> linarith
        have := dn 1 (-1/2) ((α - β/2 + 1)/2) g3 g2.le hh (by linarith)
        rw [K0 _ hh, G0 _ g2] at this
        nlinarith
      · rw [← zF]; exact mF zero_le_one
    have f2 : F (-1) = 0 := by
      apply le_antisymm
      · rw [← zF]; exact mF (by norm_num)
      · have hh : |(-α + β/2 - 1)/2| < 1 := by rw [abs_lt]; constructor <;> linarith
        have := up (-1) (1/2) ((-α + β/2 - 1)/2) g4 g1.le hh (by linarith)
        rw [K0 _ hh, G0 _ g1] at this
        nlinarith
    have f3 : G 1 = 0 := by
      apply le_antisymm
      · have hh : |(β - α/2 + 1)/2| < 1 := by rw [abs_lt]; constructor <;> linarith
        have := dn (-1/2) 1 ((β - α/2 + 1)/2) g2.le g3 hh (by linarith)
        rw [K0 _ hh, F0 _ g2] at this
        nlinarith
      · rw [← zG]; exact mG zero_le_one
    have f4 : G (-1) = 0 := by
      apply le_antisymm
      · rw [← zG]; exact mG (by norm_num)
      · have hh : |(-β + α/2 - 1)/2| < 1 := by rw [abs_lt]; constructor <;> linarith
        have := up (1/2) (-1) ((-β + α/2 - 1)/2) g1.le g4 hh (by linarith)
        rw [K0 _ hh, F0 _ g1] at this
        nlinarith
    rcases nz with h | h | h | h
    · exact h f1
    · exact h f2
    · exact h f3
    · exact h f4
  refine ⟨m*α/a', m*β/b', c0, c0pos, by positivity, by positivity, sF.2, sG.2, ?_⟩
  field_simp

theorem slope_vol (a x : Point) (hne : a ≠ x) (δ : ℝ) (hδ : 0 < δ) :
    MeasureTheory.volume {s : ℝ | s ∈ Set.Icc (-1:ℝ) 1 ∧ |(x 1 - a 1) - s * (x 0 - a 0)| < δ}
      ≤ ENNReal.ofReal (4 * δ / dist a x) := by
  have hd : 0 < dist a x := dist_pos.mpr hne
  have h0 : |x 0 - a 0| ≤ dist a x := by
    have := dist_le_pi_dist a x 0
    rwa [Real.dist_eq, abs_sub_comm] at this
  have h1 : |x 1 - a 1| ≤ dist a x := by
    have := dist_le_pi_dist a x 1
    rwa [Real.dist_eq, abs_sub_comm] at this
  have hmax : dist a x ≤ max |x 0 - a 0| |x 1 - a 1| := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, abs_sub_comm]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  by_cases hc : dist a x ≤ 2 * |x 0 - a 0|
  · have hp : 0 < |x 0 - a 0| := by linarith
    have hne0 : x 0 - a 0 ≠ 0 := abs_pos.mp hp
    have hsub : {s : ℝ | s ∈ Set.Icc (-1:ℝ) 1 ∧ |(x 1 - a 1) - s * (x 0 - a 0)| < δ} ⊆
        Metric.ball ((x 1 - a 1) / (x 0 - a 0)) (δ / |x 0 - a 0|) := by
      rintro s ⟨-, hs⟩
      rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hp, ← abs_mul]
      have : (s - (x 1 - a 1) / (x 0 - a 0)) * (x 0 - a 0) = -((x 1 - a 1) - s * (x 0 - a 0)) := by
        field_simp; ring
      rw [this, abs_neg]; exact hs
    refine (MeasureTheory.measure_mono hsub).trans ?_
    rw [Real.volume_ball]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, div_le_div_iff₀ hp hd]
    nlinarith
  · push Not at hc
    have h1' : dist a x = |x 1 - a 1| := by
      rcases le_max_iff.mp hmax with h | h
      · linarith [abs_nonneg (x 0 - a 0)]
      · exact le_antisymm h h1
    by_cases hb : 2 * δ ≤ dist a x
    · have : {s : ℝ | s ∈ Set.Icc (-1:ℝ) 1 ∧ |(x 1 - a 1) - s * (x 0 - a 0)| < δ} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hs
        have e1 : |s * (x 0 - a 0)| ≤ |x 0 - a 0| := by
          rw [abs_mul]
          have : |s| ≤ 1 := abs_le.mpr hs
          nlinarith [abs_nonneg (x 0 - a 0)]
        have := abs_sub_abs_le_abs_sub (x 1 - a 1) (s * (x 0 - a 0))
        linarith
      rw [this]; simp
    · push Not at hb
      refine (MeasureTheory.measure_mono (fun s hs => hs.1)).trans ?_
      rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hd]; linarith

open MeasureTheory in
theorem strip_meas (a : Point) (δ : ℝ) : MeasurableSet
    {q : ℝ × Point | |(q.2 1 - a 1) - q.1 * (q.2 0 - a 0)| < δ} := by
  have m : ∀ i : Fin 2, Measurable (fun q : ℝ × Point => q.2 i) :=
    fun i => (measurable_pi_apply i).comp measurable_snd
  have h : Measurable (fun q : ℝ × Point => (q.2 1 - a 1) - q.1 * (q.2 0 - a 0)) :=
    ((m 1).sub_const _).sub (measurable_fst.mul ((m 0).sub_const _))
  exact measurableSet_lt (continuous_abs.measurable.comp h) measurable_const

open MeasureTheory in
theorem energy_fibre (σ : Measure Point) [IsFiniteMeasure σ] (a : Point) (hna : σ {a} = 0)
    (δ : ℝ) (B : Set Point)
    (sv : ∀ x : Point, a ≠ x →
      volume {s : ℝ | s ∈ Set.Icc (-1:ℝ) 1 ∧ |(x 1 - a 1) - s * (x 0 - a 0)| < δ}
      ≤ ENNReal.ofReal (4 * δ / dist a x)) :
    ∫⁻ s in Set.Icc (-1:ℝ) 1, σ (B ∩ {x | |(x 1 - a 1) - s * (x 0 - a 0)| < δ})
      ≤ ∫⁻ x in B, ENNReal.ofReal (4 * δ / dist a x) ∂σ := by
  have mT := strip_meas a δ
  set T : Set (ℝ × Point) := {q | |(q.2 1 - a 1) - q.1 * (q.2 0 - a 0)| < δ} with hT
  have e1 : ∀ s : ℝ, σ (B ∩ {x | |(x 1 - a 1) - s * (x 0 - a 0)| < δ}) =
      (σ.restrict B) (Prod.mk s ⁻¹' T) := by
    intro s
    rw [Measure.restrict_apply (measurable_prodMk_left mT), Set.inter_comm]
    rfl
  simp_rw [e1]
  rw [← Measure.prod_apply mT, Measure.prod_apply_symm mT]
  have hne : ∀ᵐ x ∂(σ.restrict B), x ∉ ({a} : Set Point) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hna)
  refine lintegral_mono_ae ?_
  filter_upwards [hne] with x hx
  rw [Measure.restrict_apply (measurable_prodMk_right mT)]
  refine (measure_mono ?_).trans (sv x (fun h => hx (by rw [h]; exact Set.mem_singleton x)))
  intro s hs
  exact ⟨hs.2, hs.1⟩

open MeasureTheory in
theorem ac_of_rnDeriv_ne_zero (m v : Measure ℝ) [IsFiniteMeasure m]
    (h : ∀ᵐ t ∂m, v.rnDeriv m t ≠ 0) : m ≪ v := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hv => ?_
  have h1 : ∫⁻ t in N, v.rnDeriv m t ∂m = 0 :=
    le_antisymm ((Measure.setLIntegral_rnDeriv_le N).trans hv.le) bot_le
  rw [lintegral_eq_zero_iff (Measure.measurable_rnDeriv v m)] at h1
  have h2 : ∀ᵐ t ∂(m.restrict N), False := by
    filter_upwards [h1, ae_restrict_of_ae h] with t h3 h4
    exact h4 h3
  rw [ae_iff] at h2
  simpa using h2

theorem pencil_of_sign (p q r s h0 h1 w0 w1 : ℝ) (hd : p*s - q*r ≠ 0)
    (hh : h0 ≠ 0 ∨ h1 ≠ 0) (hw : w0 ≠ 0 ∨ w1 ≠ 0)
    (H : ∀ e0 e1 : ℝ, 0 ≤ ((p*e0+q*e1)*w1 - (r*e0+s*e1)*w0) * (e0*h1 - e1*h0)) :
    ∃ c : ℝ, c ≠ 0 ∧ w0 = c*(p*h0+q*h1) ∧ w1 = c*(r*h0+s*h1) := by
  have hN : 0 < h0*h0 + h1*h1 := by
    rcases hh with h | h
    · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg h1]
    · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg h0]
  obtain ⟨P, hP⟩ : ∃ P, P = (p*h0+q*h1)*w1 - (r*h0+s*h1)*w0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (-p*h1+q*h0)*w1 - (-r*h1+s*h0)*w0 := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N, N = h0*h0+h1*h1 := ⟨_, rfl⟩
  rw [← hN'] at hN
  have key : ∀ t : ℝ, 0 ≤ -(t * N * (P + t*Q)) := by
    intro t
    have e := H (h0 - t*h1) (h1 + t*h0)
    have e2 : ((p*(h0 - t*h1)+q*(h1 + t*h0))*w1 - (r*(h0 - t*h1)+s*(h1 + t*h0))*w0) *
        ((h0 - t*h1)*h1 - (h1 + t*h0)*h0) = -(t * N * (P + t*Q)) := by
      rw [hP, hQ, hN']; ring
    rwa [e2] at e
  have hP0 : P = 0 := by
    by_contra hne
    have hk : 0 < 1 / (2*(Q^2+1)) := by positivity
    obtain ⟨k, hk'⟩ : ∃ k, k = 1 / (2*(Q^2+1)) := ⟨_, rfl⟩
    rw [← hk'] at hk
    have k1 : k * (2*(Q^2+1)) = 1 := by rw [hk']; field_simp
    have k2 : 0 < 1 + k*Q := by nlinarith [sq_nonneg (Q+1), mul_nonneg hk.le (sq_nonneg (Q+1))]
    have k3 := key (k*P)
    have k4 : -(k*P * N * (P + k*P*Q)) = -(k * N * (P*P) * (1 + k*Q)) := by ring
    rw [k4] at k3
    have : 0 < k * N * (P*P) * (1 + k*Q) :=
      mul_pos (mul_pos (mul_pos hk hN) (mul_self_pos.mpr hne)) k2
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = p*h0+q*h1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = r*h0+s*h1 := ⟨_, rfl⟩
  rw [← hu, ← hv] at hP ⊢
  have hcross : u*w1 = v*w0 := by linarith
  by_cases hu0 : u = 0
  · have hv0 : v ≠ 0 := by
      intro hv0
      have a1 : (p*s-q*r)*h0 = 0 := by linear_combination s*hu0 - q*hv0 - s*hu + q*hv
      have a2 : (p*s-q*r)*h1 = 0 := by linear_combination p*hv0 - r*hu0 - p*hv + r*hu
      rcases hh with h | h
      · exact h ((mul_eq_zero.mp a1).resolve_left hd)
      · exact h ((mul_eq_zero.mp a2).resolve_left hd)
    have hw0 : w0 = 0 := by
      rw [hu0, zero_mul] at hcross
      exact (mul_eq_zero.mp hcross.symm).resolve_left hv0
    have hw1 : w1 ≠ 0 := hw.resolve_left (fun h => h hw0)
    exact ⟨w1/v, div_ne_zero hw1 hv0, by rw [hw0, hu0, mul_zero], by field_simp⟩
  · have hw0 : w0 ≠ 0 := by
      intro hw0
      rw [hw0, mul_zero] at hcross
      exact hw.elim (fun h => h hw0) (fun h => h ((mul_eq_zero.mp hcross).resolve_left hu0))
    refine ⟨w0/u, div_ne_zero hw0 hu0, by field_simp, ?_⟩
    field_simp; linarith

theorem covec_zero (c0 c1 c2 : ℝ) (u v w : Point)
    (hD : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) ≠ 0)
    (hu : c0 * u 0 + c1 * u 1 + c2 = 0) (hv : c0 * v 0 + c1 * v 1 + c2 = 0)
    (hw : c0 * w 0 + c1 * w 1 + c2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have a0 : c0 * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (w 1 - u 1) * (hv - hu) - (v 1 - u 1) * (hw - hu)
  have a1 : c1 * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)
  have b0 := (mul_eq_zero.mp a0).resolve_right hD
  have b1 := (mul_eq_zero.mp a1).resolve_right hD
  refine ⟨b0, b1, ?_⟩
  rw [b0, b1] at hu; linarith

theorem shared_image_false (w0 w1 w2 : ℝ) (hw : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0)
    (a a' : Point) (haa : a ≠ a') (m : Fin 3 → Point)
    (hD : (m 1 0 - m 0 0) * (m 2 1 - m 0 1) - (m 1 1 - m 0 1) * (m 2 0 - m 0 0) ≠ 0)
    (h : ∀ i, w0 * (a 1 - m i 1) - w1 * (a 0 - m i 0) + w2 * (a 0 * m i 1 - a 1 * m i 0) = 0)
    (h' : ∀ i, w0 * (a' 1 - m i 1) - w1 * (a' 0 - m i 0) + w2 * (a' 0 * m i 1 - a' 1 * m i 0) = 0) :
    False := by
  have key : ∀ b : Point,
      (∀ i, w0 * (b 1 - m i 1) - w1 * (b 0 - m i 0) + w2 * (b 0 * m i 1 - b 1 * m i 0) = 0) →
      w1 = w2 * b 1 ∧ w0 = w2 * b 0 := by
    intro b hb
    obtain ⟨c0, c1, -⟩ := covec_zero (w1 - w2 * b 1) (-w0 + w2 * b 0) (w0 * b 1 - w1 * b 0)
      (m 0) (m 1) (m 2) hD (by linear_combination hb 0) (by linear_combination hb 1)
      (by linear_combination hb 2)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p1, p0⟩ := key a h
  obtain ⟨q1, q0⟩ := key a' h'
  have hw2 : w2 ≠ 0 := by
    intro h2
    rw [h2, zero_mul] at p1 p0
    rcases hw with h | h | h
    · exact h p0
    · exact h p1
    · exact h h2
  apply haa
  funext i
  fin_cases i
  · exact mul_left_cancel₀ hw2 (p0.symm.trans q0)
  · exact mul_left_cancel₀ hw2 (p1.symm.trans q1)

theorem cross_of_slopes (m0 m3 p0 p1 p2 p3 q0 q1 q2 q3 : ℝ) (h0 : 0 < m0) (h3 : 0 < m3)
    (e1 : (q3-q1)*m0*(p1-p0) = (q1-q0)*m3*(p3-p1))
    (e2 : (q3-q2)*m0*(p2-p0) = (q2-q0)*m3*(p3-p2)) :
    (q3-q1)*(p1-p0)*((q2-q0)*(p3-p2)) = (q1-q0)*(p3-p1)*((q3-q2)*(p2-p0)) := by
  have h : m0 * m3 ≠ 0 := (mul_pos h0 h3).ne'
  apply mul_left_cancel₀ h
  linear_combination ((q2-q0)*m3*(p3-p2)) * e1 - ((q1-q0)*m3*(p3-p1)) * e2

theorem pencil_proj (K : Set Point) (f : Point → Point) (x0 x1 x2 : Point)
    (h0K : x0 ∈ K) (h1K : x1 ∈ K) (h2K : x2 ∈ K) (hD : Dt x0 x1 x2 ≠ 0)
    (p q r s p' q' r' s' : ℝ) (hd : p*s - q*r ≠ 0) (hd' : p'*s' - q'*r' ≠ 0)
    (H0 : ∀ x ∈ K, x ≠ x0 → ∃ c : ℝ, c ≠ 0 ∧
      f x 0 - f x0 0 = c * (p * (x 0 - x0 0) + q * (x 1 - x0 1)) ∧
      f x 1 - f x0 1 = c * (r * (x 0 - x0 0) + s * (x 1 - x0 1)))
    (H1 : ∀ x ∈ K, x ≠ x1 → ∃ c : ℝ, c ≠ 0 ∧
      f x 0 - f x1 0 = c * (p' * (x 0 - x1 0) + q' * (x 1 - x1 1)) ∧
      f x 1 - f x1 1 = c * (r' * (x 0 - x1 0) + s' * (x 1 - x1 1))) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.det ≠ 0 ∧ ∀ x ∈ K, Dt x0 x1 x ≠ 0 →
      ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (liftPoint x) = c • liftPoint (f x) := by
  have n10 : x1 ≠ x0 := by rintro rfl; exact hD (by simp [Dt])
  have n20 : x2 ≠ x0 := by rintro rfl; exact hD (by simp only [Dt]; ring)
  have n21 : x2 ≠ x1 := by rintro rfl; exact hD (by simp only [Dt]; ring)
  obtain ⟨c1, hc1, a1, b1⟩ := H0 x1 h1K n10
  obtain ⟨c2, hc2, a2, b2⟩ := H0 x2 h2K n20
  obtain ⟨e0, he0, a3, b3⟩ := H1 x0 h0K n10.symm
  obtain ⟨e2, he2, a4, b4⟩ := H1 x2 h2K n21
  have hD' : Dt (f x0) (f x1) (f x2) = c1 * c2 * (p*s - q*r) * Dt x0 x1 x2 := by
    simp only [Dt]; rw [a1, b1, a2, b2]; ring
  have hD'0 : Dt (f x0) (f x1) (f x2) ≠ 0 := by
    rw [hD']; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) hd) hD
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![liftPoint x0 i, liftPoint x1 i, liftPoint x2 i] j with hA
  set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    ![(e2/e0) * liftPoint (f x0) i, (c2/c1) * liftPoint (f x1) i, liftPoint (f x2) i] j with hB
  have dA : A.det = Dt x0 x1 x2 := by
    rw [Matrix.det_fin_three]; simp [hA, liftPoint, Dt]; ring
  have dB : B.det = (e2/e0) * (c2/c1) * Dt (f x0) (f x1) (f x2) := by
    rw [Matrix.det_fin_three]; simp [hB, liftPoint, Dt]; ring
  have dBne : B.det ≠ 0 := by
    rw [dB]; exact mul_ne_zero (mul_ne_zero (div_ne_zero he2 he0) (div_ne_zero hc2 hc1)) hD'0
  have dAne : A.det ≠ 0 := by rw [dA]; exact hD
  refine ⟨B * A.adjugate, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero dBne (pow_ne_zero _ dAne)
  intro x hx hxD
  have nx0 : x ≠ x0 := by rintro rfl; exact hxD (by simp only [Dt]; ring)
  have nx1 : x ≠ x1 := by rintro rfl; exact hxD (by simp only [Dt]; ring)
  obtain ⟨c, hc, a5, b5⟩ := H0 x hx nx0
  obtain ⟨e, he, a6, b6⟩ := H1 x hx nx1
  have g1 : Dt (f x0) (f x1) (f x) = c1 * c * (p*s-q*r) * Dt x0 x1 x := by
    simp only [Dt]; rw [a1, b1, a5, b5]; ring
  have g2 : Dt (f x0) (f x) (f x2) = c * c2 * (p*s-q*r) * Dt x0 x x2 := by
    simp only [Dt]; rw [a5, b5, a2, b2]; ring
  have g3 : Dt (f x) (f x1) (f x2) = e * e2 * (p'*s'-q'*r') * Dt x x1 x2 := by
    have : Dt (f x) (f x1) (f x2) = (f x2 0 - f x1 0) * (f x 1 - f x1 1) - (f x2 1 - f x1 1) * (f x 0 - f x1 0) := by
      simp only [Dt]; ring
    rw [this, a6, b6, a4, b4]; simp only [Dt]; ring
  have g4 : Dt (f x0) (f x1) (f x) = e0 * e * (p'*s'-q'*r') * Dt x0 x1 x := by
    have : Dt (f x0) (f x1) (f x) = (f x 0 - f x1 0) * (f x0 1 - f x1 1) - (f x 1 - f x1 1) * (f x0 0 - f x1 0) := by
      simp only [Dt]; ring
    rw [this, a6, b6, a3, b3]; simp only [Dt]; ring
  have hgne : Dt (f x0) (f x1) (f x) ≠ 0 := by
    rw [g1]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc) hd) hxD
  -- scaled relations
  set k := Dt x0 x1 x / Dt (f x0) (f x1) (f x) with hk
  have k1 : (c2/c1) * Dt x0 x x2 = k * Dt (f x0) (f x) (f x2) := by
    rw [hk, g2, g1]; field_simp
  have k2 : (e2/e0) * Dt x x1 x2 = k * Dt (f x) (f x1) (f x2) := by
    rw [hk, g3, g4]; field_simp
  have k3 : Dt x0 x1 x = k * Dt (f x0) (f x1) (f x) := by rw [hk]; field_simp
  have adj : A.adjugate.mulVec (liftPoint x) = ![Dt x x1 x2, Dt x0 x x2, Dt x0 x1 x] := by
    have : A.mulVec ![Dt x x1 x2, Dt x0 x x2, Dt x0 x1 x] = A.det • liftPoint x := by
      rw [dA]; funext i
      fin_cases i <;> simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_three, liftPoint, Dt] <;> ring
    have h2 := congrArg (fun v => A.adjugate.mulVec v) this
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h2
    exact (smul_right_injective _ dAne h2).symm
  refine ⟨k * Dt (f x0) (f x1) (f x2), mul_ne_zero (div_ne_zero hxD hgne) hD'0, ?_⟩
  rw [← Matrix.mulVec_mulVec, adj]
  have ex : ∀ i, B.mulVec ![Dt x x1 x2, Dt x0 x x2, Dt x0 x1 x] i =
      liftPoint (f x0) i * ((e2/e0) * Dt x x1 x2) + liftPoint (f x1) i * ((c2/c1) * Dt x0 x x2)
        + liftPoint (f x2) i * Dt x0 x1 x := by
    intro i
    simp [hB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  funext i
  rw [ex, k1, k2, k3]
  fin_cases i <;> simp [liftPoint, Dt] <;> ring

theorem scalar_of_frame (B : Matrix (Fin 3) (Fin 3) ℝ) (x0 x1 x2 x3 : Point) (t0 t1 t2 t3 : ℝ)
    (h0 : B.mulVec (liftPoint x0) = t0 • liftPoint x0)
    (h1 : B.mulVec (liftPoint x1) = t1 • liftPoint x1)
    (h2 : B.mulVec (liftPoint x2) = t2 • liftPoint x2)
    (h3 : B.mulVec (liftPoint x3) = t3 • liftPoint x3)
    (d : Dt x0 x1 x2 ≠ 0) (d0 : Dt x3 x1 x2 ≠ 0) (d1 : Dt x0 x3 x2 ≠ 0) (d2 : Dt x0 x1 x3 ≠ 0) :
    ∀ v, B.mulVec v = t3 • v := by
  have comp : ∀ (x : Point) (t : ℝ), B.mulVec (liftPoint x) = t • liftPoint x →
      (B 0 0 * x 0 + B 0 1 * x 1 + B 0 2 = t * x 0) ∧
      (B 1 0 * x 0 + B 1 1 * x 1 + B 1 2 = t * x 1) ∧
      (B 2 0 * x 0 + B 2 1 * x 1 + B 2 2 = t) := by
    intro x t h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    rw [mulVec_liftPoint] at e0 e1 e2
    simp [liftPoint] at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  obtain ⟨a0, a1, a2⟩ := comp x0 t0 h0
  obtain ⟨b0, b1, b2⟩ := comp x1 t1 h1
  obtain ⟨c0, c1, c2⟩ := comp x2 t2 h2
  obtain ⟨g0, g1, g2⟩ := comp x3 t3 h3
  have E0 : Dt x3 x1 x2 * (t0 - t3) * x0 0 + Dt x0 x3 x2 * (t1 - t3) * x1 0
      + Dt x0 x1 x3 * (t2 - t3) * x2 0 = 0 := by
    simp only [Dt] at *
    linear_combination ((x1 0 - x0 0) * (x2 1 - x0 1) - (x1 1 - x0 1) * (x2 0 - x0 0)) * g0
      - ((x1 0 - x3 0) * (x2 1 - x3 1) - (x1 1 - x3 1) * (x2 0 - x3 0)) * a0
      - ((x3 0 - x0 0) * (x2 1 - x0 1) - (x3 1 - x0 1) * (x2 0 - x0 0)) * b0
      - ((x1 0 - x0 0) * (x3 1 - x0 1) - (x1 1 - x0 1) * (x3 0 - x0 0)) * c0
  have E1 : Dt x3 x1 x2 * (t0 - t3) * x0 1 + Dt x0 x3 x2 * (t1 - t3) * x1 1
      + Dt x0 x1 x3 * (t2 - t3) * x2 1 = 0 := by
    simp only [Dt] at *
    linear_combination ((x1 0 - x0 0) * (x2 1 - x0 1) - (x1 1 - x0 1) * (x2 0 - x0 0)) * g1
      - ((x1 0 - x3 0) * (x2 1 - x3 1) - (x1 1 - x3 1) * (x2 0 - x3 0)) * a1
      - ((x3 0 - x0 0) * (x2 1 - x0 1) - (x3 1 - x0 1) * (x2 0 - x0 0)) * b1
      - ((x1 0 - x0 0) * (x3 1 - x0 1) - (x1 1 - x0 1) * (x3 0 - x0 0)) * c1
  have E2 : Dt x3 x1 x2 * (t0 - t3) + Dt x0 x3 x2 * (t1 - t3) + Dt x0 x1 x3 * (t2 - t3) = 0 := by
    simp only [Dt] at *
    linear_combination ((x1 0 - x0 0) * (x2 1 - x0 1) - (x1 1 - x0 1) * (x2 0 - x0 0)) * g2
      - ((x1 0 - x3 0) * (x2 1 - x3 1) - (x1 1 - x3 1) * (x2 0 - x3 0)) * a2
      - ((x3 0 - x0 0) * (x2 1 - x0 1) - (x3 1 - x0 1) * (x2 0 - x0 0)) * b2
      - ((x1 0 - x0 0) * (x3 1 - x0 1) - (x1 1 - x0 1) * (x3 0 - x0 0)) * c2
  have hd : (x1 0 - x0 0) * (x2 1 - x0 1) - (x1 1 - x0 1) * (x2 0 - x0 0) ≠ 0 := d
  have z0 : t0 = t3 := by
    have : Dt x0 x1 x2 * (Dt x3 x1 x2 * (t0 - t3)) = 0 := by
      have e : Dt x0 x1 x2 = (x1 1 - x2 1) * x0 0 - (x1 0 - x2 0) * x0 1
        + (x1 0 * x2 1 - x1 1 * x2 0) := by simp only [Dt]; ring
      rw [e]
      linear_combination (x1 1 - x2 1) * E0 - (x1 0 - x2 0) * E1 + (x1 0 * x2 1 - x1 1 * x2 0) * E2
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left d)).resolve_left d0)
  have z1 : t1 = t3 := by
    have : Dt x0 x1 x2 * (Dt x0 x3 x2 * (t1 - t3)) = 0 := by
      have e : Dt x0 x1 x2 = (x2 1 - x0 1) * x1 0 - (x2 0 - x0 0) * x1 1
        + (x2 0 * x0 1 - x2 1 * x0 0) := by simp only [Dt]; ring
      rw [e]
      linear_combination (x2 1 - x0 1) * E0 - (x2 0 - x0 0) * E1 + (x2 0 * x0 1 - x2 1 * x0 0) * E2
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left d)).resolve_left d1)
  have z2 : t2 = t3 := by
    have : Dt x0 x1 x2 * (Dt x0 x1 x3 * (t2 - t3)) = 0 := by
      have e : Dt x0 x1 x2 = (x0 1 - x1 1) * x2 0 - (x0 0 - x1 0) * x2 1
        + (x0 0 * x1 1 - x0 1 * x1 0) := by simp only [Dt]; ring
      rw [e]
      linear_combination (x0 1 - x1 1) * E0 - (x0 0 - x1 0) * E1 + (x0 0 * x1 1 - x0 1 * x1 0) * E2
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left d)).resolve_left d2)
  rw [z0] at a0 a1 a2
  rw [z1] at b0 b1 b2
  rw [z2] at c0 c1 c2
  obtain ⟨r1, r2, r3⟩ := covec_zero (B 0 0 - t3) (B 0 1) (B 0 2) x0 x1 x2 hd
    (by linarith) (by linarith) (by linarith)
  obtain ⟨r4, r5, r6⟩ := covec_zero (B 1 0) (B 1 1 - t3) (B 1 2) x0 x1 x2 hd
    (by linarith) (by linarith) (by linarith)
  obtain ⟨r7, r8, r9⟩ := covec_zero (B 2 0) (B 2 1) (B 2 2 - t3) x0 x1 x2 hd
    (by linarith) (by linarith) (by linarith)
  intro v
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    simp [r2, r3, r4, r6, r7, r8, sub_eq_zero.mp r1, sub_eq_zero.mp r5, sub_eq_zero.mp r9]

theorem extend_of_exists (A M : Matrix (Fin 3) (Fin 3) ℝ) (hA : 0 < A.det) (X Y : ℕ → Point)
    (hchi : ∀ x : ℕ × ℕ × ℕ,
      orientation (X x.1) (X x.2.1) (X x.2.2) = orientation (Y x.1) (Y x.2.1) (Y x.2.2))
    (hXg : GenPos X)
    (hfr : ∀ j < 4, ∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint (X j)) = c • liftPoint (Y j))
    (hMn : ∀ n, ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (liftPoint (X n)) = c • liftPoint (Y n)) :
    ∀ n, ∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint (X n)) = c • liftPoint (Y n) := by
  have hB : ∀ j < 4, ∃ t : ℝ,
      (A.adjugate * M).mulVec (liftPoint (X j)) = t • liftPoint (X j) := by
    intro j hj
    obtain ⟨c, hc, h⟩ := hfr j hj
    obtain ⟨d, -, h'⟩ := hMn j
    have e1 : c • A.adjugate.mulVec (liftPoint (Y j)) = A.det • liftPoint (X j) := by
      rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨d * (c⁻¹ * A.det), ?_⟩
    rw [← Matrix.mulVec_mulVec, h', Matrix.mulVec_smul, mul_smul, mul_smul, ← e1, smul_smul c⁻¹,
      inv_mul_cancel₀ hc.ne', one_smul]
  obtain ⟨t0, h0⟩ := hB 0 (by norm_num)
  obtain ⟨t1, h1⟩ := hB 1 (by norm_num)
  obtain ⟨t2, h2⟩ := hB 2 (by norm_num)
  obtain ⟨τ, h3⟩ := hB 3 (by norm_num)
  have hs := scalar_of_frame (A.adjugate * M) (X 0) (X 1) (X 2) (X 3) t0 t1 t2 τ h0 h1 h2 h3
    (hXg 0 1 2 (by norm_num) (by norm_num) (by norm_num))
    (hXg 3 1 2 (by norm_num) (by norm_num) (by norm_num))
    (hXg 0 3 2 (by norm_num) (by norm_num) (by norm_num))
    (hXg 0 1 3 (by norm_num) (by norm_num) (by norm_num))
  have hAM : ∀ v, A.det • M.mulVec v = τ • A.mulVec v := by
    intro v
    have e := congrArg (fun u => A.mulVec u) (hs v)
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at e
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec] at e
    exact e
  have hτ : τ ≠ 0 := by
    intro h
    obtain ⟨c, hc, hcM⟩ := hMn 0
    have e := hAM (liftPoint (X 0))
    rw [h, zero_smul, hcM] at e
    have e2 := congrFun e 2
    simp [liftPoint] at e2
    rcases e2 with e2 | e2
    · exact hA.ne' e2
    · exact hc e2
  intro n
  by_cases hn : n < 4
  · exact hfr n hn
  obtain ⟨c, hc, hcM⟩ := hMn n
  have he : A.mulVec (liftPoint (X n)) = (τ⁻¹ * (A.det * c)) • liftPoint (Y n) := by
    rw [mul_smul, mul_smul, ← hcM, hAM, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  refine ⟨_, ?_, he⟩
  obtain ⟨c0, hc0, g0⟩ := hfr 0 (by norm_num)
  obtain ⟨c1, hc1, g1⟩ := hfr 1 (by norm_num)
  have hp := vec_chiro_pos A hA X Y hchi hXg 0 1 n (by norm_num) (by omega) (by omega)
  obtain ⟨e, hee⟩ : ∃ e, e = τ⁻¹ * (A.det * c) := ⟨_, rfl⟩
  rw [g0, g1, he, ← hee] at hp
  rw [← hee]
  have hdet : (Matrix.of ![c0 • liftPoint (Y 0), c1 • liftPoint (Y 1), e • liftPoint (Y n)]).det
      = c0 * c1 * e * Dt (Y 0) (Y 1) (Y n) := by
    rw [Matrix.det_fin_three]
    simp [liftPoint, Dt]; ring
  rw [hdet] at hp
  by_contra hcon
  have hcon' : e ≤ 0 := not_lt.mp hcon
  have q1 : 0 ≤ c0 * c1 * (Dt (Y 0) (Y 1) (Y n) * Dt (Y 0) (Y 1) (Y n)) :=
    mul_nonneg (mul_pos hc0 hc1).le (mul_self_nonneg _)
  nlinarith [mul_nonneg q1 (neg_nonneg.mpr hcon')]

def chl (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(2*c.1, 2*c.2), (2*c.1+1, 2*c.2), (2*c.1, 2*c.2+1), (2*c.1+1, 2*c.2+1)}

def par (c : ℤ × ℤ) : ℤ × ℤ := (c.1 / 2, c.2 / 2)

theorem mem_chl (c d : ℤ × ℤ) : d ∈ chl c ↔ par d = c := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  simp only [chl, par, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

noncomputable def mss (Φ : ℕ → ℤ × ℤ → ℝ) : ℕ → ℤ × ℤ → ℝ
  | 0 => Φ 0
  | (k+1) => fun c => mss Φ k (par c) * (Φ (k+1) c / ∑ d ∈ chl (par c), Φ (k+1) d)

theorem mss_bd (Φ : ℕ → ℤ × ℤ → ℝ) (h0 : ∀ k c, 0 ≤ Φ k c)
    (hs : ∀ k c, Φ k c ≤ ∑ d ∈ chl c, Φ (k+1) d) : ∀ k c, 0 ≤ mss Φ k c ∧ mss Φ k c ≤ Φ k c := by
  intro k
  induction k with
  | zero => intro c; exact ⟨h0 0 c, le_refl _⟩
  | succ k ih =>
    intro c
    have h1 := ih (par c)
    have h2 : 0 ≤ ∑ d ∈ chl (par c), Φ (k+1) d := Finset.sum_nonneg fun d _ => h0 _ _
    have h3 := hs k (par c)
    simp only [mss]
    refine ⟨mul_nonneg h1.1 (div_nonneg (h0 _ _) h2), ?_⟩
    rcases h2.eq_or_lt with h | h
    · rw [← h]; simp [h0]
    · rw [mul_div_assoc', div_le_iff₀ h]
      nlinarith [h0 (k+1) c]

theorem mss_sum (Φ : ℕ → ℤ × ℤ → ℝ) (h0 : ∀ k c, 0 ≤ Φ k c)
    (hs : ∀ k c, Φ k c ≤ ∑ d ∈ chl c, Φ (k+1) d) (k : ℕ) (c : ℤ × ℤ) :
    ∑ d ∈ chl c, mss Φ (k+1) d = mss Φ k c := by
  have e : ∀ d ∈ chl c, mss Φ (k+1) d
      = mss Φ k c * (Φ (k+1) d / ∑ d ∈ chl c, Φ (k+1) d) := by
    intro d hd
    rw [mem_chl] at hd
    simp only [mss, hd]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Finset.sum_div]
  have h1 := mss_bd Φ h0 hs k c
  have h3 := hs k c
  rcases (Finset.sum_nonneg fun d (_ : d ∈ chl c) => h0 (k+1) d).eq_or_lt with h | h
  · rw [← h] at h3 ⊢; simp; linarith
  · rw [div_self h.ne', mul_one]

def lev (c : ℤ × ℤ) : ℕ → Finset (ℤ × ℤ)
  | 0 => {c}
  | (k+1) => (lev c k).biUnion chl

theorem lev_sum (g : ℤ × ℤ → ℝ) (P : ℤ × ℤ → Prop) [DecidablePred P] (F : Finset (ℤ × ℤ)) :
    ∑ d ∈ (F.biUnion chl).filter (fun d => P (par d)), g d
      = ∑ e ∈ F.filter P, ∑ d ∈ chl e, g d := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_chl]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨_, ⟨ha, h⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨_, ha, rfl⟩, h⟩
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [mem_chl] at h1 h2
    exact hab (h1.symm.trans h2)

theorem lev_total (Φ : ℕ → ℤ × ℤ → ℝ) (h0 : ∀ k c, 0 ≤ Φ k c)
    (hs : ∀ k c, Φ k c ≤ ∑ d ∈ chl c, Φ (k+1) d) (c0 : ℤ × ℤ) (n : ℕ) :
    ∑ d ∈ lev c0 n, mss Φ n d = Φ 0 c0 := by
  induction n with
  | zero => simp [lev, mss]
  | succ n ih =>
    have := lev_sum (mss Φ (n+1)) (fun _ => True) (lev c0 n)
    simp only [Finset.filter_true] at this
    simp only [lev]
    rw [this, ← ih]
    exact Finset.sum_congr rfl fun e _ => mss_sum Φ h0 hs n e

theorem lev_cell (Φ : ℕ → ℤ × ℤ → ℝ) (h0 : ∀ k c, 0 ≤ Φ k c)
    (hs : ∀ k c, Φ k c ≤ ∑ d ∈ chl c, Φ (k+1) d) (c0 c : ℤ × ℤ) (k j : ℕ) :
    ∑ d ∈ (lev c0 (k+j)).filter (fun d => par^[j] d = c), mss Φ (k+j) d ≤ mss Φ k c := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id, add_zero]
    calc _ ≤ ∑ d ∈ ({c} : Finset (ℤ × ℤ)), mss Φ k d := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd; simp only [Finset.mem_filter] at hd; simp [hd.2]
          · intro d _ _; exact (mss_bd Φ h0 hs k d).1
      _ = _ := by simp
  | succ j ih =>
    refine le_trans (le_of_eq ?_) ih
    simp only [Function.iterate_succ, Function.comp]
    have := lev_sum (mss Φ (k+(j+1))) (fun d => par^[j] d = c) (lev c0 (k+j))
    refine Eq.trans ?_ (this.trans (Finset.sum_congr rfl fun e _ => mss_sum Φ h0 hs (k+j) e))
    rfl

theorem Finset.sum_biUnion_le_sum_sum' {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

noncomputable def qz (k : ℕ) (x : Point) : ℤ × ℤ := (⌊(2:ℝ)^k * x 0⌋, ⌊(2:ℝ)^k * x 1⌋)

theorem floor_half (t : ℝ) (k : ℕ) : ⌊(2:ℝ)^(k+1) * t⌋ / 2 = ⌊(2:ℝ)^k * t⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le ((2:ℝ)^(k+1) * t)
  have h2 := Int.lt_floor_add_one ((2:ℝ)^(k+1) * t)
  generalize ⌊(2:ℝ)^(k+1) * t⌋ = n at *
  rw [pow_succ] at h1 h2
  have h3 : 2 * (n/2) ≤ n := by omega
  have h4 : n ≤ 2 * (n/2) + 1 := by omega
  have h3' : (2:ℝ) * ((n/2 : ℤ):ℝ) ≤ n := by exact_mod_cast h3
  have h4' : (n:ℝ) ≤ 2 * ((n/2 : ℤ):ℝ) + 1 := by exact_mod_cast h4
  constructor <;> nlinarith

theorem par_qz (k : ℕ) (x : Point) : par (qz (k+1) x) = qz k x := by
  simp only [par, qz, floor_half]

theorem par_iter_qz (k j : ℕ) (x : Point) : par^[j] (qz (k+j) x) = qz k x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ, Function.comp, ← add_assoc, par_qz, ih]

theorem cell_diam (k : ℕ) (c : ℤ × ℤ) :
    Metric.ediam {x : Point | qz k x = c} ≤ ENNReal.ofReal ((1/2)^k) := by
  apply Metric.ediam_le
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have p : (0:ℝ) < 2^k := by positivity
  have e : ((1:ℝ)/2)^k * 2^k = 1 := by rw [← mul_pow]; norm_num
  have hxy : qz k x = qz k y := hx.trans hy.symm
  simp only [qz, Prod.mk.injEq] at hxy
  rw [dist_pi_le_iff (by positivity)]
  have g : ∀ a b : ℝ, ⌊(2:ℝ)^k * a⌋ = ⌊(2:ℝ)^k * b⌋ → dist a b ≤ (1/2)^k := by
    intro a b h
    have := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← mul_sub, abs_mul, abs_of_pos p] at this
    rw [Real.dist_eq]
    nlinarith [abs_nonneg (a-b)]
  intro i
  fin_cases i
  · exact g _ _ hxy.1
  · exact g _ _ hxy.2

open MeasureTheory Filter Topology in
theorem content_zero (s : ℝ) (hs : 0 < s) (h0 : (fun E : Set Point => Metric.ediam E ^ s) ∅ = 0)
    (E : Set Point) (h : OuterMeasure.ofFunction (fun E : Set Point => Metric.ediam E ^ s) h0 E = 0) :
    Measure.hausdorffMeasure s E = 0 := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_antisymm (iSup₂_le fun r hr => le_of_forall_pos_le_add fun ε hε => ?_) bot_le
  rw [zero_add]
  have hp : 0 < min ε (r ^ s) := lt_min hε (ENNReal.rpow_pos_of_nonneg hr hs.le)
  rw [OuterMeasure.ofFunction_apply] at h
  rw [← h] at hp
  simp only [iInf_lt_iff] at hp
  obtain ⟨t, ht, hlt⟩ := hp
  refine iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le (fun n => ?_) ?_))
  · have h1 : Metric.ediam (t n) ^ s ≤ r ^ s :=
      (ENNReal.le_tsum n).trans (hlt.le.trans (min_le_right _ _))
    exact (ENNReal.rpow_le_rpow_iff hs).mp h1
  · refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) (hlt.le.trans (min_le_left _ _))
    exact iSup_le fun _ => le_refl _

open MeasureTheory Filter Topology in
theorem frost_data (K : Set Point) (hd : 1 < dimH K) :
    ∃ (Φ : ℕ → ℤ × ℤ → ℝ) (c0 : ℤ × ℤ) (s : ℝ) (z : ℕ → ℤ × ℤ → K), 1 < s ∧ (∀ k c, 0 ≤ Φ k c) ∧
      (∀ k c, Φ k c ≤ ((1/2)^k : ℝ)^s) ∧ (∀ k c, Φ k c ≤ ∑ d ∈ chl c, Φ (k+1) d) ∧ 0 < Φ 0 c0 ∧
      (∀ n d, Φ n d ≠ 0 → qz n (z n d) = d) := by
  classical
  obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  have hs1' : (1:ℝ) < s := by exact_mod_cast hs1
  have hs0 : (0:ℝ) < s := by linarith
  have hH := hausdorffMeasure_of_lt_dimH hs2
  have h0 : (fun E : Set Point => Metric.ediam E ^ (s:ℝ)) ∅ = 0 := by simp [hs0]
  set Φ0 := OuterMeasure.ofFunction (fun E : Set Point => Metric.ediam E ^ (s:ℝ)) h0 with hΦ0
  have small : ∀ k c, Φ0 (K ∩ {x | qz k x = c}) ≤ ENNReal.ofReal (((1/2)^k : ℝ)^(s:ℝ)) := by
    intro k c
    refine (measure_mono Set.inter_subset_right).trans ((OuterMeasure.ofFunction_le _).trans ?_)
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact ENNReal.rpow_le_rpow (cell_diam k c) hs0.le
  have fin : ∀ k c, Φ0 (K ∩ {x | qz k x = c}) ≠ ⊤ := fun k c =>
    ((small k c).trans_lt ENNReal.ofReal_lt_top).ne
  set Φ : ℕ → ℤ × ℤ → ℝ := fun k c => (Φ0 (K ∩ {x | qz k x = c})).toReal with hΦ
  have p0 : ∀ k c, 0 ≤ Φ k c := fun k c => ENNReal.toReal_nonneg
  have pb : ∀ k c, Φ k c ≤ ((1/2)^k : ℝ)^(s:ℝ) := fun k c =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (small k c)
  have ps : ∀ k c, Φ k c ≤ ∑ d ∈ chl c, Φ (k+1) d := by
    intro k c
    simp only [hΦ]
    rw [← ENNReal.toReal_sum (fun d _ => fin _ _)]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun d _ => fin _ _) ?_
    refine le_trans (measure_mono ?_) (measure_biUnion_finset_le _ _)
    rintro x ⟨h1, h2⟩
    simp only [Set.mem_iUnion]
    exact ⟨qz (k+1) x, (mem_chl _ _).mpr ((par_qz k x).trans h2), h1, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, Φ0 (K ∩ {x | qz 0 x = c0}) ≠ 0 := by
    by_contra hc
    push Not at hc
    have : Φ0 K = 0 := by
      refine measure_mono_null (t := ⋃ c, K ∩ {x | qz 0 x = c}) ?_ (measure_iUnion_null hc)
      intro x hx
      exact Set.mem_iUnion.mpr ⟨qz 0 x, hx, rfl⟩
    rw [content_zero s hs0 h0 K this] at hH
    exact ENNReal.zero_ne_top hH
  set M := Φ 0 c0 with hM
  have M0 : 0 < M := ENNReal.toReal_pos hc0 (fin _ _)
  obtain ⟨x0, hx0, -⟩ : (K ∩ {x | qz 0 x = c0}).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc] at hc0
    exact hc0 (measure_empty)
  have hz : ∀ n d, ∃ z : K, Φ n d ≠ 0 → qz n z = d := by
    intro n d
    by_cases h : (K ∩ {x | qz n x = d}).Nonempty
    · obtain ⟨z, h1, h2⟩ := h
      exact ⟨⟨z, h1⟩, fun _ => h2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h
      exact ⟨⟨x0, hx0⟩, fun h3 => absurd (by simp only [hΦ, h, measure_empty]; rfl) h3⟩
  choose z hz using hz
  exact ⟨Φ, c0, s, z, hs1', p0, pb, ps, M0, hz⟩

open MeasureTheory Filter Topology in
theorem frost (K : Set Point) (hK : IsCompact K) (hd : 1 < dimH K) :
    ∃ (σ : Measure Point) (C s : ℝ), IsProbabilityMeasure σ ∧ σ Kᶜ = 0 ∧ 1 < s ∧ 0 ≤ C ∧
      ∀ x (k : ℕ), σ (Metric.ball x ((1/2)^k)) ≤ ENNReal.ofReal (C * ((1/2)^k : ℝ)^s) := by
  classical
  obtain ⟨Φ, c0, s, z, hs1', p0, pb, ps, M0, hz⟩ := frost_data K hd
  obtain ⟨M, hM⟩ : ∃ M, M = Φ 0 c0 := ⟨_, rfl⟩
  rw [← hM] at M0
  have mb := mss_bd Φ p0 ps
  set P : ℕ → Measure K := fun n =>
    ∑ d ∈ lev c0 n, ENNReal.ofReal (mss Φ n d / M) • Measure.dirac (z n d) with hP
  have wn : ∀ n d, 0 ≤ mss Φ n d / M := fun n d => div_nonneg (mb n d).1 M0.le
  have hPp : ∀ n, IsProbabilityMeasure (P n) := by
    intro n
    constructor
    simp only [hP, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => wn n d), ← Finset.sum_div,
      lev_total Φ p0 ps, ← hM, div_self M0.ne', ENNReal.ofReal_one]
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set Q : ℕ → ProbabilityMeasure K := fun n => ⟨P n, hPp n⟩ with hQ
  obtain ⟨L, -, hL⟩ := isCompact_univ.ultrafilter_le_nhds
    ((hyperfilter ℕ : Ultrafilter ℕ).map Q) (by simp)
  have hL' : Tendsto Q (hyperfilter ℕ : Filter ℕ) (𝓝 L) := hL
  have mv : Measurable (Subtype.val : K → Point) := measurable_subtype_coe
  refine ⟨(L : Measure K).map Subtype.val, 9 / M, s, Measure.isProbabilityMeasure_map mv.aemeasurable,
    ?_, hs1', by positivity, ?_⟩
  · rw [Measure.map_apply mv hK.measurableSet.compl]
    simp
  intro x k
  rw [Measure.map_apply mv Metric.isOpen_ball.measurableSet]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL'
    (Metric.isOpen_ball.preimage continuous_subtype_val)).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  have hge : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), k ≤ n :=
    (Nat.hyperfilter_le_atTop) (eventually_ge_atTop k)
  obtain ⟨n, h1, h2⟩ := (hb.and hge).exists
  refine h1.trans ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
  change (P (k+j)) _ ≤ _
  simp only [hP, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  set Nb : Finset (ℤ × ℤ) := (Finset.Icc ((qz k x).1 - 1) ((qz k x).1 + 1)) ×ˢ
    (Finset.Icc ((qz k x).2 - 1) ((qz k x).2 + 1)) with hNb
  have card : Nb.card = 9 := by
    rw [hNb, Finset.card_product, Int.card_Icc, Int.card_Icc,
      show (qz k x).1 + 1 + 1 - ((qz k x).1 - 1) = 3 by ring,
      show (qz k x).2 + 1 + 1 - ((qz k x).2 - 1) = 3 by ring]
    rfl
  have near : ∀ d, mss Φ (k+j) d ≠ 0 → (z (k+j) d : Point) ∈ Metric.ball x ((1/2)^k) →
      par^[j] d ∈ Nb := by
    intro d hd hb
    have h3 : Φ (k+j) d ≠ 0 := fun h => hd (le_antisymm (h ▸ (mb _ d).2) (mb _ d).1)
    have h4 := par_iter_qz k j (z (k+j) d)
    rw [hz _ _ h3] at h4
    rw [h4]
    have p : (0:ℝ) < 2^k := by positivity
    have e : ((1:ℝ)/2)^k * 2^k = 1 := by rw [← mul_pow]; norm_num
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hb
    have g : ∀ a b : ℝ, dist a b < (1/2)^k → ⌊(2:ℝ)^k * b⌋ - 1 ≤ ⌊(2:ℝ)^k * a⌋ ∧
        ⌊(2:ℝ)^k * a⌋ ≤ ⌊(2:ℝ)^k * b⌋ + 1 := by
      intro a b h
      rw [Real.dist_eq, abs_lt] at h
      have q1 : 2^k * b - 1 < 2^k * a := by nlinarith
      have q2 : 2^k * a < 2^k * b + 1 := by nlinarith
      constructor
      · rw [Int.le_floor]; push_cast; linarith [Int.floor_le ((2:ℝ)^k * b)]
      · have : ⌊(2:ℝ)^k * a⌋ < ⌊(2:ℝ)^k * b⌋ + 2 := by
          rw [Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one ((2:ℝ)^k * b)]
        omega
    simp only [hNb, Finset.mem_product, Finset.mem_Icc]
    exact ⟨g _ _ (hb 0), g _ _ (hb 1)⟩
  have mU : MeasurableSet (Subtype.val ⁻¹' Metric.ball x ((1/2)^k) : Set K) :=
    mv Metric.isOpen_ball.measurableSet
  have bound : ∑ d ∈ lev c0 (k+j), (if par^[j] d ∈ Nb then mss Φ (k+j) d / M else 0)
      ≤ 9 / M * ((1/2)^k : ℝ)^s := by
    rw [← Finset.sum_filter, ← Finset.sum_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ M0.le
    have e : (lev c0 (k+j)).filter (fun d => par^[j] d ∈ Nb)
        ⊆ Nb.biUnion fun c => (lev c0 (k+j)).filter (fun d => par^[j] d = c) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hd ⊢
      exact ⟨_, hd.2, hd.1, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg e fun d _ _ => (mb _ d).1).trans ?_
    refine (Finset.sum_biUnion_le_sum_sum' Nb _ _ (fun d => (mb _ d).1)).trans ?_
    refine (Finset.sum_le_sum fun c _ => (lev_cell Φ p0 ps c0 c k j).trans ((mb k c).2.trans (pb k c))).trans ?_
    simp [card]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal bound)
  rw [ENNReal.ofReal_sum_of_nonneg (fun d _ => by split_ifs; exacts [wn _ _, le_refl _])]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Measure.dirac_apply' _ mU]
  by_cases h3 : mss Φ (k+j) d = 0
  · simp [h3]
  by_cases h4 : (z (k+j) d : Point) ∈ Metric.ball x ((1/2)^k)
  · rw [if_pos (near d h3 h4)]
    have : (Subtype.val ⁻¹' Metric.ball x ((1/2)^k) : Set K).indicator (1 : K → ENNReal) (z (k+j) d) = 1 :=
      Set.indicator_of_mem (s := (Subtype.val ⁻¹' Metric.ball x ((1/2)^k) : Set K)) h4 _
    rw [this, mul_one]
  · have : (Subtype.val ⁻¹' Metric.ball x ((1/2)^k) : Set K).indicator (1 : K → ENNReal) (z (k+j) d) = 0 :=
      Set.indicator_of_notMem (s := (Subtype.val ⁻¹' Metric.ball x ((1/2)^k) : Set K)) h4 _
    rw [this, mul_zero]
    exact bot_le

def strp (a : Point) (s δ : ℝ) : Set Point := {x | |(x 1 - a 1) - s * (x 0 - a 0)| < δ}

noncomputable def dl (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem dl_pos (n : ℕ) : 0 < dl n := by unfold dl; positivity

theorem dl_tendsto : Filter.Tendsto dl Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def Dl (σ : MeasureTheory.Measure Point) (B : Set Point) (a : Point) (s : ℝ) : ENNReal :=
  Filter.liminf (fun n => σ (B ∩ strp a s (dl n)) / ENNReal.ofReal (dl n)) Filter.atTop

open MeasureTheory Filter Topology in
theorem strp_joint (δ : ℝ) : MeasurableSet
    {q : (ℝ × Point) × Point | q.2 ∈ strp q.1.2 q.1.1 δ} := by
  have h : Measurable (fun q : (ℝ × Point) × Point =>
      (q.2 1 - q.1.2 1) - q.1.1 * (q.2 0 - q.1.2 0)) := by fun_prop
  exact measurableSet_lt (continuous_abs.measurable.comp h) measurable_const

open MeasureTheory Filter Topology in
theorem Dl_meas (σ : Measure Point) [IsFiniteMeasure σ] (B : Set Point) :
    ∀ a, Measurable (fun s => Dl σ B a s) := by
  intro a
  unfold Dl
  refine Measurable.liminf fun n => Measurable.div_const ?_ _
  have h := measurable_measure_prodMk_left (ν := σ.restrict B) (strip_meas a (dl n))
  convert h using 2 with s
  rw [Measure.restrict_apply (measurable_prodMk_left (strip_meas a (dl n))), Set.inter_comm]
  rfl

open MeasureTheory Filter Topology in
theorem Dl_meas_joint (σ : Measure Point) [IsFiniteMeasure σ] (B : Point → Set Point)
    (hB : MeasurableSet {q : Point × Point | q.2 ∈ B q.1}) :
    Measurable (fun q : ℝ × Point => Dl σ (B q.2) q.2 q.1) := by
  unfold Dl
  refine Measurable.liminf fun n => Measurable.div_const ?_ _
  have h2 : MeasurableSet {q : (ℝ × Point) × Point | q.2 ∈ B q.1.2} :=
    hB.preimage (f := fun q : (ℝ × Point) × Point => (q.1.2, q.2)) (by fun_prop)
  exact measurable_measure_prodMk_left (ν := σ) (h2.inter (strp_joint (dl n)))

open MeasureTheory Filter Topology in
theorem Dl_int (σ : Measure Point) [IsFiniteMeasure σ] (hna : ∀ a, σ {a} = 0) (B : Set Point)
    (a : Point) : ∫⁻ s in Set.Icc (-1:ℝ) 1, Dl σ B a s ≤ ∫⁻ x in B, ENNReal.ofReal (4 / dist a x) ∂σ := by
  unfold Dl
  have m : ∀ n, Measurable fun s => σ (B ∩ strp a s (dl n)) := by
    intro n
    have h := measurable_measure_prodMk_left (ν := σ.restrict B) (strip_meas a (dl n))
    convert h using 2 with s
    rw [Measure.restrict_apply (measurable_prodMk_left (strip_meas a (dl n))), Set.inter_comm]
    rfl
  refine (lintegral_liminf_le (fun n => (m n).div_const _)).trans ?_
  refine (liminf_le_liminf (v := fun _ => ∫⁻ x in B, ENNReal.ofReal (4 / dist a x) ∂σ)
    (Eventually.of_forall fun n => ?_)).trans (by simp)
  have hd := dl_pos n
  have h0 : ENNReal.ofReal (dl n) ≠ 0 := by simpa using hd
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (m n), ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  refine (energy_fibre σ a (hna a) (dl n) B (fun x hx => slope_vol a x hx _ hd)).trans ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq; ring

open MeasureTheory Filter Topology in
theorem Dl_pos (σ : Measure Point) [IsFiniteMeasure σ] (B : Set Point) (hB : MeasurableSet B) (s : ℝ) :
    ∀ᵐ a ∂(σ.restrict B), Dl σ B a s ≠ 0 := by
  have mp : Measurable (fun x : Point => x 1 - s * x 0) := by fun_prop
  have h1 := ae_of_ae_map mp.aemeasurable
    (Besicovitch.ae_tendsto_rnDeriv volume ((σ.restrict B).map (fun x : Point => x 1 - s * x 0)))
  have h2 := ae_of_ae_map mp.aemeasurable
    (Measure.rnDeriv_lt_top volume ((σ.restrict B).map (fun x : Point => x 1 - s * x 0)))
  filter_upwards [h1, h2] with a h3 h4 h5
  obtain ⟨C, hC1, hC2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h4
  have h6 : Tendsto (fun n => dl n / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using dl_tendsto.div_const 2, ?_⟩
    exact Eventually.of_forall fun n => half_pos (dl_pos n)
  have h7 := (h3.comp h6).eventually (gt_mem_nhds hC1)
  have h8 : ((C : ENNReal))⁻¹ ≤ Dl σ B a s := by
    unfold Dl
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h7] with n hn
    have hd := dl_pos n
    simp only [Function.comp, Real.volume_closedBall] at hn
    rw [show 2 * (dl n / 2) = dl n by ring] at hn
    have h9 : (σ.restrict B).map (fun x : Point => x 1 - s * x 0)
        (Metric.closedBall (a 1 - s * a 0) (dl n / 2)) ≤ σ (B ∩ strp a s (dl n)) := by
      rw [Measure.map_apply mp Metric.isClosed_closedBall.measurableSet,
        Measure.restrict_apply (mp Metric.isClosed_closedBall.measurableSet), Set.inter_comm]
      refine measure_mono (Set.inter_subset_inter_right _ fun x hx => ?_)
      simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hx
      change |x 1 - a 1 - s * (x 0 - a 0)| < dl n
      rw [show x 1 - a 1 - s * (x 0 - a 0) = x 1 - s * x 0 - (a 1 - s * a 0) by ring]
      linarith
    have h0 : ENNReal.ofReal (dl n) ≠ 0 := by simpa using hd
    refine le_trans ?_ (ENNReal.div_le_div_right h9 _)
    rw [← ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top) (Or.inr h0)]
    exact ENNReal.inv_le_inv.mpr hn.le
  rw [h5] at h8
  simp at h8

open MeasureTheory Filter Topology in
theorem radial_one (σ : Measure Point) [IsFiniteMeasure σ] (hna : ∀ a, σ {a} = 0)
    (hE : ∀ ε : ENNReal, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∫⁻ x in Metric.closedBall a ρ, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ε)
    (a : Point) (ha : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1:ℝ) 1)), Dl σ Set.univ a s ≠ 0)
    (N : Set ℝ) (hN : volume N = 0) :
    σ {x | x 0 ≠ a 0 ∧ (x 1 - a 1) / (x 0 - a 0) ∉ N} ≠ 0 := by
  intro h0
  have ms : Measurable (fun x : Point => (x 1 - a 1) / (x 0 - a 0)) := by fun_prop
  have mA : MeasurableSet {x : Point | x 0 ≠ a 0} :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).compl
  set τ := (σ.restrict {x : Point | x 0 ≠ a 0}).map (fun x : Point => (x 1 - a 1) / (x 0 - a 0)) with hτ
  have sing : τ ⟂ₘ volume := by
    refine Measure.MutuallySingular.symm ⟨toMeasurable volume N, measurableSet_toMeasurable _ _, ?_, ?_⟩
    · rw [measure_toMeasurable, hN]
    · rw [hτ, Measure.map_apply ms (measurableSet_toMeasurable _ _).compl, Measure.restrict_apply
        (ms (measurableSet_toMeasurable _ _).compl)]
      refine measure_mono_null ?_ h0
      rintro x ⟨h1, h2⟩
      exact ⟨h2, fun h3 => h1 (subset_toMeasurable _ _ h3)⟩
  have d0 := (Measure.rnDeriv_eq_zero τ volume).mpr sing
  have dd := Besicovitch.ae_tendsto_rnDeriv τ (volume : Measure ℝ)
  have key : ∀ ρ : ℝ, 0 < ρ → ∀ᵐ s ∂(volume.restrict (Set.Icc (-1:ℝ) 1)),
      Dl σ Set.univ a s ≤ Dl σ (Metric.closedBall a ρ) a s := by
    intro ρ hρ
    filter_upwards [ae_restrict_of_ae d0, ae_restrict_of_ae dd, ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
    rw [h1] at h2
    have h6 : Tendsto (fun n => 2 / ρ * dl n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using dl_tendsto.const_mul (2/ρ), ?_⟩
      exact Eventually.of_forall fun n => by have := dl_pos n; simp only [Set.mem_Ioi]; positivity
    have h7 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (4/ρ)) (h2.comp h6) (Or.inr ENNReal.ofReal_ne_top)
    simp only [Pi.zero_apply, zero_mul] at h7
    unfold Dl
    rw [← ENNReal.liminf_add_of_right_tendsto_zero h7
      (fun n => σ (Metric.closedBall a ρ ∩ strp a s (dl n)) / ENNReal.ofReal (dl n))]
    refine liminf_le_liminf ?_
    filter_upwards [dl_tendsto.eventually (gt_mem_nhds (half_pos hρ))] with n hn
    have hd := dl_pos n
    simp only [Pi.add_apply, Function.comp, Real.volume_closedBall]
    have e : τ (Metric.closedBall s (2/ρ * dl n)) / ENNReal.ofReal (2 * (2/ρ * dl n)) * ENNReal.ofReal (4/ρ)
        = τ (Metric.closedBall s (2/ρ * dl n)) / ENNReal.ofReal (dl n) := by
      have p : 0 < 4/ρ := by positivity
      rw [show 2 * (2/ρ * dl n) = (4/ρ) * dl n by ring, ENNReal.ofReal_mul p.le, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
        mul_comm (ENNReal.ofReal (4/ρ))⁻¹, mul_assoc (ENNReal.ofReal (dl n))⁻¹,
        ENNReal.inv_mul_cancel (by simpa using p) ENNReal.ofReal_ne_top, mul_one]
      simp only [div_eq_mul_inv]
    rw [e, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    rw [hτ, Measure.map_apply ms Metric.isClosed_closedBall.measurableSet,
      Measure.restrict_apply (ms Metric.isClosed_closedBall.measurableSet)]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro x ⟨-, hx⟩
    by_cases hxB : x ∈ Metric.closedBall a ρ
    · exact Or.inl ⟨hxB, hx⟩
    right
    have hx' : |(x 1 - a 1) - s * (x 0 - a 0)| < dl n := hx
    have hs' : |s| ≤ 1 := abs_le.mpr hs
    have far : ρ / 2 < |x 0 - a 0| := by
      by_contra hc
      push Not at hc
      apply hxB
      rw [Metric.mem_closedBall, dist_pi_le_iff hρ.le]
      have h8 : |s * (x 0 - a 0)| ≤ ρ/2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (x 0 - a 0), abs_nonneg s]
      intro i
      fin_cases i
      · change |x 0 - a 0| ≤ ρ; linarith
      · change |x 1 - a 1| ≤ ρ
        have := abs_add_le ((x 1 - a 1) - s * (x 0 - a 0)) (s * (x 0 - a 0))
        rw [sub_add_cancel] at this
        linarith
    have h9 : 0 < |x 0 - a 0| := by linarith
    have h10 : x 0 - a 0 ≠ 0 := abs_pos.mp h9
    refine ⟨?_, fun h => h10 (by rw [h]; ring)⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
    rw [show (x 1 - a 1)/(x 0 - a 0) - s = ((x 1 - a 1) - s * (x 0 - a 0)) / (x 0 - a 0) by field_simp,
      abs_div, div_le_iff₀ h9]
    have : 1 ≤ 2/ρ * |x 0 - a 0| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
    nlinarith
  have tot : ∫⁻ s in Set.Icc (-1:ℝ) 1, Dl σ Set.univ a s = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
    obtain ⟨ρ, hρ, h⟩ := hE ε hε
    rw [zero_add]
    exact (lintegral_mono_ae (key ρ hρ)).trans ((Dl_int σ hna _ a).trans (h a))
  rw [lintegral_eq_zero_iff (Dl_meas σ _ a)] at tot
  have hf : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1:ℝ) 1)), False := by
    filter_upwards [tot, ha] with s h1 h2 using h2 h1
  rw [ae_iff] at hf
  simp at hf
  norm_num at hf

open MeasureTheory Filter Topology in
theorem radial (σ : Measure Point) [IsFiniteMeasure σ] (hna : ∀ a, σ {a} = 0)
    (hE : ∀ ε : ENNReal, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∫⁻ x in Metric.closedBall a ρ, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ε) :
    ∀ᵐ a ∂σ, ∀ N : Set ℝ, volume N = 0 → σ {x | x 0 ≠ a 0 ∧ (x 1 - a 1) / (x 0 - a 0) ∉ N} ≠ 0 := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1:ℝ) 1)), ∀ᵐ a ∂σ, Dl σ Set.univ a s ≠ 0 :=
    Eventually.of_forall fun s => by simpa using Dl_pos σ Set.univ MeasurableSet.univ s
  have m := Dl_meas_joint σ (fun _ => Set.univ) (by simp)
  rw [Measure.ae_ae_comm (m (measurableSet_singleton 0)).compl] at h1
  filter_upwards [h1] with a ha N hN
  exact radial_one σ hna hE a ha N hN

open MeasureTheory Filter Topology in
theorem Dl_ge (σ : Measure Point) [IsFiniteMeasure σ] (s : ℝ) :
    ∀ᵐ a ∂σ, ∀ C : ENNReal, volume.rnDeriv (σ.map (fun x : Point => x 1 - s * x 0)) (a 1 - s * a 0) < C →
      C⁻¹ ≤ Dl σ Set.univ a s := by
  have mp : Measurable (fun x : Point => x 1 - s * x 0) := by fun_prop
  have h1 := ae_of_ae_map mp.aemeasurable
    (Besicovitch.ae_tendsto_rnDeriv volume (σ.map (fun x : Point => x 1 - s * x 0)))
  filter_upwards [h1] with a h3 C hC1
  have h6 : Tendsto (fun n => dl n / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using dl_tendsto.div_const 2, ?_⟩
    exact Eventually.of_forall fun n => half_pos (dl_pos n)
  have h7 := (h3.comp h6).eventually (gt_mem_nhds hC1)
  unfold Dl
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h7] with n hn
  have hd := dl_pos n
  simp only [Function.comp, Real.volume_closedBall] at hn
  rw [show 2 * (dl n / 2) = dl n by ring] at hn
  have h9 : σ.map (fun x : Point => x 1 - s * x 0)
      (Metric.closedBall (a 1 - s * a 0) (dl n / 2)) ≤ σ (Set.univ ∩ strp a s (dl n)) := by
    rw [Measure.map_apply mp Metric.isClosed_closedBall.measurableSet]
    refine measure_mono fun x hx => ⟨trivial, ?_⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hx
    change |x 1 - a 1 - s * (x 0 - a 0)| < dl n
    rw [show x 1 - a 1 - s * (x 0 - a 0) = x 1 - s * x 0 - (a 1 - s * a 0) by ring]
    linarith
  have h0 : ENNReal.ofReal (dl n) ≠ 0 := by simpa using hd
  refine le_trans ?_ (ENNReal.div_le_div_right h9 _)
  rw [← ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top) (Or.inr h0)]
  exact ENNReal.inv_le_inv.mpr hn.le

open MeasureTheory Filter Topology in
theorem pot_fin (σ : Measure Point) [IsFiniteMeasure σ]
    (hE : ∀ ε : ENNReal, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∫⁻ x in Metric.closedBall a ρ, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ε)
    (a : Point) : ∫⁻ x in Set.univ, ENNReal.ofReal (4 / dist a x) ∂σ ≠ ⊤ := by
  obtain ⟨ρ, hρ, h⟩ := hE 1 one_pos
  rw [← Set.union_compl_self (Metric.closedBall a ρ)]
  refine ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨(h a).trans_lt ENNReal.one_lt_top, ?_⟩)).ne
  have : ∫⁻ x in (Metric.closedBall a ρ)ᶜ, ENNReal.ofReal (4 / dist a x) ∂σ
      ≤ ∫⁻ x in (Metric.closedBall a ρ)ᶜ, ENNReal.ofReal (4 / ρ) ∂σ := by
    refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm x a] at hx
    exact div_le_div_of_nonneg_left (by norm_num) hρ hx.le
  refine this.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

open MeasureTheory Filter Topology in
theorem slice (σ : Measure Point) [IsFiniteMeasure σ] (hna : ∀ a, σ {a} = 0)
    (hE : ∀ ε : ENNReal, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∫⁻ x in Metric.closedBall a ρ, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ε) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (-1:ℝ) 1)),
      σ.map (fun x : Point => x 1 - s * x 0) ≪ volume ∧
      ∀ G : Set Point, IsCompact G → σ G ≠ 0 → ∃ t, (G ∩ {x : Point | x 1 - s * x 0 = t}).Infinite := by
  have mj : ∀ k, Measurable (fun q : ℝ × Point => Dl σ (Metric.closedBall q.2 (dl k)) q.2 q.1) := fun k =>
    Dl_meas_joint σ (fun a => Metric.closedBall a (dl k))
      (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have mJ : Measurable (fun q : ℝ × Point => ⨅ k, Dl σ (Metric.closedBall q.2 (dl k)) q.2 q.1) :=
    Measurable.iInf mj
  have mU := Dl_meas_joint σ (fun _ => Set.univ) (by simp)
  have h1 : ∀ᵐ a ∂σ, ∀ᵐ s ∂(volume.restrict (Set.Icc (-1:ℝ) 1)),
      Dl σ Set.univ a s ≠ ⊤ ∧ ⨅ k, Dl σ (Metric.closedBall a (dl k)) a s = 0 := by
    refine Eventually.of_forall fun a => ?_
    have h2 := ae_lt_top (Dl_meas σ Set.univ a) ((Dl_int σ hna Set.univ a).trans_lt
      (pot_fin σ hE a).lt_top).ne
    have h3 : ∫⁻ s in Set.Icc (-1:ℝ) 1, ⨅ k, Dl σ (Metric.closedBall a (dl k)) a s = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
      obtain ⟨ρ, hρ, h⟩ := hE ε hε
      obtain ⟨k, hk⟩ := (dl_tendsto.eventually (gt_mem_nhds hρ)).exists
      rw [zero_add]
      refine (lintegral_mono fun s => iInf_le _ k).trans ((Dl_int σ hna _ a).trans ?_)
      exact (lintegral_mono_set (Metric.closedBall_subset_closedBall hk.le)).trans (h a)
    rw [lintegral_eq_zero_iff (Measurable.iInf fun k => Dl_meas σ _ a)] at h3
    filter_upwards [h2, h3] with s h4 h5 using ⟨h4.ne, h5⟩
  have h1' := (Measure.ae_ae_comm (μ := volume.restrict (Set.Icc (-1:ℝ) 1)) (ν := σ)
    (p := fun s a => Dl σ Set.univ a s ≠ ⊤ ∧ ⨅ k, Dl σ (Metric.closedBall a (dl k)) a s = 0)
    ((mU (measurableSet_singleton ⊤)).compl.inter (mJ (measurableSet_singleton 0)))).mpr h1
  filter_upwards [h1'] with s hs
  have mp : Measurable (fun x : Point => x 1 - s * x 0) := by fun_prop
  constructor
  · haveI : IsFiniteMeasure (σ.map (fun x : Point => x 1 - s * x 0)) := by infer_instance
    refine ac_of_rnDeriv_ne_zero _ _ ?_
    refine (ae_map_iff mp.aemeasurable
      (p := fun t => volume.rnDeriv (σ.map (fun x : Point => x 1 - s * x 0)) t ≠ 0)
      ((Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)).compl).mpr ?_
    filter_upwards [hs, Dl_ge σ s] with a h2 h3 h4
    have h5 := h3 (Dl σ Set.univ a s + 1)⁻¹ (by
      rw [h4]; exact ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨h2.1, ENNReal.one_ne_top⟩))
    rw [inv_inv] at h5
    exact absurd h5 (not_le.mpr (ENNReal.lt_add_right h2.1 one_ne_zero))
  · intro G hG hσ
    by_contra hc
    push Not at hc
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Point
    have h2 : ∀ m k, ∀ᵐ a ∂σ, a ∈ G ∩ Metric.closedBall (q m) (dl k / 2) →
        Dl σ (G ∩ Metric.closedBall (q m) (dl k / 2)) a s ≠ 0 := by
      intro m k
      have mm := hG.measurableSet.inter (Metric.isClosed_closedBall (x := q m) (ε := dl k / 2)).measurableSet
      exact (ae_restrict_iff' mm).mp (Dl_pos σ _ mm s)
    have h3 : ∀ᵐ a ∂σ, ∀ m k, a ∈ G ∩ Metric.closedBall (q m) (dl k / 2) →
        Dl σ (G ∩ Metric.closedBall (q m) (dl k / 2)) a s ≠ 0 :=
      ae_all_iff.mpr fun m => ae_all_iff.mpr fun k => h2 m k
    obtain ⟨a, haG, ha1, ha2⟩ : ∃ a ∈ G, (⨅ k, Dl σ (Metric.closedBall a (dl k)) a s = 0) ∧
        ∀ m k, a ∈ G ∩ Metric.closedBall (q m) (dl k / 2) →
        Dl σ (G ∩ Metric.closedBall (q m) (dl k / 2)) a s ≠ 0 := by
      by_contra hn
      push Not at hn
      refine hσ (measure_mono_null ?_ (ae_iff.mp (hs.and h3)))
      intro a ha h4
      obtain ⟨m, k, h5, h6⟩ := hn a ha h4.1.2
      exact h4.2 m k h5 h6
    have hfin := hc (a 1 - s * a 0)
    obtain ⟨k, hk⟩ : ∃ k, ∀ b ∈ G, b 1 - s * b 0 = a 1 - s * a 0 → dist b a ≤ dl k → b = a := by
      have hcl : IsClosed ((G ∩ {x : Point | x 1 - s * x 0 = a 1 - s * a 0}) \ {a}) :=
        (hfin.subset Set.diff_subset).isClosed
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl a (by simp)
      obtain ⟨k, hk⟩ := (dl_tendsto.eventually (gt_mem_nhds hr)).exists
      refine ⟨k, fun b hb1 hb2 hb3 => ?_⟩
      by_contra hne
      exact hb (Metric.mem_ball.mpr (hb3.trans_lt hk)) ⟨⟨hb1, hb2⟩, hne⟩
    obtain ⟨m, hm⟩ := hq.exists_dist_lt a (half_pos (dl_pos k))
    refine ha2 m k ⟨haG, hm.le⟩ (le_antisymm ?_ bot_le)
    rw [← ha1]
    refine le_iInf fun j => ?_
    have hT : IsCompact ((G ∩ Metric.closedBall (q m) (dl k / 2)) \ Metric.ball a (dl j)) :=
      (hG.inter_right Metric.isClosed_closedBall).diff Metric.isOpen_ball
    obtain ⟨e, he, hT2⟩ : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ (G ∩ Metric.closedBall (q m) (dl k / 2)) \ Metric.ball a (dl j),
        e ≤ |(x 1 - a 1) - s * (x 0 - a 0)| := by
      rcases Set.eq_empty_or_nonempty ((G ∩ Metric.closedBall (q m) (dl k / 2)) \ Metric.ball a (dl j)) with h | h
      · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
      · obtain ⟨x, hx, hmin⟩ := hT.exists_isMinOn h
          (f := fun x : Point => |(x 1 - a 1) - s * (x 0 - a 0)|) (by fun_prop)
        refine ⟨_, abs_pos.mpr fun h0 => ?_, fun y hy => hmin hy⟩
        have hxa : x = a := by
          refine hk x hx.1.1 (by linarith) ?_
          have h7 := hx.1.2
          rw [Metric.mem_closedBall] at h7
          have := dist_triangle x (q m) a
          rw [dist_comm (q m) a] at this
          linarith
        exact hx.2 (by rw [hxa]; exact Metric.mem_ball_self (dl_pos j))
    unfold Dl
    refine liminf_le_liminf ?_
    filter_upwards [dl_tendsto.eventually (gt_mem_nhds he)] with n hn
    have sub : (G ∩ Metric.closedBall (q m) (dl k / 2)) ∩ strp a s (dl n) ⊆
        Metric.closedBall a (dl j) ∩ strp a s (dl n) := by
      intro x hx
      refine ⟨?_, hx.2⟩
      by_contra hx2
      have h8 := hT2 x ⟨hx.1, fun h => hx2 (Metric.ball_subset_closedBall h)⟩
      have h9 : |(x 1 - a 1) - s * (x 0 - a 0)| < dl n := hx.2
      linarith
    exact ENNReal.div_le_div_right (measure_mono sub) _

open MeasureTheory Filter Topology in
theorem frost_energy (σ : Measure Point) [IsFiniteMeasure σ] (C s : ℝ) (hs : 1 < s) (hC : 0 ≤ C)
    (hb : ∀ x (k : ℕ), σ (Metric.ball x ((1/2)^k)) ≤ ENNReal.ofReal (C * ((1/2)^k : ℝ)^s)) :
    (∀ a, σ {a} = 0) ∧
    (∀ ε : ENNReal, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∫⁻ x in Metric.closedBall a ρ, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ε) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * (1/2:ℝ)^s := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q < 1 := by
    have := Real.rpow_lt_rpow_of_exponent_gt (x := (1/2:ℝ)) (by norm_num) (by norm_num) hs
    rw [Real.rpow_one] at this
    rw [hq]; linarith
  have e : ∀ k : ℕ, 2^k * ((1/2)^k : ℝ)^s = q^k := by
    intro k
    rw [hq, mul_pow, ← Real.rpow_natCast ((1/2:ℝ)^s), ← Real.rpow_mul (by norm_num), mul_comm s,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hna : ∀ a, σ {a} = 0 := by
    intro a
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k : ℕ => ENNReal.ofReal (C * q^k)) ?_ fun k => ?_) bot_le
    · have := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul C)
      simpa using this
    · refine (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (by positivity)))).trans
        ((hb a k).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [← e k]
      have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have h2 : 0 ≤ ((1/2)^k : ℝ)^s := by positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith) hC
  refine ⟨hna, fun ε hε => ?_⟩
  have lim : Tendsto (fun N : ℕ => ENNReal.ofReal (8 * C * q^N * (1-q)⁻¹)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul (8*C)).mul_const (1-q)⁻¹)
    simpa using this
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_nhds_zero.mp lim) ε hε).exists
  refine ⟨(1/2)^(N+1), by positivity, fun a => le_trans ?_ hN⟩
  set A : ℕ → Set Point := fun k => Metric.ball a ((1/2)^(N+k)) \ Metric.ball a ((1/2)^(N+k+1)) with hA
  have cov : Metric.closedBall a ((1/2)^(N+1)) ⊆ {a} ∪ ⋃ k, A k := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    right
    have hd : 0 < dist x a := dist_pos.mpr hxa
    have hP : ∃ m : ℕ, (1/2:ℝ)^(N+m+1) ≤ dist x a := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/2:ℝ) < 1)
      exact ⟨m, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hm.le⟩
    classical
    refine Set.mem_iUnion.mpr ⟨Nat.find hP, ?_, fun h => absurd (Nat.find_spec hP) (not_le.mpr h)⟩
    rw [Metric.mem_ball]
    rcases Nat.eq_zero_or_pos (Nat.find hP) with h | h
    · rw [h, add_zero]
      refine (Metric.mem_closedBall.mp hx).trans_lt ?_
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    · have := Nat.find_min hP (Nat.sub_lt h one_pos)
      rw [not_le, show N + (Nat.find hP - 1) + 1 = N + Nat.find hP by omega] at this
      exact this
  refine (lintegral_mono_set cov).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [setLIntegral_measure_zero _ _ (hna a), zero_add]
  refine (lintegral_iUnion_le _ _).trans ?_
  have each : ∀ k, ∫⁻ x in A k, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ENNReal.ofReal (8 * C * q^N * q^k) := by
    intro k
    have h1 : ∫⁻ x in A k, ENNReal.ofReal (4 / dist a x) ∂σ
        ≤ ∫⁻ x in A k, ENNReal.ofReal (8 * 2^(N+k)) ∂σ := by
      refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
      have h2 := hx.2
      rw [Metric.mem_ball, not_lt, dist_comm] at h2
      have p : (0:ℝ) < (1/2)^(N+k+1) := by positivity
      have e2 : ((1:ℝ)/2)^(N+k+1) * 2^(N+k+1) = 1 := by rw [← mul_pow]; norm_num
      have e3 : (2:ℝ)^(N+k+1) = 2^(N+k) * 2 := pow_succ _ _
      rw [div_le_iff₀ (p.trans_le h2)]
      have p2 : (0:ℝ) < 2^(N+k) := by positivity
      rw [e3] at e2
      nlinarith
    refine h1.trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right ((measure_mono Set.diff_subset).trans (hb a (N+k))) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    rw [mul_assoc (8*C), ← pow_add, ← e (N+k)]; ring
  refine (ENNReal.tsum_le_tsum each).trans ?_
  have hsum := (hasSum_geometric_of_lt_one q0.le q1).mul_left (8 * C * q^N)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]

open MeasureTheory Filter Topology in
theorem frost_null (σ : Measure Point) [IsFiniteMeasure σ] (C s : ℝ) (hs : 1 < s) (hC : 0 ≤ C)
    (hna : ∀ a, σ {a} = 0)
    (hb : ∀ x (k : ℕ), σ (Metric.ball x ((1/2)^k)) ≤ ENNReal.ofReal (C * ((1/2)^k : ℝ)^s))
    (E : Set Point) (hE : dimH E ≤ 1) : σ E = 0 := by
  have s0 : 0 < s := by linarith
  have hH : Measure.hausdorffMeasure s E = 0 := by
    have q : (1:ENNReal) < (s.toNNReal : ENNReal) := by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ s0.le]
      exact_mod_cast hs
    have := hausdorffMeasure_of_dimH_lt (s := E) (d := s.toNNReal) (hE.trans_lt q)
    rwa [Real.coe_toNNReal _ s0.le] at this
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (C + 1) * 4^s := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have dne : ENNReal.ofReal D ≠ 0 := by simpa using D0
  have key : (ENNReal.ofReal D)⁻¹ • σ ≤ Measure.hausdorffMeasure s := by
    refine Measure.le_hausdorffMeasure s _ (ENNReal.ofReal (1/2)) (by simp) fun T hT => ?_
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    have hfin : Metric.ediam T ≠ ⊤ := (hT.trans_lt ENNReal.ofReal_lt_top).ne
    rcases T.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    rcases eq_or_ne (Metric.ediam T) 0 with h0 | h0
    · have : T ⊆ {x} := fun y hy => Metric.ediam_eq_zero_iff.mp h0 hy hx
      rw [measure_mono_null this (hna x)]; exact bot_le
    obtain ⟨d, hd⟩ : ∃ d, d = (Metric.ediam T).toReal := ⟨_, rfl⟩
    have d0 : 0 < d := hd ▸ ENNReal.toReal_pos h0 hfin
    have ed : Metric.ediam T = ENNReal.ofReal d := by rw [hd, ENNReal.ofReal_toReal hfin]
    have d1 : d < 1 := by
      rw [ed, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hT; linarith
    obtain ⟨k, k1, k2⟩ := exists_nat_pow_near_of_lt_one d0 d1.le (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    have sub : T ⊆ Metric.closedBall x d := by
      intro y hy
      have := Metric.edist_le_ediam_of_mem hy hx
      rw [ed, edist_dist, ENNReal.ofReal_le_ofReal_iff d0.le] at this
      exact this
    obtain ⟨j, j1, j2⟩ : ∃ j : ℕ, d < (1/2:ℝ)^j ∧ (1/2:ℝ)^j ≤ 4 * d := by
      cases k with
      | zero => exact ⟨0, by simpa using d1, by norm_num at k1 ⊢; linarith⟩
      | succ m =>
        have e1 : (1/2:ℝ)^(m+1+1) = (1/2)^m/4 := by ring
        have e2 : (1/2:ℝ)^(m+1) = (1/2)^m/2 := by ring
        have e3 : (0:ℝ) < (1/2)^m := by positivity
        rw [e1] at k1; rw [e2] at k2
        exact ⟨m, by linarith, by linarith⟩
    calc σ T ≤ σ (Metric.ball x ((1/2)^j)) :=
          measure_mono (sub.trans (Metric.closedBall_subset_ball j1))
      _ ≤ _ := hb x j
      _ ≤ ENNReal.ofReal (D * d^s) := by
          apply ENNReal.ofReal_le_ofReal
          have : ((1/2:ℝ)^j)^s ≤ 4^s * d^s := by
            rw [← Real.mul_rpow (by norm_num) d0.le]
            exact Real.rpow_le_rpow (by positivity) j2 s0.le
          rw [hD]
          have q : 0 ≤ (4:ℝ)^s * d^s := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this hC]
      _ = _ := by
          rw [ed, ENNReal.ofReal_rpow_of_pos d0, ENNReal.ofReal_mul D0.le, mul_comm]
  have h1 := key E
  rw [hH, Measure.smul_apply, smul_eq_mul] at h1
  rcases mul_eq_zero.mp (le_antisymm h1 bot_le) with h | h
  · exact absurd h (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  · exact h

open Filter Topology in
theorem tend_of (f : ℕ → ℝ) (L : ℝ) (h : ∀ n : ℕ, |f n - L| < 1/((n:ℝ)+1)) :
    Tendsto f atTop (𝓝 L) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact (h n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

open Filter Topology in
theorem ex_lim (ψ : ℕ → ℝ) (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), |ψ n| ≤ 3) :
    ∃ L : ℝ, |L| ≤ 3 ∧ Tendsto ψ (hyperfilter ℕ : Filter ℕ) (𝓝 L) := by
  obtain ⟨L, hL, hl⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map ψ) (by
      rw [le_principal_iff]
      show ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ψ n ∈ Set.Icc (-3:ℝ) 3
      filter_upwards [h] with n hn using abs_le.mp hn)
  exact ⟨L, abs_le.mpr hL, hl⟩

open Filter Topology in
theorem tri_ev (x y U V : Point → ℝ) (Z : Set Point) (l : Filter ℕ)
    (W : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, 0 ≤ ((x b - x a)*(y c - y a) - (y b - y a)*(x c - x a))
      * ((U b - U a)*(V c - V a) - (V b - V a)*(U c - U a)))
    (r c : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hc : ∀ n, 0 < c n) (z0 zk z3 : ℕ → Point)
    (m0 : ∀ n, z0 n ∈ Z) (mk : ∀ n, zk n ∈ Z) (m3 : ∀ n, z3 n ∈ Z) (p0 pk p3 u h w : ℝ)
    (h0 : Tendsto (fun n => x (z0 n)) l (𝓝 p0)) (hk : Tendsto (fun n => x (zk n)) l (𝓝 pk))
    (h3 : Tendsto (fun n => x (z3 n)) l (𝓝 p3))
    (g0 : Tendsto (fun n => y (z0 n) / r n) l (𝓝 u)) (gk : Tendsto (fun n => y (zk n) / r n) l (𝓝 h))
    (g3 : Tendsto (fun n => y (z3 n) / r n) l (𝓝 w))
    (pos : 0 < (pk - p0)*w + (p3 - pk)*u - (p3 - p0)*h) :
    ∀ᶠ n in l, 0 ≤ (U (zk n) - U (z0 n))*(V (z3 n) / c n) + (U (z3 n) - U (zk n))*(V (z0 n) / c n)
      - (U (z3 n) - U (z0 n))*(V (zk n) / c n) := by
  have T := (((hk.sub h0).mul g3).add ((h3.sub hk).mul g0)).sub ((h3.sub h0).mul gk)
  filter_upwards [T.eventually (lt_mem_nhds pos)] with n hn
  have w1 := W _ (m0 n) _ (mk n) _ (m3 n)
  have r0 := hr n
  have c0 := hc n
  have e1 : (x (zk n) - x (z0 n))*(y (z3 n) - y (z0 n)) - (y (zk n) - y (z0 n))*(x (z3 n) - x (z0 n))
      = r n * ((x (zk n) - x (z0 n))*(y (z3 n) / r n) + (x (z3 n) - x (zk n))*(y (z0 n) / r n)
      - (x (z3 n) - x (z0 n))*(y (zk n) / r n)) := by field_simp; ring
  have e2 : (U (zk n) - U (z0 n))*(V (z3 n) - V (z0 n)) - (V (zk n) - V (z0 n))*(U (z3 n) - U (z0 n))
      = c n * ((U (zk n) - U (z0 n))*(V (z3 n) / c n) + (U (z3 n) - U (zk n))*(V (z0 n) / c n)
      - (U (z3 n) - U (z0 n))*(V (zk n) / c n)) := by field_simp; ring
  rw [e1, e2] at w1
  have w2 := nonneg_of_mul_nonneg_right w1 (mul_pos r0 hn)
  exact nonneg_of_mul_nonneg_right w2 c0

open Filter Topology in
theorem four_pt (x y U V : Point → ℝ) (Z : Set Point)
    (W : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, 0 ≤ ((x b - x a)*(y c - y a) - (y b - y a)*(x c - x a))
      * ((U b - U a)*(V c - V a) - (V b - V a)*(U c - U a)))
    (P : Fin 4 → Point) (hP : ∀ i, P i ∈ Z) (hy : ∀ i, y (P i) = 0) (hV : ∀ i, V (P i) = 0)
    (hx : ∀ i j, i < j → x (P i) < x (P j)) (hU : ∀ i j, i ≠ j → U (P i) ≠ U (P j))
    (hU3 : U (P 0) < U (P 3))
    (dens : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r, 0 < r → r < ρ → ∀ h : ℝ, |h| ≤ 1 →
      ∃ z ∈ Z, |x z - x (P i)| < ε ∧ |U z - U (P i)| < ε ∧ |y z - r*h| < ε*r ∧ V z ≠ 0) :
    (∀ i j, i < j → U (P i) < U (P j)) ∧
    (U (P 3) - U (P 1))*(x (P 1) - x (P 0))*((U (P 2) - U (P 0))*(x (P 3) - x (P 2)))
      = (U (P 1) - U (P 0))*(x (P 3) - x (P 1))*((U (P 3) - U (P 2))*(x (P 2) - x (P 0))) := by
  have hUm : ∀ i j, i < j → U (P i) < U (P j) := by
    obtain ⟨ρ, ρ0, hρ⟩ := dens 0 (1/2) (by norm_num)
    obtain ⟨z, zZ, _, _, z3, z4⟩ := hρ (ρ/2) (by linarith) (by linarith) 1 (by norm_num)
    have yz : 0 < y z := by have := (abs_lt.mp z3).1; linarith
    have key : ∀ i j, i < j → 0 ≤ (U (P j) - U (P i)) * V z := by
      intro i j hij
      have w := W _ (hP i) _ (hP j) _ zZ
      rw [hy, hy, hV, hV] at w
      have h1 := hx i j hij
      have : 0 ≤ ((x (P j) - x (P i)) * y z) * ((U (P j) - U (P i)) * V z) := by
        convert w using 2 <;> ring
      exact nonneg_of_mul_nonneg_right this (mul_pos (by linarith) yz)
    have Vz : 0 < V z := by
      have := key 0 3 (by decide)
      have h2 : 0 ≤ V z := nonneg_of_mul_nonneg_right this (by linarith)
      exact lt_of_le_of_ne h2 (Ne.symm z4)
    intro i j hij
    have h1 := nonneg_of_mul_nonneg_left (key i j hij) Vz
    exact lt_of_le_of_ne (by linarith) (hU i j hij.ne)
  refine ⟨hUm, ?_⟩
  have c1 : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ i, ∀ h : ℝ, ∃ z, |h| ≤ 1 → z ∈ Z ∧
      |x z - x (P i)| < 1/((n:ℝ)+1) ∧ |U z - U (P i)| < 1/((n:ℝ)+1) ∧
      |y z - r*h| < 1/((n:ℝ)+1)*r ∧ (h ≠ 0 → V z ≠ 0) ∧ (h = 0 → V z = 0) := by
    intro n
    have e0 : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    choose ρ ρ0 hρ using fun i => dens i _ e0
    obtain ⟨r, hr⟩ : ∃ r, r = min (min (ρ 0) (ρ 1)) (min (ρ 2) (ρ 3)) / 2 := ⟨_, rfl⟩
    have m0 : 0 < min (min (ρ 0) (ρ 1)) (min (ρ 2) (ρ 3)) :=
      lt_min (lt_min (ρ0 0) (ρ0 1)) (lt_min (ρ0 2) (ρ0 3))
    have r0 : 0 < r := by rw [hr]; linarith
    have rl : ∀ i, r < ρ i := by
      intro i
      have : min (min (ρ 0) (ρ 1)) (min (ρ 2) (ρ 3)) ≤ ρ i := by
        fin_cases i <;> simp
      linarith
    refine ⟨r, r0, fun i h => ?_⟩
    by_cases h0 : h = 0
    · refine ⟨P i, fun _ => ⟨hP i, by simpa using e0, by simpa using e0, ?_, fun h' => absurd h0 h', fun _ => hV i⟩⟩
      rw [h0, hy]; simp only [mul_zero, sub_zero, abs_zero]; positivity
    · by_cases h1 : |h| ≤ 1
      · obtain ⟨z, a1, a2, a3, a4, a5⟩ := hρ i r r0 (rl i) h h1
        exact ⟨z, fun _ => ⟨a1, a2, a3, a4, fun _ => a5, fun h' => absurd h' h0⟩⟩
      · exact ⟨0, fun h' => absurd h' h1⟩
  choose r r0 z hz using c1
  obtain ⟨l, hl⟩ : ∃ l : Filter ℕ, l = (hyperfilter ℕ : Filter ℕ) := ⟨_, rfl⟩
  haveI : l.NeBot := by rw [hl]; infer_instance
  have la : l ≤ atTop := by rw [hl]; exact Nat.hyperfilter_le_atTop
  have tx : ∀ i h, |h| ≤ 1 → Tendsto (fun n => x (z n i h)) l (𝓝 (x (P i))) := fun i h hh =>
    (tend_of _ _ fun n => (hz n i h hh).2.1).mono_left la
  have tU : ∀ i h, |h| ≤ 1 → Tendsto (fun n => U (z n i h)) l (𝓝 (U (P i))) := fun i h hh =>
    (tend_of _ _ fun n => (hz n i h hh).2.2.1).mono_left la
  have ty : ∀ i h, |h| ≤ 1 → Tendsto (fun n => y (z n i h) / r n) l (𝓝 h) := fun i h hh =>
    (tend_of _ _ fun n => by
      have h1 := (hz n i h hh).2.2.2.1
      have h2 := r0 n
      have : y (z n i h) / r n - h = (y (z n i h) - r n * h) / r n := by field_simp
      rw [this, abs_div, abs_of_pos h2, div_lt_iff₀ h2]; exact h1).mono_left la
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun n => max (max |V (z n 0 1)| |V (z n 0 (-1))|)
    (max |V (z n 3 1)| |V (z n 3 (-1))|) := ⟨_, rfl⟩
  have i1 : |(1:ℝ)| ≤ 1 := by norm_num
  have i2 : |(-1:ℝ)| ≤ 1 := by norm_num
  have c0 : ∀ n, 0 < c n := by
    intro n; rw [hc]
    exact lt_max_of_lt_left (lt_max_of_lt_left (abs_pos.mpr ((hz n 0 1 i1).2.2.2.2.1 one_ne_zero)))
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin 4 → ℝ → ℕ → ℝ, φ = fun i h n => V (z n i h) / c n := ⟨_, rfl⟩
  have b1 : ∀ i, (i = 0 ∨ i = 3) → ∀ h, (h = 1 ∨ h = -1) → ∀ n, |φ i h n| ≤ 1 := by
    intro i hi h hh n
    rw [hφ]
    try simp only
    rw [abs_div, abs_of_pos (c0 n), div_le_one (c0 n), hc]
    rcases hi with rfl | rfl <;> rcases hh with rfl | rfl <;> simp
  -- comparison in one cluster
  have mono_ev : ∀ i j, i ≠ j → ∀ h h', |h| ≤ 1 → |h'| ≤ 1 → h < h' →
      ∀ᶠ n in l, (U (z n i h') - U (P j)) / (U (P i) - U (P j)) * φ i h n
        ≤ (U (z n i h) - U (P j)) / (U (P i) - U (P j)) * φ i h' n := by
    intro i j hij h h' a1 a2 hh
    rw [hφ]; try simp only
    rcases lt_or_gt_of_ne hij with g | g
    · have E := tri_ev x y U V Z l W r c r0 c0 (fun _ => P j) (fun n => z n i h') (fun n => z n i h)
        (fun _ => hP j) (fun n => (hz n i h' a2).1) (fun n => (hz n i h a1).1) _ _ _ 0 h' h
        tendsto_const_nhds (tx i h' a2) (tx i h a1) (by simp [hy]) (ty i h' a2) (ty i h a1)
        (by nlinarith [hx i j g])
      filter_upwards [E] with n hn
      have q := hUm i j g
      rw [hV] at hn
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_right_of_neg (by linarith)]
      simp only [zero_div, mul_zero] at hn
      linarith
    · have E := tri_ev x y U V Z l W r c r0 c0 (fun _ => P j) (fun n => z n i h) (fun n => z n i h')
        (fun _ => hP j) (fun n => (hz n i h a1).1) (fun n => (hz n i h' a2).1) _ _ _ 0 h h'
        tendsto_const_nhds (tx i h a1) (tx i h' a2) (by simp [hy]) (ty i h a1) (ty i h' a2)
        (by nlinarith [hx j i g])
      filter_upwards [E] with n hn
      have q := hUm j i g
      rw [hV] at hn
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
      simp only [zero_div, mul_zero] at hn
      linarith
  have coef : ∀ i j, i ≠ j → ∀ h, |h| ≤ 1 →
      Tendsto (fun n => (U (z n i h) - U (P j)) / (U (P i) - U (P j))) l (𝓝 1) := by
    intro i j hij h hh
    have := ((tU i h hh).sub_const (U (P j))).div_const (U (P i) - U (P j))
    rwa [div_self (sub_ne_zero.mpr (hU i j hij))] at this
  -- comparison across three clusters
  have T_up : ∀ k, 0 < k → k < 3 → ∀ u w h, |u| ≤ 1 → |w| ≤ 1 → |h| ≤ 1 →
      (x (P 3) - x (P 0)) * h < (x (P 3) - x (P k)) * u + (x (P k) - x (P 0)) * w →
      ∀ᶠ n in l, 0 ≤ (U (z n k h) - U (z n 0 u))*(φ 3 w n) + (U (z n 3 w) - U (z n k h))*(φ 0 u n)
      - (U (z n 3 w) - U (z n 0 u))*(φ k h n) := by
    intro k _ _ u w h a1 a2 a3 hh
    have E := tri_ev x y U V Z l W r c r0 c0 (fun n => z n 0 u) (fun n => z n k h) (fun n => z n 3 w)
      (fun n => (hz n 0 u a1).1) (fun n => (hz n k h a3).1) (fun n => (hz n 3 w a2).1) _ _ _ u h w
      (tx 0 u a1) (tx k h a3) (tx 3 w a2) (ty 0 u a1) (ty k h a3) (ty 3 w a2) (by linarith)
    rw [hφ]; exact E
  have T_dn : ∀ k, 0 < k → k < 3 → ∀ u w h, |u| ≤ 1 → |w| ≤ 1 → |h| ≤ 1 →
      (x (P 3) - x (P k)) * u + (x (P k) - x (P 0)) * w < (x (P 3) - x (P 0)) * h →
      ∀ᶠ n in l, (U (z n k h) - U (z n 0 u))*(φ 3 w n) + (U (z n 3 w) - U (z n k h))*(φ 0 u n)
      - (U (z n 3 w) - U (z n 0 u))*(φ k h n) ≤ 0 := by
    intro k _ _ u w h a1 a2 a3 hh
    have E := tri_ev x y U V Z l W r c r0 c0 (fun n => z n 3 w) (fun n => z n k h) (fun n => z n 0 u)
      (fun n => (hz n 3 w a2).1) (fun n => (hz n k h a3).1) (fun n => (hz n 0 u a1).1) _ _ _ w h u
      (tx 3 w a2) (tx k h a3) (tx 0 u a1) (ty 3 w a2) (ty k h a3) (ty 0 u a1) (by linarith)
    rw [hφ]; filter_upwards [E] with n hn
    try simp only at hn ⊢
    linarith
  have bd03 : ∀ i, (i = 0 ∨ i = 3) → ∀ h, |h| ≤ 1 → ∀ᶠ n in l, |φ i h n| ≤ 3 := by
    intro i hi h hh
    obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by rcases hi with rfl | rfl; exacts [⟨3, by decide⟩, ⟨0, by decide⟩]
    by_cases e1 : h = 1
    · exact Eventually.of_forall fun n => (b1 i hi h (Or.inl e1) n).trans (by norm_num)
    by_cases e2 : h = -1
    · exact Eventually.of_forall fun n => (b1 i hi h (Or.inr e2) n).trans (by norm_num)
    have l1 : h < 1 := lt_of_le_of_ne (abs_le.mp hh).2 e1
    have l2 : -1 < h := lt_of_le_of_ne (abs_le.mp hh).1 (Ne.symm e2)
    filter_upwards [mono_ev i j hij h 1 hh i1 l1, mono_ev i j hij (-1) h i2 hh l2,
      (coef i j hij h hh).eventually (Icc_mem_nhds (show (4/5:ℝ) < 1 by norm_num) (show (1:ℝ) < 6/5 by norm_num)),
      (coef i j hij 1 i1).eventually (Icc_mem_nhds (show (4/5:ℝ) < 1 by norm_num) (show (1:ℝ) < 6/5 by norm_num)),
      (coef i j hij (-1) i2).eventually (Icc_mem_nhds (show (4/5:ℝ) < 1 by norm_num) (show (1:ℝ) < 6/5 by norm_num))]
      with n q1 q2 q3 q4 q5
    have d1 := abs_le.mp (b1 i hi 1 (Or.inl rfl) n)
    have d2 := abs_le.mp (b1 i hi (-1) (Or.inr rfl) n)
    obtain ⟨A, hA⟩ : ∃ A, A = (U (z n i h) - U (P j)) / (U (P i) - U (P j)) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ A, A = (U (z n i 1) - U (P j)) / (U (P i) - U (P j)) := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ A, A = (U (z n i (-1)) - U (P j)) / (U (P i) - U (P j)) := ⟨_, rfl⟩
    rw [← hA] at q1 q2 q3
    rw [← hB] at q1 q4
    rw [← hC] at q2 q5
    obtain ⟨q3, q3'⟩ := q3
    obtain ⟨q4, q4'⟩ := q4
    obtain ⟨q5, q5'⟩ := q5
    rw [abs_le]
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith
    · by_contra hcon
      push Not at hcon
      nlinarith
  have bdk : ∀ k, 0 < k → k < 3 → ∀ h, |h| < 1 → ∀ᶠ n in l, |φ k h n| ≤ 3 := by
    intro k k0 k3 h hh
    obtain ⟨g1, g2⟩ := abs_lt.mp hh
    have o1 := hx 0 k k0
    have o2 := hx k 3 k3
    have u1 := hUm 0 k k0
    have u2 := hUm k 3 k3
    have cc : ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ n in l, 0 < U (z n k h) - U (z n 0 s) ∧ 0 < U (z n 3 s) - U (z n k h) := by
      intro s hs
      exact (((tU k h hh.le).sub (tU 0 s hs)).eventually (lt_mem_nhds (by linarith))).and
        (((tU 3 s hs).sub (tU k h hh.le)).eventually (lt_mem_nhds (by linarith)))
    filter_upwards [T_up k k0 k3 1 1 h i1 i1 hh.le (by nlinarith),
      T_dn k k0 k3 (-1) (-1) h i2 i2 hh.le (by nlinarith), cc 1 i1, cc (-1) i2] with n q1 q2 q3 q4
    have d1 := (abs_le.mp (b1 0 (Or.inl rfl) 1 (Or.inl rfl) n)).2
    have d2 := (abs_le.mp (b1 3 (Or.inr rfl) 1 (Or.inl rfl) n)).2
    have d3 := (abs_le.mp (b1 0 (Or.inl rfl) (-1) (Or.inr rfl) n)).1
    have d4 := (abs_le.mp (b1 3 (Or.inr rfl) (-1) (Or.inr rfl) n)).1
    rw [abs_le]
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg q4.1.le (sub_nonneg.mpr d4), mul_nonneg q4.2.le (sub_nonneg.mpr d3),
        mul_pos (add_pos q4.1 q4.2) (sub_pos.mpr hcon)]
    · by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg q3.1.le (sub_nonneg.mpr d2), mul_nonneg q3.2.le (sub_nonneg.mpr d1),
        mul_pos (add_pos q3.1 q3.2) (sub_pos.mpr hcon)]
  have exL : ∀ i h, ∃ L : ℝ, (∀ᶠ n in l, |φ i h n| ≤ 3) → |L| ≤ 3 ∧ Tendsto (φ i h) l (𝓝 L) := by
    intro i h
    by_cases hb : ∀ᶠ n in l, |φ i h n| ≤ 3
    · rw [hl] at hb ⊢
      obtain ⟨L, h1, h2⟩ := ex_lim _ hb
      exact ⟨L, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hb⟩
  choose L hL using exL
  have Lmono : ∀ i j, i ≠ j → ∀ h h', |h| ≤ 1 → |h'| ≤ 1 → h ≤ h' → (∀ᶠ n in l, |φ i h n| ≤ 3) →
      (∀ᶠ n in l, |φ i h' n| ≤ 3) → L i h ≤ L i h' := by
    intro i j hij h h' a1 a2 hh b b'
    rcases hh.eq_or_lt with rfl | hh
    · exact le_rfl
    have := le_of_tendsto_of_tendsto ((coef i j hij h' a2).mul (hL i h b).2)
      ((coef i j hij h a1).mul (hL i h' b').2) (mono_ev i j hij h h' a1 a2 hh)
    simpa using this
  have L0 : ∀ i, (∀ᶠ n in l, |φ i 0 n| ≤ 3) → L i 0 = 0 := by
    intro i hb
    refine tendsto_nhds_unique (hL i 0 hb).2 ?_
    have : φ i 0 = fun _ => 0 := by
      funext n; rw [hφ]; try simp only
      rw [(hz n i 0 (by norm_num)).2.2.2.2.2 rfl, zero_div]
    rw [this]; exact tendsto_const_nhds
  obtain ⟨cl, hcl⟩ : ∃ cl : ℝ → ℝ, cl = fun h => max (-1) (min 1 h) := ⟨_, rfl⟩
  have cl1 : ∀ h, |cl h| ≤ 1 := by
    intro h; rw [hcl, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have cl2 : ∀ h, |h| ≤ 1 → cl h = h := by
    intro h hh; rw [hcl]; try simp only
    rw [min_eq_right (abs_le.mp hh).2, max_eq_right (abs_le.mp hh).1]
  have clm : Monotone cl := by
    rw [hcl]; intro a b hab
    exact max_le_max le_rfl (min_le_min le_rfl hab)
  have mE : ∀ i, (i = 0 ∨ i = 3) → Monotone (fun h => L i (cl h)) := by
    intro i hi a b hab
    obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by rcases hi with rfl | rfl; exacts [⟨3, by decide⟩, ⟨0, by decide⟩]
    exact Lmono i j hij _ _ (cl1 a) (cl1 b) (clm hab) (bd03 i hi _ (cl1 a)) (bd03 i hi _ (cl1 b))
  have zz : |(0:ℝ)| ≤ 1 := by norm_num
  have main : ∀ k, 0 < k → k < 3 → ∃ m0 m3 c, 0 < c ∧ 0 < m0 ∧ 0 < m3 ∧
      (∀ u, |u| < c → L 0 (cl u) = m0*u) ∧ (∀ u, |u| < c → L 3 (cl u) = m3*u) ∧
      (U (P 3) - U (P k))*m0*(x (P k) - x (P 0)) = (U (P k) - U (P 0))*m3*(x (P 3) - x (P k)) := by
    intro k k0 k3
    have o1 := hx 0 k k0
    have o2 := hx k 3 k3
    have u1 := hUm 0 k k0
    have u2 := hUm k 3 k3
    have o3 : 0 < x (P 3) - x (P 0) := by linarith
    have u3 : 0 < U (P 3) - U (P 0) := by linarith
    have k3' : k ≠ 3 := k3.ne
    obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun h => if 1 ≤ h then 3 else if h ≤ -1 then -3 else L k h := ⟨_, rfl⟩
    have K1 : ∀ h, |h| < 1 → K h = L k h := by
      intro h hh; rw [hK]; try simp only
      rw [if_neg (not_le.mpr (abs_lt.mp hh).2), if_neg (not_le.mpr (abs_lt.mp hh).1)]
    have mK : Monotone K := by
      intro a b hab
      by_cases a1 : 1 ≤ a
      · rw [hK]; try simp only; rw [if_pos a1, if_pos (a1.trans hab)]
      by_cases b2 : b ≤ -1
      · rw [hK]; try simp only
        rw [if_neg a1, if_pos (hab.trans b2), if_neg (by linarith), if_pos b2]
      push Not at a1 b2
      by_cases b1 : 1 ≤ b
      · by_cases a2 : a ≤ -1
        · rw [hK]; try simp only; rw [if_neg (by linarith), if_pos a2, if_pos b1]; norm_num
        · push Not at a2
          have := (abs_le.mp (hL k a (bdk k k0 k3 a (abs_lt.mpr ⟨a2, a1⟩))).1).2
          rw [K1 a (abs_lt.mpr ⟨a2, a1⟩), hK]; try simp only; rw [if_pos b1]; exact this
      · push Not at b1
        by_cases a2 : a ≤ -1
        · have := (abs_le.mp (hL k b (bdk k k0 k3 b (abs_lt.mpr ⟨b2, b1⟩))).1).1
          rw [K1 b (abs_lt.mpr ⟨b2, b1⟩), hK]; try simp only; rw [if_neg (by linarith), if_pos a2]; exact this
        · push Not at a2
          have ha := abs_lt.mpr ⟨a2, a1⟩
          have hb := abs_lt.mpr ⟨b2, b1⟩
          rw [K1 a ha, K1 b hb]
          exact Lmono k 3 k3' a b ha.le hb.le hab (bdk k k0 k3 a ha) (bdk k k0 k3 b hb)
    have TT : ∀ u w h, |u| ≤ 1 → |w| ≤ 1 → |h| < 1 → Tendsto (fun n =>
        (U (z n k h) - U (z n 0 u))*(φ 3 w n) + (U (z n 3 w) - U (z n k h))*(φ 0 u n)
        - (U (z n 3 w) - U (z n 0 u))*(φ k h n)) l (𝓝 ((U (P k) - U (P 0)) * L 3 w
          + (U (P 3) - U (P k)) * L 0 u - (U (P 3) - U (P 0)) * L k h)) := by
      intro u w h a1 a2 a3
      exact ((((tU k h a3.le).sub (tU 0 u a1)).mul (hL 3 w (bd03 3 (Or.inr rfl) w a2)).2).add
        (((tU 3 w a2).sub (tU k h a3.le)).mul (hL 0 u (bd03 0 (Or.inl rfl) u a1)).2)).sub
        (((tU 3 w a2).sub (tU 0 u a1)).mul (hL k h (bdk k k0 k3 h a3)).2)
    obtain ⟨m0, m3, c', h1, h2, h3, h4, h5, h6⟩ := tri_lin
      ((x (P 3) - x (P k))/(x (P 3) - x (P 0))) ((x (P k) - x (P 0))/(x (P 3) - x (P 0)))
      ((U (P 3) - U (P k))/(U (P 3) - U (P 0))) ((U (P k) - U (P 0))/(U (P 3) - U (P 0)))
      (div_pos (by linarith) o3) (div_pos (by linarith) o3) (by field_simp; ring)
      (div_pos (by linarith) u3) (div_pos (by linarith) u3)
      (fun h => L 0 (cl h)) (fun h => L 3 (cl h)) K (mE 0 (Or.inl rfl)) (mE 3 (Or.inr rfl)) mK
      (by
        intro u w h a1 a2 a3 hh
        try simp only
        rw [cl2 u a1, cl2 w a2, K1 h a3]
        have q : (x (P 3) - x (P 0)) * h < (x (P 3) - x (P k)) * u + (x (P k) - x (P 0)) * w := by
          have : (x (P 3) - x (P k)) / (x (P 3) - x (P 0)) * u + (x (P k) - x (P 0)) / (x (P 3) - x (P 0)) * w
            = ((x (P 3) - x (P k)) * u + (x (P k) - x (P 0)) * w) / (x (P 3) - x (P 0)) := by ring
          rw [this, lt_div_iff₀ o3] at hh; linarith
        have := ge_of_tendsto (TT u w h a1 a2 a3) (T_up k k0 k3 u w h a1 a2 a3.le q)
        have e : (U (P 3) - U (P k)) / (U (P 3) - U (P 0)) * L 0 u + (U (P k) - U (P 0)) / (U (P 3) - U (P 0)) * L 3 w
          = ((U (P 3) - U (P k)) * L 0 u + (U (P k) - U (P 0)) * L 3 w) / (U (P 3) - U (P 0)) := by ring
        rw [e, le_div_iff₀ u3]; linarith)
      (by
        intro u w h a1 a2 a3 hh
        try simp only
        rw [cl2 u a1, cl2 w a2, K1 h a3]
        have q : (x (P 3) - x (P k)) * u + (x (P k) - x (P 0)) * w < (x (P 3) - x (P 0)) * h := by
          have : (x (P 3) - x (P k)) / (x (P 3) - x (P 0)) * u + (x (P k) - x (P 0)) / (x (P 3) - x (P 0)) * w
            = ((x (P 3) - x (P k)) * u + (x (P k) - x (P 0)) * w) / (x (P 3) - x (P 0)) := by ring
          rw [this, div_lt_iff₀ o3] at hh; linarith
        have := le_of_tendsto (TT u w h a1 a2 a3) (T_dn k k0 k3 u w h a1 a2 a3.le q)
        have e : (U (P 3) - U (P k)) / (U (P 3) - U (P 0)) * L 0 u + (U (P k) - U (P 0)) / (U (P 3) - U (P 0)) * L 3 w
          = ((U (P 3) - U (P k)) * L 0 u + (U (P k) - U (P 0)) * L 3 w) / (U (P 3) - U (P 0)) := by ring
        rw [e, div_le_iff₀ u3]; linarith)
      (by
          rw [cl2 0 zz]
          exact L0 0 (bd03 0 (Or.inl rfl) 0 zz))
      (by
          rw [cl2 0 zz]
          exact L0 3 (bd03 3 (Or.inr rfl) 0 zz))
      (by rw [K1 0 (by norm_num)]; exact L0 k (bdk k k0 k3 0 (by norm_num)))
      (by
        try simp only
        rw [cl2 1 i1, cl2 (-1) i2]
        by_contra hcon
        push Not at hcon
        obtain ⟨y1, y2, y3, y4⟩ := hcon
        have t1 := (hL 0 1 (bd03 0 (Or.inl rfl) 1 i1)).2
        have t2 := (hL 0 (-1) (bd03 0 (Or.inl rfl) (-1) i2)).2
        have t3 := (hL 3 1 (bd03 3 (Or.inr rfl) 1 i1)).2
        have t4 := (hL 3 (-1) (bd03 3 (Or.inr rfl) (-1) i2)).2
        rw [y1] at t1; rw [y2] at t2; rw [y3] at t3; rw [y4] at t4
        have t := (t1.abs.max t2.abs).max (t3.abs.max t4.abs)
        have e : (fun n => max (max |φ 0 1 n| |φ 0 (-1) n|) (max |φ 3 1 n| |φ 3 (-1) n|)) = fun _ => (1:ℝ) := by
          funext n
          rw [hφ]; try simp only
          have c1 := c0 n
          rw [abs_div, abs_div, abs_div, abs_div, abs_of_pos c1, max_div_div_right c1.le,
            max_div_div_right c1.le, max_div_div_right c1.le]
          have : max (max |V (z n 0 1)| |V (z n 0 (-1))|) (max |V (z n 3 1)| |V (z n 3 (-1))|) = c n := by
            rw [hc]
          rw [this, div_self c1.ne']
        rw [e] at t
        have := tendsto_nhds_unique t tendsto_const_nhds
        simp at this)
    refine ⟨m0, m3, c', h1, h2, h3, h4, h5, ?_⟩
    have o3' := o3.ne'
    have u3' := u3.ne'
    have h7 : (U (P 3) - U (P k)) / (U (P 3) - U (P 0)) * m0 * ((x (P k) - x (P 0)) / (x (P 3) - x (P 0)))
        = ((U (P 3) - U (P k)) * m0 * (x (P k) - x (P 0))) / ((U (P 3) - U (P 0)) * (x (P 3) - x (P 0))) := by
      field_simp
    have h8 : (U (P k) - U (P 0)) / (U (P 3) - U (P 0)) * m3 * ((x (P 3) - x (P k)) / (x (P 3) - x (P 0)))
        = ((U (P k) - U (P 0)) * m3 * (x (P 3) - x (P k))) / ((U (P 3) - U (P 0)) * (x (P 3) - x (P 0))) := by
      field_simp
    rw [h7, h8, div_left_inj' (mul_ne_zero u3' o3')] at h6
    exact h6
  obtain ⟨m0, m3, d, d0, h0, h3, f1, f2, e1⟩ := main 1 (by decide) (by decide)
  obtain ⟨m0', m3', d', d0', h0', h3', f1', f2', e2⟩ := main 2 (by decide) (by decide)
  have dm : 0 < min d d' / 2 := by have := lt_min d0 d0'; linarith
  have j1 : |min d d' / 2| < d := by
    rw [abs_of_pos dm]; have := min_le_left d d'; linarith
  have j2 : |min d d' / 2| < d' := by
    rw [abs_of_pos dm]; have := min_le_right d d'; linarith
  have g1 : m0 = m0' := mul_right_cancel₀ dm.ne' ((f1 _ j1).symm.trans (f1' _ j2))
  have g2 : m3 = m3' := mul_right_cancel₀ dm.ne' ((f2 _ j1).symm.trans (f2' _ j2))
  rw [← g1, ← g2] at e2
  exact cross_of_slopes m0 m3 _ _ _ _ _ _ _ _ h0 h3 e1 e2

theorem prop_all (S : Set Point) (hS : 1 < dimH S) (f : Point → Point)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0)
    (hf : ∀ x ∈ S, ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (liftPoint x) = c • liftPoint (f x))
    (x y : Point) (H : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b x
      * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) y) :
    ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (liftPoint x) = c • liftPoint y := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, u = M⁻¹.mulVec (liftPoint y) := ⟨_, rfl⟩
  have hMu : M.mulVec u = liftPoint y := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec]
  -- determinant with u
  obtain ⟨d, hd⟩ : ∃ d : Point → Point → ℝ, d = fun a b => (a 0*(b 1) - a 1*(b 0))*u 2
      + (a 1 - b 1)*u 0 - (a 0 - b 0)*u 1 := ⟨_, rfl⟩
  have key : ∀ a b : Point, ∀ ca cb : ℝ, M.mulVec (liftPoint a) = ca • liftPoint (f a) →
      M.mulVec (liftPoint b) = cb • liftPoint (f b) →
      ca * cb * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) y = M.det * d a b := by
    intro a b ca cb ha hb
    have a0 := congrFun ha 0
    have a1 := congrFun ha 1
    have a2 := congrFun ha 2
    have b0 := congrFun hb 0
    have b1 := congrFun hb 1
    have b2 := congrFun hb 2
    have y0 := congrFun hMu 0
    have y1 := congrFun hMu 1
    have y2 := congrFun hMu 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, liftPoint] at a0 a1 a2 b0 b1 b2 y0 y1 y2
    have e : ca * cb * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) y
        = (ca * f a 0) * ((cb * f b 1) * 1 - cb * y 1) - (ca * f a 1) * ((cb * f b 0) * 1 - cb * y 0)
          + ca * ((cb * f b 0) * y 1 - (cb * f b 1) * y 0) := by
      simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
    rw [e, ← a0, ← a1, ← a2, ← b0, ← b1, ← b2, ← y0, ← y1, ← y2, hd, Matrix.det_fin_three]
    rw [← sub_eq_zero]
    simp only
    ring
  -- constant sign pieces
  obtain ⟨S', σ, hS', hσ, H'⟩ : ∃ (S' : Set Point) (σ : ℝ), 1 < dimH S' ∧ σ ≠ 0 ∧
      ∀ a ∈ S', ∀ b ∈ S', 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b x * (σ * d a b) := by
    have hcov : S ⊆ {a | a ∈ S ∧ ∃ c : ℝ, 0 < c ∧ M.mulVec (liftPoint a) = c • liftPoint (f a)}
        ∪ {a | a ∈ S ∧ ∃ c : ℝ, c < 0 ∧ M.mulVec (liftPoint a) = c • liftPoint (f a)} := by
      intro a ha
      obtain ⟨c, c0, hc⟩ := hf a ha
      rcases lt_or_gt_of_ne c0 with h | h
      · exact Or.inr ⟨ha, c, h, hc⟩
      · exact Or.inl ⟨ha, c, h, hc⟩
    have h1 := hS.trans_le (dimH_mono hcov)
    rw [dimH_union, lt_max_iff] at h1
    rcases h1 with h1 | h1
    · refine ⟨_, M.det, h1, hM, ?_⟩
      rintro a ⟨ha, ca, c0, hca⟩ b ⟨hb, cb, c1, hcb⟩
      rw [← key a b ca cb hca hcb]
      have := mul_nonneg (mul_pos c0 c1).le (H a ha b hb)
      linarith
    · refine ⟨_, M.det, h1, hM, ?_⟩
      rintro a ⟨ha, ca, c0, hca⟩ b ⟨hb, cb, c1, hcb⟩
      rw [← key a b ca cb hca hcb]
      have := mul_nonneg (mul_pos_of_neg_of_neg c0 c1).le (H a ha b hb)
      linarith
  have fin : ∀ τ : ℝ, τ ≠ 0 → (∃ a ∈ S', ∃ b ∈ S', Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b x * (τ * d a b) < 0) →
      (∃ a ∈ S', ∃ b ∈ S', 0 < Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b x * (τ * d a b)) → False := by
    rintro τ h0 ⟨a, ha, b, hb, h1⟩ ⟨a', ha', b', hb', h2⟩
    have g1 := H' a ha b hb
    have g2 := H' a' ha' b' hb'
    have e : ∀ p q : Point, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt p q x * (σ * d p q)
        = (σ/τ) * (Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt p q x * (τ * d p q)) := by
      intro p q; field_simp
    rw [e] at g1 g2
    rcases lt_or_gt_of_ne (div_ne_zero hσ h0) with h | h
    · nlinarith
    · nlinarith
  by_cases u2 : u 2 = 0
  · exfalso
    have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : u = 0 := by funext i; fin_cases i <;> simp [hcon.1, hcon.2, u2]
      rw [this, Matrix.mulVec_zero] at hMu
      have := congrFun hMu 2
      simp [liftPoint] at this
    refine fin 1 one_ne_zero ?_ ?_
    · obtain ⟨a, ha, b, hb, h⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.sep_dim_inf S' hS' x (u 0) (u 1) hu01
      refine ⟨a, ha, b, hb, ?_⟩
      rw [hd]; simp only; rw [u2]
      convert h using 2; ring
    · obtain ⟨a, ha, b, hb, h⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.sep_dim_inf S' hS' x (-u 0) (-u 1)
        (by simpa using hu01)
      refine ⟨a, ha, b, hb, ?_⟩
      rw [hd]; simp only; rw [u2]
      have : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b x * (1 * ((a 0*(b 1) - a 1*(b 0))*0
        + (a 1 - b 1)*u 0 - (a 0 - b 0)*u 1)) = -(Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b x
          * ((b 0 - a 0) * (-u 1) - (b 1 - a 1) * (-u 0))) := by ring
      rw [this]; linarith
  obtain ⟨p, hp⟩ : ∃ p : Point, p = ![u 0 / u 2, u 1 / u 2] := ⟨_, rfl⟩
  have p0 : u 0 = u 2 * p 0 := by rw [hp]; simp; field_simp
  have p1 : u 1 = u 2 * p 1 := by rw [hp]; simp; field_simp
  have dp : ∀ a b, d a b = u 2 * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b p := by
    intro a b; rw [hd]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; rw [p0, p1]; ring
  have ul : u = u 2 • liftPoint p := by
    funext i; fin_cases i
    · simpa [liftPoint] using p0
    · simpa [liftPoint] using p1
    · simp [liftPoint]
  by_cases hxp : x = p
  · refine ⟨(u 2)⁻¹, inv_ne_zero u2, ?_⟩
    have : liftPoint x = (u 2)⁻¹ • u := by
      rw [ul, smul_smul]; simp [liftPoint, hxp, u2]
    rw [this, Matrix.mulVec_smul, hMu]
  · exfalso
    have e : ∀ a b, (u 2)⁻¹ * d a b = Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b p := by
      intro a b; rw [dp]; field_simp
    refine fin (u 2)⁻¹ (inv_ne_zero u2) ?_ ?_
    · obtain ⟨a, ha, b, hb, h⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.sep_dim S' hS' x p hxp
      exact ⟨a, ha, b, hb, by rw [e]; exact h⟩
    · have hne : p 0 - x 0 ≠ 0 ∨ p 1 - x 1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hxp (by funext i; fin_cases i <;> simp <;> linarith [hcon.1, hcon.2])
      obtain ⟨a, ha, b, hb, h⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.same_dim S' hS' x p _ _ hne (by ring)
      exact ⟨a, ha, b, hb, by rw [e]; exact h⟩

open Filter Topology MeasureTheory in
/-- Monotone relation: differentiable off a null set of abscissas. -/
theorem mono_diff (Z : Set Point) (s τ : Point → ℝ) (hb : ∀ z ∈ Z, |τ z| ≤ 2)
    (hm : ∀ z ∈ Z, ∀ z' ∈ Z, s z < s z' → τ z ≤ τ z') :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ z0 ∈ Z, s z0 ∉ N → ∃ g : ℝ, 0 ≤ g ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ Z, |s z - s z0| < δ → |τ z - τ z0 - g * (s z - s z0)| ≤ ε * |s z - s z0| := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => sSup ({-2} ∪ τ '' {z | z ∈ Z ∧ s z ≤ t}) := ⟨_, rfl⟩
  have bdd : ∀ t, BddAbove ({-2} ∪ τ '' {z | z ∈ Z ∧ s z ≤ t}) := by
    intro t; refine ⟨2, ?_⟩
    rintro v (h | ⟨z, ⟨hz, _⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.mp h]; norm_num
    · exact (abs_le.mp (hb z hz)).2
  have mG : Monotone G := by
    intro a b hab; rw [hG]
    refine csSup_le_csSup (bdd b) ⟨-2, Or.inl rfl⟩ ?_
    rintro v (h | ⟨z, ⟨hz, h1⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, ⟨hz, h1.trans hab⟩, rfl⟩
  have up : ∀ z ∈ Z, τ z ≤ G (s z) := by
    intro z hz; rw [hG]; exact le_csSup (bdd _) (Or.inr ⟨z, ⟨hz, le_rfl⟩, rfl⟩)
  have lo : ∀ z ∈ Z, ∀ t < s z, G t ≤ τ z := by
    intro z hz t ht; rw [hG]
    refine csSup_le ⟨-2, Or.inl rfl⟩ ?_
    rintro v (h | ⟨z', ⟨hz', h1⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.mp h]; exact (abs_le.mp (hb z hz)).1
    · exact hm z' hz' z hz (h1.trans_lt ht)
  refine ⟨{t | ¬ DifferentiableAt ℝ G t}, mG.ae_differentiableAt, fun z0 h0 hN => ?_⟩
  have hd : DifferentiableAt ℝ G (s z0) := not_not.mp hN
  have e0 : τ z0 = G (s z0) := by
    refine le_antisymm (up z0 h0) ?_
    have h1 : Tendsto G (𝓝[<] (s z0)) (𝓝 (G (s z0))) := hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with t ht using lo z0 h0 t ht)
  refine ⟨deriv G (s z0), mG.deriv_nonneg, fun ε ε0 => ?_⟩
  have g0 : 0 ≤ deriv G (s z0) := mG.deriv_nonneg
  obtain ⟨g, hg⟩ : ∃ g, g = deriv G (s z0) := ⟨_, rfl⟩
  have h2 := (hasDerivAt_iff_isLittleO.mp hd.hasDerivAt).def (show 0 < ε/4 by linarith)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp h2
  rw [← hg] at hδ g0 ⊢
  simp only [smul_eq_mul, Real.norm_eq_abs, Real.dist_eq] at hδ
  refine ⟨δ/2, by linarith, fun z hz hzd => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = s z - s z0 := ⟨_, rfl⟩
  have sz : s z = s z0 + t := by rw [ht]; ring
  rw [← ht] at hzd ⊢
  by_cases t0 : t = 0
  · have : τ z = τ z0 := by
      refine le_antisymm ?_ ?_
      · rw [e0]; have := up z hz; rwa [sz, t0, add_zero] at this
      · rw [e0]
        have h1 : Tendsto G (𝓝[<] (s z0)) (𝓝 (G (s z0))) := hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto h1 ?_
        filter_upwards [self_mem_nhdsWithin] with t' ht'
        exact lo z hz t' (by rw [sz, t0, add_zero]; exact ht')
    rw [this, t0]; simp
  have at0 : 0 < |t| := abs_pos.mpr t0
  obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ * g ≤ ε/4 := by
    refine ⟨min 1 (ε/4/(g+1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ (ε/4/(g+1)) * g := mul_le_mul_of_nonneg_right (min_le_right _ _) g0
      _ ≤ ε/4 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = κ * |t| := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ |t| := by rw [hw]; nlinarith
  have tt : |t - w| ≤ 2 * |t| := by
    have := abs_sub t w
    rw [abs_of_pos w0] at this; linarith
  have a1 := hδ (y := s z) (by rw [← ht]; linarith)
  have es : s z - w - s z0 = t - w := by rw [sz]; ring
  have a2 := hδ (y := s z - w) (by rw [es]; linarith)
  rw [es] at a2
  have b1 := up z hz
  have b2 := lo z hz (s z - w) (by linarith)
  rw [← ht] at a1
  have c1 := abs_le.mp a1
  have c2 := abs_le.mp (a2.trans (mul_le_mul_of_nonneg_left tt (by linarith : (0:ℝ) ≤ ε/4)))
  have c4 : w * g ≤ ε/4 * |t| := by
    rw [hw]
    calc κ * |t| * g = κ * g * |t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right κ2 at0.le
  have c5 := mul_pos ε0 at0
  rw [e0, abs_le]
  constructor <;> nlinarith

open Filter Topology MeasureTheory in
/-- Anchor a : off a null set of slopes, cross products with the anchor are differentiable. -/
theorem anchor_diff (K : Set Point) (f : Point → Point) (hc : ContinuousOn f K)
    (hi : Set.InjOn f K)
    (W : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b c
      * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (f c)) (a : Point) (ha : a ∈ K) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ z0 ∈ K, z0 0 ≠ a 0 → (z0 1 - a 1)/(z0 0 - a 0) ∉ N →
      ∃ g : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
        |Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f z0) (f z)
          - g * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z0 z| ≤ ε * dist z z0 := by
  -- charts: e source side, (p,q,k) target chart
  have chart : ∀ e : ℝ, e ≠ 0 → ∀ p q : ℝ, ∃ N : Set ℝ, volume N = 0 ∧
      ∀ z0 ∈ K, 0 < e * (z0 0 - a 0) → (z0 1 - a 1)/(z0 0 - a 0) ∉ N →
      0 < p * (f z0 0 - f a 0) + q * (f z0 1 - f a 1) →
      |p * (f z0 1 - f a 1) - q * (f z0 0 - f a 0)| < 2 * (p * (f z0 0 - f a 0) + q * (f z0 1 - f a 1)) →
      (p*p + q*q = 1) →
      ∃ g : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
        |Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f z0) (f z)
          - g * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z0 z| ≤ ε * dist z z0 := by
    intro e e0 p q
    by_cases pq : p*p + q*q = 1
    swap
    · exact ⟨∅, measure_empty, fun _ _ _ _ _ _ h => absurd h pq⟩
    obtain ⟨A, hA⟩ : ∃ A : Point → ℝ, A = fun z => p * (f z 0 - f a 0) + q * (f z 1 - f a 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : Point → ℝ, B = fun z => p * (f z 1 - f a 1) - q * (f z 0 - f a 0) := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : Point → ℝ, X = fun z => z 0 - a 0 := ⟨_, rfl⟩
    have tgt : ∀ z z', Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f z) (f z') = A z * B z' - B z * A z' := by
      intro z z'
      rw [hA, hB]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]
      linear_combination (-((f z 0 - f a 0) * (f z' 1 - f a 1) - (f z 1 - f a 1) * (f z' 0 - f a 0))) * pq
    have src : ∀ z z', Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z z' = X z * (z' 1 - a 1) - (z 1 - a 1) * X z' := by
      intro z z'; rw [hX]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]
    obtain ⟨Z, hZ⟩ : ∃ Z : Set Point, Z = {z | z ∈ K ∧ 0 < e * X z ∧ 0 < A z ∧ |B z| < 2 * A z} := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : Point → ℝ, S = fun z => (z 1 - a 1)/X z := ⟨_, rfl⟩
    have srcS : ∀ z ∈ Z, ∀ z' ∈ Z, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z z' = X z * X z' * (S z' - S z) := by
      intro z hz z' hz'
      rw [hZ] at hz hz'
      have h1 : X z ≠ 0 := by intro h; have := hz.2.1; rw [h] at this; simp at this
      have h2 : X z' ≠ 0 := by intro h; have := hz'.2.1; rw [h] at this; simp at this
      rw [src, hS]; field_simp
    have tgtT : ∀ z ∈ Z, ∀ z' ∈ Z, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f z) (f z')
        = A z * A z' * (B z'/A z' - B z/A z) := by
      intro z hz z' hz'
      rw [hZ] at hz hz'
      have h1 := hz.2.2.1.ne'
      have h2 := hz'.2.2.1.ne'
      rw [tgt]; field_simp
    have XX : ∀ z ∈ Z, ∀ z' ∈ Z, 0 < X z * X z' := by
      intro z hz z' hz'
      rw [hZ] at hz hz'
      have h1 := mul_pos hz.2.1 hz'.2.1
      have h2 : 0 < e * e := mul_self_pos.mpr e0
      have h3 : e * X z * (e * X z') = (e*e) * (X z * X z') := by ring
      rw [h3] at h1
      exact (mul_pos_iff_of_pos_left h2).mp h1
    obtain ⟨N, hN, hd⟩ := mono_diff Z S (fun z => B z / A z)
      (by
        intro z hz; rw [hZ] at hz
        rw [abs_div, abs_of_pos hz.2.2.1, div_le_iff₀ hz.2.2.1]; exact hz.2.2.2.le)
      (by
        intro z hz z' hz' hlt
        have w := W a ha z (by rw [hZ] at hz; exact hz.1) z' (by rw [hZ] at hz'; exact hz'.1)
        rw [srcS z hz z' hz', tgtT z hz z' hz'] at w
        have h1 := nonneg_of_mul_nonneg_right w (mul_pos (XX z hz z' hz') (sub_pos.mpr hlt))
        have h2 : 0 < A z * A z' := by rw [hZ] at hz hz'; exact mul_pos hz.2.2.1 hz'.2.2.1
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 h2))
    refine ⟨N, hN, fun z0 h0 k1 k2 k3 k4 _ => ?_⟩
    have z0Z : z0 ∈ Z := by
      rw [hZ, hA, hB, hX]; exact ⟨h0, k1, k3, k4⟩
    obtain ⟨g, g0, hg⟩ := hd z0 z0Z (by rw [hS, hX]; exact k2)
    have fc : ContinuousWithinAt f K z0 := hc z0 h0
    have f0 : Tendsto (fun z => f z 0) (𝓝[K] z0) (𝓝 (f z0 0)) := (tendsto_pi_nhds.mp fc) 0
    have f1 : Tendsto (fun z => f z 1) (𝓝[K] z0) (𝓝 (f z0 1)) := (tendsto_pi_nhds.mp fc) 1
    have cX : Tendsto X (𝓝[K] z0) (𝓝 (X z0)) := by
      rw [hX]; exact (((continuous_apply 0).sub continuous_const).tendsto z0).mono_left nhdsWithin_le_nhds
    have cy : Tendsto (fun z : Point => z 1 - a 1) (𝓝[K] z0) (𝓝 (z0 1 - a 1)) :=
      (((continuous_apply 1).sub continuous_const).tendsto z0).mono_left nhdsWithin_le_nhds
    have cA : Tendsto A (𝓝[K] z0) (𝓝 (A z0)) := by
      rw [hA]; exact ((f0.sub_const _).const_mul p).add ((f1.sub_const _).const_mul q)
    have cB : Tendsto B (𝓝[K] z0) (𝓝 (B z0)) := by
      rw [hB]; exact ((f1.sub_const _).const_mul p).sub ((f0.sub_const _).const_mul q)
    have z0' := z0Z
    rw [hZ] at z0'
    have X0 : X z0 ≠ 0 := by intro h; have := z0'.2.1; rw [h] at this; simp at this
    have cS : Tendsto S (𝓝[K] z0) (𝓝 (S z0)) := by rw [hS]; exact cy.div cX X0
    have evZ : ∀ᶠ z in 𝓝[K] z0, z ∈ Z := by
      filter_upwards [self_mem_nhdsWithin, (cX.const_mul e).eventually (lt_mem_nhds z0'.2.1),
        cA.eventually (lt_mem_nhds z0'.2.2.1),
        (cB.abs.sub (cA.const_mul 2)).eventually (gt_mem_nhds (sub_neg.mpr z0'.2.2.2))] with z y1 y2 y3 y4
      rw [hZ]; exact ⟨y1, y2, y3, sub_neg.mp y4⟩
    have hX2 : 0 < X z0 * X z0 := mul_self_pos.mpr X0
    obtain ⟨G, hG⟩ : ∃ G, G = A z0 * A z0 * g / (X z0 * X z0) := ⟨_, rfl⟩
    -- ratio functions
    have cR : Tendsto (fun z => A z0 * A z / (X z0 * X z)) (𝓝[K] z0) (𝓝 (A z0 * A z0 / (X z0 * X z0))) :=
      (cA.const_mul _).div (cX.const_mul _) hX2.ne'
    -- Dt a z0 z is Lipschitz
    obtain ⟨C, C0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ z : Point, |Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z0 z| ≤ C * dist z z0 := by
      refine ⟨|z0 0 - a 0| + |z0 1 - a 1| + 1, by positivity, fun z => ?_⟩
      have d0 : |z 0 - z0 0| ≤ dist z z0 := by rw [← Real.dist_eq]; exact dist_le_pi_dist z z0 0
      have d1 : |z 1 - z0 1| ≤ dist z z0 := by rw [← Real.dist_eq]; exact dist_le_pi_dist z z0 1
      have e1 : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z0 z = (z0 0 - a 0) * (z 1 - z0 1) - (z0 1 - a 1) * (z 0 - z0 0) := by
        simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
      rw [e1]
      calc _ ≤ |(z0 0 - a 0) * (z 1 - z0 1)| + |(z0 1 - a 1) * (z 0 - z0 0)| := abs_sub _ _
        _ = |z0 0 - a 0| * |z 1 - z0 1| + |z0 1 - a 1| * |z 0 - z0 0| := by rw [abs_mul, abs_mul]
        _ ≤ |z0 0 - a 0| * dist z z0 + |z0 1 - a 1| * dist z z0 := by gcongr
        _ ≤ _ := by have : 0 ≤ dist z z0 := dist_nonneg
                    nlinarith
    refine ⟨G, fun ε ε0 => ?_⟩
    obtain ⟨R, hR⟩ : ∃ R, R = A z0 * A z0 / (X z0 * X z0) := ⟨_, rfl⟩
    have R0 : 0 ≤ R := by rw [hR]; exact div_nonneg (mul_self_nonneg _) hX2.le
    obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η * (C * (R + 1 + g)) ≤ ε ∧ η ≤ 1 := by
      refine ⟨min 1 (ε / (C * (R+1+g))), lt_min one_pos (by positivity), ?_, min_le_left _ _⟩
      calc _ ≤ (ε / (C * (R+1+g))) * (C * (R + 1 + g)) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := by field_simp
    obtain ⟨δ, δ0, hδ⟩ := hg η η0
    have ev1 := cS.eventually (Metric.ball_mem_nhds (S z0) δ0)
    have ev2 := cR.eventually (Metric.ball_mem_nhds _ η0)
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhdsWithin_iff.mp (evZ.and (ev1.and ev2))
    refine ⟨ρ, ρ0, fun z hz hzd => ?_⟩
    obtain ⟨hzZ, h1, h2⟩ := hρ ⟨hzd, hz⟩
    have h1' : dist (S z) (S z0) < δ := h1
    rw [Real.dist_eq] at h1'
    have h3 := hδ z hzZ h1'
    have h2 : |A z0 * A z / (X z0 * X z) - A z0 * A z0 / (X z0 * X z0)| < η := by
      have h2' : dist (A z0 * A z / (X z0 * X z)) (A z0 * A z0 / (X z0 * X z0)) < η := h2
      rwa [Real.dist_eq] at h2'
    rw [← hR] at h2
    have hXX := XX z0 z0Z z hzZ
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = A z0 * A z / (X z0 * X z) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z0 z := ⟨_, rfl⟩
    rw [← hQ] at h2
    have s1 := srcS z0 z0Z z hzZ
    have t1 := tgtT z0 z0Z z hzZ
    have hA' : A z0 * A z = Q * (X z0 * X z) := by rw [hQ, div_mul_cancel₀ _ hXX.ne']
    have hGR : G = R * g := by rw [hG, hR]; ring
    have Q0 : |Q| ≤ R + 1 := by
      have h2 := abs_le.mp h2.le
      rw [abs_le]
      constructor <;> linarith
    have hEC := hC z
    rw [← hE] at hEC s1 ⊢
    have t2 : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f z0) (f z) - G * E
        = Q * ((X z0 * X z) * (B z / A z - B z0 / A z0 - g * (S z - S z0))) + (Q - R) * g * E := by
      rw [t1, hA', hGR, s1]; ring
    have t3 : |(X z0 * X z) * (B z / A z - B z0 / A z0 - g * (S z - S z0))| ≤ η * |E| := by
      rw [abs_mul (X z0 * X z), s1, abs_mul (X z0 * X z)]
      calc _ ≤ |X z0 * X z| * (η * |S z - S z0|) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = _ := by ring
    rw [t2]
    calc _ ≤ |Q * ((X z0 * X z) * (B z / A z - B z0 / A z0 - g * (S z - S z0)))| + |(Q - R) * g * E| := abs_add_le _ _
      _ ≤ (R+1) * (η * |E|) + η * g * |E| := by
          rw [abs_mul Q, abs_mul ((Q-R)*g) E, abs_mul (Q-R) g, abs_of_nonneg g0]
          gcongr
      _ = η * (R + 1 + g) * |E| := by ring
      _ ≤ η * (R + 1 + g) * (C * dist z z0) := by gcongr
      _ = η * (C * (R + 1 + g)) * dist z z0 := by ring
      _ ≤ ε * dist z z0 := by gcongr
  choose N hN hch using chart
  refine ⟨⋃ e ∈ ({1, -1} : Set ℝ), ⋃ v ∈ ({(1,0), (-1,0), (0,1), (0,-1)} : Set (ℝ × ℝ)),
    {t | ∃ h : e ≠ 0, t ∈ N e h v.1 v.2}, ?_, ?_⟩
  · refine (measure_biUnion_null_iff (Set.toFinite _).countable).mpr fun e _ => ?_
    refine (measure_biUnion_null_iff (Set.toFinite _).countable).mpr fun v _ => ?_
    by_cases h : e ≠ 0
    · exact measure_mono_null (fun t ht => ht.2) (hN e h v.1 v.2)
    · exact measure_mono_null (fun t ht => absurd ht.1 h) measure_empty
  · intro z0 h0 hne hNz
    have hfa : f z0 ≠ f a := fun h => hne (by rw [hi h0 ha h])
    obtain ⟨e, he, e0, ee⟩ : ∃ e : ℝ, e ∈ ({1, -1} : Set ℝ) ∧ e ≠ 0 ∧ 0 < e * (z0 0 - a 0) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨-1, by simp, by norm_num, by linarith⟩
      · exact ⟨1, by simp, by norm_num, by linarith⟩
    obtain ⟨p, hp⟩ : ∃ p, p = f z0 0 - f a 0 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ p, p = f z0 1 - f a 1 := ⟨_, rfl⟩
    have hpq : 0 < |p| ∨ 0 < |q| := by
      by_contra hcon
      push Not at hcon
      have h1 := abs_nonpos_iff.mp hcon.1
      have h2 := abs_nonpos_iff.mp hcon.2
      exact hfa (by funext i; fin_cases i <;> simp <;> linarith)
    obtain ⟨v, hv, v1, v2, v3⟩ : ∃ v : ℝ × ℝ, v ∈ ({(1,0), (-1,0), (0,1), (0,-1)} : Set (ℝ × ℝ)) ∧
        0 < v.1 * p + v.2 * q ∧ |v.1 * q - v.2 * p| < 2 * (v.1 * p + v.2 * q) ∧ v.1*v.1+v.2*v.2 = 1 := by
      rcases le_total |q| |p| with h | h
      · have pp : 0 < |p| := by rcases hpq with h' | h' <;> linarith
        rcases lt_or_gt_of_ne (abs_pos.mp pp) with h1 | h1
        · rw [abs_of_neg h1] at h
          exact ⟨(-1,0), by simp, by simp; linarith, by simp; linarith, by norm_num⟩
        · rw [abs_of_pos h1] at h
          exact ⟨(1,0), by simp, by simp; linarith, by simp; linarith, by norm_num⟩
      · have pp : 0 < |q| := by rcases hpq with h' | h' <;> linarith
        rcases lt_or_gt_of_ne (abs_pos.mp pp) with h1 | h1
        · rw [abs_of_neg h1] at h
          exact ⟨(0,-1), by simp, by simp; linarith, by simp; linarith, by norm_num⟩
        · rw [abs_of_pos h1] at h
          exact ⟨(0,1), by simp, by simp; linarith, by simp; linarith, by norm_num⟩
    refine hch e e0 v.1 v.2 z0 h0 ee (fun h => hNz ?_) (by rw [← hp, ← hq]; exact v1)
      (by rw [← hp, ← hq]; exact v2) v3
    exact Set.mem_biUnion he (Set.mem_biUnion hv ⟨e0, h⟩)

open Filter Topology MeasureTheory in
theorem dens_ae (m : Measure ℝ) [IsFiniteMeasure m] (hm : m ≪ volume) :
    ∀ᵐ t ∂m, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r, 0 < r → r < ρ → ∀ h : ℝ, |h| ≤ 1 →
      m {x | |x - t - r*h| < η*r} ≠ 0 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set ℝ, Q = {t | m.rnDeriv volume t ≠ 0} := ⟨_, rfl⟩
  have mQ : MeasurableSet Q := by
    rw [hQ]; exact (Measure.measurable_rnDeriv m volume) (measurableSet_singleton 0).compl
  have mz : m Qᶜ = 0 := by
    rw [← Measure.setLIntegral_rnDeriv hm]
    rw [setLIntegral_congr_fun mQ.compl (g := fun _ => 0) (fun t ht => by
      rw [hQ] at ht; exact not_not.mp ht)]
    simp
  have pos : ∀ J : Set ℝ, MeasurableSet J → m J = 0 → volume (Q ∩ J) = 0 := by
    intro J hJ h0
    rw [← Measure.setLIntegral_rnDeriv hm] at h0
    have h1 := (setLIntegral_eq_zero_iff hJ (Measure.measurable_rnDeriv m volume)).mp h0
    refine measure_mono_null (fun t ht => ?_) (ae_iff.mp h1)
    intro h2; rw [hQ] at ht; exact ht.1 (h2 ht.2)
  have B := (ae_restrict_iff' mQ).mp (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) Q)
  filter_upwards [hm.ae_le B, (measure_eq_zero_iff_ae_notMem.mp mz)] with t h1 h2 η0 hη0
  have tQ : t ∈ Q := not_not.mp h2
  have T := h1 tQ
  obtain ⟨η, hη, he1, he2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ η0 :=
    ⟨min 1 η0, lt_min one_pos hη0, min_le_left _ _, min_le_right _ _⟩
  have lt1 : ENNReal.ofReal (1 - η/2) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]; linarith
  have ev := T.eventually (lt_mem_nhds lt1)
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhdsWithin_iff.mp ev
  refine ⟨ρ/2, by linarith [show (0:ℝ) < ρ from ρ0], fun r r0 r1 h hh h0 => ?_⟩
  have hd : ENNReal.ofReal (1 - η/2) < volume (Q ∩ Metric.closedBall t (2*r)) / volume (Metric.closedBall t (2*r)) := by
    refine hρ ⟨?_, show (0:ℝ) < 2*r by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ, J = Set.Ioo (t + r*h - η*r) (t + r*h + η*r) := ⟨_, rfl⟩
  have J0 : volume (Q ∩ J) = 0 := by
    refine pos J (by rw [hJ]; exact measurableSet_Ioo) (measure_mono_null (fun x hx => ?_) h0)
    rw [hJ] at hx
    show |x - t - r*h| < η0*r
    have := mul_le_mul_of_nonneg_right he2 r0.le
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hh' := abs_le.mp hh
  have JB : J ⊆ Metric.closedBall t (2*r) := by
    intro x hx; rw [hJ] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  have v1 : volume (Q ∩ Metric.closedBall t (2*r)) ≤ volume (Metric.closedBall t (2*r) \ J) := by
    calc _ ≤ volume ((Q ∩ J) ∪ (Metric.closedBall t (2*r) \ J)) := by
          refine measure_mono fun x hx => ?_
          by_cases hxJ : x ∈ J
          · exact Or.inl ⟨hx.1, hxJ⟩
          · exact Or.inr ⟨hx.2, hxJ⟩
      _ ≤ _ := (measure_union_le _ _).trans (by rw [J0, zero_add])
  have vJ : volume J = ENNReal.ofReal (2*η*r) := by rw [hJ, Real.volume_Ioo]; congr 1; ring
  rw [measure_diff JB (by rw [hJ]; exact measurableSet_Ioo.nullMeasurableSet) (by rw [vJ]; exact ENNReal.ofReal_ne_top),
    vJ, Real.volume_closedBall, ← ENNReal.ofReal_sub _ (by positivity)] at v1
  rw [Real.volume_closedBall, ENNReal.lt_div_iff_mul_lt (Or.inl (by simp; linarith)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by linarith)] at hd
  have := hd.trans_le v1
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by nlinarith)] at this
  nlinarith

def DD (K : Set Point) (z0 : Point) : Prop :=
  ∀ e : Point, e ≠ 0 → ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ → ∃ z ∈ K, dist z z0 < δ ∧ ∃ t : ℝ, t ≠ 0 ∧
    dist (t • (z - z0)) e < η

open Filter Topology MeasureTheory in
theorem dir_ae (σ : Measure Point) (hnull : ∀ E : Set Point, dimH E ≤ 1 → σ E = 0) (K : Set Point) :
    σ {z0 | z0 ∈ K ∧ ¬ DD K z0} = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : Point → ℕ → ℕ → Set Point, T = fun (w : Point) (m n : ℕ) => {z0 : Point | z0 ∈ K ∧ ∀ z ∈ K, dist z z0 < 1/((n:ℝ)+1) →
    |w 0*(z 0 - z0 0) + w 1*(z 1 - z0 1)| ≤ m * |w 0*(z 1 - z0 1) - w 1*(z 0 - z0 0)|} := ⟨_, rfl⟩
  obtain ⟨D, Dc, Dd⟩ := TopologicalSpace.exists_countable_dense Point
  have T0 : ∀ w m n, w ≠ 0 → σ (T w m n) = 0 := by
    intro w m n hw
    have cov : T w m n ⊆ ⋃ x ∈ D, (T w m n ∩ Metric.ball x (1/((n:ℝ)+1)/2)) := by
      intro z hz
      obtain ⟨x, hx, hxz⟩ := Dd.exists_dist_lt z (show 0 < 1/((n:ℝ)+1)/2 by positivity)
      exact Set.mem_biUnion hx ⟨hz, hxz⟩
    refine measure_mono_null cov ((measure_biUnion_null_iff Dc).mpr fun x _ => hnull _ ?_)
    refine Prove2MeProjectiveRigidity.Proof_projective_equivalence.dimH_le_one_of_cone _ (w 0) (w 1) m ?_ (Nat.cast_nonneg m) ?_
    · by_contra hcon
      push Not at hcon
      exact hw (by funext i; fin_cases i <;> simp [hcon.1, hcon.2])
    · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
      rw [hT] at ha hb
      refine ha.2 b hb.1 ?_
      rw [Metric.mem_ball] at ha' hb'
      have := dist_triangle_right b a x
      linarith
  have T1 : σ (⋃ w ∈ D, ⋃ m : ℕ, ⋃ n : ℕ, {z | w ≠ 0 ∧ z ∈ T w m n}) = 0 := by
    refine (measure_biUnion_null_iff Dc).mpr fun w _ => measure_iUnion_null fun m => measure_iUnion_null fun n => ?_
    by_cases hw : w = 0
    · simp [hw]
    · exact measure_mono_null (fun z hz => hz.2) (T0 w m n hw)
  refine measure_mono_null ?_ T1
  rintro z0 ⟨hz0, hbad⟩
  by_contra hcon
  apply hbad
  intro e he η η0 δ δ0
  have en : 0 < ‖e‖ := norm_pos_iff.mpr he
  obtain ⟨w, hwD, hwe⟩ := Dd.exists_dist_lt e (show 0 < min (η/2) (‖e‖/2) from lt_min (by linarith) (by linarith))
  have w1 : dist e w < η/2 := hwe.trans_le (min_le_left _ _)
  have w2 : dist e w < ‖e‖/2 := hwe.trans_le (min_le_right _ _)
  have wn : w ≠ 0 := by
    rintro rfl; rw [dist_zero_right] at w2; linarith
  obtain ⟨N, hN⟩ : ∃ N, N = w 0 * w 0 + w 1 * w 1 := ⟨_, rfl⟩
  have N0 : 0 < N := by
    rw [hN]
    by_contra h
    have h0 : w 0 = 0 := by nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]
    exact wn (by funext i; fin_cases i <;> simp [h0, h1])
  obtain ⟨m, hm⟩ := exists_nat_gt ((|w 0| + |w 1|) * 2 / η)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ0
  have hnot : z0 ∉ T w m n := fun h => hcon (Set.mem_biUnion hwD (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨n, wn, h⟩⟩))
  rw [hT] at hnot
  have : ∃ z ∈ K, dist z z0 < 1/((n:ℝ)+1) ∧ m * |w 0*(z 1 - z0 1) - w 1*(z 0 - z0 0)| < |w 0*(z 0 - z0 0) + w 1*(z 1 - z0 1)| := by
    by_contra h
    push Not at h
    exact hnot ⟨hz0, h⟩
  obtain ⟨z, hz, hzd, hzc⟩ := this
  obtain ⟨u, hu⟩ : ∃ u, u = w 0*(z 0 - z0 0) + w 1*(z 1 - z0 1) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = w 0*(z 1 - z0 1) - w 1*(z 0 - z0 0) := ⟨_, rfl⟩
  rw [← hu, ← hv] at hzc
  have u0 : 0 < |u| := lt_of_le_of_lt (by positivity) hzc
  have u1 : u ≠ 0 := abs_pos.mp u0
  refine ⟨z, hz, hzd.trans hn, N/u, div_ne_zero N0.ne' u1, ?_⟩
  have m0 : 0 ≤ (|w 0| + |w 1|) * 2 / η := by positivity
  have mp : (0:ℝ) < m := lt_of_le_of_lt m0 hm
  have vu : |v/u| < 1/m := by
    rw [abs_div, div_lt_div_iff₀ u0 mp]; linarith
  have bd : (|w 0| + |w 1|) * |v/u| < η/2 := by
    rw [div_lt_iff₀ η0] at hm
    rcases (add_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1))).eq_or_lt with h | h
    · rw [← h]; simp; exact η0
    · calc _ < (|w 0| + |w 1|) * (1/m) := mul_lt_mul_of_pos_left vu h
        _ ≤ η/2 := by rw [mul_one_div, div_le_iff₀ mp]; linarith
  have dw : dist ((N/u) • (z - z0)) w < η/2 := by
    rw [dist_pi_lt_iff (by linarith)]
    intro i
    rw [Real.dist_eq]
    have e0 : N/u * (z 0 - z0 0) - w 0 = -(w 1) * (v/u) := by field_simp; rw [hN, hv, hu]; ring
    have e1 : N/u * (z 1 - z0 1) - w 1 = (w 0) * (v/u) := by field_simp; rw [hN, hv, hu]; ring
    have p0 := abs_nonneg (v/u)
    fin_cases i
    · show |N/u * (z 0 - z0 0) - w 0| < η/2
      rw [e0, abs_mul, abs_neg]
      nlinarith [mul_nonneg (abs_nonneg (w 0)) p0]
    · show |N/u * (z 1 - z0 1) - w 1| < η/2
      rw [e1, abs_mul]
      nlinarith [mul_nonneg (abs_nonneg (w 1)) p0]
  have := dist_triangle_right ((N/u) • (z - z0)) e w
  linarith

open Filter Topology in
/-- limit form of the sign condition at a differentiability point -/
theorem sign_lim (K : Set Point) (f : Point → Point) (z0 : Point) (hz0 : z0 ∈ K)
    (W : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b c
      * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (f c)) (hDD : DD K z0) (p q r s : ℝ)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
      |f z 0 - f z0 0 - (p*(z 0 - z0 0) + q*(z 1 - z0 1))| ≤ ε * dist z z0 ∧
      |f z 1 - f z0 1 - (r*(z 0 - z0 0) + s*(z 1 - z0 1))| ≤ ε * dist z z0)
    (b : Point) (hb : b ∈ K) (e0 e1 : ℝ) :
    0 ≤ ((p*e0+q*e1)*(f b 1 - f z0 1) - (r*e0+s*e1)*(f b 0 - f z0 0))
      * (e0*(b 1 - z0 1) - e1*(b 0 - z0 0)) := by
  obtain ⟨w0, hw0⟩ : ∃ w, w = f b 0 - f z0 0 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w, w = f b 1 - f z0 1 := ⟨_, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ w, w = b 0 - z0 0 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ w, w = b 1 - z0 1 := ⟨_, rfl⟩
  rw [← hw0, ← hw1, ← hh0, ← hh1]
  by_contra hcon
  push Not at hcon
  obtain ⟨F, hF⟩ : ∃ F : Point → ℝ, F = fun e => ((p*e 0+q*e 1)*w1 - (r*e 0+s*e 1)*w0) * (e 0*h1 - e 1*h0) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Point, e = ![e0, e1] := ⟨_, rfl⟩
  have Fe : F e < 0 := by rw [hF, he]; simpa using hcon
  have en : e ≠ 0 := by rintro h; rw [h, hF] at Fe; simp at Fe
  have cF : Continuous F := by rw [hF]; fun_prop
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.mp (cF.continuousAt.eventually (gt_mem_nhds (show F e < F e / 2 by linarith)))
  obtain ⟨C, hC⟩ : ∃ C, C = (|w0| + |w1|) * (|h0| + |h1|) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = ‖e‖ + η := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (C * E^2) ≤ -(F e)/2 := by
    refine ⟨-(F e)/2 / (C*E^2 + 1), by apply div_pos; linarith; positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ, δ0, hδ⟩ := hd ε ε0
  obtain ⟨z, hz, hzd, t, t0, ht⟩ := hDD e en η η0 δ δ0
  obtain ⟨g0, g1⟩ := hδ z hz hzd
  have Ft := hη ht
  obtain ⟨d0, hd0⟩ : ∃ w, w = z 0 - z0 0 := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ w, w = z 1 - z0 1 := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ w, w = f z 0 - f z0 0 - (p*(z 0 - z0 0) + q*(z 1 - z0 1)) := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ w, w = f z 1 - f z0 1 - (r*(z 0 - z0 0) + s*(z 1 - z0 1)) := ⟨_, rfl⟩
  have Fq : F (t • (z - z0)) = t^2 * (((p*d0+q*d1)*w1 - (r*d0+s*d1)*w0) * (d0*h1 - d1*h0)) := by
    rw [hF, hd0, hd1]; simp; ring
  rw [Fq] at Ft
  have w := W z0 hz0 z hz b hb
  have we : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt z0 z b * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f z0) (f z) (f b)
      = ((p*d0+q*d1)*w1 - (r*d0+s*d1)*w0) * (d0*h1 - d1*h0) + (R0*w1 - R1*w0)*(d0*h1 - d1*h0) := by
    rw [hd0, hd1, hR0, hR1, hw0, hw1, hh0, hh1]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
  rw [we] at w
  obtain ⟨ds, hds⟩ : ∃ ds, ds = dist z z0 := ⟨_, rfl⟩
  have dsn : 0 ≤ ds := by rw [hds]; exact dist_nonneg
  rw [← hR0, ← hds] at g0
  rw [← hR1, ← hds] at g1
  have k0 : |d0| ≤ ds := by rw [hd0, hds, ← Real.dist_eq]; exact dist_le_pi_dist z z0 0
  have k1 : |d1| ≤ ds := by rw [hd1, hds, ← Real.dist_eq]; exact dist_le_pi_dist z z0 1
  have r1 : (R0*w1 - R1*w0)*(d0*h1 - d1*h0) ≤ ε * C * ds^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have j1 : |R0*w1 - R1*w0| ≤ ε * ds * (|w0| + |w1|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ (ε*ds)*|w1| + (ε*ds)*|w0| := add_le_add (mul_le_mul_of_nonneg_right g0 (abs_nonneg w1)) (mul_le_mul_of_nonneg_right g1 (abs_nonneg w0))
        _ = _ := by ring
    have j2 : |d0*h1 - d1*h0| ≤ ds * (|h0| + |h1|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ ds*|h1| + ds*|h0| := add_le_add (mul_le_mul_of_nonneg_right k0 (abs_nonneg h1)) (mul_le_mul_of_nonneg_right k1 (abs_nonneg h0))
        _ = _ := by ring
    calc _ ≤ (ε * ds * (|w0| + |w1|)) * (ds * (|h0| + |h1|)) := mul_le_mul j1 j2 (abs_nonneg _) (by positivity)
      _ = _ := by rw [hC]; ring
  have r2 : |t| * ds ≤ E := by
    have h1 : ‖t • (z - z0)‖ = |t| * ds := by rw [norm_smul, hds, dist_eq_norm, Real.norm_eq_abs]
    rw [← h1, hE]
    have := norm_sub_norm_le (t • (z - z0)) e
    rw [← dist_eq_norm] at this; linarith
  have r3 : t^2 * ds^2 ≤ E^2 := by
    have : t^2 * ds^2 = (|t| * ds)^2 := by rw [mul_pow, sq_abs]
    rw [this]; exact pow_le_pow_left₀ (by positivity) r2 2
  have t2 : 0 < t^2 := by positivity
  have r4 := mul_nonneg t2.le (w.trans (by gcongr :
    _ ≤ ((p*d0+q*d1)*w1 - (r*d0+s*d1)*w0) * (d0*h1 - d1*h0) + ε * C * ds^2))
  have r5 : t^2 * (ε * C * ds^2) ≤ ε * (C * E^2) := by
    calc _ = ε * C * (t^2 * ds^2) := by ring
      _ ≤ ε * C * E^2 := by gcongr
      _ = _ := by ring
  rw [mul_add] at r4
  linarith

/-- rank one derivative is impossible -/
theorem rank1_false (K : Set Point) (f : Point → Point) (hK : 1 < dimH K) (z0 : Point)
    (hline : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → dimH {z | z ∈ K ∧ a * f z 0 + b * f z 1 = c} ≤ 1)
    (V0 V1 u0 u1 τ : ℝ) (hτ : τ ≠ 0) (hV : V0 ≠ 0 ∨ V1 ≠ 0) (hu : u0 ≠ 0 ∨ u1 ≠ 0)
    (H : ∀ b ∈ K, ∀ e0 e1 : ℝ, 0 ≤ τ * (V0*e1 - V1*e0) * (u0*(f b 1 - f z0 1) - u1*(f b 0 - f z0 0))
      * (e0*(b 1 - z0 1) - e1*(b 0 - z0 0))) : False := by
  have cov : K ⊆ {p : Point | (-V1)*p 0 + V0*p 1 = V0 * z0 1 - V1 * z0 0} ∪
      {z | z ∈ K ∧ (-u1) * f z 0 + u0 * f z 1 = u0 * f z0 1 - u1 * f z0 0} := by
    intro b hb
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨n1, n2⟩ := hcon
    obtain ⟨c, hc⟩ : ∃ c, c = V0*(b 1 - z0 1) - V1*(b 0 - z0 0) := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = u0*(f b 1 - f z0 1) - u1*(f b 0 - f z0 0) := ⟨_, rfl⟩
    have c0 : c ≠ 0 := by
      intro h; apply n1; show (-V1)*b 0 + V0*b 1 = V0 * z0 1 - V1 * z0 0; linarith
    have d0 : d ≠ 0 := by
      intro h; apply n2; exact ⟨hb, by linarith⟩
    have h1 := H b hb (V0 + (b 0 - z0 0)) (V1 + (b 1 - z0 1))
    have h2 := H b hb (V0 - (b 0 - z0 0)) (V1 - (b 1 - z0 1))
    rw [← hd] at h1 h2
    have e1 : τ * (V0*(V1 + (b 1 - z0 1)) - V1*(V0 + (b 0 - z0 0))) * d * ((V0 + (b 0 - z0 0))*(b 1 - z0 1) - (V1 + (b 1 - z0 1))*(b 0 - z0 0)) = τ * d * (c*c) := by rw [hc]; ring
    have e2 : τ * (V0*(V1 - (b 1 - z0 1)) - V1*(V0 - (b 0 - z0 0))) * d * ((V0 - (b 0 - z0 0))*(b 1 - z0 1) - (V1 - (b 1 - z0 1))*(b 0 - z0 0)) = -(τ * d * (c*c)) := by rw [hc]; ring
    rw [e1] at h1; rw [e2] at h2
    have : τ * d * (c*c) ≠ 0 := mul_ne_zero (mul_ne_zero hτ d0) (mul_ne_zero c0 c0)
    exact this (le_antisymm (by linarith) h1)
  have h1 := hK.trans_le (dimH_mono cov)
  rw [dimH_union, lt_max_iff] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (not_lt.mpr (Prove2MeProjectiveRigidity.Proof_projective_equivalence.dimH_line_le _ _ _ (by
      rcases hV with h | h
      · exact Or.inr h
      · exact Or.inl (neg_ne_zero.mpr h))))
  · exact absurd h1 (not_lt.mpr (hline _ _ _ (by
      rcases hu with h | h
      · exact Or.inr h
      · exact Or.inl (neg_ne_zero.mpr h))))

def Flat (K : Set Point) (f : Point → Point) (z0 : Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
    |f z 0 - f z0 0| ≤ ε * dist z z0 ∧ |f z 1 - f z0 1| ≤ ε * dist z z0

def Penc (K : Set Point) (f : Point → Point) (z0 : Point) : Prop :=
  ∃ p q r s : ℝ, p*s - q*r ≠ 0 ∧ ∀ x ∈ K, x ≠ z0 → ∃ c : ℝ, c ≠ 0 ∧
    f x 0 - f z0 0 = c * (p * (x 0 - z0 0) + q * (x 1 - z0 1)) ∧
    f x 1 - f z0 1 = c * (r * (x 0 - z0 0) + s * (x 1 - z0 1))

theorem point_dich (K : Set Point) (f : Point → Point) (hK : 1 < dimH K) (hi : Set.InjOn f K)
    (W : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b c
      * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (f c))
    (hline : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → dimH {z | z ∈ K ∧ a * f z 0 + b * f z 1 = c} ≤ 1)
    (z0 a0 a1 : Point) (hz0 : z0 ∈ K) (hDD : DD K z0)
    (hs : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a0 a1 z0 ≠ 0)
    (ht : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a0) (f a1) (f z0) ≠ 0) (g g' : ℝ)
    (D0 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
        |Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a0) (f z0) (f z)
          - g * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a0 z0 z| ≤ ε * dist z z0)
    (D1 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
        |Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a1) (f z0) (f z)
          - g' * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a1 z0 z| ≤ ε * dist z z0) :
    Flat K f z0 ∨ Penc K f z0 := by
  obtain ⟨V0, hV0⟩ : ∃ v, v = z0 0 - a0 0 := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ v, v = z0 1 - a0 1 := ⟨_, rfl⟩
  obtain ⟨U0, hU0⟩ : ∃ v, v = z0 0 - a1 0 := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ v, v = z0 1 - a1 1 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v, v = f z0 0 - f a0 0 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = f z0 1 - f a0 1 := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ v, v = f z0 0 - f a1 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ v, v = f z0 1 - f a1 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = v0*u1 - v1*u0 := ⟨_, rfl⟩
  have k0 : k ≠ 0 := by
    intro h; apply ht; rw [← h, hk, hv0, hv1, hu0, hu1]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
  have K0 : V0*U1 - V1*U0 ≠ 0 := by
    intro h; apply hs; rw [← h, hV0, hV1, hU0, hU1]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
  obtain ⟨p, hp⟩ : ∃ p, p = (-(g*V1*u0) + g'*U1*v0)/k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ p, p = (g*V0*u0 - g'*U0*v0)/k := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ p, p = (-(g*V1*u1) + g'*U1*v1)/k := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ p, p = (g*V0*u1 - g'*U0*v1)/k := ⟨_, rfl⟩
  have hd : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
      |f z 0 - f z0 0 - (p*(z 0 - z0 0) + q*(z 1 - z0 1))| ≤ ε * dist z z0 ∧
      |f z 1 - f z0 1 - (r*(z 0 - z0 0) + s*(z 1 - z0 1))| ≤ ε * dist z z0 := by
    intro ε ε0
    obtain ⟨M, hM⟩ : ∃ M, M = |u0| + |v0| + |u1| + |v1| + 1 := ⟨_, rfl⟩
    have M0 : 0 < M := by rw [hM]; positivity
    have kk : 0 < |k| := abs_pos.mpr k0
    obtain ⟨δ, δ0, h1⟩ := D0 (ε * |k| / M) (by positivity)
    obtain ⟨δ', δ0', h2⟩ := D1 (ε * |k| / M) (by positivity)
    refine ⟨min δ δ', lt_min δ0 δ0', fun z hz hzd => ?_⟩
    have b1 := h1 z hz (hzd.trans_le (min_le_left _ _))
    have b2 := h2 z hz (hzd.trans_le (min_le_right _ _))
    obtain ⟨E, hE⟩ : ∃ E, E = Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a0) (f z0) (f z)
          - g * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a0 z0 z := ⟨_, rfl⟩
    obtain ⟨E', hE'⟩ : ∃ E, E = Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a1) (f z0) (f z)
          - g' * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a1 z0 z := ⟨_, rfl⟩
    rw [← hE] at b1; rw [← hE'] at b2
    have dn : 0 ≤ dist z z0 := dist_nonneg
    have gen : ∀ a b : ℝ, |a| + |b| ≤ M → |(E*a - E'*b)/k| ≤ ε * dist z z0 := by
      intro a b hab
      rw [abs_div, div_le_iff₀ kk]
      calc _ ≤ |E| * |a| + |E'| * |b| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ (ε * |k| / M * dist z z0) * |a| + (ε * |k| / M * dist z z0) * |b| :=
            add_le_add (mul_le_mul_of_nonneg_right b1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right b2 (abs_nonneg _))
        _ = (ε * |k| / M * dist z z0) * (|a| + |b|) := by ring
        _ ≤ (ε * |k| / M * dist z z0) * M := mul_le_mul_of_nonneg_left hab (by positivity)
        _ = _ := by field_simp
    have := abs_nonneg u0
    have := abs_nonneg u1
    have := abs_nonneg v0
    have := abs_nonneg v1
    constructor
    · convert gen u0 v0 (by rw [hM]; linarith) using 2
      have pk := (eq_div_iff k0).mp hp
      have qk := (eq_div_iff k0).mp hq
      have e3 : (p*(z 0 - z0 0) + q*(z 1 - z0 1))*k = (p*k)*(z 0 - z0 0) + (q*k)*(z 1 - z0 1) := by ring
      rw [eq_div_iff k0, sub_mul, e3, pk, qk]
      rw [hE, hE', hk, hv0, hv1, hu0, hu1, hV0, hV1, hU0, hU1]
      simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
    · convert gen u1 v1 (by rw [hM]; linarith) using 2
      have pk := (eq_div_iff k0).mp hr
      have qk := (eq_div_iff k0).mp hs'
      have e3 : (r*(z 0 - z0 0) + s*(z 1 - z0 1))*k = (r*k)*(z 0 - z0 0) + (s*k)*(z 1 - z0 1) := by ring
      rw [eq_div_iff k0, sub_mul, e3, pk, qk]
      rw [hE, hE', hk, hv0, hv1, hu0, hu1, hV0, hV1, hU0, hU1]
      simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
  have H := sign_lim K f z0 hz0 W hDD p q r s hd
  by_cases g0 : g = 0
  · by_cases g1 : g' = 0
    · left
      intro ε ε0
      obtain ⟨δ, δ0, h⟩ := hd ε ε0
      refine ⟨δ, δ0, fun z hz hzd => ?_⟩
      have := h z hz hzd
      rw [hp, hq, hr, hs', g0, g1] at this
      simpa using this
    · exfalso
      refine rank1_false K f hK z0 hline U0 U1 v0 v1 (-(g'/k)) (neg_ne_zero.mpr (div_ne_zero g1 k0)) ?_ ?_ ?_
      · by_contra h; push Not at h; apply K0; rw [h.1, h.2]; ring
      · by_contra h; push Not at h; apply k0; rw [hk, h.1, h.2]; ring
      · intro b hb e0 e1
        have := H b hb e0 e1
        rw [hp, hq, hr, hs', g0] at this
        convert this using 1; ring
  · by_cases g1 : g' = 0
    · exfalso
      refine rank1_false K f hK z0 hline V0 V1 u0 u1 (g/k) (div_ne_zero g0 k0) ?_ ?_ ?_
      · by_contra h; push Not at h; apply K0; rw [h.1, h.2]; ring
      · by_contra h; push Not at h; apply k0; rw [hk, h.1, h.2]; ring
      · intro b hb e0 e1
        have := H b hb e0 e1
        rw [hp, hq, hr, hs', g1] at this
        convert this using 1; ring
    · right
      have det : p*s - q*r ≠ 0 := by
        have : p*s - q*r = g*g'*(V0*U1 - V1*U0)/k := by
          rw [hp, hq, hr, hs']; field_simp; rw [hk]; ring
        rw [this]; exact div_ne_zero (mul_ne_zero (mul_ne_zero g0 g1) K0) k0
      refine ⟨p, q, r, s, det, fun x hx hne => ?_⟩
      refine pencil_of_sign p q r s _ _ _ _ det ?_ ?_ (H x hx)
      · by_contra h; push Not at h
        exact hne (by funext i; fin_cases i <;> simp <;> linarith [h.1, h.2])
      · by_contra h; push Not at h
        exact hne (hi hx hz0 (by funext i; fin_cases i <;> simp <;> linarith [h.1, h.2]))

set_option maxHeartbeats 1000000 in
open Filter Topology MeasureTheory in
theorem flat_false (σ : Measure Point) [IsFiniteMeasure σ] (hna : ∀ a, σ {a} = 0)
    (hE : ∀ ε : ENNReal, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∫⁻ x in Metric.closedBall a ρ, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ε)
    (hnull : ∀ E : Set Point, dimH E ≤ 1 → σ E = 0)
    (K : Set Point) (hKm : MeasurableSet K) (f : Point → Point) (hc : ContinuousOn f K) (hi : Set.InjOn f K)
    (W : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b c
      * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (f c))
    (hline : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → dimH {z | z ∈ K ∧ a * f z 0 + b * f z 1 = c} ≤ 1)
    (G : Set Point) (hGK : G ⊆ K) (hGm : MeasurableSet G) (hG : σ G ≠ 0)
    (flat : ∀ z ∈ G, Flat K f z) : False := by
  haveI : (ae ((volume : Measure ℝ).restrict (Set.Icc (-1:ℝ) 1))).NeBot := ae_restrict_neBot.mpr (by simp)
  obtain ⟨s, hac, hsl⟩ := (slice σ hna hE).exists
  obtain ⟨π, hπ⟩ : ∃ π : Point → ℝ, π = fun x => x 1 - s * x 0 := ⟨_, rfl⟩
  have cπ : Continuous π := by rw [hπ]; fun_prop
  rw [← hπ] at hac
  obtain ⟨D, Dc, Dd⟩ := TopologicalSpace.exists_countable_dense Point
  obtain ⟨Bl, hBl⟩ : ∃ B : Point → ℕ → Set Point, B = fun (x : Point) (n : ℕ) => K ∩ Metric.ball x (1/((n:ℝ)+1)) := ⟨_, rfl⟩
  have mB : ∀ x n, MeasurableSet (Bl x n) := by
    intro x n; rw [hBl]; exact hKm.inter measurableSet_ball
  obtain ⟨Pr, hPr⟩ : ∃ P : Set Point → ℝ → Prop, P = fun B t => ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r, 0 < r → r < ρ →
      ∀ h : ℝ, |h| ≤ 1 → σ (B ∩ {x | |π x - t - r*h| < η*r}) ≠ 0 := ⟨_, rfl⟩
  have bad0 : ∀ x n, σ {a | a ∈ Bl x n ∧ ¬ Pr (Bl x n) (π a)} = 0 := by
    intro x n
    have h1 := dens_ae ((σ.restrict (Bl x n)).map π)
      ((Measure.map_mono Measure.restrict_le_self cπ.measurable).absolutelyContinuous.trans hac)
    have h2 := (ae_restrict_iff' (mB x n)).mp (ae_of_ae_map cπ.measurable.aemeasurable h1)
    refine measure_mono_null (fun a ha => ?_) (ae_iff.mp h2)
    intro h3
    apply ha.2
    rw [hPr]
    intro η η0
    obtain ⟨ρ, ρ0, hρ⟩ := h3 ha.1 η η0
    refine ⟨ρ, ρ0, fun r r0 r1 h hh h0 => hρ r r0 r1 h hh ?_⟩
    have mJ : MeasurableSet {x : ℝ | |x - π a - r*h| < η*r} :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    rw [Measure.map_apply cπ.measurable mJ, Measure.restrict_apply (cπ.measurable mJ), Set.inter_comm]
    exact h0
  obtain ⟨Nu, hNu⟩ : ∃ N, N = ⋃ x ∈ D, ⋃ n : ℕ, {a | a ∈ Bl x n ∧ ¬ Pr (Bl x n) (π a)} := ⟨_, rfl⟩
  have N0 : σ Nu = 0 := by
    rw [hNu]; exact (measure_biUnion_null_iff Dc).mpr fun x _ => measure_iUnion_null fun n => bad0 x n
  have G1 : σ (G \ toMeasurable σ Nu) ≠ 0 := by
    rw [measure_diff_null (by rw [measure_toMeasurable]; exact N0)]; exact hG
  obtain ⟨H, hHs, hHc, hH0⟩ := (hGm.diff (measurableSet_toMeasurable σ Nu)).exists_lt_isCompact (pos_iff_ne_zero.mpr G1)
  obtain ⟨t, hI⟩ := hsl H hHc hH0.ne'
  obtain ⟨I, hIe⟩ : ∃ I, I = H ∩ {x : Point | x 1 - s * x 0 = t} := ⟨_, rfl⟩
  rw [← hIe] at hI
  have Ic : IsCompact I := by
    rw [hIe]; exact hHc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have IK : ∀ c ∈ I, c ∈ K := fun c h => by rw [hIe] at h; exact hGK (hHs h.1).1
  have IG : ∀ c ∈ I, c ∈ G := fun c h => by rw [hIe] at h; exact (hHs h.1).1
  have It : ∀ c ∈ I, c 1 = t + s * c 0 := fun c h => by
    rw [hIe] at h; have : c 1 - s * c 0 = t := h.2; linarith
  -- density at slice points
  have dn : ∀ c ∈ I, ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ r, 0 < r → r < ρ → ∀ h : ℝ, |h| ≤ 1 →
      ∀ E : Set Point, σ E = 0 → ∃ z ∈ K, dist z c < δ ∧ z ∉ E ∧ |π z - t - r*h| < ε*r := by
    intro c hcI δ δ0 ε ε0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ/2 by linarith)
    obtain ⟨x, hxD, hx⟩ := Dd.exists_dist_lt c (show 0 < 1/((n:ℝ)+1) by positivity)
    have cB : c ∈ Bl x n := by rw [hBl]; exact ⟨IK c hcI, hx⟩
    have hPc : Pr (Bl x n) (π c) := by
      by_contra hno
      have h1 : c ∈ Nu := by
        rw [hNu]; exact Set.mem_biUnion hxD (Set.mem_iUnion.mpr ⟨n, cB, hno⟩)
      rw [hIe] at hcI
      exact (hHs hcI.1).2 (subset_toMeasurable σ Nu h1)
    have pc : π c = t := by rw [hπ]; simp only; rw [It c hcI]; ring
    rw [hPr, pc] at hPc
    obtain ⟨ρ, ρ0, hρ⟩ := hPc ε ε0
    refine ⟨ρ, ρ0, fun r r0 r1 h hh E hE0 => ?_⟩
    by_contra hcon
    push Not at hcon
    refine hρ r r0 r1 h hh (measure_mono_null (fun z hz => ?_) hE0)
    by_contra hzE
    rw [hBl] at hz
    have h2 : dist z c < δ := by
      have := dist_triangle_right z c x
      have h3 : dist z x < 1/((n:ℝ)+1) := hz.1.2
      linarith
    exact absurd hz.2 (not_lt.mpr (hcon z hz.1.1 h2 hzE))
  -- images on a slice are collinear
  have col : ∀ p ∈ I, ∀ b ∈ I, ∀ c ∈ I, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f p) (f b) (f c) = 0 := by
    intro p hp b hb c hcI
    by_cases hpb : p 0 = b 0
    · have : p = b := by
        funext i; fin_cases i
        · exact hpb
        · show p 1 = b 1; rw [It p hp, It b hb, hpb]
      rw [this]; simp [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]
    by_contra hne
    obtain ⟨Q, hQ⟩ : ∃ Q : Point → ℝ, Q = fun z => Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f p) (f b) (f z) := ⟨_, rfl⟩
    have cQ : ContinuousWithinAt Q K c := by
      have h0 : ContinuousWithinAt (fun z => f z 0) K c := (continuous_apply 0).continuousAt.comp_continuousWithinAt (hc c (IK c hcI))
      have h1 : ContinuousWithinAt (fun z => f z 1) K c := (continuous_apply 1).continuousAt.comp_continuousWithinAt (hc c (IK c hcI))
      rw [hQ]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]
      exact (continuousWithinAt_const.mul (h1.sub continuousWithinAt_const)).sub (continuousWithinAt_const.mul (h0.sub continuousWithinAt_const))
    have Qc : Q c ≠ 0 := by rw [hQ]; exact hne
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (cQ.tendsto.eventually
      ((continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds (show 0 < Q c * Q c from mul_self_pos.mpr Qc))))
    obtain ⟨ρ, ρ0, hρ⟩ := dn c hcI δ δ0 (1/2) (by norm_num)
    have two : ∀ h : ℝ, |h| ≤ 1 → h * h = 1 → 0 ≤ (b 0 - p 0) * h * Q c := by
      intro h hh hh1
      obtain ⟨z, hzK, hzd, _, hz⟩ := hρ (ρ/2) (by linarith) (by linarith) h hh ∅ measure_empty
      have h1 : 0 < Q c * Q z := hδ ⟨hzd, hzK⟩
      have h2 := W p (IK p hp) b (IK b hb) z hzK
      have e1 : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt p b z = (b 0 - p 0) * (π z - t) := by
        simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; rw [hπ, It p hp, It b hb]; ring
      have e2 : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f p) (f b) (f z) = Q z := by rw [hQ]
      rw [e1, e2] at h2
      have h3 : 0 < h * (π z - t) := by
        have a1 := abs_lt.mp hz
        have a2 : h * (π z - t) = h * (π z - t - ρ/2*h) + ρ/2 * (h*h) := by ring
        rw [a2, hh1]
        have a3 : |h * (π z - t - ρ/2*h)| ≤ 1 * |π z - t - ρ/2*h| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
        have a4 := neg_abs_le (h * (π z - t - ρ/2*h))
        linarith
      by_contra hneg
      push Not at hneg
      have h4 : (b 0 - p 0) * h * Q c * ((h * (π z - t)) * (Q c * Q z)) < 0 :=
        mul_neg_of_neg_of_pos hneg (mul_pos h3 h1)
      have h5 : (b 0 - p 0) * h * Q c * ((h * (π z - t)) * (Q c * Q z))
        = (h*h) * (Q c * Q c) * ((b 0 - p 0) * (π z - t) * Q z) := by ring
      rw [h5, hh1, one_mul] at h4
      exact absurd h4 (not_lt.mpr (mul_nonneg (mul_self_nonneg _) h2))
    have t1 := two 1 (by norm_num) (by norm_num)
    have t2 := two (-1) (by norm_num) (by norm_num)
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hpb)) Qc (by linarith)
  -- accumulation point
  obtain ⟨p, hpI, hacc⟩ := hI.exists_accPt_of_subset_isCompact Ic subset_rfl
  have acc : ∀ δ : ℝ, 0 < δ → ∃ z ∈ I, z ≠ p ∧ |z 0 - p 0| < δ := by
    intro δ δ0
    obtain ⟨z, hz, hzp⟩ := accPt_iff_nhds.mp hacc _ (Metric.ball_mem_nhds p δ0)
    refine ⟨z, hz.2, hzp, ?_⟩
    rw [← Real.dist_eq]; exact (dist_le_pi_dist z p 0).trans_lt hz.1
  have I0 : ∀ z ∈ I, ∀ w ∈ I, z 0 = w 0 → z = w := by
    intro z hz w hw h; funext i; fin_cases i
    · exact h
    · show z 1 = w 1; rw [It z hz, It w hw, h]
  obtain ⟨τ, hτ, side⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ ∀ δ : ℝ, 0 < δ → ∃ z ∈ I, 0 < τ * (z 0 - p 0) ∧ τ * (z 0 - p 0) < δ := by
    by_cases hr : ∀ δ : ℝ, 0 < δ → ∃ z ∈ I, 0 < 1 * (z 0 - p 0) ∧ 1 * (z 0 - p 0) < δ
    · exact ⟨1, by norm_num, hr⟩
    · push Not at hr
      obtain ⟨δ1, d1, h1⟩ := hr
      refine ⟨-1, by norm_num, fun δ δ0 => ?_⟩
      obtain ⟨z, hz, hzp, hzd⟩ := acc (min δ δ1) (lt_min δ0 d1)
      have a1 := abs_lt.mp (hzd.trans_le (min_le_left _ _))
      have a2 := abs_lt.mp (hzd.trans_le (min_le_right _ _))
      have hz0 : z 0 - p 0 < 0 := by
        by_contra h
        push Not at h
        rcases h.eq_or_lt with h | h
        · exact hzp (I0 z hz p hpI (by linarith))
        · have := h1 z hz (by linarith); linarith
      exact ⟨z, hz, by linarith, by linarith⟩
  have habs : |τ| = 1 := by
    rcases mul_self_eq_one_iff.mp hτ with h | h <;> rw [h] <;> simp
  have ha1 : |τ| ≤ 1 := habs.le
  obtain ⟨b, hbI, hb0, _⟩ := side 1 one_pos
  obtain ⟨a, haI, ha0, hab⟩ := side _ hb0
  obtain ⟨x, hx⟩ : ∃ x : Point → ℝ, x = fun z => τ * z 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Point → ℝ, y = fun z => τ * (π z - t) := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ u, u = f b 0 - f p 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u, u = f b 1 - f p 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Point → ℝ, U = fun z => u0 * (f z 0 - f p 0) + u1 * (f z 1 - f p 1) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Point → ℝ, V = fun z => u0 * (f z 1 - f p 1) - u1 * (f z 0 - f p 0) := ⟨_, rfl⟩
  have uu : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra h
    push Not at h
    have : b = p := hi (IK b hbI) (IK p hpI) (by funext i; fin_cases i <;> simp <;> linarith [h.1, h.2])
    rw [this] at hb0; simp at hb0
  have un : 0 < u0*u0 + u1*u1 := by
    rcases uu with h | h
    · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg u1]
    · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg u0]
  have WW : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, 0 ≤ ((x b - x a)*(y c - y a) - (y b - y a)*(x c - x a))
      * ((U b - U a)*(V c - V a) - (V b - V a)*(U c - U a)) := by
    intro a' ha' b' hb' c' hc'
    have h1 := mul_nonneg un.le (W a' ha' b' hb' c' hc')
    have e : ((x b' - x a')*(y c' - y a') - (y b' - y a')*(x c' - x a'))
      * ((U b' - U a')*(V c' - V a') - (V b' - V a')*(U c' - U a'))
      = (τ*τ) * ((u0*u0+u1*u1) * (Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a' b' c'
      * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a') (f b') (f c'))) := by
      rw [hx, hy, hU, hV, hπ]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
    rw [e, hτ, one_mul]; exact h1
  have cU : ∀ c ∈ K, ContinuousWithinAt U K c := by
    intro c hcK
    have h0 : ContinuousWithinAt (fun z => f z 0) K c := (continuous_apply 0).continuousAt.comp_continuousWithinAt (hc c hcK)
    have h1 : ContinuousWithinAt (fun z => f z 1) K c := (continuous_apply 1).continuousAt.comp_continuousWithinAt (hc c hcK)
    rw [hU]
    exact (continuousWithinAt_const.mul (h0.sub continuousWithinAt_const)).add (continuousWithinAt_const.mul (h1.sub continuousWithinAt_const))
  have VI : ∀ c ∈ I, V c = 0 := by
    intro c hcI
    have := col p hpI b hbI c hcI
    rw [hV, hu0, hu1]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt] at this; exact this
  have UI : ∀ c ∈ I, ∀ c' ∈ I, c ≠ c' → U c ≠ U c' := by
    intro c hcI c' hcI' hne h
    have h1 := VI c hcI
    have h2 := VI c' hcI'
    rw [hU] at h; rw [hV] at h1 h2; simp only at h h1 h2
    apply hne
    apply hi (IK c hcI) (IK c' hcI')
    have e0 : (u0*u0+u1*u1) * (f c 0 - f c' 0) = 0 := by linear_combination u0 * h - u1 * h1 + u1 * h2
    have e1 : (u0*u0+u1*u1) * (f c 1 - f c' 1) = 0 := by linear_combination u1 * h + u0 * h1 - u0 * h2
    have g0 := (mul_eq_zero.mp e0).resolve_left un.ne'
    have g1 := (mul_eq_zero.mp e1).resolve_left un.ne'
    funext i; fin_cases i <;> simp <;> linarith
  have V0 : σ {z | z ∈ K ∧ V z = 0} = 0 := by
    refine hnull _ ((dimH_mono ?_).trans (hline (-u1) u0 (u0 * f p 1 - u1 * f p 0) (by
      rcases uu with h | h
      · exact Or.inr h
      · exact Or.inl (neg_ne_zero.mpr h))))
    rintro z ⟨hz, h⟩
    rw [hV] at h; simp only at h
    exact ⟨hz, by linarith⟩
  have xI : ∀ c c' : Point, x c < x c' → c ≠ c' := by rintro c c' h rfl; exact lt_irrefl _ h
  have xpa : x p < x a := by rw [hx]; simp only; linarith
  have xab : x a < x b := by rw [hx]; simp only; linarith
  -- the cross-ratio identity
  have cross : ∀ z ∈ I, x p < x z → x z < x a →
      U p < U z ∧ U z < U a ∧ U a < U b ∧
      (U b - U z)*(x z - x p)*((U a - U p)*(x b - x a)) = (U z - U p)*(x b - x z)*((U b - U a)*(x a - x p)) := by
    intro z hz z1 z2
    obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Point, P = ![p, z, a, b] := ⟨_, rfl⟩
    have PI : ∀ i, P i ∈ I := by
      intro i; rw [hP]; fin_cases i
      · exact hpI
      · exact hz
      · exact haI
      · exact hbI
    have Px : ∀ i j, i < j → x (P i) < x (P j) := by
      intro i j hij; rw [hP]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    have hU3 : U (P 0) < U (P 3) := by
      rw [hP]; show U p < U b
      rw [hU]; simp only; rw [← hu0, ← hu1]; simp; linarith
    obtain ⟨m, e⟩ := four_pt x y U V K WW P (fun i => IK _ (PI i))
      (fun i => by rw [hy, hπ]; simp only; rw [It _ (PI i)]; ring) (fun i => VI _ (PI i)) Px
      (fun i j hij => by
        rcases lt_or_gt_of_ne hij with h | h
        · exact UI _ (PI i) _ (PI j) (xI _ _ (Px i j h))
        · exact (UI _ (PI j) _ (PI i) (xI _ _ (Px j i h))).symm) hU3
      (fun i ε ε0 => by
        obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((cU _ (IK _ (PI i))).tendsto.eventually (Metric.ball_mem_nhds _ ε0))
        obtain ⟨ρ, ρ0, hρ⟩ := dn _ (PI i) (min δ ε) (lt_min δ0 ε0) ε ε0
        refine ⟨ρ, ρ0, fun r r0 r1 h hh => ?_⟩
        obtain ⟨w, wK, w1, w2, w3⟩ := hρ r r0 r1 (τ*h) (by
          rw [abs_mul, habs, one_mul]; exact hh) _ V0
        refine ⟨w, wK, ?_, ?_, ?_, fun h0 => w2 ⟨wK, h0⟩⟩
        · have h1 := (dist_le_pi_dist w (P i) 0).trans_lt (w1.trans_le (min_le_right _ _))
          rw [Real.dist_eq] at h1
          have e : x w - x (P i) = τ * (w 0 - P i 0) := by rw [hx]; ring
          rw [e, abs_mul, habs, one_mul]; exact h1
        · have h1 : dist (U w) (U (P i)) < ε := hδ ⟨w1.trans_le (min_le_left _ _), wK⟩
          rwa [Real.dist_eq] at h1
        · have e : y w - r*h = τ * (π w - t - r*(τ*h)) := by
            rw [hy]; simp only; linear_combination (r*h) * hτ
          rw [e, abs_mul, habs, one_mul]; exact w3)
    have m1 := m 0 1 (by decide)
    have m2 := m 1 2 (by decide)
    have m3 := m 2 3 (by decide)
    rw [hP] at m1 m2 m3 e
    exact ⟨m1, m2, m3, e⟩
  -- contradiction with flatness
  have Upb : U p < U b := by
    obtain ⟨z, hz, h1, h2⟩ := side _ ha0
    obtain ⟨m1, m2, m3, _⟩ := cross z hz (by rw [hx]; simp only; linarith) (by rw [hx]; simp only; linarith)
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (U a - U p)*(x b - x a) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ A, A = (U b - U a)*(x a - x p) := ⟨_, rfl⟩
  have AB : 0 < A ∧ 0 < B := by
    obtain ⟨z, hz, h1, h2⟩ := side _ ha0
    obtain ⟨m1, m2, m3, _⟩ := cross z hz (by rw [hx]; simp only; linarith) (by rw [hx]; simp only; linarith)
    rw [hA, hB]
    exact ⟨mul_pos (by linarith) (by linarith), mul_pos (by linarith) (by linarith)⟩
  obtain ⟨A0, B0⟩ := AB
  obtain ⟨M, hM⟩ : ∃ M, M = (|u0| + |u1|) * (1 + |s|) + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have xx : 0 < x b - x p := by linarith
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (M * (x b - x p) * B) < (U b - U p)/2 * A := by
    refine ⟨(U b - U p)/4 * A / (M * (x b - x p) * B), by
      have : 0 < U b - U p := by linarith
      positivity, ?_⟩
    have : 0 < U b - U p := by linarith
    rw [div_mul_cancel₀ _ (by positivity)]
    nlinarith
  obtain ⟨δ, δ0, hδ⟩ := flat p (IG p hpI) ε ε0
  have Upb' : 0 < U b - U p := by linarith
  obtain ⟨z, hz, z1, z2⟩ := side (min (τ*(a 0 - p 0)) (min (δ/(1+|s|)) ((U b - U p)/2/(ε*M))))
    (lt_min ha0 (lt_min (by positivity) (by positivity)))
  have z3 := z2.trans_le (min_le_left _ _)
  have z4 := z2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have z5 := z2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨d, hd⟩ : ∃ d, d = τ * (z 0 - p 0) := ⟨_, rfl⟩
  rw [← hd] at z1 z3 z4 z5
  have xz : x z - x p = d := by rw [hx, hd]; ring
  have dz : |z 0 - p 0| = d := by
    have : |d| = |z 0 - p 0| := by
      rw [hd, abs_mul]
      rw [habs, one_mul]
    rw [← this, abs_of_pos z1]
  have ds : dist z p ≤ (1+|s|) * d := by
    rw [dist_pi_le_iff (by positivity)]
    intro i; rw [Real.dist_eq]; fin_cases i
    · show |z 0 - p 0| ≤ _
      rw [dz]; nlinarith [abs_nonneg s]
    · show |z 1 - p 1| ≤ _
      have : z 1 - p 1 = s * (z 0 - p 0) := by rw [It z hz, It p hpI]; ring
      rw [this, abs_mul, dz]; nlinarith [abs_nonneg s]
  obtain ⟨f0, f1⟩ := hδ z (IK z hz) (ds.trans_lt (by rw [lt_div_iff₀ (by positivity)] at z4; linarith))
  obtain ⟨m1, m2, m3, e⟩ := cross z hz (by linarith) (by rw [hx] at xz ⊢; simp only at xz ⊢; linarith)
  have UZ : U z - U p ≤ ε * M * d := by
    have e1 : U z - U p = u0 * (f z 0 - f p 0) + u1 * (f z 1 - f p 1) := by rw [hU]; ring
    rw [e1]
    calc _ ≤ |u0| * |f z 0 - f p 0| + |u1| * |f z 1 - f p 1| := by
          rw [← abs_mul, ← abs_mul]; exact add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ |u0| * (ε * ((1+|s|) * d)) + |u1| * (ε * ((1+|s|) * d)) := by
          have h1 := f0.trans (mul_le_mul_of_nonneg_left ds ε0.le)
          have h2 := f1.trans (mul_le_mul_of_nonneg_left ds ε0.le)
          gcongr
      _ = ε * (M - 1) * d := by rw [hM]; ring
      _ ≤ _ := by have := mul_pos ε0 z1; nlinarith
  have UZ2 : (U b - U p)/2 ≤ U b - U z := by
    rw [lt_div_iff₀ (by positivity)] at z5
    linarith
  rw [← hA, ← hB, xz] at e
  have l1 : (U b - U p)/2 * d * A ≤ (U b - U z) * d * A := by gcongr
  have xza : x z < x a := by
    have : x a - x p = τ*(a 0 - p 0) := by rw [hx]; ring
    linarith
  have l2 : (U z - U p)*(x b - x z)*B ≤ (ε * M * d) * (x b - x p) * B := by
    have : x b - x z ≤ x b - x p := by linarith
    have h3 : 0 ≤ x b - x z := by linarith
    gcongr
  have l3 := mul_lt_mul_of_pos_right hε z1
  nlinarith

def D3 (a b c : Fin 3 → ℝ) : ℝ := a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)
  + a 2 * (b 0 * c 1 - b 1 * c 0)

noncomputable def nv (Y : ℕ → Point) (n : ℕ) : Fin 3 → ℝ := ‖liftPoint (Y n)‖⁻¹ • liftPoint (Y n)

def Rl (X Y : ℕ → Point) : Set (Point × (Fin 3 → ℝ)) := closure (Set.range fun n => (X n, nv Y n))

theorem lift_ne (p : Point) : liftPoint p ≠ 0 := by
  intro h; have := congrFun h 2; simp [liftPoint] at this

theorem D3_lift (a b c : Point) : D3 (liftPoint a) (liftPoint b) (liftPoint c) = Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b c := by
  simp [D3, liftPoint, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring

theorem idx_sign (X Y : ℕ → Point)
    (hchi : ∀ x : ℕ × ℕ × ℕ,
      orientation (X x.1) (X x.2.1) (X x.2.2) = orientation (Y x.1) (Y x.2.1) (Y x.2.2))
    (hXg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos X) (i j k : ℕ) :
    0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k) := by
  by_cases h1 : i = j
  · rw [h1]; simp [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]
  by_cases h2 : i = k
  · rw [h2]; simp [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]
  by_cases h3 : j = k
  · rw [h3]; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]
    apply le_of_eq; ring
  exact (Prove2MeProjectiveRigidity.Proof_projective_equivalence.orient_prod_pos _ _ _ _ _ _ (hchi (i, j, k)) (hXg i j k h1 h2 h3)).le

open Filter Topology in
theorem Rl_sign (X Y : ℕ → Point)
    (hs : ∀ i j k, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k))
    (p q r : Point × (Fin 3 → ℝ)) (hp : p ∈ Rl X Y) (hq : q ∈ Rl X Y) (hr : r ∈ Rl X Y) :
    0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt p.1 q.1 r.1 * D3 p.2 q.2 r.2 := by
  obtain ⟨u, hu, tu⟩ := mem_closure_iff_seq_limit.mp hp
  obtain ⟨v, hv, tv⟩ := mem_closure_iff_seq_limit.mp hq
  obtain ⟨w, hw, tw⟩ := mem_closure_iff_seq_limit.mp hr
  have cF : Continuous (fun t : (Point × (Fin 3 → ℝ)) × (Point × (Fin 3 → ℝ)) × (Point × (Fin 3 → ℝ)) =>
      Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt t.1.1 t.2.1.1 t.2.2.1 * D3 t.1.2 t.2.1.2 t.2.2.2) := by
    simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt, D3]; fun_prop
  refine ge_of_tendsto' ((cF.tendsto (p, q, r)).comp (tu.prodMk_nhds (tv.prodMk_nhds tw))) fun n => ?_
  obtain ⟨i, hi⟩ := hu n
  obtain ⟨j, hj⟩ := hv n
  obtain ⟨k, hk⟩ := hw n
  show 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (u n).1 (v n).1 (w n).1 * D3 (u n).2 (v n).2 (w n).2
  rw [← hi, ← hj, ← hk]
  have h1 := hs i j k
  have e : D3 (nv Y i) (nv Y j) (nv Y k) = ‖liftPoint (Y i)‖⁻¹ * ‖liftPoint (Y j)‖⁻¹ * ‖liftPoint (Y k)‖⁻¹
      * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k) := by
    rw [← D3_lift]; simp only [D3, nv, Pi.smul_apply, smul_eq_mul]; ring
  show 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * D3 (nv Y i) (nv Y j) (nv Y k)
  rw [e]
  have h2 : 0 ≤ ‖liftPoint (Y i)‖⁻¹ * ‖liftPoint (Y j)‖⁻¹ * ‖liftPoint (Y k)‖⁻¹ := by positivity
  have := mul_nonneg h2 h1
  linarith

theorem Rl_prop (X Y : ℕ → Point) (p : Point × (Fin 3 → ℝ)) (hp : p ∈ Rl X Y) : ‖p.2‖ = 1 ∧ 0 ≤ p.2 2 := by
  have hc : IsClosed {p : Point × (Fin 3 → ℝ) | ‖p.2‖ = 1 ∧ 0 ≤ p.2 2} :=
    (isClosed_eq continuous_snd.norm continuous_const).inter
      (isClosed_le continuous_const ((continuous_apply 2).comp continuous_snd))
  refine closure_minimal ?_ hc hp
  rintro _ ⟨n, rfl⟩
  have h0 := norm_pos_iff.mpr (lift_ne (Y n))
  refine ⟨?_, ?_⟩
  · show ‖nv Y n‖ = 1
    rw [nv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · show 0 ≤ nv Y n 2
    simp [nv, liftPoint]

open Filter Topology in
theorem Rl_ex (X Y : ℕ → Point) (x : Point) (hx : ∀ r > 0, ∃ n, dist (X n) x < r) : ∃ w, (x, w) ∈ Rl X Y := by
  choose m hm using fun n : ℕ => hx (1/((n:ℝ)+1)) (by positivity)
  have t1 : Tendsto (fun n => X (m n)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hm n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w, _, φ, hφ, t2⟩ := (isCompact_sphere (0 : Fin 3 → ℝ) 1).tendsto_subseq (x := fun n => nv Y (m n)) (fun n => by
    have := (Rl_prop X Y (X (m n), nv Y (m n)) (subset_closure ⟨m n, rfl⟩)).1
    simpa using this)
  exact ⟨w, mem_closure_of_tendsto ((t1.comp hφ.tendsto_atTop).prodMk_nhds t2)
    (Eventually.of_forall fun n => ⟨m (φ n), rfl⟩)⟩

theorem nv_D3 (X Y : ℕ → Point) (hs : ∀ i j k, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k))
    (i j : ℕ) (a : Point) (w : Fin 3 → ℝ) (ha : (a, w) ∈ Rl X Y) :
    0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) a * D3 (liftPoint (Y i)) (liftPoint (Y j)) w := by
  have h := Rl_sign X Y hs (X i, nv Y i) (X j, nv Y j) (a, w) (subset_closure ⟨i, rfl⟩) (subset_closure ⟨j, rfl⟩) ha
  have h1 := norm_pos_iff.mpr (lift_ne (Y i))
  have h2 := norm_pos_iff.mpr (lift_ne (Y j))
  have e : D3 (nv Y i) (nv Y j) w = (‖liftPoint (Y i)‖⁻¹ * ‖liftPoint (Y j)‖⁻¹) * D3 (liftPoint (Y i)) (liftPoint (Y j)) w := by
    simp only [D3, nv, Pi.smul_apply, smul_eq_mul]; ring
  simp only at h
  rw [e] at h
  have h3 : 0 < ‖liftPoint (Y i)‖⁻¹ * ‖liftPoint (Y j)‖⁻¹ := by positivity
  refine nonneg_of_mul_nonneg_right (a := ‖liftPoint (Y i)‖⁻¹ * ‖liftPoint (Y j)‖⁻¹) ?_ h3
  linarith

theorem Rl_inj (X Y : ℕ → Point) (hs : ∀ i j k, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k))
    (hYg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos Y) (S : Set Point) (hS : 1 < dimH S)
    (hinf : ∀ x ∈ S, ∀ r > 0, ∀ n : ℕ, ∃ m > n, dist (X m) x < r)
    (a b : Point) (hab : a ≠ b) (w w' : Fin 3 → ℝ) (ha : (a, w) ∈ Rl X Y) (hb : (b, w') ∈ Rl X Y)
    (l : ℝ) (hl : l ≠ 0) (hw : w' = l • w) : False := by
  obtain ⟨s, hsS, t, htS, hst⟩ : ∃ s ∈ S, ∃ t ∈ S, l * (Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt s t a * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt s t b) < 0 := by
    rcases lt_or_gt_of_ne hl with h | h
    · have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hab (by funext i; fin_cases i <;> simp <;> linarith [hcon.1, hcon.2])
      obtain ⟨s, h1, t, h2, h3⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.same_dim S hS a b _ _ hne (by ring)
      exact ⟨s, h1, t, h2, mul_neg_of_neg_of_pos h h3⟩
    · obtain ⟨s, h1, t, h2, h3⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.sep_dim S hS a b hab
      exact ⟨s, h1, t, h2, mul_neg_of_pos_of_neg h h3⟩
  have cF : Continuous (fun q : Point × Point => l * (Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt q.1 q.2 a * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt q.1 q.2 b)) := by
    simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; fun_prop
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp ((cF.tendsto (s, t)).eventually (gt_mem_nhds hst))
  have zero : ∀ i j, dist (X i) s < r → dist (X j) t < r → D3 (liftPoint (Y i)) (liftPoint (Y j)) w = 0 := by
    intro i j hi hj
    have h1 := hr (y := (X i, X j)) (by rw [Prod.dist_eq]; exact max_lt hi hj)
    simp only at h1
    have h2 := nv_D3 X Y hs i j a w ha
    have h3 := nv_D3 X Y hs i j b w' hb
    have e : D3 (liftPoint (Y i)) (liftPoint (Y j)) w' = l * D3 (liftPoint (Y i)) (liftPoint (Y j)) w := by
      rw [hw]; simp only [D3, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at h3
    by_contra hne
    have h4 := mul_nonneg h2 h3
    have h5 := mul_neg_of_neg_of_pos h1 (mul_self_pos.mpr hne)
    linarith
  obtain ⟨i, _, hi⟩ := hinf s hsS r r0 0
  obtain ⟨i', hii, hi'⟩ := hinf s hsS r r0 i
  obtain ⟨j0, hj0, h0⟩ := hinf t htS r r0 i'
  obtain ⟨j1, hj1, h1⟩ := hinf t htS r r0 j0
  obtain ⟨j2, hj2, h2⟩ := hinf t htS r r0 j1
  have w0 : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra h
    push Not at h
    have h3 := (Rl_prop X Y _ ha).1
    have : w = 0 := by funext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
    simp [this] at h3
  have YY : Y i ≠ Y i' := by
    intro h
    have := hYg i i' j0 (by omega) (by omega) (by omega)
    rw [h] at this; simp at this
  have conv : ∀ a m : Point, D3 (liftPoint a) (liftPoint m) w = 0 →
      w 0 * (a 1 - m 1) - w 1 * (a 0 - m 0) + w 2 * (a 0 * m 1 - a 1 * m 0) = 0 := by
    intro a m h
    rw [← h]; simp [D3, liftPoint]; ring
  refine shared_image_false (w 0) (w 1) (w 2) w0 (Y i) (Y i') YY ![Y j0, Y j1, Y j2]
    (hYg j0 j1 j2 (by omega) (by omega) (by omega)) ?_ ?_
  · intro k; fin_cases k
    · exact conv _ _ (zero i j0 hi h0)
    · exact conv _ _ (zero i j1 hi h1)
    · exact conv _ _ (zero i j2 hi h2)
  · intro k; fin_cases k
    · exact conv _ _ (zero i' j0 hi' h0)
    · exact conv _ _ (zero i' j1 hi' h1)
    · exact conv _ _ (zero i' j2 hi' h2)

theorem Rl_line (X Y : ℕ → Point) (hs : ∀ i j k, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k))
    (hXg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos X)
    (hYg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos Y) (S : Set Point) (hS : 1 < dimH S)
    (hinf : ∀ x ∈ S, ∀ r > 0, ∀ n : ℕ, ∃ m > n, dist (X m) x < r)
    (a b c : ℝ) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    dimH {x | ∃ w, (x, w) ∈ Rl X Y ∧ a * w 0 + b * w 1 + c * w 2 = 0} ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun i => a * Y i 0 + b * Y i 1 + c := ⟨_, rfl⟩
  -- at most two samples on the line
  have trip : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ (g i = 0 ∧ g j = 0 ∧ g k = 0) := by
    rintro i j k h1 h2 h3 ⟨g1, g2, g3⟩
    rw [hg] at g1 g2 g3
    obtain ⟨r1, r2, r3⟩ := covec_zero a b c _ _ _ (hYg i j k h1 h2 h3) g1 g2 g3
    rcases habc with h | h | h
    · exact h r1
    · exact h r2
    · exact h r3
  obtain ⟨i, j, hij, gi, gj⟩ : ∃ i j, i ≠ j ∧ g i ≠ 0 ∧ g j ≠ 0 := by
    have t1 := trip 0 1 2 (by norm_num) (by norm_num) (by norm_num)
    by_cases h0 : g 0 = 0
    · by_cases h1 : g 1 = 0
      · exact ⟨2, 3, by norm_num, fun h => t1 ⟨h0, h1, h⟩, fun h => trip 0 1 3 (by norm_num) (by norm_num) (by norm_num) ⟨h0, h1, h⟩⟩
      · by_cases h2 : g 2 = 0
        · exact ⟨1, 3, by norm_num, h1, fun h => trip 0 2 3 (by norm_num) (by norm_num) (by norm_num) ⟨h0, h2, h⟩⟩
        · exact ⟨1, 2, by norm_num, h1, h2⟩
    · by_cases h1 : g 1 = 0
      · by_cases h2 : g 2 = 0
        · exact ⟨0, 3, by norm_num, h0, fun h => trip 1 2 3 (by norm_num) (by norm_num) (by norm_num) ⟨h1, h2, h⟩⟩
        · exact ⟨0, 2, by norm_num, h0, h2⟩
      · exact ⟨0, 1, by norm_num, h0, h1⟩
  have Xne : X i ≠ X j := by
    intro h
    obtain ⟨k, k1, k2⟩ : ∃ k, i ≠ k ∧ j ≠ k := ⟨i + j + 1, by omega, by omega⟩
    have := hXg i j k hij k1 k2
    rw [h] at this; simp at this
  obtain ⟨s, ⟨w, hw, lw⟩, t, ⟨w', hw', lw'⟩, hst⟩ : ∃ s ∈ {x | ∃ w, (x, w) ∈ Rl X Y ∧ a * w 0 + b * w 1 + c * w 2 = 0},
      ∃ t ∈ {x | ∃ w, (x, w) ∈ Rl X Y ∧ a * w 0 + b * w 1 + c * w 2 = 0},
      (g i * g j) * (Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt s t (X i) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt s t (X j)) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero gi gj) with h | h
    · have hne : X j 0 - X i 0 ≠ 0 ∨ X j 1 - X i 1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact Xne (by funext i; fin_cases i <;> simp <;> linarith [hcon.1, hcon.2])
      obtain ⟨s, h1, t, h2, h3⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.same_dim _ hcon (X i) (X j) _ _ hne (by ring)
      exact ⟨s, h1, t, h2, mul_neg_of_neg_of_pos h h3⟩
    · obtain ⟨s, h1, t, h2, h3⟩ := Prove2MeProjectiveRigidity.Proof_projective_equivalence.sep_dim _ hcon (X i) (X j) Xne
      exact ⟨s, h1, t, h2, mul_neg_of_pos_of_neg h h3⟩
  have st : s ≠ t := by rintro rfl; simp [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt] at hst
  have si := nv_D3 X Y hs i i s w hw
  have sg : ∀ i, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt s t (X i) * D3 w w' (liftPoint (Y i)) := by
    intro i
    have h := Rl_sign X Y hs (s, w) (t, w') (X i, nv Y i) hw hw' (subset_closure ⟨i, rfl⟩)
    have h1 := norm_pos_iff.mpr (lift_ne (Y i))
    have e : D3 w w' (nv Y i) = ‖liftPoint (Y i)‖⁻¹ * D3 w w' (liftPoint (Y i)) := by
      simp only [D3, nv, Pi.smul_apply, smul_eq_mul]; ring
    simp only at h
    rw [e] at h
    refine nonneg_of_mul_nonneg_right (a := ‖liftPoint (Y i)‖⁻¹) ?_ (by positivity)
    linarith
  -- cross product is a multiple of (a,b,c)
  obtain ⟨n0, hn0⟩ : ∃ n, n = w 1 * w' 2 - w 2 * w' 1 := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n, n = w 2 * w' 0 - w 0 * w' 2 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n, n = w 0 * w' 1 - w 1 * w' 0 := ⟨_, rfl⟩
  have c1 : n0 * b = n1 * a := by rw [hn0, hn1]; linear_combination (w' 2) * lw - (w 2) * lw'
  have c2 : n0 * c = n2 * a := by rw [hn0, hn2]; linear_combination (w 1) * lw' - (w' 1) * lw
  have c3 : n1 * c = n2 * b := by rw [hn1, hn2]; linear_combination (w' 0) * lw - (w 0) * lw'
  obtain ⟨m, m0, m1, m2⟩ : ∃ m, n0 = m * a ∧ n1 = m * b ∧ n2 = m * c := by
    rcases habc with h | h | h
    · exact ⟨n0/a, by field_simp, by field_simp; linarith, by field_simp; linarith⟩
    · exact ⟨n1/b, by field_simp; linarith, by field_simp, by field_simp; linarith⟩
    · exact ⟨n2/c, by field_simp; linarith, by field_simp; linarith, by field_simp⟩
  have dg : ∀ i, D3 w w' (liftPoint (Y i)) = m * g i := by
    intro i
    have : D3 w w' (liftPoint (Y i)) = n0 * Y i 0 + n1 * Y i 1 + n2 := by
      rw [hn0, hn1, hn2]; simp [D3, liftPoint]; ring
    rw [this, m0, m1, m2, hg]; ring
  have mz : m = 0 := by
    by_contra hm
    have h1 := sg i
    have h2 := sg j
    rw [dg] at h1 h2
    have h3 := mul_nonneg h1 h2
    have h4 := mul_neg_of_neg_of_pos hst (mul_self_pos.mpr hm)
    linarith
  rw [mz, zero_mul] at m0 m1 m2
  rw [hn0] at m0; rw [hn1] at m1; rw [hn2] at m2
  have nw := (Rl_prop X Y _ hw).1
  have nw' := (Rl_prop X Y _ hw').1
  simp only at nw nw'
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h
    push Not at h
    have : w = 0 := funext h
    simp [this] at nw
  have hw2 : w' = (w' k / w k) • w := by
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hk]
    fin_cases k <;> fin_cases l <;> simp <;> linarith
  refine Rl_inj X Y hs hYg S hS hinf s t st w w' hw hw' _ ?_ hw2
  intro h0
  rw [h0, zero_smul] at hw2
  simp [hw2] at nw'

theorem Rl_dbl (X Y : ℕ → Point) (hs : ∀ i j k, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k))
    (hYg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos Y) (σ : MeasureTheory.Measure Point)
    (hnull : ∀ E : Set Point, dimH E ≤ 1 → σ E = 0) :
    σ {x | ∃ y y' : Point, y ≠ y' ∧ (∃ w, (x, w) ∈ Rl X Y ∧ 0 < w 2 ∧ w = w 2 • liftPoint y) ∧
      (∃ w, (x, w) ∈ Rl X Y ∧ 0 < w 2 ∧ w = w 2 • liftPoint y')} = 0 := by
  obtain ⟨D, Dc, Dd⟩ := TopologicalSpace.exists_countable_dense Point
  obtain ⟨Q, hQ⟩ : ∃ Q : Point → Point → Prop, Q = fun x y => ∃ w, (x, w) ∈ Rl X Y ∧ 0 < w 2 ∧ w = w 2 • liftPoint y := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Point → Point → ℕ → ℕ → Set Point, T = fun (d d' : Point) (n i : ℕ) =>
    {x : Point | (∀ p ∈ Metric.ball d (1/((n:ℝ)+1)), ∀ q ∈ Metric.ball d (1/((n:ℝ)+1)), ∀ p' ∈ Metric.ball d' (1/((n:ℝ)+1)),
      ∀ q' ∈ Metric.ball d' (1/((n:ℝ)+1)), 0 < Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt p p' (Y i) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt q q' (Y i)) ∧
      ∃ y y', y ∈ Metric.ball d (1/((n:ℝ)+1)) ∧ y' ∈ Metric.ball d' (1/((n:ℝ)+1)) ∧ Q x y ∧ Q x y'} := ⟨_, rfl⟩
  have qs : ∀ x1 x2 y1 y2, Q x1 y1 → Q x2 y2 → ∀ i, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt x1 x2 (X i) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt y1 y2 (Y i) := by
    intro x1 x2 y1 y2 h1 h2 i
    rw [hQ] at h1 h2
    obtain ⟨w1, a1, b1, c1⟩ := h1
    obtain ⟨w2, a2, b2, c2⟩ := h2
    have h := Rl_sign X Y hs (x1, w1) (x2, w2) (X i, nv Y i) a1 a2 (subset_closure ⟨i, rfl⟩)
    have h1 := norm_pos_iff.mpr (lift_ne (Y i))
    have e : D3 w1 w2 (nv Y i) = (w1 2 * w2 2 * ‖liftPoint (Y i)‖⁻¹) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt y1 y2 (Y i) := by
      rw [← D3_lift]
      have g1 := fun k => congrFun c1 k
      have g2 := fun k => congrFun c2 k
      simp only [Pi.smul_apply, smul_eq_mul] at g1 g2
      simp only [D3, nv, Pi.smul_apply, smul_eq_mul]
      rw [g1 0, g1 1, g2 0, g2 1]
      simp [liftPoint]; ring
    simp only at h
    rw [e] at h
    refine nonneg_of_mul_nonneg_right (a := w1 2 * w2 2 * ‖liftPoint (Y i)‖⁻¹) ?_ (by positivity)
    linarith
  have T0 : ∀ d d' n i, σ (T d d' n i) = 0 := by
    intro d d' n i
    have col : ∀ x1 ∈ T d d' n i, ∀ x2 ∈ T d d' n i, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt x1 x2 (X i) = 0 := by
      intro x1 h1 x2 h2
      rw [hT] at h1 h2
      obtain ⟨hb, y1, y1', a1, a2, a3, a4⟩ := h1
      obtain ⟨_, y2, y2', b1, b2, b3, b4⟩ := h2
      have c1 := qs x1 x2 y1 y2' a3 b4 i
      have c2 := qs x1 x2 y1' y2 a4 b3 i
      have c3 := hb y1 a1 y2 b1 y2' b2 y1' a2
      by_contra hne
      have e : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt y1' y2 (Y i) = - Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt y2 y1' (Y i) := by
        simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; ring
      rw [e] at c2
      have c4 := mul_nonneg c1 c2
      have c5 := mul_pos (mul_self_pos.mpr hne) c3
      linarith
    refine hnull _ ?_
    by_cases hx : ∃ x1 ∈ T d d' n i, x1 ≠ X i
    · obtain ⟨x1, h1, h2⟩ := hx
      refine (dimH_mono (fun x hx => ?_)).trans (Prove2MeProjectiveRigidity.Proof_projective_equivalence.dimH_line_le (-(X i 1 - x1 1)) (X i 0 - x1 0)
        (-(X i 1 - x1 1) * x1 0 + (X i 0 - x1 0) * x1 1) ?_)
      · have := col x1 h1 x hx
        simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt] at this
        show -(X i 1 - x1 1) * x 0 + (X i 0 - x1 0) * x 1 = _
        linarith
      · by_contra hcon
        push Not at hcon
        exact h2 (by funext i; fin_cases i <;> simp <;> linarith [hcon.1, hcon.2])
    · push Not at hx
      have : (T d d' n i).Subsingleton := fun a ha b hb => (hx a ha).trans (hx b hb).symm
      rw [this.dimH_zero]; exact bot_le
  refine MeasureTheory.measure_mono_null ?_ ((MeasureTheory.measure_biUnion_null_iff Dc).mpr fun d _ =>
    (MeasureTheory.measure_biUnion_null_iff Dc).mpr fun d' _ => MeasureTheory.measure_iUnion_null fun n =>
      MeasureTheory.measure_iUnion_null fun i => T0 d d' n i)
  rintro x ⟨y, y', hne, h1, h2⟩
  obtain ⟨i, hi⟩ : ∃ i, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt y y' (Y i) ≠ 0 := by
    by_contra h
    push Not at h
    have k : ∀ i, -(y' 1 - y 1) * Y i 0 + (y' 0 - y 0) * Y i 1 + ((y' 1 - y 1) * y 0 - (y' 0 - y 0) * y 1) = 0 := by
      intro i; have := h i; simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt] at this; linarith
    obtain ⟨r1, r2, _⟩ := covec_zero _ _ _ _ _ _ (hYg 0 1 2 (by norm_num) (by norm_num) (by norm_num)) (k 0) (k 1) (k 2)
    exact hne (by funext i; fin_cases i <;> simp <;> linarith)
  have cF : Continuous (fun q : (Point × Point) × (Point × Point) => Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt q.1.1 q.2.1 (Y i) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt q.1.2 q.2.2 (Y i)) := by
    simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt]; fun_prop
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp ((cF.tendsto ((y, y), (y', y'))).eventually (lt_mem_nhds (mul_self_pos.mpr hi)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < r/2 by linarith)
  obtain ⟨d, hd, hd'⟩ := Dd.exists_dist_lt y (show 0 < 1/((n:ℝ)+1) by positivity)
  obtain ⟨e, he, he'⟩ := Dd.exists_dist_lt y' (show 0 < 1/((n:ℝ)+1) by positivity)
  refine Set.mem_biUnion hd (Set.mem_biUnion he (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩))
  rw [hT]
  refine ⟨fun p hp q hq p' hp' q' hq' => ?_, y, y', hd', he', by rw [hQ]; exact h1, by rw [hQ]; exact h2⟩
  have near : ∀ c u v : Point, u ∈ Metric.ball c (1/((n:ℝ)+1)) → dist v c < 1/((n:ℝ)+1) → dist u v < r := by
    intro c u v h1 h2
    have := dist_triangle_right u v c
    rw [Metric.mem_ball] at h1; linarith
  exact hr (y := ((p, q), (p', q'))) (by
    simp only [Prod.dist_eq]
    exact max_lt (max_lt (near d _ _ hp hd') (near d _ _ hq hd')) (max_lt (near e _ _ hp' he') (near e _ _ hq' he')))

open Filter Topology MeasureTheory in
theorem graph_ex (X Y : ℕ → Point) (hs : ∀ i j k, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (X i) (X j) (X k) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (Y i) (Y j) (Y k))
    (hXg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos X)
    (hYg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos Y) (S : Set Point) (hSm : MeasurableSet S) (hS : 1 < dimH S)
    (hinf : ∀ x ∈ S, ∀ r > 0, ∀ n : ℕ, ∃ m > n, dist (X m) x < r)
    (σ : Measure Point) [IsFiniteMeasure σ] (hσ : σ S ≠ 0)
    (hnull : ∀ E : Set Point, dimH E ≤ 1 → σ E = 0) :
    ∃ (K : Set Point) (f : Point → Point), IsCompact K ∧ σ K ≠ 0 ∧ ContinuousOn f K ∧ Set.InjOn f K ∧
      (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b c * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (f c)) ∧
      (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → dimH {z | z ∈ K ∧ a * f z 0 + b * f z 1 = c} ≤ 1) ∧
      (∀ a ∈ K, ∀ b ∈ K, ∀ n, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b (X n) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (Y n)) := by
  obtain ⟨E1, hE1⟩ : ∃ E, E = {x | ∃ w, (x, w) ∈ Rl X Y ∧ 0 * w 0 + 0 * w 1 + 1 * w 2 = 0} := ⟨_, rfl⟩
  have e1 : σ E1 = 0 := by rw [hE1]; exact hnull _ (Rl_line X Y hs hXg hYg S hS hinf 0 0 1 (by simp))
  obtain ⟨E2, hE2⟩ : ∃ E : Set Point, E = {x | ∃ y y' : Point, y ≠ y' ∧ (∃ w, (x, w) ∈ Rl X Y ∧ 0 < w 2 ∧ w = w 2 • liftPoint y) ∧
      (∃ w, (x, w) ∈ Rl X Y ∧ 0 < w 2 ∧ w = w 2 • liftPoint y')} := ⟨_, rfl⟩
  have e2 : σ E2 = 0 := by rw [hE2]; exact Rl_dbl X Y hs hYg σ hnull
  have e3 : σ (S \ toMeasurable σ (E1 ∪ E2)) ≠ 0 := by
    rw [measure_diff_null (by rw [measure_toMeasurable]; exact measure_union_null e1 e2)]; exact hσ
  obtain ⟨K, hKs, hKc, hK0⟩ := (hSm.diff (measurableSet_toMeasurable σ _)).exists_lt_isCompact (pos_iff_ne_zero.mpr e3)
  have KS : ∀ x ∈ K, x ∈ S := fun x hx => (hKs hx).1
  have KE : ∀ x ∈ K, x ∉ E1 ∪ E2 := fun x hx h => (hKs hx).2 (subset_toMeasurable _ _ h)
  have ex : ∀ x, ∃ w, x ∈ K → (x, w) ∈ Rl X Y := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨w, hw⟩ := Rl_ex X Y x (fun r r0 => by obtain ⟨m, _, h⟩ := hinf x (KS x hx) r r0 0; exact ⟨m, h⟩)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose w hw using ex
  have pos : ∀ x ∈ K, ∀ v, (x, v) ∈ Rl X Y → 0 < v 2 := by
    intro x hx v hv
    refine lt_of_le_of_ne (Rl_prop X Y _ hv).2 fun h => KE x hx (Or.inl ?_)
    rw [hE1]; exact ⟨v, hv, by
      have h' : (0:ℝ) = v 2 := h
      rw [← h']; ring⟩
  have pr : ∀ v : Fin 3 → ℝ, 0 < v 2 → v = v 2 • liftPoint ![v 0 / v 2, v 1 / v 2] := by
    intro v h; funext i; fin_cases i <;> simp [liftPoint] <;> field_simp
  have uniq : ∀ x ∈ K, ∀ v, (x, v) ∈ Rl X Y → v = w x := by
    intro x hx v hv
    have p1 := pos x hx v hv
    have p2 := pos x hx _ (hw x hx)
    have h1 : (![v 0 / v 2, v 1 / v 2] : Point) = ![w x 0 / w x 2, w x 1 / w x 2] := by
      by_contra hne
      exact KE x hx (Or.inr (by rw [hE2]; exact ⟨_, _, hne, ⟨v, hv, p1, pr v p1⟩, ⟨w x, hw x hx, p2, pr _ p2⟩⟩))
    have n1 := (Rl_prop X Y _ hv).1
    have n2 := (Rl_prop X Y _ (hw x hx)).1
    simp only at n1 n2
    have q1 := pr v p1
    have q2 := pr _ p2
    rw [h1] at q1
    rw [q1, norm_smul, Real.norm_eq_abs, abs_of_pos p1] at n1
    rw [q2, norm_smul, Real.norm_eq_abs, abs_of_pos p2] at n2
    have l0 := norm_pos_iff.mpr (lift_ne ![w x 0 / w x 2, w x 1 / w x 2])
    have h2 : v 2 = w x 2 := mul_right_cancel₀ l0.ne' (n1.trans n2.symm)
    rw [q1, h2, ← q2]
  have cw : ContinuousOn w K := by
    intro x hx
    refine IsCompact.tendsto_nhds_of_unique_mapClusterPt (isCompact_sphere (0 : Fin 3 → ℝ) 1) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have := (Rl_prop X Y _ (hw z hz)).1
      simpa using this
    · intro v _ hv
      apply uniq x hx
      by_contra hno
      have op : (Rl X Y)ᶜ ∈ 𝓝 (x, v) := isClosed_closure.isOpen_compl.mem_nhds hno
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp op
      have f1 := (mapClusterPt_iff_frequently.mp hv) B hB
      have f2 : ∀ᶠ z in 𝓝[K] x, z ∈ A ∧ z ∈ K := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hA, self_mem_nhdsWithin] with z a b using ⟨a, b⟩
      obtain ⟨z, h1, h2, h3⟩ := (f1.and_eventually f2).exists
      exact hAB (Set.mk_mem_prod h2 h1) (hw z h3)
  obtain ⟨f, hf⟩ : ∃ f : Point → Point, f = fun x => ![w x 0 / w x 2, w x 1 / w x 2] := ⟨_, rfl⟩
  have wf : ∀ x ∈ K, w x = w x 2 • liftPoint (f x) := by
    intro x hx; rw [hf]; exact pr _ (pos x hx _ (hw x hx))
  have wD : ∀ a ∈ K, ∀ b ∈ K, ∀ v, D3 (w a) (w b) v = (w a 2 * w b 2) * D3 (liftPoint (f a)) (liftPoint (f b)) v := by
    intro a ha b hb v
    rw [wf a ha, wf b hb]; simp [D3, liftPoint]; ring
  refine ⟨K, f, hKc, hK0.ne', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    refine continuousOn_pi.mpr fun i => ?_
    have c : ∀ k, ContinuousOn (fun x => w x k) K := fun k => (continuous_apply k).comp_continuousOn cw
    fin_cases i
    · exact (c 0).div (c 2) (fun x hx => (pos x hx _ (hw x hx)).ne')
    · exact (c 1).div (c 2) (fun x hx => (pos x hx _ (hw x hx)).ne')
  · intro a ha b hb hab
    by_contra hne
    have p1 := pos a ha _ (hw a ha)
    have p2 := pos b hb _ (hw b hb)
    refine Rl_inj X Y hs hYg S hS hinf a b hne (w a) (w b) (hw a ha) (hw b hb) (w b 2 / w a 2) (div_pos p2 p1).ne' ?_
    have q1 := wf a ha
    have q2 := wf b hb
    rw [← hab] at q2
    have : (w b 2 / w a 2) • w a = (w b 2 / w a 2) • (w a 2 • liftPoint (f a)) := by rw [← q1]
    rw [this, smul_smul, div_mul_cancel₀ _ p1.ne']; exact q2
  · intro a ha b hb c hc
    have h := Rl_sign X Y hs _ _ _ (hw a ha) (hw b hb) (hw c hc)
    have p1 := pos a ha _ (hw a ha)
    have p2 := pos b hb _ (hw b hb)
    have p3 := pos c hc _ (hw c hc)
    simp only at h
    have e : D3 (w a) (w b) (w c) = (w a 2 * w b 2 * w c 2) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (f c) := by
      rw [wD a ha b hb, ← D3_lift, wf c hc]; simp [D3, liftPoint]; ring
    rw [e] at h
    refine nonneg_of_mul_nonneg_right (a := w a 2 * w b 2 * w c 2) ?_ (by positivity)
    linarith
  · intro a b c hab
    refine (dimH_mono ?_).trans (Rl_line X Y hs hXg hYg S hS hinf a b (-c) (by tauto))
    rintro z ⟨hz, h⟩
    refine ⟨w z, hw z hz, ?_⟩
    have p := pos z hz _ (hw z hz)
    rw [hf] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    field_simp at h
    linarith
  · intro a ha b hb n
    have h := Rl_sign X Y hs _ _ (X n, nv Y n) (hw a ha) (hw b hb) (subset_closure ⟨n, rfl⟩)
    have p1 := pos a ha _ (hw a ha)
    have p2 := pos b hb _ (hw b hb)
    have h1 := norm_pos_iff.mpr (lift_ne (Y n))
    simp only at h
    have e : D3 (w a) (w b) (nv Y n) = (w a 2 * w b 2 * ‖liftPoint (Y n)‖⁻¹) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (Y n) := by
      rw [wD a ha b hb, ← D3_lift]; simp only [D3, nv, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at h
    refine nonneg_of_mul_nonneg_right (a := w a 2 * w b 2 * ‖liftPoint (Y n)‖⁻¹) ?_ (by positivity)
    linarith

open Filter Topology MeasureTheory in
theorem samples_inf (μ : Measure Point) (hμ : LineNull μ) (X : ℕ → Point)
    (hXd : Prove2MeProjectiveRigidity.Proof_projective_equivalence.DenseSupp μ X) :
    ∀ x ∈ support μ, ∀ r > 0, ∀ n : ℕ, ∃ m > n, dist (X m) x < r := by
  intro x hx r r0 n
  have h := Prove2MeProjectiveRigidity.Proof_projective_equivalence.support_ball_not_sub_lines μ hμ x hx (r/2) (by linarith)
    (fun k => (0, 1, X k 1)) (fun k => Or.inr one_ne_zero)
  obtain ⟨q, ⟨hq, hqx⟩, hqn⟩ := Set.not_subset.mp h
  have hne : ∀ k, q ≠ X k := by
    rintro k rfl; apply hqn; exact Set.mem_iUnion.mpr ⟨k, by simp⟩
  have ev : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k ≤ n, ρ ≤ dist (X k) q := by
    induction n with
    | zero => exact ⟨dist (X 0) q, dist_pos.mpr (hne 0).symm, fun k hk => by rw [Nat.le_zero.mp hk]⟩
    | succ n ih =>
      obtain ⟨ρ, ρ0, hρ⟩ := ih
      refine ⟨min ρ (dist (X (n+1)) q), lt_min ρ0 (dist_pos.mpr (hne _).symm), fun k hk => ?_⟩
      rcases Nat.le_succ_iff.mp hk with h | h
      · exact (min_le_left _ _).trans (hρ k h)
      · rw [h]; exact min_le_right _ _
  obtain ⟨ρ, ρ0, hρ⟩ := ev
  obtain ⟨m, hm⟩ := hXd.2 q hq (min ρ (r/2)) (lt_min ρ0 (by linarith))
  refine ⟨m, ?_, ?_⟩
  · by_contra h
    exact absurd (hρ m (not_lt.mp h)) (not_le.mpr (hm.trans_le (min_le_left _ _)))
  · have := dist_triangle (X m) q x
    have h2 := hm.trans_le (min_le_right _ _)
    rw [Metric.mem_ball] at hqx; linarith

open Filter Topology MeasureTheory in
/-- Two points with an invertible pencil give the projective map. -/
theorem two_penc (K : Set Point) (hK : 1 < dimH K) (f : Point → Point) (z0 z1 : Point) (h0 : z0 ∈ K) (h1 : z1 ∈ K)
    (hne : z0 ≠ z1) (P0 : Penc K f z0) (P1 : Penc K f z1) (X Y : ℕ → Point)
    (hsm : ∀ a ∈ K, ∀ b ∈ K, ∀ n, 0 ≤ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a b (X n) * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f b) (Y n)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.det ≠ 0 ∧
      ∀ n, ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (liftPoint (X n)) = c • liftPoint (Y n) := by
  have hS : 1 < dimH {x | x ∈ K ∧ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt z0 z1 x ≠ 0} := by
    by_contra hcon
    have cov : K ⊆ {x | x ∈ K ∧ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt z0 z1 x ≠ 0} ∪
        {p : Point | (-(z1 1 - z0 1))*p 0 + (z1 0 - z0 0)*p 1 = (-(z1 1 - z0 1))*z0 0 + (z1 0 - z0 0)*z0 1} := by
      intro x hx
      by_cases h : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt z0 z1 x = 0
      · right
        simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt] at h
        show (-(z1 1 - z0 1))*x 0 + (z1 0 - z0 0)*x 1 = _
        linarith
      · exact Or.inl ⟨hx, h⟩
    have h2 := hK.trans_le (dimH_mono cov)
    rw [dimH_union, lt_max_iff] at h2
    rcases h2 with h2 | h2
    · exact hcon h2
    · refine absurd h2 (not_lt.mpr (Prove2MeProjectiveRigidity.Proof_projective_equivalence.dimH_line_le _ _ _ ?_))
      by_contra h
      push Not at h
      exact hne (by funext i; fin_cases i <;> simp <;> linarith [h.1, h.2])
  obtain ⟨x2, h2K, hD⟩ : ∃ x2 ∈ K, Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt z0 z1 x2 ≠ 0 := by
    by_contra h
    push Not at h
    have : {x | x ∈ K ∧ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt z0 z1 x ≠ 0} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨a, b⟩; exact b (h x a)
    rw [this, dimH_empty] at hS; exact absurd hS (by simp)
  obtain ⟨p, q, r, s, hd, H0⟩ := P0
  obtain ⟨p', q', r', s', hd', H1⟩ := P1
  obtain ⟨M, hM, hMf⟩ := pencil_proj K f z0 z1 x2 h0 h1 h2K hD p q r s p' q' r' s' hd hd' H0 H1
  exact ⟨M, hM, fun n => prop_all _ hS f M hM (fun x hx => hMf x hx.1 hx.2) (X n) (Y n)
    (fun a ha b hb => hsm a ha.1 b hb.1 n)⟩

open Filter Topology MeasureTheory in
theorem two_anchors (σ : Measure Point) [IsFiniteMeasure σ] (hσ : σ Set.univ ≠ 0) (hna : ∀ a, σ {a} = 0)
    (Go : Point → Prop) (hGo : ∀ᵐ a ∂σ, Go a) (G : Point → Set Point) (hGm : ∀ a, MeasurableSet (G a))
    (hG : ∀ a, Go a → σ (G a) ≠ 0) : ∃ a b, Go a ∧ Go b ∧ a ≠ b ∧ σ (G a ∩ G b) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := σ) (As := fun a : {a // Go a} => G a.1)
    (fun a => (hGm a.1).nullMeasurableSet)
    (fun a b hab => hcon a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h)))
  have hu : {a : {a // Go a} | 0 < σ (G a.1)} = Set.univ := by
    ext a; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact pos_iff_ne_zero.mpr (hG a.1 a.2)
  rw [hu] at h
  have hc : {a | Go a}.Countable := by
    have := h.image Subtype.val
    rw [Set.image_univ] at this
    refine Set.Countable.mono ?_ this
    intro a ha
    have ha' : Go a := ha
    exact Set.mem_range.mpr ⟨(⟨a, ha'⟩ : {a // Go a}), rfl⟩
  have z1 : σ {a | Go a} = 0 := by
    rw [← Set.biUnion_of_singleton {a | Go a}]
    exact (measure_biUnion_null_iff hc).mpr fun a _ => hna a
  apply hσ
  refine le_antisymm ?_ bot_le
  calc σ Set.univ ≤ σ ({a | Go a} ∪ {a | ¬ Go a}) := measure_mono fun a _ => by
        by_cases h : Go a
        · exact Or.inl h
        · exact Or.inr h
    _ ≤ 0 := (measure_union_le _ _).trans (by rw [z1, ae_iff.mp hGo, add_zero])

open Filter Topology MeasureTheory in
theorem exists_projective (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν) (hdim : 1 < dimH (support μ)) (X Y : ℕ → Point)
    (hchi : ∀ x : ℕ × ℕ × ℕ,
      orientation (X x.1) (X x.2.1) (X x.2.2) = orientation (Y x.1) (Y x.2.1) (Y x.2.2))
    (hXg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos X) (hXd : Prove2MeProjectiveRigidity.Proof_projective_equivalence.DenseSupp μ X)
    (hYg : Prove2MeProjectiveRigidity.Proof_projective_equivalence.GenPos Y) (hYd : Prove2MeProjectiveRigidity.Proof_projective_equivalence.DenseSupp ν Y) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.det ≠ 0 ∧
      ∀ n, ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (liftPoint (X n)) = c • liftPoint (Y n) := by
  have hs := idx_sign X Y hchi hXg
  have hcl : IsClosed (support μ) := by
    rw [Prove2MeProjectiveRigidity.Proof_projective_equivalence.support_eq]; exact Measure.isClosed_support
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 < dimH (support μ ∩ Metric.closedBall 0 n) := by
    have e : support μ = ⋃ n : ℕ, support μ ∩ Metric.closedBall 0 n := by
      rw [← Set.inter_iUnion, Metric.iUnion_closedBall_nat, Set.inter_univ]
    rw [e, dimH_iUnion, lt_iSup_iff] at hdim
    exact hdim
  obtain ⟨S, hSe⟩ : ∃ S, S = support μ ∩ Metric.closedBall 0 (n:ℝ) := ⟨_, rfl⟩
  rw [← hSe] at hn
  have hSc : IsCompact S := by rw [hSe]; exact (isCompact_closedBall _ _).inter_left hcl
  obtain ⟨σ0, C, s, hσp, hσS, hs1, hC, hb⟩ := frost S hSc hn
  obtain ⟨hna0, hE0⟩ := frost_energy σ0 C s hs1 hC hb
  have hnull0 := frost_null σ0 C s hs1 hC hna0 hb
  have hinf : ∀ x ∈ S, ∀ r > 0, ∀ n : ℕ, ∃ m > n, dist (X m) x < r := by
    intro x hx; rw [hSe] at hx; exact samples_inf μ hμ X hXd x hx.1
  have hσS' : σ0 S ≠ 0 := by
    intro h
    have h1 := measure_union_le (μ := σ0) S Sᶜ
    rw [Set.union_compl_self, h, hσS, measure_univ] at h1
    simp at h1
  obtain ⟨K, f, hKc, hK0, hfc, hfi, W, hline, hsm⟩ := graph_ex X Y hs hXg hYg S hSc.measurableSet hn hinf σ0 hσS' hnull0
  have hKd : 1 < dimH K := by
    by_contra h; exact hK0 (hnull0 K (not_lt.mp h))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = σ0.restrict K := ⟨_, rfl⟩
  haveI : IsFiniteMeasure σ := by rw [hσ]; infer_instance
  have le : σ ≤ σ0 := by rw [hσ]; exact Measure.restrict_le_self
  have hna : ∀ a, σ {a} = 0 := fun a => le_antisymm ((le {a}).trans (hna0 a).le) bot_le
  have hnull : ∀ E : Set Point, dimH E ≤ 1 → σ E = 0 := fun E h => le_antisymm ((le E).trans (hnull0 E h).le) bot_le
  have hE : ∀ ε : ENNReal, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ∫⁻ x in Metric.closedBall a ρ, ENNReal.ofReal (4 / dist a x) ∂σ ≤ ε := by
    intro ε ε0
    obtain ⟨ρ, ρ0, h⟩ := hE0 ε ε0
    exact ⟨ρ, ρ0, fun a => (lintegral_mono' (Measure.restrict_mono le_rfl le) le_rfl).trans (h a)⟩
  have hKm := hKc.measurableSet
  have hKcn : σ Kᶜ = 0 := by rw [hσ, Measure.restrict_apply hKm.compl]; simp
  have hun : σ Set.univ ≠ 0 := by rw [hσ, Measure.restrict_apply_univ]; exact hK0
  have exN : ∀ a, ∃ N : Set ℝ, MeasurableSet N ∧ volume N = 0 ∧ (a ∈ K → ∀ z0 ∈ K, z0 0 ≠ a 0 → (z0 1 - a 1)/(z0 0 - a 0) ∉ N →
      ∃ g : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, dist z z0 < δ →
        |Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a) (f z0) (f z)
          - g * Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a z0 z| ≤ ε * dist z z0) := by
    intro a
    by_cases ha : a ∈ K
    · obtain ⟨N, hN, h⟩ := anchor_diff K f hfc hfi W a ha
      exact ⟨toMeasurable volume N, measurableSet_toMeasurable _ _, by rw [measure_toMeasurable]; exact hN,
        fun _ z0 hz h1 h2 => h z0 hz h1 fun h3 => h2 (subset_toMeasurable _ _ h3)⟩
    · exact ⟨∅, MeasurableSet.empty, measure_empty, fun h => absurd h ha⟩
  choose N hNm hN0 hN using exN
  obtain ⟨a0, a1, ⟨ha0, _⟩, ⟨ha1, _⟩, ha, hG⟩ := two_anchors σ hun hna
    (fun a => a ∈ K ∧ ∀ N : Set ℝ, volume N = 0 → σ {x | x 0 ≠ a 0 ∧ (x 1 - a 1) / (x 0 - a 0) ∉ N} ≠ 0)
    ((show ∀ᵐ a ∂σ, a ∈ K from hKcn).and (radial σ hna hE))
    (fun a => {x | x 0 ≠ a 0 ∧ (x 1 - a 1) / (x 0 - a 0) ∉ N a})
    (fun a => by
      have m0 : Measurable fun x : Point => x 0 - a 0 := (measurable_pi_apply 0).sub_const _
      have m1 : Measurable fun x : Point => x 1 - a 1 := (measurable_pi_apply 1).sub_const _
      exact ((measurable_pi_apply (0 : Fin 2)) (measurableSet_singleton (a 0)).compl).inter ((m1.div m0) (hNm a).compl))
    (fun a h => h.2 _ (hN0 a))
  obtain ⟨G, hGe⟩ : ∃ G, G = {x : Point | x 0 ≠ a0 0 ∧ (x 1 - a0 1) / (x 0 - a0 0) ∉ N a0} ∩ {x | x 0 ≠ a1 0 ∧ (x 1 - a1 1) / (x 0 - a1 0) ∉ N a1} := ⟨_, rfl⟩
  have hGm : MeasurableSet G := by
    have mm : ∀ a, MeasurableSet {x : Point | x 0 ≠ a 0 ∧ (x 1 - a 1) / (x 0 - a 0) ∉ N a} := fun a => by
      have m0 : Measurable fun x : Point => x 0 - a 0 := (measurable_pi_apply 0).sub_const _
      have m1 : Measurable fun x : Point => x 1 - a 1 := (measurable_pi_apply 1).sub_const _
      exact ((measurable_pi_apply (0 : Fin 2)) (measurableSet_singleton (a 0)).compl).inter ((m1.div m0) (hNm a).compl)
    rw [hGe]; exact (mm a0).inter (mm a1)
  rw [hGe.symm] at hG
  have fne : f a0 ≠ f a1 := fun h => ha (hfi ha0 ha1 h)
  have ne2 : ∀ u v : Point, u ≠ v → (-(v 1 - u 1) ≠ 0 ∨ v 0 - u 0 ≠ 0) := by
    intro u v h
    by_contra hcon
    push Not at hcon
    exact h (by funext i; fin_cases i <;> simp <;> linarith [hcon.1, hcon.2])
  have b1 : σ {z | Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a0 a1 z = 0} = 0 := by
    refine hnull _ ((dimH_mono fun z hz => ?_).trans (Prove2MeProjectiveRigidity.Proof_projective_equivalence.dimH_line_le (-(a1 1 - a0 1)) (a1 0 - a0 0)
      (-(a1 1 - a0 1) * a0 0 + (a1 0 - a0 0) * a0 1) (ne2 _ _ ha)))
    have hz' : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a0 a1 z = 0 := hz
    simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt] at hz'
    show -(a1 1 - a0 1) * z 0 + (a1 0 - a0 0) * z 1 = _
    linarith
  have b2 : σ {z | z ∈ K ∧ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a0) (f a1) (f z) = 0} = 0 := by
    refine hnull _ ((dimH_mono fun z hz => ?_).trans (hline (-(f a1 1 - f a0 1)) (f a1 0 - f a0 0)
      (-(f a1 1 - f a0 1) * f a0 0 + (f a1 0 - f a0 0) * f a0 1) (ne2 _ _ fne)))
    have hz' := hz.2
    simp only [Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt] at hz'
    exact ⟨hz.1, by linarith⟩
  have b3 := dir_ae σ hnull K
  obtain ⟨Bd, hBd⟩ : ∃ B, B = Kᶜ ∪ ({z | Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a0 a1 z = 0} ∪
    ({z | z ∈ K ∧ Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a0) (f a1) (f z) = 0} ∪ {z0 | z0 ∈ K ∧ ¬ DD K z0})) := ⟨_, rfl⟩
  have Bd0 : σ Bd = 0 := by
    rw [hBd]; exact measure_union_null hKcn (measure_union_null b1 (measure_union_null b2 b3))
  have dich : ∀ z ∈ G, z ∉ Bd → z ∈ K ∧ (Flat K f z ∨ Penc K f z) := by
    intro z hz hzB
    rw [hBd] at hzB
    have k1 : z ∈ K := by by_contra h; exact hzB (Or.inl h)
    have k2 : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt a0 a1 z ≠ 0 := fun h => hzB (Or.inr (Or.inl h))
    have k3 : Prove2MeProjectiveRigidity.Proof_projective_equivalence.Dt (f a0) (f a1) (f z) ≠ 0 := fun h => hzB (Or.inr (Or.inr (Or.inl ⟨k1, h⟩)))
    have k4 : DD K z := by by_contra h; exact hzB (Or.inr (Or.inr (Or.inr ⟨k1, h⟩)))
    rw [hGe] at hz
    obtain ⟨g, hg⟩ := hN a0 ha0 z k1 hz.1.1 hz.1.2
    obtain ⟨g', hg'⟩ := hN a1 ha1 z k1 hz.2.1 hz.2.2
    exact ⟨k1, point_dich K f hKd hfi W hline z a0 a1 k1 k4 k2 k3 g g' hg hg'⟩
  by_cases two : ∃ z0 ∈ K, ∃ z1 ∈ K, z0 ≠ z1 ∧ Penc K f z0 ∧ Penc K f z1
  · obtain ⟨z0, h0, z1, h1, hne, P0, P1⟩ := two
    exact two_penc K hKd f z0 z1 h0 h1 hne P0 P1 X Y hsm
  · exfalso
    push Not at two
    have b4 : σ {z | z ∈ K ∧ Penc K f z} = 0 := by
      have hsub : {z | z ∈ K ∧ Penc K f z}.Subsingleton := by
        intro z hz z' hz'
        by_contra h
        exact two z hz.1 z' hz'.1 h hz.2 hz'.2
      refine hnull _ ?_
      rw [hsub.dimH_zero]; exact bot_le
    have b5 : σ (toMeasurable σ (Bd ∪ {z | z ∈ K ∧ Penc K f z})) = 0 := by
      rw [measure_toMeasurable]; exact measure_union_null Bd0 b4
    have good : ∀ z ∈ G \ toMeasurable σ (Bd ∪ {z | z ∈ K ∧ Penc K f z}), z ∈ K ∧ Flat K f z := by
      rintro z ⟨hz, hzn⟩
      have h1 : z ∉ Bd ∪ {z | z ∈ K ∧ Penc K f z} := fun h => hzn (subset_toMeasurable _ _ h)
      obtain ⟨h2, h3⟩ := dich z hz (fun h => h1 (Or.inl h))
      exact ⟨h2, h3.resolve_right fun h => h1 (Or.inr ⟨h2, h⟩)⟩
    exact flat_false σ hna hE hnull K hKm f hfc hfi W hline _ (fun z hz => (good z hz).1)
      (hGm.diff (measurableSet_toMeasurable _ _)) (by rw [measure_diff_null b5]; exact hG) (fun z hz => (good z hz).2)

/-- DEEP CORE: the frame map extends to all sample points. -/
theorem rigidity_extend (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν) (hdim : 1 < dimH (support μ)) (X Y : ℕ → Point)
    (hchi : ∀ x : ℕ × ℕ × ℕ,
      orientation (X x.1) (X x.2.1) (X x.2.2) = orientation (Y x.1) (Y x.2.1) (Y x.2.2))
    (hXf : FreqConv μ X) (hXg : GenPos X) (hXd : DenseSupp μ X)
    (hYf : FreqConv ν Y) (hYg : GenPos Y) (hYd : DenseSupp ν Y)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0)
    (hfr : ∀ j < 4, ∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint (X j)) = c • liftPoint (Y j)) :
    ∀ n, ∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint (X n)) = c • liftPoint (Y n) := by
  obtain ⟨c0, hc0, h0⟩ := hfr 0 (by norm_num)
  obtain ⟨c1, hc1, h1⟩ := hfr 1 (by norm_num)
  obtain ⟨c2, hc2, h2⟩ := hfr 2 (by norm_num)
  have hApos : 0 < A.det := det_pos_of_frame A (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2) c0 c1 c2
    hc0 hc1 hc2 h0 h1 h2 (hchi (0, 1, 2)) (hXg 0 1 2 (by norm_num) (by norm_num) (by norm_num))
  have hvc := vec_chiro_pos A hApos X Y hchi hXg
  obtain ⟨M, -, hMn⟩ := exists_projective μ ν hμ hν hdim X Y hchi hXg hXd hYg hYd
  exact extend_of_exists A M hApos X Y hchi hXg hfr hMn

/-- DEEP STEP (c): deterministic rigidity of chirotopes of good samples. -/
theorem rigidity_det (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν) (hdim : 1 < dimH (support μ)) (X Y : ℕ → Point)
    (hchi : ∀ x : ℕ × ℕ × ℕ,
      orientation (X x.1) (X x.2.1) (X x.2.2) = orientation (Y x.1) (Y x.2.1) (Y x.2.2))
    (hXf : FreqConv μ X) (hXg : GenPos X) (hXd : DenseSupp μ X)
    (hYf : FreqConv ν Y) (hYg : GenPos Y) (hYd : DenseSupp ν Y) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      ∀ n, 0 < (A.mulVec (liftPoint (X n))) 2 ∧ Y n = project A (X n) := by
  obtain ⟨A, hA, f0, f1, f2, f3⟩ := frame (X 0) (X 1) (X 2) (X 3) (Y 0) (Y 1) (Y 2) (Y 3)
    (hXg 0 1 2 (by norm_num) (by norm_num) (by norm_num))
    (hXg 3 1 2 (by norm_num) (by norm_num) (by norm_num))
    (hXg 0 3 2 (by norm_num) (by norm_num) (by norm_num))
    (hXg 0 1 3 (by norm_num) (by norm_num) (by norm_num))
    (hchi (0, 1, 2)) (hchi (3, 1, 2)) (hchi (0, 3, 2)) (hchi (0, 1, 3))
  have hfr : ∀ j < 4, ∃ c : ℝ, 0 < c ∧ A.mulVec (liftPoint (X j)) = c • liftPoint (Y j) := by
    intro j hj
    interval_cases j
    · exact f0
    · exact f1
    · exact f2
    · exact f3
  have key := rigidity_extend μ ν hμ hν hdim X Y hchi hXf hXg hXd hYf hYg hYd A hA hfr
  refine ⟨A, hA, fun n => ?_⟩
  obtain ⟨c, hc, h⟩ := key n
  obtain ⟨h1, h2⟩ := lift_eq A (X n) (Y n) c hc h
  exact ⟨h1, h2.symm⟩

/-- CORE: assembled from coupling + rigidity_det + transfer. -/
theorem core_rigidity (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν)
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n)
    (hdim : 1 < dimH (support μ)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      ∀ s, MeasurableSet s → μ (project A ⁻¹' s) = ν s := by
  obtain ⟨Gμ, hGμm, hGμs, hGμ0⟩ := exists_measurable_good _ _ (sample_good μ hμ)
  obtain ⟨Gν, hGνm, hGνs, hGν0⟩ := exists_measurable_good _ _ (sample_good ν hν)
  obtain ⟨X, hX, Y, hY, hXY⟩ :=
    coupling_same_chirotope μ ν horder Gμ Gν hGμm hGνm hGμ0 hGν0
  obtain ⟨hXf, hXg, hXd⟩ := hGμs hX
  obtain ⟨hYf, hYg, hYd⟩ := hGνs hY
  obtain ⟨A, hA, hAX⟩ := rigidity_det μ ν hμ hν hdim X Y hXY hXf hXg hXd hYf hYg hYd
  exact ⟨A, hA, transfer μ ν hμ hν X Y hXf hXd hYf A hA (fun n => (hAX n).1)
    (fun n => (hAX n).2)⟩

end Prove2MeProjectiveRigidity.Proof_projective_equivalence

open Prove2MeProjectiveRigidity.Proof_projective_equivalence

theorem Prove2MeProjectiveRigidity.projective_equivalence (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν)
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n)
    (hdim : 1 < dimH (support μ)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      μ {p | (A.mulVec (liftPoint p)) 2 = 0} = 0 ∧
      MeasureTheory.Measure.map (project A) μ = ν := by
  obtain ⟨A, hA, hpre⟩ := core_rigidity μ ν hμ hν horder hdim
  exact ⟨A, hA, null_line_at_infinity μ hμ A hA, map_eq_of_preimage μ ν A hpre⟩
