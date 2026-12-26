/- Reading edition
For a closed relation on bounded profiles, shows representable differences form a
lattice-like class containing constants and pair scores, and uses circle functions to
prove density among continuous functions for L² approximation.
-/

module

public import P.PrimeCoordinates.G.GeometricCeilingPairScoreBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Closure2
open GaloisWeightFamily
section Periodic3
variable {T a : ℝ} [Fact (0 < T)]
theorem exists_circle_approx_sq_integral_lt (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ}
    [IsFiniteMeasure m] (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set ν := m.map ((↑) : ℝ → AddCircle T)
  set F := AddCircle.liftIco T a f
  have hF : MemLp F 2 ν := .of_bound (hf.comp (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco T a).measurable)).aestronglyMeasurable C
    (ae_of_all _ fun x => hC _ (AddCircle.equivIco T a x).2)
  obtain ⟨g, hg, hg2⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (by simpa using hF) (ε := ε / 4) (by positivity)
  have hi : Integrable (fun x => (F x - g x) ^ 2) ν := (hF.sub (by simpa using hg2)).integrable_sq
  set N := ν.real univ
  set η := min 1 (ε / (8 * (N + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨θ, hθ, hd⟩ := Metric.mem_closure_iff.1
    (by simp [hL] : g.toContinuousMap ∈ closure L) η hη
  refine ⟨θ, hθ, ?_⟩
  have hEtaSqMulNLeEpsEighth : η ^ 2 * N ≤ ε / 8 := by
    have : η * (8 * (N + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [min_le_left 1 (ε / (8 * (N + 1))), measureReal_nonneg (μ := ν) (s := univ)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hg
  calc ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ x, (F x - θ x) ^ 2 ∂ν := by
        refine .trans ?_ (integral_map AddCircle.measurable_mk'.aemeasurable
          ((hF.aestronglyMeasurable.sub θ.continuous.aestronglyMeasurable).pow 2)).symm
        exact integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from mem_ae_iff.2 h).mono
          fun μ hμ => by simp [F, AddCircle.liftIco_coe_apply hμ])
    _ ≤ ∫ x, (2 * (F x - g x) ^ 2 + 2 * η ^ 2) ∂ν := integral_mono_of_nonneg
        (ae_of_all _ fun _ => sq_nonneg _) ((hi.const_mul 2).add (integrable_const _))
        (ae_of_all _ fun x => by
          have := (ContinuousMap.dist_apply_le_dist x).trans_lt hd
          rw [Real.dist_eq, abs_lt] at this
          change -η < g x - θ x ∧ g x - θ x < η at this
          nlinarith [sq_nonneg (F x - g x - (g x - θ x))])
    _ < ε := by
        rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
        nlinarith
end Periodic3
variable {p : ℕ} (R : GaloisWeightFamily (p := p) → GaloisWeightFamily (p := p) → Prop)
def DegreeCompatible (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure Closed2 [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.weightTruncatedSub γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).extendedProfile3.add (const l).roundingDeficit) (.const 0)
variable {R} [Fact p.Prime] (H : Closed2 R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem DegreeCompatible.congr (h : DegreeCompatible R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : DegreeCompatible R θ' :=
  let ⟨γ, γ', r, hθ⟩ := h; ⟨γ, γ', r, fun μ hμ => (e μ hμ).trans (hθ μ hμ)⟩
namespace Closed2
include H
theorem represents_add (h : DegreeCompatible R θ) (h' : DegreeCompatible R θ') : DegreeCompatible R fun μ => θ μ + θ' μ :=
  let ⟨_, _, r, e⟩ := h; let ⟨_, _, r', e'⟩ := h'
  ⟨_, _, H.add _ _ _ _ r r', fun μ hμ => by simp [GaloisWeightFamily.add, e μ hμ, e' μ hμ]; ring⟩
theorem represents_neg (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => -θ μ :=
  let ⟨γ, γ', r, e⟩ := h; ⟨γ', γ, H.neg _ _ r, fun μ hμ => by simp [e μ hμ]⟩
theorem represents_nnreal_smul (c : ℝ≥0) (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => c * θ μ :=
  let ⟨_, _, r, e⟩ := h; ⟨_, _, H.smul c _ _ r, fun μ hμ => by simp [GaloisWeightFamily.smul, e μ hμ]; ring⟩
theorem represents_real_smul (c : ℝ) (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact (H.represents_nnreal_smul c.toNNReal h).congr fun μ _ => by simp [hc]
  · exact (H.represents_nnreal_smul (-c).toNNReal (H.represents_neg h)).congr fun μ _ => by simp [hc]
theorem represents_positive_part (h : DegreeCompatible R θ) : DegreeCompatible R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', r, e⟩ := h
  exact ⟨_, _, H.pos _ _ r, fun μ hμ => by simp [GaloisWeightFamily.weightTruncatedSub, GaloisWeightFamily.const, NNReal.coe_sub_def, e μ hμ]⟩
theorem represents_max (h : DegreeCompatible R θ) (h' : DegreeCompatible R θ') : DegreeCompatible R fun μ => max (θ μ) (θ' μ) :=
  (H.represents_add (H.represents_positive_part (H.represents_add h (H.represents_neg h'))) h').congr fun μ _ => by
    simp [← max_add_add_right]
theorem represents_min (h : DegreeCompatible R θ) (h' : DegreeCompatible R θ') : DegreeCompatible R fun μ => min (θ μ) (θ' μ) :=
  (H.represents_neg (H.represents_max (H.represents_neg h) (H.represents_neg h'))).congr fun μ _ => by simp [max_neg_neg]
theorem represents_const (c : ℝ) : DegreeCompatible R fun _ => c :=
  (H.represents_real_smul c (θ := fun _ => 1) ⟨_, _, H.one, fun μ _ => by simp [GaloisWeightFamily.const]⟩).congr
    fun μ _ => by simp
theorem represents_pair_score {l : ℝ} (hl : 0 < l) : DegreeCompatible R (pairScore p l) := by
  refine ⟨_, _, H.star l.toNNReal (by simpa), fun μ hμ => ?_⟩
  have := hl.le.trans (geometricCeil_bounds_strict2 (p := p) hl (one_pos.trans_le hμ.1)).1
  simp [GaloisWeightFamily.add, GaloisWeightFamily.extendedProfile3, GaloisWeightFamily.roundingDeficit, GaloisWeightFamily.weightTruncatedSub, GaloisWeightFamily.roundedProfile, GaloisWeightFamily.smul, GaloisWeightFamily.const, pairScore,
    NNReal.coe_sub_def, hl.le, max_eq_left this]
  rw [← max_zero_add_max_neg_zero_eq_abs_self, add_comm]; congr 2 <;> ring
end Closed2
instance prime_sub_one_pos : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 one_lt_prime_cast2⟩
def circlePairScore {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (pairScore p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, pairScore, pairScore, ← geometricCeil_mul_prime_scale one_pos hl, mul_one])
    ((continuousOn_pair_score hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem circlePairScore_apply {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) :
    circlePairScore (p := p) hl μ = pairScore p l μ :=
  show AddCircle.liftIco _ 1 (pairScore p l) μ = _ from
    AddCircle.liftIco_coe_apply (by rwa [add_sub_cancel])
theorem pair_score_eq_zero_iff {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    pairScore p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := one_lt_prime_cast2
  have hNuPos : 0 < ν := lt_of_lt_of_le one_pos hν.1
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  have hmid : ((p : ℝ) + 1) * (2 * μ / (p + 1)) / 2 = μ := by field_simp
  rw [pairScore, hmid, abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    rw [geometricCeil_of_pos hl] at h
    set n := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have h1 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp.le (by omega)
      rw [zpow_neg_one] at h1
      have h2 : ν * (p : ℝ) ^ n ≤ ν * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hNuPos.le
      have h3 : ν * (p : ℝ)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; exact hν.2
      linarith [hμ.1]
    · rw [hn, zpow_zero, mul_one] at h; exact h.symm
    · have h1 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ n := zpow_le_zpow_right₀ hp.le (by omega)
      rw [zpow_one] at h1
      have h2 : 1 * (p : ℝ) ≤ ν * (p : ℝ) ^ n := mul_le_mul hν.1 h1 (by linarith) hNuPos.le
      linarith [hμ.2]
  · rintro rfl
    refine (geometricCeil_eq_scale hl ?_ ?_).symm
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; nlinarith
theorem Closed2.closure_representable_eq_top (H : Closed2 R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | DegreeCompatible R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, (H.represents_const 0).congr fun _ _ => rfl⟩
    (fun f hf g hg => (H.represents_min hf hg).congr fun _ _ => rfl)
    (fun f hf g hg => (H.represents_max hf hg).congr fun _ _ => rfl) fun v x y => ?_
  have lift (x : AddCircle ((p : ℝ) - 1)) : ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle _) = x :=
    ⟨_, by simpa using (AddCircle.equivIco _ 1 x).2, (AddCircle.equivIco _ 1).symm_apply_apply x⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  set G := circlePairScore (p := p) hl.le
  by_cases e : ν = μ
  · exact ⟨.const _ (v μ), (H.represents_const _).congr fun _ _ => rfl, rfl, by simp [e]⟩
  have hG : G ν ≠ 0 := by rw [circlePairScore_apply _ hν]; exact mt (pair_score_eq_zero_iff hμ hν).1 e
  refine ⟨.const _ (v μ) + ((v ν - v μ) / G ν) • G, (H.represents_add (H.represents_const (v μ)) (H.represents_real_smul
    ((v ν - v μ) / G ν) (H.represents_pair_score hl))).congr fun z hz => by simp [G, circlePairScore_apply _ hz], ?_, ?_⟩
  · simp [G, circlePairScore_apply _ hμ, (pair_score_eq_zero_iff hμ hμ).2 rfl]
  · simp [hG]
theorem Closed2.exists_approx_energy (H : Closed2 R) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico 1 (p : ℝ))ᶜ = 0) (γ γ' : GaloisWeightFamily (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', r, e⟩, hθ⟩ := exists_circle_approx_sq_integral_lt (a := 1) _ H.closure_representable_eq_top
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real)
    (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have := NNReal.coe_le_coe.2 (hC ⟨μ, hμ, rfl⟩)
      have := NNReal.coe_le_coe.2 (hC' ⟨μ, hμ, rfl⟩)
      simp only [Pi.sub_apply, abs_le]; constructor <;> linarith [(γ.1 μ).2, (γ'.1 μ).2]) hε
  refine ⟨δ, δ', r, (integral_congr_ae ?_).trans_lt hθ⟩
  filter_upwards [(mem_ae_iff.2 h : ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ))] with μ hμ
  simp [show θ μ = _ from e μ hμ]
end AuxiliaryTheory.PrimeCoordinates.Closure2
