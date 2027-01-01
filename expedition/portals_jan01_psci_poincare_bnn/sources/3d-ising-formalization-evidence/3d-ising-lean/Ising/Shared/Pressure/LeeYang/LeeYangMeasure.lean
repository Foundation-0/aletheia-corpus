import Ising.Shared.HighField.LatticeGas.GasZeroMultiset
import Ising.Shared.HighField.LatticeGas.MayerLimit

/-!
# The Lee–Yang measure: a weak limit of the normalised zero-counting measures
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace Ising3D

/-- Every real function is integrable against a finite sum of Dirac masses on the circle, and
its integral is the sum of its values. -/
theorem integrable_and_integral_multiset_dirac (s : Multiset Circle) (f : Circle → ℝ) :
    Integrable f (s.map Measure.dirac).sum ∧
      ∫ z, f z ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
    exact ⟨ha.add_measure ih.1, by rw [integral_add_measure ha ih.1, integral_dirac, ih.2]⟩

/-- A finite sum of Dirac masses on the circle has total mass the number of points. -/
theorem multiset_dirac_sum_univ (s : Multiset Circle) :
    (s.map Measure.dirac).sum Set.univ = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, add_comm]

/-- The normalised counting (empirical) measure of a multiset of points of the circle, as a
probability measure; the empty multiset gets the Dirac mass at `1`. -/
noncomputable def circleEmpirical (s : Multiset Circle) : ProbabilityMeasure Circle := by
  classical
  refine ⟨if s = 0 then Measure.dirac 1 else
    (Multiset.card s : ℝ≥0∞)⁻¹ • (s.map Measure.dirac).sum, ?_⟩
  split_ifs with hs
  · infer_instance
  · exact ⟨by rw [smul_apply, multiset_dirac_sum_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (by simpa using hs) (by simp)]⟩

/-- Integrals against the empirical measure of a nonempty multiset are averages. -/
theorem integral_circleEmpirical (s : Multiset Circle) (hs : s ≠ 0) (f : Circle → ℝ) :
    ∫ z, f z ∂(circleEmpirical s : Measure Circle) = (s.map f).sum / Multiset.card s := by
  rw [circleEmpirical, ProbabilityMeasure.coe_mk, ite_eq_right hs, integral_smul_measure,
    (integrable_and_integral_multiset_dirac s f).2]
  simp [div_eq_inv_mul]

/-- For `K ≥ 0` there is an inversion-invariant probability measure on the unit circle whose
cosine moments are `-n b_n(K)`. -/
theorem exists_leeYang_measure (K : ℝ) (hK : 0 ≤ K) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
      ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K := by
  choose s hcard hinv hcoef using
    fun L : Fin 3 → ℕ ↦ exists_multiset_circle_gasLogCoeff (box L) K hK
  set ν : (Fin 3 → ℕ) → ProbabilityMeasure Circle := fun L ↦ circleEmpirical (s L) with hν
  set U : Ultrafilter (Fin 3 → ℕ) := Ultrafilter.of atTop
  have hU : (U : Filter (Fin 3 → ℕ)) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map ν) (by simp)
  have hT : ∀ f : Circle →ᵇ ℝ, Tendsto (fun L ↦ ∫ z, f z ∂(ν L : Measure Circle)) U
      (𝓝 (∫ z, f z ∂(μ : Measure Circle))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
  have hev : ∀ᶠ L in (U : Filter (Fin 3 → ℕ)), s L ≠ 0 := by
    refine hU ((eventually_ge_atTop (1 : Fin 3 → ℕ)).mono fun L hL ↦ ?_)
    rw [← Multiset.card_pos, hcard, card_box]
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    simp only [Pi.one_apply] at h0 h1 h2
    positivity
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · have hmeas : Measurable fun z : Circle ↦ z⁻¹ := continuous_inv.measurable
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable]
    let g : Circle →ᵇ ℝ := f.compContinuous ⟨fun z ↦ z⁻¹, continuous_inv⟩
    refine tendsto_nhds_unique (hT g) ((hT f).congr' ?_)
    filter_upwards [hev] with L hL
    simp only [hν, g, integral_circleEmpirical _ hL]
    congr 2
    conv_lhs => rw [← hinv L, Multiset.map_map]
    rfl
  · intro n hn
    let f : Circle →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ ((z : ℂ) ^ n).re, by fun_prop⟩
    refine tendsto_nhds_unique (hT f) ?_
    refine (((tendsto_mayerCoeff K hK n).mono_left hU).const_mul (-(n : ℝ))).congr' ?_
    filter_upwards [hev] with L hL
    simp only [hν, f, integral_circleEmpirical _ hL, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk]
    rw [hcoef L n hn, hcard, card_box]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp

end Ising3D
