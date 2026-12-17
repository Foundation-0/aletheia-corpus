/- Reading edition
Collects degree estimates for a support filtration and step index computations. It proves
adaptedness of unipotent pairs, vanishing of the score on the empty product, and
elementary arithmetic bounds for heights.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.S.SaturatedFiltrationLocalPairing
public import P.Auxiliary.S.SaturatedFiltrationApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates LocalModels
namespace FiltrationDegree
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) {k : ℕ} (E : h.ExpansionData k)

theorem degree_le_sum_gram_sub_sq {p : L × L} (hp : p ≠ 0) :
    E.supportFiltration.degree4 ≤ ∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (-(E.g v 0 1), E.g v 0 0)) - norm2 (E.supportFiltration.eval2 p) ^ 2 := by
  have h1 := E.toData2.filtrationScore_supportFiltration
  have h2 := E.supportFiltration.generic_self_eq_fiber_norm_sq hp
  have h3 : ∀ v, E.supportFiltration.truncatedLocalPairing (E.g v) (E.z v) (E.R v) ≤ pairing2 (E.z v) (E.supportFiltration.eval2 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (LocalModels.truncated_local_pairing_bounds (E.det v) E.supportFiltration (E.z v) (E.R v) (E.int v)).2
  simp only [LocalModels.Data2.filtrationScore] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem stepIndex_eq_succ {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.degree2 : ℝ) - j - 1) (E.degree2 - j)) :
    E.toData2.stepIndex a = j + 1 := by
  have hc : ⌈a⌉ = (E.degree2 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [LocalModels.Data2.stepIndex, hc]
  omega

theorem sum_generated_degree_le : ∑ j ∈ Finset.range (2 * E.degree2), (E.toData2.generatedFamily (j + 1)).degree4 ≤ E.supportFiltration.degree4 := by
  set f : ℝ → ℝ := fun a => (E.supportFiltration.step a).degree4 with hf
  have hfNonneg : ∀ a, 0 ≤ f a := fun a => LocalModels.SaturatedFamily.degree_nonneg _
  have hint : Integrable f := LocalModels.StepIntegrability.integrable_step_degree E.supportFiltration
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.degree2 : ℝ) - j - 1) (E.degree2 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.degree2)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hIntegralDegree : ∀ j, ∫ a in s j, f a = (E.toData2.generatedFamily (j + 1)).degree4 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData2.generatedFamily (j + 1)).degree4)
      (fun a ha => by simp only [hf]; rw [show E.supportFiltration.step a = E.toData2.generatedFamily (E.toData2.stepIndex a) from rfl,
        stepIndex_eq_succ h E    ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.degree2), (E.toData2.generatedFamily (j + 1)).degree4
      = ∑ j ∈ Finset.range (2 * E.degree2), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (hIntegralDegree j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.degree2), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall hfNonneg)
    _ = E.supportFiltration.degree4 := rfl

theorem matrixBlock_eq_unipotent (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) (i j : Fin 2) :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem isAdapted_unipotent_pair (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.IsAdapted ((Q : L), 1) := by
  refine ⟨fun h0 => one_ne_zero (congrArg Prod.snd h0), fun v => ?_⟩
  simp only [LocalModels.Data2.ratio_scalar_descends, matrixBlock_eq_unipotent h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem frobeniusScore_empty_product : h.normalizedDegreeScore (E.sectionSubmodule 0) = 0 := by
  have : h.e (Fin 0) (E.sectionSubmodule 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp only [Ext.normalizedDegreeScore, this, ← DegreeTheory.adjustedDegree_triv h.deg, DegreeTheory.adjustedDegree_bot, zero_div]

theorem radius_inequalities {d k R : ℝ} (hOneLeCardD2 : 1 ≤ d) (hOneLe29 : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have hkLeSq : k ≤ k ^ 2 := by nlinarith
  have hOneLeKR : 1 ≤ k * R := by nlinarith
  have hSqLeSqR : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have hOneLeSqR : 1 ≤ k ^ 2 * R := by nlinarith
  have hdk : k ^ 2 * R ≤ d * (k ^ 2 * R) := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, hOneLeKR⟩
  have hxx : 4 * (4 * d * k ^ 2 * R) ≤ (4 * d * k ^ 2 * R) ^ 2 := by nlinarith
  have e1 : d * (k * R) ≤ d * (k ^ 2 * R) := by nlinarith
  nlinarith

theorem two_mul_radius_mul_le {c1 degree2 K Λ logTerm2 : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (hTotalRadiusEq2 : degree2 = K) (hRadiusSucc : degree2 + 1 ≤ 2 * K)
    (hTermNonneg27 : 0 ≤ logTerm2) (hTermLe7 : logTerm2 ≤ 2 * Λ) : 2 * degree2 * (c1 * (degree2 + 1) * logTerm2) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst hTotalRadiusEq2
  have h1 : (degree2 + 1) * logTerm2 ≤ (2 * degree2) * (2 * Λ) := mul_le_mul hRadiusSucc hTermLe7 hTermNonneg27 (by linarith)
  have h2 : 0 ≤ 2 * degree2 * c1 := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

end FiltrationDegree
end ZeroEstimates.Field
