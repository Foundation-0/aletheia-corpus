/- Reading edition
Expresses product sections as infima of transformed families and shows how Frobenius-type
exponents rescale data, comparing sections, step indices and generic fibers before and
after the q-power substitution.
-/

module
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.Auxiliary.F.FrobeniusPullbackOfGradedFamiliesPart2
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k q : ℕ}

theorem productSections_eq_iInf (D : Data2 M k) (e : ℕ) :
    D.sectionSubmodule e = ⨅ v, transformedFamily (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem isFrobeniusPower_of_data (Λ : FrobeniusData K) : IsFrobeniusExponent K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.hPointwiseEq3, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.hPointwiseEq3, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem isFrobeniusPower_prime_pow (P i : ℕ) [Fact P.Prime] [CharP K P] : IsFrobeniusExponent K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

theorem step_nsmul_sub (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hq'.ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

theorem productSections_frobenius (hq : IsFrobeniusExponent K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.sectionSubmodule e = StructuralData.pull q D.sectionSubmodule e := by
  calc D'.sectionSubmodule e = ⨅ v, transformedFamily (D'.g v) (fun j => (D.z v).step (D.R v - (j / q : ℕ))) e := by
        have hs := fun v j => step_nsmul_sub (M := M) hq.1 (D.int v) j
        simp only [productSections_eq_iInf, hz, hR, hs]
    _ = ⨅ v, StructuralData.pull q (transformedFamily (D.g v) fun j => (D.z v).step (D.R v - j)) e := iInf_congr fun v =>
        transformedFamily_eq_pull (g := D.g v) (g' := D'.g v) (A := fun j => (D.z v).step (D.R v - j)) hq.1
            (D.det v) (D'.det v)
          (by rw [linearForm, linearForm, hq.2, hg, hg])
          (fun i j h => (D.z v).anti (by simp only [sub_le_sub_iff_left, Nat.cast_le]; exact h)) e
    _ = StructuralData.pull q D.sectionSubmodule e :=
        by simp only [StructuralData.pull, Data2.sectionSubmodule, transformedFamily, FiniteRankModel.comap_iInf2]; exact iInf_comm

theorem scaled_comparison_le (hq : 0 < q) (D D' : Data2 M k) (hR : D'.degree2 = q * D.degree2) (a : ℝ) : D'.stepIndex a ≤
    q * D.stepIndex (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' hq').1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.degree2 : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [Data2.stepIndex, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

variable [Infinite K]
theorem genericFiber_frobenius (hq : IsFrobeniusExponent K q) (D D' : Data2 M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.supportFiltration.eval2 p = (q : ℝ≥0) • D.supportFiltration.eval2 (p.1 ^ q, p.2 ^ q) := by
  have hRadiusEq : D'.degree2 = q * D.degree2 := by simp only [Data2.degree2, hR, ← Finset.mul_sum]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) (le_of_eq ?_)
  · rw [Filtration2.smul_step_of_ne_zero
      (by exact_mod_cast hq.1.ne'), D.supportFiltration_eval_step, D'.supportFiltration_eval_step, NNReal.coe_natCast]
    have hi := scaled_comparison_le hq.1 D D' hRadiusEq a
    generalize D.stepIndex (a / q) = e0, D'.stepIndex a = e at hi ⊢
    let 𝔟 : SaturatedFamily M := ⟨StructuralData.pull q (D.shiftPreimageFamily e0), is_saturated_pull hq (D.saturatedFamily_isSaturated e0) (D.saturatedFamily_isSaturated e0).mul⟩
    have hle : D'.generatedFamily e ≤ 𝔟 := D'.generatedFamily_le_of_sections_le <| by
      rw [productSections_frobenius hq D D' hg hz hR]
      refine pull_mono_at_degree fun r hr => D.sections_le_saturatedFamily ?_
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold SaturatedFamily.eval2
    refine iSup_le fun n => (SubmoduleModel.Sub.map_mono2 _ (SaturatedFamily.le_iff_pointwise.1 hle n)).trans ?_
    exact map_evalRow_pull_le hq.1 p n fun m => le_iSup (fun m => (D.shiftPreimageFamily e0 m).map (evalRow _ m)) m
  · rw [Filtration2.degree_smul, D.supportFiltration_degree_eq_sum hp', D'.supportFiltration_degree_eq_sum hp, Finset.mul_sum]
    simp only [hz, Filtration2.degree_smul]

omit [Infinite K] in
private theorem isIntegerStep_nsmul (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    IsIntegerStep ((q : ℝ≥0) • z) (q * R) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ∀ a, ((q : ℝ≥0) • z).step a = z.step ⌈a / q⌉ := fun a => by
    rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have key : ∀ x : ℝ, ⌈x / q⌉ = -(⌊-x⌋ / q) := fun x => by
      rw [← Int.floor_div_natCast, neg_div, Int.floor_neg, neg_neg]
    rw [hs, hs, key, key, Int.floor_neg, Int.floor_neg, Int.ceil_intCast]
  · have : -((q * R : ℕ) : ℝ) / q = ((-R : ℤ) : ℝ) := by
      rw [Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ hq'.ne']; simp
    rw [hs, this, Int.ceil_intCast]
    exact_mod_cast hz.2.1
  · have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : ⌈((q * R : ℕ) + 1 : ℝ)     / q⌉ = ((R + 1 : ℕ) : ℤ) := Int.ceil_eq_iff.2
      ⟨by push_cast; rw [lt_div_iff₀  hq']; nlinarith, by push_cast; rw [div_le_iff₀ hq']; nlinarith⟩
    rw [hs, this]
    exact_mod_cast hz.2.2

theorem genericFiber_frobenius_noRadius (hq : IsFrobeniusExponent K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.supportFiltration.eval2 p = (q : ℝ≥0) • D.supportFiltration.eval2 (p.1 ^ q, p.2 ^ q) := by
  let D'' : Data2 M k :=
    { D' with R := fun v => q * D.R v, int :=
        fun v => by rw [hz]; exact isIntegerStep_nsmul hq.1 (D.int v) }
  have h := support_genericFiber_reindex_translate D'' D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩)
    (fun v => by simp [D'']) (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, Filtration2.translate_zero] at h
  rw [h]
  exact genericFiber_frobenius hq D D'' hg hz (fun v => rfl) hp

end PolynomialAction
end LocalModels
end AuxiliaryTheory
