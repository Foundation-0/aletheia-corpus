/- Reading edition
Combines degree comparison for integrated filtrations with local pairing estimates to
bound pairing differences by Gram terms for approximable families and projective
filtrations.
-/

module
public import P.Auxiliary.L.LevelExtensionUniquenessAndComparison
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing
public import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap

section CompleteValuedLattices
variable {L : Type*} [CompleteValuedLattice L]

theorem integratedDegree_sub_le {f g k : L → ℝ} (hAtZero3 : f ⊥ = 0) (hStepAux5 : g ⊥ = 0) (hK6 : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : Filtration2 L} (hx : (Set.range x.step).Finite) :
    Filtration2.integratedDegree f x - Filtration2.integratedDegree g x ≤ Filtration2.integratedDegree k x := by
  have hf := FiltrationCost.integrable_centered_step_of_finite hAtZero3 hx
  have hg := FiltrationCost.integrable_centered_step_of_finite hStepAux5 hx
  have hk := FiltrationCost.integrable_centered_step_of_finite hK6 hx
  rw [FiltrationCost.integratedDegree_eq_integral_of_int hf, FiltrationCost.integratedDegree_eq_integral_of_int hg,
    FiltrationCost.integratedDegree_eq_integral_of_int hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end CompleteValuedLattices

variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c : CellDecomposition M} {F : ApproximableFamily Λ M →o M.Sub Unit} (hF : IsLevelExtension j s c F)
include hF

private theorem localPairing_sub_le_gram_gen (y : M.F) (i : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ApproximableFamily.localPairing s y (ApproximableFamily.gen Λ (j + i) 𝔟 h) - ApproximableFamily.localPairing s ((Λ.Q j)⁻¹ • c.z) (ApproximableFamily.gen Λ (j + i) 𝔟 h) ≤
      pairing2 (Filtration2.indicator2 (F (ApproximableFamily.gen Λ (j + i) 𝔟 h))) (c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [FrobeniusData.Q, pow_add]; push_cast; ring
  have hSmulQ : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u => by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.qpow_pos j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).pushforward2.toFiltration3 u = c.pushforward2.toFiltration3 u := fun u =>
    Filtration2.ext (funext fun a => hF.smul_pow_eval_eq i (u.step a))
  have key := SaturatedFamily.localPairing_sub_le_inner_gradedJet (det_ne_zero2 (Λ.onePointInverseIterate (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [smul_fst_filtration, ← hSmulQ, smul_snd_filtration, ← hSmulQ, hd, FiniteRankModel.DimensionPreservingMap.transfer_smul, ← smul_box, inner_smul_right2] at key
  rw [ApproximableFamily.extension_gen, ApproximableFamily.extension_gen, SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.qpow_pos (j + i)), levelSub, mul_comm]
  exact key

theorem localPairing_sub_le_gram (y : M.F) (x : ApproximableFamily Λ M) : ApproximableFamily.localPairing s y x - ApproximableFamily.localPairing s ((Λ.Q j)⁻¹ • c.z) x ≤
    pairing2 (Filtration2.indicator2 (F x)) (c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := norm2 y + norm2 z + norm2 w
  have hC : 0 ≤ C := by have := normOf_nonneg y; have := normOf_nonneg z; have := normOf_nonneg w; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := mem_closure_tail j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(ValuedLattice.dist2 x (ApproximableFamily.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := ApproximableFamily.extension_sub_le s y x (ApproximableFamily.gen Λ (j + i) 𝔟 h)
  have h2 := ApproximableFamily.extension_sub_le s z (ApproximableFamily.gen Λ (j + i) 𝔟 h) x
  have h3 := localPairing_sub_le_gram_gen hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (Filtration2.abs_inner_indicator_sub_le (F (ApproximableFamily.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(ValuedLattice.dist2 (F (ApproximableFamily.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.dist_map_le _ _)).trans_eq (by rw [ValuedLattice.valDist_comm])
  rw [ValuedLattice.valDist_comm] at h2
  have hMulLe := mul_le_mul_of_nonneg_left h5 (normOf_nonneg w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

theorem extension_sub_le (y : M.F) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration.localPairing s y ξ - ProjectiveFiltration.localPairing s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    pairing2 (c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (Filtration2.map2 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have hPairingBot : ∀ u : M.F, ApproximableFamily.localPairing s u (⊥ : ApproximableFamily Λ M) = 0 := fun u => by
    rw [← ApproximableFamily.const_bot (Λ := Λ), ApproximableFamily.extension_basic, Filtration2.indicator_bot, gram_zero_left4]
  have ctop : ∀ u : M.F, ApproximableFamily.localPairing s u (⊤ : ApproximableFamily Λ M) = u.mean2 := fun u => by
    rw [← ApproximableFamily.const_top (Λ := Λ), ApproximableFamily.extension_basic, Filtration2.inner_indicator_top]
  have cont : ∀ u : M.F, Continuous fun η : ProjectiveFiltration Λ M => ProjectiveFiltration.localPairing s u η := fun u =>
    (LipschitzWith.of_le_add_mul' (norm2 u) fun η η' => by
      linarith [ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist η η' s u]).continuous
  have hClosed : IsClosed {η : ProjectiveFiltration Λ M | ProjectiveFiltration.localPairing s y η - ProjectiveFiltration.localPairing s z η ≤ pairing2 w (Filtration2.map2 F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (continuous_inner2.comp (continuous_const.prodMk (Filtration2.lipschitz_map F hF.val hF.top).continuous))
  refine hClosed.closure_subset_iff.2 (fun η hη => ?_) (Filtration2.dense_finite_step_range ξ)
  have e : pairing2 w (Filtration2.map2 F hF.val hF.top η) = Filtration2.integratedDegree (fun x => pairing2 (Filtration2.indicator2 (F x)) w) η := by
    rw [inner_comm, Filtration2.inner_eq_indicator_extension]; simp only [Filtration2.integratedDegree, Filtration2.step_map, hF.top]
  simp only [Set.mem_ofPred_eq, ProjectiveFiltration.localPairing, e]
  refine integratedDegree_sub_le (hPairingBot y) (hPairingBot z) (by rw [hF.map_const_bot, Filtration2.indicator_bot, gram_zero_left4]) ?_ (hF.localPairing_sub_le_gram y) hη
  rw [ctop, ctop, hF.top, Filtration2.inner_indicator_top, Filtration2.degree_box, FiniteRankModel.DimensionPreservingMap.transfer_preserves_degree, Filtration2.degree_smul, Filtration2.degree_smul,
    c.of_equiv2.mean2]
  ring
end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
