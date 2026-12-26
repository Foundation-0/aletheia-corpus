/- Reading edition
Proves uniqueness and coordinate equivariance of level extensions and bounds their
discrepancy when the defining filtrations agree on a common complementary summand.
-/

module
public import P.Auxiliary.L.LevelMapsOnApproximableFamilies
public import P.Auxiliary.A.ApproximableFamilyTransport

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem hom_compatibility {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ApproximableFamily.hom φ hφ (ApproximableFamily.gen Λ f 𝔟 h) = ApproximableFamily.gen Λ f (𝔟.hom φ) ((𝔟.hom_growth_and_degree φ hφ).2.1.2 h) :=
  ApproximableFamily.ext fun _ => (𝔟.generic_fiber_hom φ hφ _).symm

section GeneralLinear
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem exists_twisted_projective_action (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.onePointInverseIterate f (γ • s) = γ' • Λ.onePointInverseIterate f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem projective_action_gen {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.onePointInverseIterate f (γ • s) = γ' • Λ.onePointInverseIterate f s) (𝔟 : SaturatedFamily M)
    (h : 𝔟.HasFiniteDegree) : ApproximableFamily.changeCoordinates γ (ApproximableFamily.gen Λ f 𝔟 h) = ApproximableFamily.gen Λ f (𝔟.changeCoordinates γ') ((𝔟.change_coordinates_growth_and_degree γ').2.1.2 h) := by
  refine ApproximableFamily.ext fun t => ?_
  show 𝔟.eval2 (point2 (Λ.onePointInverseIterate f (γ • t))) = (𝔟.changeCoordinates γ').eval2 (point2 (Λ.onePointInverseIterate f t))
  obtain ⟨a, ha, e⟩ := exists_smul_pointToModel_action γ' (Λ.onePointInverseIterate f t)
  rw [hγ, SaturatedFamily.generic_fiber_change_coordinates, e, SaturatedFamily.eval_smul_of_ne_zero _ _ ha]
end GeneralLinear

omit [Infinite K] in
theorem q_pow_ne_zero (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c c' : CellDecomposition M} {F F' : ApproximableFamily Λ M →o M.Sub Unit} (hF : IsLevelExtension j s c F)
include hF

theorem eval_pairing_cancels (x : ApproximableFamily Λ M) : Filtration2.IsCellSplit c.z c.z' (F x) := by
  refine c.of_equiv2.compatible_elements_closed.2.2.2.2 (show F x ∈ ValuedLattice.valClosure _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := mem_closure_tail j x ε hε
  refine ⟨_, ?_, (hF.dist_map_le _ _).trans_lt hy⟩
  have hk := SaturatedFamily.gradedJetSpace_cancels (g := chartMatrix (Λ.onePointInverseIterate (j + i) s)) (det_ne_zero2 _) 𝔟 (c.smul (Λ.q ^ i))
  rw [smul_fst_filtration, smul_snd_filtration] at hk
  unfold Filtration2.IsCellSplit at hk
  rw [inner_smul_right2, inner_smul_right2, ← mul_add] at hk
  show Filtration2.IsCellSplit c.z c.z' (F (ApproximableFamily.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast q_pow_ne_zero i)

theorem topPath (hz : c.z = 0) (x : ApproximableFamily Λ M) : F x = x.1 s :=
  eq_of_monotone_agree_on_gen j F.monotone (fun _ _ h => h s) hF.val (fun y => ApproximableFamily.val_apply2 s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.gradedJetSpace (chartMatrix (Λ.onePointInverseIterate (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.eval2 (point2 (Λ.onePointInverseIterate (j + i) s))
    rw [SaturatedFamily.gradedJetSpace_of_zero (det_ne_zero2 _) _ _ (by rw [smul_fst_filtration, hz, MetricCone.smul_zero2])]
    rcases kernelVector_chartMatrix_eq_or_neg (Λ.onePointInverseIterate (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (point2 _), SaturatedFamily.eval_smul_of_ne_zero _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem succ_smul : IsLevelExtension (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (levelSub_congr 𝔟 (by rw [smul_smul_z, pow_succ]) (by rw [smul_smul_zPrime, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.translate2 m) (hz' : c'.z' = c.z'.translate2 (-m)) : IsLevelExtension j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (SaturatedFamily.gradedJetSpace_translate (g := chartMatrix (Λ.onePointInverseIterate (j + i) s)) (det_ne_zero2 _) 𝔟 (c.smul (Λ.q ^ i)) (det_ne_zero2 _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [smul_fst_filtration, smul_fst_filtration, hz, nat_smul_translate (q_pow_ne_zero i)]; congr 1; push_cast; ring
    · rw [smul_snd_filtration, smul_snd_filtration, hz', nat_smul_translate (q_pow_ne_zero i)]; congr 1; push_cast; ring

theorem unique2 (hF' : IsLevelExtension j s c F') (x : ApproximableFamily Λ M) : F x = F' x :=
  eq_of_monotone_agree_on_gen j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem changeCoordinates [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : IsLevelExtension j t c F') (e : s = γ • t) (x : ApproximableFamily Λ M) :
    F' (ApproximableFamily.changeCoordinates γ x) = F x := by
  refine eq_of_monotone_agree_on_gen j (F'.monotone.comp (ApproximableFamily.changeCoordinates γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (ApproximableFamily.val_change_coordinates γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := exists_twisted_projective_action (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [projective_action_gen γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold levelSub
  rw [hγ, gradedJetSpace_changeCoordinates]

theorem hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) {d : CellDecomposition N} {G : ApproximableFamily Λ N →o N.Sub Unit}
    (hG : IsLevelExtension j s d G) (hz : d.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : d.z' = FiniteRankModel.mapFiltration φ hφ c.z') (x : ApproximableFamily Λ M) :
    G (ApproximableFamily.hom φ hφ x) = φ.app Unit (F x) := by
  refine eq_of_monotone_agree_on_gen j (G.monotone.comp (ApproximableFamily.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (ApproximableFamily.val_hom φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [hom_compatibility φ hφ, hG.gen, hF.gen]
  exact SaturatedFamily.gradedJetSpace_map (det_ne_zero2 _) 𝔟 _ φ hφ _ (by rw [smul_fst_filtration, smul_fst_filtration, hz, FiniteRankModel.isoTransfer_smul])
    (by rw [smul_snd_filtration, smul_snd_filtration, hz', FiniteRankModel.isoTransfer_smul])

theorem eval_discrepancy_le_compl_rank (hF' : IsLevelExtension j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitAlong A B (c.z.step a) ∧ IsSplitAlong A B (c.z'.step a) ∧ IsSplitAlong A B (c'.z.step a) ∧
      IsSplitAlong A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : ApproximableFamily Λ M) :
    ValuedLattice.dist2 (F x) (F' x) ≤ 4 * FiniteRankModel.size2 B := by
  have key : ∀ y ∈ four_point_height_bound Λ M j, ValuedLattice.dist2 (F y) (F' y) ≤ 4 * FiniteRankModel.size2 B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast q_pow_ne_zero i
    rw [hF.gen, hF'.gen]
    refine SaturatedFamily.gradedJetSpace_dist_le_four_dim (det_ne_zero2 _) 𝔟 _ _ hAB (fun a => ?_) (fun a => ?_)
    · simp only [smul_fst_filtration, smul_snd_filtration, Filtration2.smul_step_of_ne_zero hn]; exact hs _
    · simp only [smul_fst_filtration, smul_snd_filtration, Filtration2.smul_step_of_ne_zero hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := mem_closure_tail j x (ε / 2) (half_pos hε)
  linarith [key y hy, ValuedLattice.valDist_triangle (F x) (F y) (F' x), ValuedLattice.valDist_triangle (F y) (F' y) (F' x),
    hF.dist_map_le x y, hF'.dist_map_le y x, ValuedLattice.valDist_comm y x]

end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
