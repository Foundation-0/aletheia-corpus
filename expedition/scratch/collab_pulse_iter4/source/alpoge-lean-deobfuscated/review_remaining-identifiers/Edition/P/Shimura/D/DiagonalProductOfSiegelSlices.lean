/- Reading edition
Studies the doubled Lie subspace and block sums of Siegel points, characterising slices
and admissible pairs for product data and showing the pairing map is equivariant under
arithmetic actions.
-/

import P.Shimura.D.DiagonalBlockLieEmbedding
import P.Shimura.J.JacobianControlAndWeaklySpecialSets
import P.Shimura.M.ModularActionOrbitBasics
import P.MixedShimura.A.ApproximateParallelogramLimitProof

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open Matrix Complex PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace MixedShimura2.LT.BlockSum MixedDatum
open Siegel2 (MatrixFamily CoordinateFamily)
open MixedShimura2 (reindexedBlockDiagonal siegelBlockMatrices modular_uniform_below_budget baseChangeSubmodule idempotent_combination_mul)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : MixedShimura2.Sub r}

def hLeMul3 (𝔲 : MixedShimura2.Sub r) : MixedShimura2.Sub (r + r) := (𝔲.prod 𝔲).map (scaledBoxBudget ℚ finSumFinEquiv).toLinearMap
theorem doubled_sub_symm (hyPolar : ∀ S ∈ 𝔲, S.IsSymm) : ∀ S ∈ hLeMul3 𝔲, S.IsSymm := by
  rintro _ ⟨S, ⟨u, v⟩, rfl⟩
  exact (IsSymm.fromBlocks (hyPolar _ u) transpose_zero (hyPolar _ v)).submatrix _
theorem mem_span_doubled_iff {S : CoordinateFamily (r + r)} : S ∈ baseChangeSubmodule ℂ (hLeMul3 𝔲) ↔ ∃ P ∈ baseChangeSubmodule ℂ 𝔲, ∃ Q ∈ baseChangeSubmodule ℂ 𝔲, S = scaledBoxBudget ℂ finSumFinEquiv (P, Q) := ⟨fun h => by
  obtain ⟨P, u, rfl⟩ := (Submodule.span_le (p := ((baseChangeSubmodule ℂ 𝔲).prod (baseChangeSubmodule ℂ 𝔲)).map (scaledBoxBudget ℂ finSumFinEquiv).toLinearMap)).2 (by
    rintro _ ⟨_, ⟨S, ⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨Submodule.subset_span ⟨_, u, rfl⟩, Submodule.subset_span ⟨_, v, rfl⟩⟩, (block_diag_map2 S _ Rat.cast_zero).symm⟩) h
  exact ⟨_, u.1, _, u.2, rfl⟩, by
  rintro ⟨P, u, Q, v, rfl⟩
  exact MixedShimura2.LocalUniformization.mem_scalar_extension_iff_map_mem.2 fun f => ⟨(_, _), ⟨MixedShimura2.LocalUniformization.mem_scalar_extension_iff_map_mem.1 u f, MixedShimura2.LocalUniformization.mem_scalar_extension_iff_map_mem.1 v f⟩, (block_diag_map2 (P, Q) _ f.map_zero).symm⟩⟩
theorem gridCorner_blockSum (P Q : CoordinateFamily r) : idempotent_combination_mul (g + g) (scaledBoxBudget ℂ finSumFinEquiv (P, Q)) = reindexedBlockDiagonal (idempotent_combination_mul g P) (idempotent_combination_mul g Q) := by
  ext a b
  obtain ⟨a, rfl⟩ := (MixedShimura2.blockIndexEquiv g r g r).surjective a
  obtain ⟨b, rfl⟩ := (MixedShimura2.blockIndexEquiv g r g r).surjective b
  rw [reindexedBlockDiagonal, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, boxComm_inl_castAdd, boxComm_inl_natAdd, boxComm_inr_castAdd, boxComm_inr_natAdd, idempotent_combination_mul, block_diag_eq_reindex, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
section
variable (l : MixedShimura2.auxiliaryForms) (hyPolar : ∀ S ∈ 𝔲, S.IsSymm) {T T' : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r)
include l hyPolar h
theorem mem_slice_doubled_iff (h' : T' ∈ siegelBlockMatrices g r) {Y} : Y ∈ MixedShimura2.lieLocus (modular_uniform_below_budget (g + g) (hLeMul3 𝔲)) (reindexedBlockDiagonal T T') ↔
    ∃ Z ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T, ∃ Z' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T', Y = reindexedBlockDiagonal Z Z' := by
  rw [MixedShimura2.C.generated_lie_orbit_eq_grid_translates l (doubled_sub_symm hyPolar) ((siegelBlockSum_mem_mixed_iff _ _).2 ⟨h, h'⟩), MixedShimura2.C.generated_lie_orbit_eq_grid_translates l hyPolar h, MixedShimura2.C.generated_lie_orbit_eq_grid_translates l hyPolar h']
  constructor
  · rintro ⟨S, s, rfl⟩
    obtain ⟨P, u, Q, v, rfl⟩ := mem_span_doubled_iff.1 s
    exact ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, by rw [gridCorner_blockSum, siegelBlockSum_add]⟩
  · rintro ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, rfl⟩
    exact ⟨_, mem_span_doubled_iff.2 ⟨P, u, Q, v, rfl⟩, by rw [gridCorner_blockSum, siegelBlockSum_add]⟩
theorem le_of_slice_subset {𝔨 : Siegel2.Lie (g + r)} (s : MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T ⊆ MixedShimura2.lieLocus 𝔨 T) : modular_uniform_below_budget g 𝔲 ≤ 𝔨 := fun A a => by
  obtain ⟨S, u, rfl⟩ := ((l.hML2 g r).2.2.1 𝔲 A).1 a
  obtain ⟨m, w⟩ := s ((MixedShimura2.C.generated_lie_orbit_eq_grid_translates l hyPolar h).ge ⟨_, Submodule.subset_span ⟨S, u, rfl⟩, rfl⟩)
  obtain ⟨-, b, -, c⟩ := (l.hSymmetricInput g r).1 T h
  obtain ⟨-, c1, c2, hC, -⟩ := (l.hSymmetricInput g r).2.1 (MixedShimura2.tau2 T) h.2 (MixedShimura2.lowerUnit T) _ (b.add ((hyPolar S u).map (Rat.cast : ℚ → ℂ)))
  rw [← c] at c1 c2 hC
  have e : MixedShimura2.inducedMap (T + idempotent_combination_mul g (S.map Rat.cast)) = MixedShimura2.inducedMap T + (2 * I) • MixedShimura2.toC (MixedShimura2.toSubmodule2 0 0 0 S) := by
    rw [(l.hMFourth g r _ m).2.2.1, (l.hMFourth g r _ h).2.2.1, c1, c2, hC, show MixedShimura2.toC _ = _ from MixedShimura2.scaleFactor5.toSubmodule_map (Rat.castHom ℂ) _ _ _ _,
      ((l.hML2 g r).1 ℂ _ _ _ _ _ _ _ _ _).1, map_zero, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), mul_zero, smul_zero,
      smul_zero, add_zero, add_zero, add_zero, smul_add, add_sub_right_comm]
    rfl
  rw [e, add_sub_cancel_left, Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)] at w
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  convert MixedShimura2.BlockLieProducts.mem_rationalSpan_iff_forall_functional.1 w f using 1
  exact Matrix.ext fun i j => (LinearMap.congr_fun hf _).symm
end

variable {B : MixedDatum g} {B₂ : MixedDatum (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
abbrev pairPoint (p z : B.P r) : B₂.P (r + r) := (reindexedBlockDiagonal p.1 z.1, prob e p.2 z.2)
variable {e} (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) (hCompatEquiv : IsProductDatum e) {p z : B.P r} {l : B₂.L (r + r)}
include hCompatEquiv
theorem mem_pair_iff2 : pairPoint e p z ∈ B₂.X (r + r) ↔ p ∈ B.X r ∧ z ∈ B.X r := (and_congr (siegelBlockSum_mem_mixed_iff _ _) (hCompatEquiv.2.1 _ _)).trans and_and_and_comm
theorem mem_of_admissible_pairIndex (h : IsAdmissibleExtension l (pairPoint e p z)) : p ∈ B.X r ∧ z ∈ B.X r := (mem_pair_iff2 hCompatEquiv).1 ⟨h.1.1, (paired_point_mem_domain B₂ h.1.1).1 h.2.1⟩
include a
theorem hTwo {E₂ : Datum2} {e₂} (p₂ : IsProductDatum (E := E₂) e₂) (s : B₂.E.Sub l.2) : ∃ G, ∀ p z, IsAdmissibleExtension l (pairPoint e p z) ↔ ExplicitAbc B B e₂ l.1 G p z := by
  obtain ⟨b, -, m⟩ := ResidueSubspaceFamily.exists_basis_of_siegelModel B.sum_single_mul_eq
  obtain ⟨b₂, -, m₂⟩ := ResidueSubspaceFamily.exists_basis_of_siegelModel B₂.sum_single_mul_eq
  obtain ⟨Λ, h⟩ := exists_product_lattice_map hCompatEquiv p₂ m m m₂
  refine ⟨l.2.comap (Λ.map Int.cast).mulVecLin, fun p z => and_congr_right fun u => ?_⟩
  obtain ⟨m1, rho_inv_mul_rho⟩ := (siegelBlockSum_mem_mixed_iff _ _).1 u.1
  refine and_congr ((paired_point_mem_domain B₂ u.1).trans ((hCompatEquiv.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (paired_point_mem_domain B m1) (paired_point_mem_domain B rho_inv_mul_rho))).symm))
    (and_congr (iff_of_true s fun v c w d => Submodule.mem_comap.2 (by rw [mulVecLin_apply, h.monoElt]; exact s _ c _ d)) ?_)
  rw [h.flipFirstBlock a.l m1 rho_inv_mul_rho, ← ratCast_intMatrix_eq]
  exact mem_realSpan_comap_iff.symm
theorem pairIndex_equivariant (lv : F.CanonicalHeights2) (m : p ∈ B.X r) {γ} (u : MixedShimura2.FixesLowVectors γ) {δ} (v : δ ∈ B.D.level2 3) :
    ∃ γ', MixedShimura2.FixesLowVectors γ' ∧ ∃ δ' ∈ B₂.D.level2 3, ∀ w ∈ B.X r, pairPoint e p (modularAction γ δ w) = modularAction γ' δ' (pairPoint e p w) := by
  obtain ⟨γ', i, -, j⟩ := (a.l.orbitEquiv g r g r).2.1 1 γ (fun _ => one_mulVec _) u
  refine ⟨γ', i, _, (mem_congruence_product_iff hCompatEquiv lv dvd_rfl _).2 ⟨1, one_mem _, δ, v, rfl⟩, fun w k => Prod.ext ?_ ?_⟩
  · exact ((j _ m.1 _ k.1).trans (congrArg (reindexedBlockDiagonal · _) (MixedShimura2.arithmeticAction_one_apply _))).symm
  · exact ((action_pair_concat 1 δ p.2 w.2).trans (congrArg (hJT e · (act2 δ w.2)) (PrimeFiltrationFamily.arithmeticAction_one_apply p.2))).symm
variable (hyPolar : ∀ S ∈ 𝔲, S.IsSymm)
include y hyPolar
omit hCompatEquiv y in
theorem admissible_of_pair_slices {𝔥} (u : modular_uniform_below_budget (g + g) (hLeMul3 𝔲) ≤ 𝔥) (T T' : CoordinateFamily (g + r)) (h : MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal T T')) :
    ∀ Z ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T, ∀ Z' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T', MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal Z Z') := fun Z c Z' d => h.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono u _
  ((mem_slice_doubled_iff a.l hyPolar ((siegelBlockSum_mem_mixed_iff _ _).1 h.1).1 ((siegelBlockSum_mem_mixed_iff _ _).1 h.1).2).2 ⟨Z, c, Z', d, rfl⟩))
theorem eval2 (h : IsAdmissibleExtension l (pairPoint e p z)) (u : modular_uniform_below_budget (g + g) (hLeMul3 𝔲) ≤ l.1) : ∃ k, TorsionMatrixCompatibility k z ∧ modular_uniform_below_budget g 𝔲 ≤ k.1 ∧ pairedLocus k z = {w | IsAdmissibleExtension l (pairPoint e p w)} := by
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  obtain ⟨G, q⟩ := hTwo a hCompatEquiv p₂ h.2.2.1
  obtain ⟨𝔨, hAdjointPairs, hkAddTwo, -⟩ := (a.l.orbitEquiv g r g r).2.2.1 _ _ _ h.1
  obtain ⟨t1, t2, hT⟩ := ((q p z).1 h).2
  obtain ⟨m1, rho_inv_mul_rho⟩ := (p₂.2.1 _ _).1 t1
  have c : ∀ w, w ∈ project2 (G.comap (concatLinear ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)) ↔ hJT e₂ 0 w ∈ project2 G := fun w =>
    mem_real_span_iff_rho_add_central.trans (Iff.trans (forall_congr' fun φ => by
      rw [show φ ∘ hJT e₂ 0 w = hJT e₂ 0 (φ ∘ w) from (map_concat_comp 0 w φ).trans (congrArg (hJT e₂ · _) (funext fun _ => φ.map_zero))]; rfl) mem_real_span_iff_rho_add_central.symm)
  refine ⟨(𝔨, G.comap (concatLinear ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)), ⟨hAdjointPairs, rho_inv_mul_rho, fun v i w j => ?_, fun w j => (c _).2 ?_⟩,
    le_of_slice_subset a.l hyPolar hAdjointPairs.1 fun T t => hkAddTwo.ge (admissible_of_pair_slices a hyPolar u _ _ h.1 _ (MixedShimura2.mem_own_lie_domain _ (mem_of_admissible_pairIndex hCompatEquiv h).1.1) T t), Set.ext fun w => Iff.trans
      (and_congr (hkAddTwo ▸ Iff.rfl) (and_congr ((p₂.2.1 _ _).trans (and_iff_right m1)).symm (((c _).trans ?_).trans (and_iff_right t2).symm)))
      (q p w).symm⟩
  · have := t2 (hJT e₂ 0 v) i (hJT e₂ 0 w) j
    rwa [ad_concat_mulVec p₂, mulVec_zero] at this
  · have : ad E₂.L ℝ (hJT e₂ _ _) *ᵥ hJT e₂ 0 _ ∈ project2 G := realSpan_isSub t2 (hJT e₂ _ _) hT _ ((c _).1 (cast_mem_realSpan j))
    rwa [ad_concat_mulVec p₂, mulVec_zero] at this
  · rw [show hJT e₂ 0 (B.flipFirstBlock w - B.flipFirstBlock z) = hJT e₂ (B.flipFirstBlock p) (B.flipFirstBlock w) - hJT e₂ (B.flipFirstBlock p) (B.flipFirstBlock z) by rw [concat_sub, sub_self]]
    exact (project2 G).sub_mem_iff_left hT
theorem sliceSet_iff_admissible_pair (slotDegree : ProductCompatibility4) {S} : IsOptimalOrbit M 𝔲 p S ↔ ∃ l z, IsAdmissibleExtension l (pairPoint e p z) ∧ modular_uniform_below_budget (g + g) (hLeMul3 𝔲) ≤ l.1 ∧ S = levelOrbit M {w | IsAdmissibleExtension l (pairPoint e p w)} := by
  constructor
  · rintro ⟨E₂, e₂, 𝔥, G, p₂, n, s, rfl⟩
    obtain ⟨_, _, -, _, -, z, t, -⟩ := n
    obtain ⟨-, _, slotDegree⟩ := slotDegree g r B B B₂ e E₂ e₂ hCompatEquiv p₂
    obtain ⟨U, -, slotDegree⟩ := slotDegree G
    refine ⟨(𝔥, U), z, (slotDegree _ _ _).2 t, le_of_slice_subset a.l (doubled_sub_symm hyPolar) t.1.1 fun Y c => ?_, congrArg _ (Set.ext fun w => (slotDegree _ _ _).symm)⟩
    obtain ⟨Z, b, Z', d, rfl⟩ := (mem_slice_doubled_iff a.l hyPolar ((siegelBlockSum_mem_mixed_iff _ _).1 t.1.1).1 ((siegelBlockSum_mem_mixed_iff _ _).1 t.1.1).2).1 c
    exact t.1.mem_lie_domain_iff_admissible.2 (s _ _ t.1 Z b Z' d)
  · rintro ⟨l, z, h, u, rfl⟩
    obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
    obtain ⟨G, q⟩ := hTwo a hCompatEquiv p₂ h.2.2.1
    exact ⟨E₂, e₂, l.1, G, p₂, ⟨z, mem_orbit_hull h⟩, admissible_of_pair_slices a hyPolar u, congrArg _ (Set.ext (q p))⟩
end MixedShimura3.T
