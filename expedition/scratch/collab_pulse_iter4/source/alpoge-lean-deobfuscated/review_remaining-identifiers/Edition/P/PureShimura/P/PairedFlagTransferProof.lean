/- Reading edition
Combines an irreducible Galois-compatible representation, its block replication, and
generation by root vectors to establish the paired flag transfer property.
-/

import P.PureShimura.G.GaloisOrbitTorusClosureFramework
import P.PureShimura.R.RepresentationFixedPartsAndTypeAFrames
import P.PureShimura.B.BlockReplicationAndWeightShifts
import P.PureShimura.C.CartanGeneratorsAndSimplicity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.M
open Matrix Complex PureShimura2.Lie PureShimura2.L PureShimura2.Top PureShimura2.Top.U PureShimura2.LT.M.DegreeCompatible
open scoped ComplexOrder
variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem exists_irreducible_rep (P : RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E) (exists_fourth_roots : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ R : DegreeCompatible L J E s,
      (∀ x, R.ρ x = 0 ↔ ∀ i, monoElt L ℂ x (P.e i) = 0 ∧ monoElt L ℂ x (P.f i) = 0) ∧
        ∀ M, (∀ x, M * R.ρ x = R.ρ x * M) → ∃ w : ℂ, M = w • 1 := by
  have : LieAlgebra.IsKilling ℂ (G L) := isKilling_of_period L ℂ hIndexJ
  obtain ⟨ϖ, ⟨hMem, w⟩, hSpec⟩ := exists_fourth_roots
  have d := det_ne_zero_of_cartan P.isActiveSlot.1
  have t := P.isActiveSlot.1.two
  obtain ⟨s, a, hSpec2, hA⟩ := exists_finite_invariant_family d w
  have r' := raising_satisfies_relations t P.isActiveSlot.1.neg hSpec2 hA
  have top := EndomorphismLevelData.top P hIndexJ cm
  obtain ⟨sf, progression2⟩ : _ ∧ IsTranslationBound (L := G L) A P.e P.f := EndomorphismLevelData.progression2 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := progression2.exists_matrix_rep d t ne r' raising_conjTranspose_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, IsRelated s i ≠ 0 := fun i => (P.isActiveSlot.1.con {i | IsRelated s i ≠ 0} ((Function.ne_iff.1 hMem).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (raising_bracket_self_diagonal t hSpec2 hA i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have hBasisEntriesMemE : ∀ i p q, IsRelated s i p q ∈ E := fun i p q => by rw [IsRelated, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have exists_scalar_of_commute : ∀ M, (∀ x, M * ρ x = ρ x * M) → ∃ w : ℂ, M = w • 1 := fun M u => by
    obtain ⟨e, k⟩ := diagonal_of_commutes_with_weight_shifts d t hSpec2 hA (M := M) fun i => ⟨by rw [← (val i).1]; exact u _, by rw [← (val i).2]; exact u _⟩
    have y : ∀ m (b : IsInvariantFamily A ϖ m), M.diag ⟨m, (a m).2 b⟩ = M.diag ⟨0, o⟩ := fun m b => by
      induction b with
      | z => rfl
      | s m i b ih => exact (k ⟨m, (a m).2 b⟩ i).trans ih
    exact ⟨M.diag ⟨0, o⟩, e.trans ((congrArg diagonal (funext fun m : s => y m ((a m).1 m.2))).trans (smul_one_eq_diagonal _).symm)⟩
  refine ⟨s, ⟨0, o⟩, ⟨ρ, _, lie, trace_eq_zero (L := G L) top lie val z, exists_rep_of_generator_data ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (hBasisEntriesMemE i p q), fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (hBasisEntriesMemE i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (EndomorphismLevelData.hCompat7 P cm i))) _, ?_⟩, fiberPerm (starConj L) degree_closure_realization starConj_starConj (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => eq_zero_of_ad_eq_zero hIndexJ (ext_of_mulVec_single fun l => (EndomorphismLevelData.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, fun x => ⟨nsmul_eq_zero_of_mem_kernel (L := G L) top lie val progression2 r' d t ne ne', z x⟩, exists_scalar_of_commute⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [monoElt, base_scale_input, u, v, ad_zero, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : Vec2 n ℂ) := congrArg (fun w : Vec2 n ℂ => σ ∘ w)
      (nsmul_eq_zero_of_mem_kernel (L := G L) top lie val progression2 r' d t ne ne' (b σ.symm) i).1
    rwa [comp_ad_mulVec, comp_symm_comp, comp_zero2] at this
  obtain ⟨q, hq⟩ := exists_rat_diagonal_rep (L := G L) (x := σ.symm ∘ permutationTags J) lie val z progression2 d (raising_bracket_self_diagonal t hSpec2 hA) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(symm_eigenvector_of_eigenvector (P.third_joint_of_generation_and_bounds σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (symm_eigenvector_of_eigenvector (EndomorphismLevelData.basisThreePointLimit P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := exists_two_values_of_diff_le_one (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (hSpec _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (EndomorphismLevelData.signMatrix P hIndexJ cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((EndomorphismLevelData.progression2 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_pow_eq_pow_sum, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem DegreeCompatible.exists_block_replicate (R : DegreeCompatible L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ R' : DegreeCompatible L J E τ, ∀ x, R'.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o ∧ (R'.ρ x = 0 ↔ R.ρ x = 0) := by
  obtain ⟨Φ, d, a, b, c⟩ := BlockDiagonalEmbedding (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.partitionEntropy k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, fun x => ⟨d _, a _, fun u => (congrArg Φ u).trans (map_zero Φ)⟩⟩
  · have := congrArg Φ (R.fiberPerm x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.third_joint_of_generation_and_bounds σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem exists_preimage_of_trace_zero (R : DegreeCompatible L J E (Fin (r + 1))) {e : Fin r → Vec2 n ℂ} (h : ∀ i, R.ρ (e i) = single i.castSucc i.succ 1 ∧ e i ∈ R.On2)
    {B} (t : trace B = 0) : ∃ x ∈ R.On2, R.ρ x = B := mem_of_trace_zero_of_root_generators (R.On2.map R.ρ) (by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
  exact ⟨_, ad_mem_fixedPart v x, R.lie x y⟩) (fun i => ⟨⟨_, (h i).2, (h i).1⟩, _, R.On2.smul_mem (-R.h i.succ / R.h i.castSucc)
    (star_mem_fixedPart (h i).2), Matrix.ext fun p q => mul_left_cancel₀ (R.projective_height_properties p) (by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, R.hermitian_relation, (h i).1, single_apply, single_apply,
        if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, star_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ (R.projective_height_properties _), neg_neg, mul_one]
      · simp)⟩) t
theorem condition_top : HasPairedFlagTransfer.specialPointQuotientExists := fun D E _ _ P cm z exists_fourth_roots => by
  obtain ⟨s, a, R₀, hRZero, exists_scalar_of_commute⟩ := exists_irreducible_rep P D.mem cm exists_fourth_roots
  have := a.card_pos
  have := a.to_subtype
  obtain ⟨R, c⟩ := R₀.exists_block_replicate (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, hScaledNOneLe, -, hTagCapacity, P', hPProp, R', -, k, -, e⟩ := R.unitaryLieAlgebra cm (by omega) z
  have q : ∀ b, ad D'.L ℂ b * HasPairedFlagTransfer.ratMatrixToComplex α = 0 ↔ ∀ x, ad D'.L ℂ b *ᵥ hqMem3 ℂ α *ᵥ x = 0 := fun b => ext_iff_mulVec.trans
    (forall_congr' fun x => by rw [zero_mulVec, ← mulVec_mulVec]; rfl)
  have q' : ∀ (σ : ℂ ≃+* ℂ) b, ad D'.L ℂ b * HasPairedFlagTransfer.ratMatrixToComplex α = 0 → ad D'.L ℂ (σ ∘ b) * HasPairedFlagTransfer.ratMatrixToComplex α = 0 := fun σ b u => (q _).2 fun x => by
    rw [← comp_symm_comp σ x, ← signMatrix, ← comp_ad_mulVec, (q b).1 u, comp_zero2]
  refine ⟨D', α, hScaledNOneLe, hTagCapacity, ⟨⟨1, fun _ => _, fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨hPProp.1, hAPos2.1, by omega, hPProp.2⟩⟩⟩, hasFiniteDegreeSteps_of_frame P' D'.mem, fun σ =>
    ⟨LinearMap.ker (R'.bracket2 σ), fun x y u => (R'.twistedRep_bracket σ x y).trans (by rw [LinearMap.mem_ker.1 u, mul_zero, zero_mul, sub_zero]),
    fun x => ?_⟩, fun x u v => R'.inj x fun σ => eq_zero_of_trace_commute _ (fun x => (c x).1) exists_scalar_of_commute (fun y => sub_eq_zero.1 ?_) (fun B t w => ?_) (R'.tr _)⟩
  · have y : ∀ w, monoElt D.L ℂ (σ.symm ∘ x) w = 0 ↔ monoElt D.L ℂ x (σ ∘ w) = 0 := fun w => ⟨fun u => by
      rw [monoElt, ← comp_symm_comp σ x, ← comp_ad_mulVec, show _ *ᵥ w = 0 from u, comp_zero2], fun u => by rw [monoElt, ← symm_comp_comp σ w, ← comp_ad_mulVec, show _ *ᵥ σ ∘ w = 0 from u, comp_zero2]⟩
    rw [LinearMap.mem_ker, digitCombo_eq, show σ.symm ∘ (HasPairedFlagTransfer.ratMatrixToComplex α *ᵥ x) = _ from signMatrix σ.symm x, k]
    exact (σ.mapMatrix.map_eq_zero_iff.trans ((c _).2.trans (hRZero _))).trans (forall_congr' fun i => and_congr (y _) (y _))
  · rw [← k, ← R'.lie, (q _).1 (q' σ x u), map_zero]
  · obtain ⟨b, m, rfl⟩ := exists_preimage_of_trace_zero R' e t
    rw [← sub_eq_zero, ← R'.lie, ← comp_symm_comp σ b, ← comp_ad_mulVec, show _ *ᵥ σ.symm ∘ b = 0 from v _ (q' _ b ((q b).2 fun y => ?_)), comp_zero2, map_zero]
    rw [ad_mul_vec_antisymm, neg_eq_zero]
    exact injective_on_fixedPart cm (ad_mem_fixedPart m _) (zero_mem _) (by rw [R'.lie, k, w, sub_self, map_zero])
end PureShimura2.LT.M
