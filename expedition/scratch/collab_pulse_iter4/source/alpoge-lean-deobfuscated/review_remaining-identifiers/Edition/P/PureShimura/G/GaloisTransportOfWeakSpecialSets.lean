/- Reading edition
Proves divisibility is preserved by integral matrix multiplication, shows contained weakly
special orbits of no larger rank are lattice translates, and assembles a Galois transport
statement.
-/

import P.PureShimura.C.ClosedSetsAndOrbitTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.UniformStatement
open Matrix Module PureShimura2.Datum2
open Siegel2.F (coordForm relImage)
open PureShimura2.L (canonical_heights_holds3)
open PureShimura2.PrimeFiltrationFamily (subset_arithmetic_saturation mem_own_lie_domain lie_domain_eq_of_admissible)

theorem dvd_mul_vec_of_dvd {n : ℕ} {N : ℤ} (A : SquareMatrix n ℤ) {w : Vec2 n ℤ} (h : ∀ j, N ∣ w j) (i : Fin n) : N ∣ (A *ᵥ w) i := by
  unfold mulVec dotProduct
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem target_matches (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) {D : Datum2} {U V : RationalSubspace D.n} {x y : Vec2 D.n ℝ} (ht : D.IsMinimalLie U y)
    (hn : D.TorsionMatrixCompatibility V x) (s : D.subspaceSlice U y ⊆ orbitSet (D.level2 3) (D.subspaceSlice V x)) (r : finrank ℚ V ≤ finrank ℚ U) :
    ∃ γ ∈ D.level2 3, V.map (castMap2 γ).mulVecLin = U ∧ act2 γ '' D.subspaceSlice V x = D.subspaceSlice U y := by
  obtain ⟨γ, a, h⟩ := (fieldInput2 D V x hn).2 3 U y ht.1 s
  obtain ⟨b, e, -⟩ := PrimeFiltrationFamily.translateWitt canonical_heights_holds3 map_arithmeticAction2 (isAut_unipotent_real a) hn
  rw [e] at h
  obtain rfl := Submodule.eq_of_le_of_finrank_le (((minLie D U y).2 ht).2.2 _ _ b h) ((finrank_map_gl γ V).le.trans r)
  exact ⟨γ, a, rfl, e.trans (lie_domain_eq_of_admissible (h (mem_own_lie_domain ht.1.1)).2).symm⟩

theorem height_bound_of_offdiag (base : ThetaBaseExistence) (alg : ThetaAlgebraicityFromTorsion) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (c2 : F.hTwoLeC) (k : K)
    (m0 : FrobeniusNorm) (tr : CorrespondencePreservesClosedSets) (slotLabels : DiagonalAbsoluteValueEstimates) (hPowerLower2 : growthStatement) : MinimalLieDomainGaloisTransport := by
  intro D T σ y y' u U co m ht
  have rk : ∀ {σ a b u} {V V' : RationalSubspace D.n}, T.GaloisCompatibleData σ a b u → IsModularlyIntertwined u V V' → finrank ℚ V ≤ finrank ℚ V' := fun m c =>
    let ⟨_, w, _⟩ := (m0 D T _ _ _ _ m).1; (k D _ _ w _ _ c).1
  obtain ⟨U', ht', r, d, exists_orbit_subset_with_same_saturation⟩ : ∃ U', D.IsMinimalLie U' y' ∧ finrank ℚ U' = finrank ℚ U ∧ D.hFinMod U' y' = D.hFinMod U y ∧
      T.MapsIntoAtAllLevels σ u (D.subspaceSlice U y) (D.subspaceSlice U' y') := by
    obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
    obtain ⟨u', m', fl⟩ := eq_of_comp_equiv_symm_eq m0 m
    obtain ⟨U₁, x₁, _, _, t₁, -, m₁, k₁, s₁⟩ := hPowerLower2 D T σ.symm y' y u' U y co m' ht
    obtain ⟨U₂, x₂, _, _, t₂, -, m₂, k₂, s₂⟩ := hPowerLower2 D T σ y y' u U₁ x₁ co m t₁
    have z := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U y ht.1
    have z₁ := alg D 3 _ θ 𝒯 three_pos dvd_rfl b U₁ x₁ t₁.1
    have ch := (tr D 3 _ θ 𝒯 three_pos dvd_rfl b T _ _ _ _ co m' _ z₁.1.1).2.2.2
    rw [← fl 3 three_pos] at s₁ ch
    have s₀ : orbitSet (D.level2 3) (D.subspaceSlice U y) ⊆ relImage (flip (T.IsConjugateAtLevel σ u 3)) (orbitSet (D.level2 3) (D.subspaceSlice U₁ x₁)) := fun p a =>
      (T.tot 3 σ y y' u three_pos dvd_rfl m p (closed_subset z.1.1 a)).imp fun _ r => ⟨s₁ ⟨p, a, r⟩, r⟩
    have r₁ := rk m₁ k₁
    have r₂ := rk m₂ k₂
    obtain ⟨γ, a, e₀, e⟩ := target_matches minLie map_arithmeticAction2 fieldInput2 ht t₂.1 (((subset_arithmetic_saturation _ _).trans s₀).trans s₂) (r₂.trans r₁)
    rw [← orbit_image_eq (S := D.subspaceSlice U₂ x₂) a, e] at s₂
    rw [← s₀.antisymm s₂] at ch
    obtain ⟨δ, a', h, exists_orbit_subset_with_same_saturation⟩ := slotLabels D T σ y y' u U₁ x₁ _ co m t₁.1 (mem_own_lie_domain ht.1.1) (fun _ => And.left)
      (overflow_le_bucket_capacity D U y ht.1).2.2.2.2.2.2.2.1 fun p a => s₀ (subset_arithmetic_saturation _ _ a)
    obtain ⟨c, e', d, -, t⟩ := map_arithmeticAction2 D D _ U₁ x₁ ((canonical_heights_holds3 D 3).2 δ (isAut_unipotent_real a')) t₁.1
    rw [← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, e'] at h exists_orbit_subset_with_same_saturation
    exact ⟨_, ((minLie D _ _).2 (t t₁)).1 y' h, (finrank_map_gl δ U₁).trans (r₁.antisymm (e₀ ▸ (finrank_map_gl γ U₂).trans_le r₂)),
      ((energyBounds D _ _ c).1 y' h).2.trans (d.trans (z₁.2.symm.trans ((congrArg sSup ch.symm).trans z.2))), lie_domain_eq_of_admissible h.2 ▸ exists_orbit_subset_with_same_saturation⟩
  refine ⟨U', ht', ?_, r, d, fun x a => ?_⟩
  · obtain ⟨V, x'', x, v, t, hg, m₂, k₂, s⟩ := hPowerLower2 D T σ y y' u U' y' co m ht'
    obtain ⟨γ, a, rfl, e⟩ := target_matches minLie map_arithmeticAction2 fieldInput2 ht t.1 (fun p a => let ⟨q, b, r⟩ := exists_orbit_subset_with_same_saturation 3 three_pos p a
      s ⟨q, subset_arithmetic_saturation _ _ b, r⟩) ((rk m₂ k₂).trans r.le)
    rintro N p A ⟨s, s1, s2⟩
    obtain ⟨_, b, w, m₁, c⟩ := exists_orbit_subset_with_same_saturation N p _ (e.subset ⟨x'', mem_own_lie_domain t.1.1, rfl⟩)
    obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x'' x v m₂).2.1 γ a _ w m₁
    obtain ⟨B, hBCond, hBRelation⟩ := k₂ N p (γ⁻¹.1 *ᵥ A) (by
      rwa [PrimeFiltrationFamily.int_cast_mulVec_rat, ← s2, mulVecLin_apply, mulVec_mulVec, castMap2, (L.cast_integral_matrix_inv_products γ).2, one_mulVec])
    refine ⟨β.1 *ᵥ B, (c2 D U' y' β a' ht' (hg.2 β a' b)).1.le ⟨_, hBCond, (PrimeFiltrationFamily.int_cast_mulVec_rat _ B).symm⟩, fun i => ?_⟩
    have := dvd_add (dvd_mulVec_sub (sameValueAt_trans (sameValueAt_mul2 (sameValueAt_symm c) congr_refl2) (c' N p)) (γ⁻¹.1 *ᵥ A) i)
      (dvd_mul_vec_of_dvd β.1 hBRelation i)
    rwa [mulVec_mulVec, Units.mul_inv_cancel_right, ← Pi.add_apply, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel] at this
  obtain ⟨q, -, v, m₀, -⟩ := exists_orbit_subset_with_same_saturation 1 one_pos x a
  obtain ⟨Y, -, h⟩ := Siegel2.CongruenceAndGaloisLifting.exists_uniform_witness_of_dvd_mono ((fieldInput2 D U' y' ht'.1).1 {q} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m₀).2.1)
    isCompact_singleton) (fun Y n => ∃ β ∈ D.level2 3, act2 β⁻¹ '' D.subspaceSlice U' y' = Y ∧ act2 β q ∈ D.subspaceSlice U' y' ∧ sameValueAt n (β.1 * v n) (u n))
    (fun Y n n' p d ⟨β, a, e, b, c⟩ => ⟨β, a, e, b, sameValueAt_trans (sameValueAt_mul2 congr_refl2 ((T.wf _ _ _ _ m₀).2.2.2.1 n n' p d))
      (sameValueAt_trans (sameValueAt_of_dvd d c) (sameValueAt_symm ((T.wf _ _ _ _ m).2.2.2.1 n n' p d)))⟩) fun n p => by
      obtain ⟨z, b, w, m₁, c⟩ := exists_orbit_subset_with_same_saturation n p x a
      obtain ⟨β, a', rfl, c'⟩ := (m0 D T σ x q v m₀).2.1 1 (one_mem _) z w (by rwa [PrimeFiltrationFamily.arithmeticAction_one_apply])
      exact ⟨_, ⟨⟨β⁻¹, isAut_unipotent_real (inv_mem a'), rfl⟩, q, ⟨_, b, action_inv_action3 β q⟩, rfl⟩, β, a', rfl, b,
        sameValueAt_trans (sameValueAt_symm (c' n p)) (by rwa [Units.val_one, mul_one])⟩
  obtain ⟨β, a', e, b, -⟩ := h 1 one_pos
  refine ⟨_, b, _, ((m0 D T σ x q v m₀).2.2.1 β a').1, fun N p => ?_⟩
  obtain ⟨β', a'', e', -, c⟩ := h N p
  have := sameValueAt_mul2 (congr_refl2 (A := (β * β'⁻¹).1)) c
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right] at this
  exact ⟨_, mul_mem a' (inv_mem a''), by rw [L.arithmeticAction_mul_apply, e', image_eq_of_inv_image e], this⟩

end PureShimura2.LinearGroup.UniformStatement
