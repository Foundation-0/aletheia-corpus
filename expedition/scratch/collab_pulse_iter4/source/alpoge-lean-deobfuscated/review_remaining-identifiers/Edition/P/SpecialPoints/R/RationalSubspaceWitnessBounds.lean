/- Reading edition
Uses bounded integral kernels to control an associated rational subspace and combines
reconstruction and auxiliary estimates to obtain the valuation witness criterion.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.T.TorusIdentificationAndEigenvalueFields

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels
open PureShimura2 Matrix PureShimuraBounds2.AlgebraicHeight Submodule IntermediateField
open PureShimura2.Top (TriBits FrameReduction)
open PureShimura2.normProduct.RealRootApproximation (reindexRat T mem_torus_iff_commutes_conj_basepoint torus_eq_rationalPart lieCenter_eq_self exists_eigenvalue_in_field le_of_span_eigen full_of_rescale special_adjoin_of_integral hundred_le_lam)
variable {F G : Sc} {R : ℕ} {D : Datum2} {E : TriBits} {p : FrameReduction D E}

theorem rational_subspace_bound_of_datum (g : MonotoneWithAckermannLowerBound F) (al : p.everyAtom) (s : isBoundedDatum D R) : hasBoundedSpanningSet (F (F R)) (reindexRat (T p)) := fun x m => by
  obtain ⟨sl, hsl⟩ := bounded_datum_iff_lattice_and_point.1 s
  have z := (K.everyAtom.bounded_integral_kernel (Fin D.n) (F R) (Set.range fun q : IsIntegralAutomorph × Fin D.n => ad D.L ℂ (LT.A.S q.1 (permutationTags D.y₀)) q.2) (exists_model_with_given_periods g s.1)
    ((Fintype.card_fin _).trans_le (sl.2.1.trans (self_le_ground g R))) (by
      rintro _ ⟨q, rfl⟩ k
      exact matrix_height_bound_ad g sl (fun i => height_bound_map q.1.toRingHom (height_bound_map Complex.ofRealHom (hsl i))) q.2 k.1)).1
  have U : ∀ y : Vec2 D.n ℚ, y ∈ reindexRat (T p) ↔ ∀ l ∈ Set.range fun q : IsIntegralAutomorph × Fin D.n => ad D.L ℂ (LT.A.S q.1 (permutationTags D.y₀)) q.2,
      l ⬝ᵥ (fun i => (y i : ℂ)) = 0 := fun y => (mem_torus_iff_commutes_conj_basepoint al).trans ⟨fun h => Set.forall_mem_range.2 fun q => congrFun (h q.1) q.2,
    fun h σ => funext fun k => h _ ⟨(σ, k), rfl⟩⟩
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {x ∈ reindexRat (T p) | IsIrreducibleClosed (F (F R)) x}).toAddSubgroup).2
    (fun y a => subset_span (s := {x ∈ reindexRat (T p) | IsIrreducibleClosed (F (F R)) x}) ⟨(U y).2 a.1, fun i => ?_⟩)
    (z _ ((U _).1 (Submodule.smul_mem _ _ m)) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact of_int_cast_abs_le (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (ack_le_ground g (F R) (k := 1)))) (b2 (exists_model_with_given_periods g (exists_model_with_given_periods g s.1)))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem pre (a2 : Siegel2.F.GaloisTransitivity) (g : MonotoneWithAckermannLowerBound F) (hJetRows : jetRowReconstruction F) (shifted_power_root_bound : boundedFrameRescaling F) (s : isBoundedDatum D R) (al : p.everyAtom) (n0 : 0 < D.n) :
    hasBoundedFrameReduction (F^[5] R) D E FrameReduction.everyAtom := by
  obtain ⟨𝔱, b⟩ := hundred_le_lam a2 D ⟨E, p, al⟩
  obtain rfl := torus_eq_rationalPart a2 al b
  have sl := (bounded_datum_iff_lattice_and_point.1 s).1
  have t := rational_subspace_bound_of_datum g al s
  obtain ⟨j⟩ : Nonempty (Fin p.m) := by_contra fun z => by
    have := not_nonempty_iff.1 z
    have e := p.sum.1
    rw [iSup_of_empty] at e
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 (e.ge (Submodule.mem_top (x := 1)))) ⟨0, n0⟩)
  have sf : IsBoundedIntegral (F^[4] R) E := le_of_span_eigen a2 (adjoin_le_iff.2 fun _ a => a.1) j ⟨0, (p.P j).isActiveSlot.2⟩ t (fun a m => m.1) fun a m l lE e =>
    subset_adjoin _ _ ⟨lE, (hJetRows _ _ (large_growth_iterate g s.1 3) ((Fintype.card_fin _).trans_le (sl.2.1.trans (up g R 0 3)))).2 _ l _
      (matrix_height_bound_ad g (sl.mono (up g R 0 2)) fun i => height_bound_map (Rat.castHom ℂ) (m.2 i)) ((p.P j).mem _).1 e⟩
  choose P' hP using fun j => shifted_power_root_bound D _ D.y₀ E _ _ _ (p.P j) _ E (sl.mono (up g R 0 4)) b.1 (lieCenter_eq_self b) (t.mono (up g R 2 4)) sf
    fun a m i => exists_eigenvalue_in_field a2 m j i
  refine ⟨bounded_datum_mono (up g R 0 5) s, sf.mono (up g R 4 5), { p with
    P := P'
    bounded_equiv_of_indep_specialization := fun j => ⟨full_of_rescale (p.bounded_equiv_of_indep_specialization j).1 (hP j).2.2, (p.bounded_equiv_of_indep_specialization j).2.1, (p.bounded_equiv_of_indep_specialization j).2.2.1, (hP j).2.1 ▸ (p.bounded_equiv_of_indep_specialization j).2.2.2⟩ },
    fun j => ?_, fun j => (hP j).1⟩
  show ∀ σ μ, PureShimura2.Lie.wronskianDet2 (p.A j) ((P' j).μ σ) μ → ∃ σ', (P' j).μ σ' = μ
  rw [(hP j).2.1]
  exact al j
theorem selectionMatrix (a2 : Siegel2.F.GaloisTransitivity) (h : DominatesIterates F G) (hJetRows : jetRowReconstruction F) (shifted_power_root_bound : boundedFrameRescaling F) : BoundedToriAndFrameReductions G := fun D R s sl => by
  have g := h.1
  have hTorusProp : ∀ 𝔱, normProduct.IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱 → boundedPointAndTorus (G R) D D.y₀ 𝔱 := let ⟨_, _, al⟩ := sl; fun 𝔱 b =>
    ⟨bounded_datum_mono (h.iterate_le_dominating_scale R 0) s, b, (torus_eq_rationalPart a2 al b).symm ▸ (rational_subspace_bound_of_datum g al s).mono (h.iterate_le_dominating_scale R 2), (bounded_datum_iff_lattice_and_point.1 s).2.mono (h.iterate_le_dominating_scale R 0)⟩
  have hPreMono := fun E (p : FrameReduction D E) al n0 => (pre (p := p) a2 g hJetRows shifted_power_root_bound s al n0).mono (h.iterate_le_dominating_scale R 5)
  refine ⟨(hundred_le_lam a2 D sl).imp hTorusProp, hTorusProp, D.n.eq_zero_or_pos.elim (fun n0 => ?_) fun n0 => sl.imp fun E ⟨p, al⟩ => hPreMono E p al n0, hPreMono⟩
  have i : flagWeightsSatisfy (G R) Complex.I := K.P.height_bound_of_mul_fourth_pow_eq_one (s.1.trans (h.iterate_le_dominating_scale R 0)) 1 (by omega) (by simp)
  exact ⟨adjoin ℚ {Complex.I}, bounded_datum_mono (h.iterate_le_dominating_scale R 0) s, adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 ⟨mem_adjoin_simple_self ℚ _, i⟩),
    ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      special_adjoin_of_integral (IsIntegral.of_pow two_pos (Complex.I_sq ▸ isIntegral_one.neg)),
      ⟨top_le_iff.1 fun x _ => (show x = 0 from funext fun i => (i.cast n0).elim0) ▸ Submodule.zero_mem _, fun j => j.elim0⟩,
      fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩

end PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels
