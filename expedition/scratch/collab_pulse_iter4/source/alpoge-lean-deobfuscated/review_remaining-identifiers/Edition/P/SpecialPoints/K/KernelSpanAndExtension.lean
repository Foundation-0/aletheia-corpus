/- Reading edition
Shows kernels of bounded matrix families are spanned by bounded vectors, bounds vectors
determined by bounded images, and assembles the field extension lifting statement.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.I.IntegralLatticeFrameDescent

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.KernelSpans
open PureShimura2 PureShimura2.LT.A Matrix PureShimuraBounds2.AlgebraicHeight
variable {F G : Sc} {R : ℕ} {σ τ ι : Type} [Fintype σ] {M : ι → Matrix τ σ ℂ} {x : σ → ℂ}
theorem nsmul_eq_zero_of_mem_kernel (lin : BoundedLinearSystemSolutions F) (b : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R) (m : ∀ a, Condition R (M a)) (e : ∀ a, M a *ᵥ x = 0) :
    x ∈ Submodule.span ℂ {y | (∀ a, M a *ᵥ y = 0) ∧ IsIrreducibleClosed (F R) y} := by
  refine Submodule.span_mono ?_ (((lin R σ (ι × τ) (of fun p => M p.1 p.2) 0 ⊤ b c
    (fun p => m p.1 p.2) fun _ => bounded_zero3 (b2 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1 x (funext fun p => congrFun (e p.1) p.2))
  exact fun _ h => ⟨fun a => funext fun i => congrFun h.1 (a, i), h.2.1⟩
theorem bounded_of_joint_kernel_trivial (lin : BoundedLinearSystemSolutions F) (b : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R) (m : ∀ a, Condition R (M a)) (v : ∀ a, IsIrreducibleClosed R (M a *ᵥ x))
    (u : ∀ y, (∀ a, M a *ᵥ y = 0) → y = 0) : IsIrreducibleClosed (F R) x := by
  obtain ⟨y, e, s, -⟩ := ((lin R σ (ι × τ) (of fun p => M p.1 p.2) (fun p => (M p.1 *ᵥ x) p.2) ⊤ b c
    (fun p => m p.1 p.2) fun p => v p.1 p.2).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  rwa [sub_eq_zero.1 (u (x - y) fun a => (mulVec_sub _ _ _).trans (sub_eq_zero.2 (funext fun i => (congrFun e (a, i)).symm)))]
theorem ext (a2 : Siegel2.F.GaloisTransitivity) (h : DominatesIterates F G) (lin : BoundedLinearSystemSolutions F) (bas : RepresentationIdentities F) (exists_galois_basis : BoundedNumberFieldAndConjugates F) : ResiduePowerLifting G := fun D E' r A P R s _ sp E cm le sf => by
  obtain ⟨s, hSSpec⟩ := bounded_datum_iff_lattice_and_point.1 s
  have g := h.1
  have b := large_growth_iterate g s.1
  have u : ∀ k, R ≤ F^[k] R := fun k => up g R 0 k
  have c : ∀ k, Fintype.card (Fin D.n) ≤ F^[k] R := fun k => (Fintype.card_fin _).trans_le (s.2.1.trans (u k))
  have t : IsSplitGadget D.L E A P.e P.f P.c := { degree_blockSum_ge P with hMemSmul := fun i k => le ((degree_blockSum_ge P).hMemSmul i k), hMem54 := fun i k => le ((degree_blockSum_ge P).hMem54 i k) }
  obtain ⟨π, p1, p2, hPiFirst, hPiSecond, hPiSpec⟩ := consequence_of_common_and_shared D.mem P t cm
  obtain ⟨θ, hThetaProp, ⟨Q, q0, hQDefinable, q⟩, hPos, hSelfAdj, hBoundOne, T, -, T1, hSizeBounds⟩ := ((exists_galois_basis R E s.1 sf).2.2.2.2 cm).2.2
  obtain ⟨a, a'⟩ := exists_projection3 D.mem p1 p2 hPiFirst
  have hBasisFixed : ∀ i, IsIrreducibleClosed R (Sum.elim P.e P.f i) ∧ π (Sum.elim P.e P.f i) = Sum.elim P.e P.f i :=
    Sum.forall.2 ⟨fun i => ⟨(sp.2 i).1, p2 _ (e_mem_generated i)⟩, fun i => ⟨(sp.2 i).2, p2 _ (f_mem_generated i)⟩⟩
  have hProjPreserves : ∀ x, IsIrreducibleClosed R x → IsIrreducibleClosed (F^[5] R) (π x) := fun x v =>
    bounded_of_joint_kernel_trivial (F := F) (M := fun v : {v // IsIrreducibleClosed (F^[2] R) v ∧ IsIrreducibleClosed (F^[2] R) (π v)} => ad D.L ℂ v.1) lin (b 4) (c 4)
      (fun w => (matrix_height_bound_ad g (s.mono (u 2)) w.2.1).mono (up g R 3 4))
      (fun w => (congrArg (IsIrreducibleClosed _) (a w.1 x)).mpr (vector_height_bound_lie_bracket (F := F) g (s.mono (u 2)) w.2.2 (v.mono (u 2)))) fun y k => eq_zero_of_bracket_left_zero D.mem fun z => by
        have hProjZero : π y = 0 := (a' y).1 fun i => k ⟨_, (hBasisFixed i).1.mono (u 2), (hBasisFixed i).2.symm ▸ (hBasisFixed i).1.mono (u 2)⟩
        have hDiffInSpan : z - π z ∈ Submodule.span ℂ {y | (∀ i, ad D.L ℂ (Sum.elim P.e P.f i) *ᵥ y = 0) ∧ IsIrreducibleClosed (F^[2] R) y} :=
          nsmul_eq_zero_of_mem_kernel (F := F) lin (b 1) (c 1) (fun i => matrix_height_bound_ad (F := F) g s (hBasisFixed i).1) ((a' _).2 (by rw [map_sub, p2 _ (p1 z), sub_self]))
        have hPairingZero : B D.L y (z - π z) = 0 := (Submodule.span_le (p := LinearMap.ker (B D.L y))).2 (fun w m => (bracket_antisymm _ _).trans (neg_eq_zero.2
          (k ⟨w, m.2, by rw [(a' w).1 m.1]; exact fun _ => bounded_zero3 (b2 (b 2))⟩))) hDiffInSpan
        rwa [map_sub, a, hProjZero, map_zero, LinearMap.zero_apply, sub_zero] at hPairingZero
  obtain ⟨n, hNBound, β, sβ⟩ := bas _ _ (LT.A.BoundedRepresentation π θ (F R)) (b 7) (c 7) (by
    rintro _ ⟨k, l, j, rfl⟩ i
    refine height_bound_mul (F := F) g (b 6) ?_ (alg_bound_mono (hProjPreserves _ (height_bound_single_one s.1 j) i) (up g R 5 6))
    have := height_bound_prod (s := Finset.range k) (f := fun _ => θ) g (b 1) ((Finset.card_range k).trans_le l) fun _ _ => ⟨Q, q0, hQDefinable, q⟩
    rw [Finset.prod_const, Finset.card_range] at this
    exact alg_bound_mono this (up g R 2 6))
  obtain ⟨L, φ, Θ, ι, ⟨e1, e2, hDualPairingBound, hAlgProjection, hCentralizerBounds⟩, em, pt, hCount, P', f1, f2, hFactorialScale, hConstraint⟩ := descend_frame_to_integral_lattice a2 D.mem P cm t p1 p2 hPiFirst hPiSecond hPiSpec hThetaProp hPos hSelfAdj hBoundOne T1 hSizeBounds
    ((Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hPos q.2) q0).trans hQDefinable) β
  have hIterateRelation : Condition (F^[8] R) Θ := fun i j => e1 i j ▸ sβ j i
  have hIrreducibleLift : ∀ v, (∀ ρ, IsIrreducibleClosed (F^[10] R) (Θ *ᵥ S ρ v)) → IsIrreducibleClosed (F^[11] R) v := fun v k =>
    bounded_of_joint_kernel_trivial (F := F) (M := fun ρ : IsIntegralAutomorph => Θ.map ρ.symm) lin (b 10) ((Fintype.card_fin _).trans_le (hNBound.trans (up g R 8 10)))
      (fun ρ => (hIterateRelation.map ρ.symm.toRingHom).mono (up g R 8 10))
      (fun ρ i => by rw [← galoisMap_symm_galoisMap ρ v, ← galoisMap_mulVec]; exact height_bound_map ρ.symm.toRingHom (k ρ i))
      fun y k => e2 y fun ρ => by_contra fun d => galoisMap_ne_zero (σ := ρ.symm) d (by rw [galoisMap_mulVec, galoisMap_symm_galoisMap, k])
  have s1 : ∀ {k} (ρ : IsIntegralAutomorph) (j : Fin k), S ρ (Pi.single j 1) = Pi.single j 1 := fun ρ j => domainActionMatrix_single j ▸ galois_fixes_int_cast ρ _
  have hIntCastInj := (Int.castRingHom ℂ).injective_int
  have hBlock : Condition (F^[11] R) φ := fun i j => bound_of_injective_map (Int.castRingHom ℂ) hIntCastInj (by
    have := hIrreducibleLift (intToComplex φ *ᵥ Pi.single j 1) (fun ρ => by rw [hAlgProjection, s1]; exact (hProjPreserves _ (height_bound_single_one s.1 j)).mono (up g R 5 10)) i
    rwa [mulVec_single_one] at this)
  have sι : ∀ x, IsIrreducibleClosed R x → IsIrreducibleClosed (G R) (ι x) := fun x v => (hIrreducibleLift _ fun ρ => by
    rw [hCentralizerBounds]
    split_ifs
    exacts [(hProjPreserves _ fun i => height_bound_map ρ.toRingHom (v i)).mono (up g R 5 10), fun _ => bounded_zero3 (b2 (b 10))]).mono (h.iterate_le_dominating_scale R 11)
  have sc : ∀ i k j, flagWeightsSatisfy (F^[11] R) (L.c i k j : ℂ) := fun i k j => by
    have := hIrreducibleLift (B L (Pi.single i 1) (Pi.single j 1)) (fun ρ => by
      rw [hDualPairingBound, s1, s1, mulVec_single_one, mulVec_single_one]
      exact vector_height_bound_lie_bracket (F := F) g (s.mono (u 8)) (hIterateRelation · i) (hIterateRelation · j)) k
    simpa [bracket_apply, ad, Pi.single_apply] using this
  refine ⟨⟨n, L, _, pt⟩, φ, bounded_datum_iff_lattice_and_point.2 ⟨BoxRow.mono (h.iterate_le_dominating_scale R 11) ⟨b 11, hNBound.trans (up g R 8 11), fun i k j => abs_int_le_height (bound_of_injective_map (Int.castRingHom ℂ) hIntCastInj (sc i k j))⟩,
    (vector_height_bound_mul_vec g (b 11) (c 11) (hBlock.map (Int.castRingHom ℝ)) (hSSpec.mono (u 11))).mono (h.iterate_le_dominating_scale R 12)⟩, hBlock.mono (h.iterate_le_dominating_scale R 11), em, rfl,
    hCount.trans (Submodule.span_mono ?_), P', f1, f2, sf.mono (h.iterate_le_dominating_scale R 0), fun i => ?_⟩
  · exact fun _ ⟨ω, x, p, q⟩ => ⟨ω, p, x, q⟩
  rw [hFactorialScale, hConstraint]
  exact (sp.2 i).imp (sι _) (sι _)
end PureShimuraBounds2.LatticeExpressionJoinBound.KernelSpans
