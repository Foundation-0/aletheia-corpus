/- Reading edition
Shows that homogeneity passes to integral restrictions and, over algebraically closed
fields, finds homogeneous generators whose Jacobian minor is nonzero at a residue point,
assembling the residual Jacobian statement.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.J.JacobianMinorsAtGenericPoints
import P.Varieties.S.SaturationAndTangentSpaceLaws
import P.Varieties.L.LinearSubstitutionMoveLemmas
import P.Varieties.J.JacobianCriteriaUnderCoordinateChanges
set_option autoImplicit false

noncomputable section
open MvPolynomial Set IsLocalRing SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.SmoothCase2

namespace ProjectiveVarieties2.W
namespace JacobianMinors
variable {N n d a b σ D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (Poly2 N K)}

theorem hom (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.comap (map O.subtype), ∀ m, homogeneousComponent m f ∈ I.comap (map O.subtype) :=
  fun f p m => Ideal.mem_comap.2 (by rw [map_homogeneousComponent5]; exact h _ p m)

theorem exists_gens_residue_jacobian_ne_zero [CharZero K] [IsAlgClosed K] (o : DirectionsIncluded) (la : SmoothnessLaws) (sr : JacobianPrimitiveElement) (hInterp8 : IntegralOverProjection)
    (hInduction10 : ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (G : Fin c → Poly2 c F) (x : Fin c → L) (t : Poly2 c F),
      (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) → aeval x (jacobianMinor G id id) ≠ 0 → t.totalDegree ≤ 1 →
        ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0)
    (le : N + d ≤ σ) (hGenerated12 : importedIsModel n d a b I) {κ : Fin (N - (n + 1)) → Fin N} (i : κ.Injective)
    (bounds_pull : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) z, On2 (I.comap (map O.subtype)) (φ.comp (residue O)) z → ∃ l ∉ range κ, z l ≠ 0)
    {x : Fin N → ResidueField O} (x0 : x ≠ 0)
    (ta : On2 (I.comap (map O.subtype)) (residue O) x → ∀ v ∈ tangent2 (I.comap (map O.subtype)) (residue O) x, (∀ l ∉ range κ, v l = 0) → v = 0)
    (va : ∀ f ∈ I.comap (map O.subtype), f.IsHomogeneous D → eval₂ (residue O) x f = 0) : On2 (I.comap (map O.subtype)) (residue O) x ∧
      ∃ G : Fin (N - (n + 1)) → Poly2 N O, (∀ j, G j ∈ I.comap (map O.subtype) ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (jacobianMinor G id κ) ≠ 0 := by
  classical
  have := isAlgClosed_residueField3 O
  obtain ⟨hDim14, hI, -⟩ := (la N n K I).1 d a b hGenerated12
  have nN := ((la N n K I).2 hDim14).2.2 inferInstance
  have hIdealEq : I = hom_isSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext hGenerated12.cut
  obtain ⟨P, pr, hP, ln⟩ := hGenerated12.integral K (RingHom.id K)
  obtain rfl : P = I := Ideal.ext fun f => by
    rw [hP, show (map (RingHom.id K) : Poly2 N K →+* Poly2 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id, ← TangentIdeal.mem_saturation_iff, hIdealEq, TangentIdeal.saturation_idem2]
  obtain ⟨L, _, _, ξ, hXiAux, hξ⟩ := exists_generic_point4 P
  have on : On2 P (algebraMap K L) ξ := ⟨fun z => X_ne_zero (R := K) (⟨0, by omega⟩ : Fin N) (ln _ ((hξ _).2 (by simp [z])) (isHomogeneous_X _ _)), fun f m => (hξ f).1 m⟩
  have hIndexJ : ∀ f, f ∈ P.comap (map O.subtype) ↔ aeval ξ (map O.subtype f) = 0 := fun f => hξ _
  have hEvalMap : ∀ f, eval₂ ((algebraMap K L).comp O.subtype) ξ f = aeval ξ (map O.subtype f) := fun f => (eval₂_map _ _ _ _).symm
  have it := hInterp8 N O L ((algebraMap K L).comp O.subtype) _ (range κ)ᶜ ξ (hom hI) (fun f m => (hEvalMap f).trans ((hIndexJ f).1 m)) bounds_pull
  obtain ⟨Z, hLow, fibreInterpInt⟩ := finite_specializations_of_isIntegral _ (residue O) x it
  rw [show range ((algebraMap K L).comp O.subtype) = algebraMap K L '' O from Set.ext fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u, u.2, e⟩, fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e⟩⟩] at it
  obtain ⟨w, li, hw⟩ := hDim14.smooth L _ ξ on.1 on.2
  have lF : Subring.closure (algebraMap K L '' O ∪ ξ '' (range κ)ᶜ) ≤ (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)).toSubring := Subring.closure_le.2
    (union_subset (image_subset_iff.2 fun u _ => IntermediateField.algebraMap_mem _ u) (IntermediateField.subset_adjoin K _))
  obtain ⟨inj, hInjSpec⟩ := algebraicIndependent_compl_of_tangent o.derive o.latticeInput i hXiAux (by omega) li (fun v m f z => hw.le m f ((hξ f).2 z)) fun l =>
    ((it l).map_of_comp_eq (T := IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) ((Subring.subtype _).codRestrict _ fun u => lF u.2) (RingHom.id L) rfl).isAlgebraic
  obtain ⟨G, mG, hGSpec21⟩ := exists_jacobian_minor_ne_zero (algebraMap K L) ξ {g | g ∈ P ∧ g.IsHomogeneous d} i fun v h => inj v (hw.ge (by
    have s : Ideal.span {g | g ∈ P ∧ g.IsHomogeneous d} ≤ TangentIdeal.tangentVanishingIdeal2 (algebraMap K L) ξ v := Ideal.span_le.2 fun f m => (TangentIdeal.mem_tangentIdeal_iff _ _ _ f).2 ⟨on.2 f m.1, h f m⟩
    rw [hIdealEq, TangentIdeal.tangent_saturation_eq _ _ _ ⟨on.1, fun f m => ((TangentIdeal.mem_tangentIdeal_iff _ _ _ f).1 (s m)).1⟩]
    exact fun f m => ((TangentIdeal.mem_tangentIdeal_iff _ _ _ f).1 (s m)).2))
  obtain ⟨θ, hθ⟩ := exists_restrict_vars_algHom (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) i fun l m => IntermediateField.subset_adjoin K _ ⟨l, m, rfl⟩
  have : CharZero (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) := algebraRat.charZero _
  obtain ⟨l, xl⟩ := Function.ne_iff.1 x0
  have one : ∀ s : Fin N → ResidueField O, (∀ u ∈ (· - x) '' Z, ∑ i, s i * u i = 0 → u = 0) → On2 (P.comap (map O.subtype)) (residue O) x ∧
      ∃ f, (f ∈ P.comap (map O.subtype) ∧ f.IsHomogeneous D) ∧ ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * s (κ j) := fun s hs => by
    choose t ht using fun l => residue_surjective (s l)
    obtain ⟨χ, evalHom, hChiSpec, hChiBound⟩ := hInduction10 _ (by omega) _ L (fun j => θ (G j)) (ξ ∘ κ) (θ (∑ l, C (t l : K) * X l))
      (fun j => ⟨(hθ _).2.1.trans ((mG j).2.totalDegree_le.trans (by omega)), (hθ _).1.trans ((hξ _).1 (mG j).1)⟩)
      (by
        rw [show jacobianMinor (fun j => θ (G j)) id id = θ (jacobianMinor G id κ) from (congrArg Matrix.det (Matrix.ext fun p q => (hθ (G p)).2.2 q)).trans (θ.map_det _).symm, (hθ _).1]
        exact hGSpec21)
      ((hθ _).2.1.trans (IsHomogeneous.sum _ _ 1 fun l _ => isHomogeneous_C_mul_X _ l).totalDegree_le)
    rw [(hθ _).1, show aeval ξ (∑ l, C (t l : K) * X l : Poly2 N K) = ∑ l, (t l : K) • ξ l by simp [Algebra.smul_def]] at hChiBound
    obtain ⟨f, hfSpec, m, hmSpec, hf, f1, f2⟩ := sr N _ D K L O ξ κ _ t x χ hIndexJ (hom hI) hInjSpec it evalHom hChiSpec hChiBound fun k _ φ z p q r => by
      obtain ⟨y, my, rfl⟩ := fibreInterpInt k φ z (fun f e => p f ((hIndexJ f).2 ((hEvalMap f).symm.trans e))) q
      rw [sub_eq_zero.1 (hs _ ⟨y, my, rfl⟩ (φ.injective (by simpa [ht] using r)))]
    have mF : X l ^ (D - m) * f ∈ P.comap (map O.subtype) ∧ (X l ^ (D - m) * f).IsHomogeneous D :=
      ⟨Ideal.mul_mem_left _ _ hfSpec, by simpa [Nat.sub_add_cancel hmSpec] using (isHomogeneous_X_pow l (D - m)).mul hf⟩
    have z := va _ mF.1 mF.2
    rw [eval₂_mul, eval₂_pow, eval₂_X] at z
    replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ xl)
    have hResidue13 : On2 (P.comap (map O.subtype)) (residue O) x := ⟨x0, fun g p => by_contra fun q => f1 ⟨g, p, q⟩ z⟩
    obtain ⟨H, hHSub, hMinorNeZero⟩ := exists_jacobian_minor_ne_zero (residue O) x (P.comap (map O.subtype)) i (ta hResidue13)
    obtain ⟨u, u0, hu⟩ := f2 H hHSub hResidue13.2 hMinorNeZero
    refine ⟨hResidue13, _, mF, x l ^ (D - m) * u, mul_ne_zero (pow_ne_zero _ xl) u0, fun j => ?_⟩
    rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, z, hu, ht, eval₂_pow, eval₂_X]
    ring
  obtain ⟨s₀, h₀⟩ := exists_linearForm_ne_zero_on_finite (hLow.image (· - x))
  obtain ⟨s, hs, hsSpec⟩ := exists_forms_avoiding_finite_det_ne_zero (hLow.image (· - x)) i
  choose f hfSpec u u0 hu using fun p => (one _ (hs p)).2
  refine ⟨(one _ h₀).1, f, hfSpec, ?_⟩
  rw [show eval₂ (residue O) x (jacobianMinor f id κ) = (Matrix.of fun p j => u p * (Matrix.of fun p j => s p (κ j)) p j).det from
    ((eval₂Hom (residue O) x).map_det _).trans (congrArg Matrix.det (Matrix.ext hu)), Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => u0 p) hsSpec
end JacobianMinors
open JacobianMinors

theorem residual_jacobian_of_inputs : DirectionsIncluded → ArithmeticComputability2 → SmoothnessLaws → algebraicDegreeBound → JacobianPrimitiveElement → NoetherPositionExists → IntegralOverProjection → residualJacobianWitness := by
  rintro o e la ⟨c, cc, hInduction10⟩ sr hFormulaIndex hInterp8
  refine ⟨fun σ => σ + c σ, ((e id c).2 Computable.id cc).1, fun σ => ⟨Nat.le_add_right _ _, fun N n d a b K _ _ O I le hGenerated12 hDim14 cl x x0 va => ?_⟩⟩
  have := isAlgClosed_residueField3 O
  have hSubst := o.subst
  have hIndexJ := hom (O := O) ((la N n K I).1 d a b hGenerated12).2.1
  have nN := ((la N n O _).2 hDim14).2.2 inferInstance
  obtain ⟨w, li, hw⟩ : ∃ w : Fin (n + 1) → Fin N → ResidueField O, LinearIndependent (ResidueField O) w ∧ (On2 (I.comap (map O.subtype)) (residue O) x →
      (Submodule.span (ResidueField O) (range w) : Set _) = tangent2 (I.comap (map O.subtype)) (residue O) x) := by
    by_cases h : On2 (I.comap (map O.subtype)) (residue O) x
    · exact (hDim14.smooth _ _ x h.1 h.2).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨_, (Pi.basisFun (ResidueField O) (Fin N)).linearIndependent.comp _ (Fin.castLE_injective nN), fun p => absurd p h⟩
  obtain ⟨g', κ, i, bounds_pull, ta⟩ := hFormulaIndex N n _ _ w (((la N n O _).2 hDim14).2.1 _ (residue O)) (fun f p m => by
    obtain ⟨f, q, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 p
    rw [← map_homogeneousComponent5]
    exact Ideal.mem_map_of_mem _ (hIndexJ f q m)) li
  obtain ⟨g, rfl⟩ := lift g'
  have mv : (move (Matrix.GeneralLinearGroup.map O.subtype g) I).comap (map O.subtype) = move g (I.comap (map O.subtype)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, form_line_reduction.mem_move_iff hSubst, form_line_reduction.mem_move_iff hSubst, Ideal.mem_comap, ((hSubst N O f).2.2.2.2.2.1 K O.subtype).1, ← map_inv]
    rfl
  have hInvMulVec : (g.val.map (residue O)).mulVec ((g⁻¹.val.map (residue O)).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have k := exists_gens_residue_jacobian_ne_zero (D := σ + c σ) (O := O) (x := (g⁻¹.val.map (residue O)).mulVec x) o la sr hInterp8
    (fun r h F L _ _ _ _ G y t p q s => (hInduction10 σ r h F L G y t p q s).imp fun χ u => ⟨u.1, u.2.1.trans (Nat.le_add_left _ _), u.2.2⟩) le
    ((o.hEquationTransfer N n a b K I (Matrix.GeneralLinearGroup.map O.subtype g)).2 d hGenerated12) i
  rw [mv] at k
  obtain ⟨hResidue13, G, mG, hGSpec21⟩ := k (fun k _ φ z p => bounds_pull k φ z (by rw [← form_line_reduction.move_map hSubst]; exact (TangentIdeal.on_map_iff _ _ φ z).2 p))
    (fun z => x0 (by rw [← hInvMulVec, z, Matrix.mulVec_zero])) (fun p v q => ta v (by
      rw [form_line_reduction.on_gen_subst_iff hSubst, hInvMulVec] at p
      rw [form_line_reduction.mem_tangent_move_iff hSubst, hInvMulVec, ← hw p] at q
      exact q)) fun f p q => by
      rw [← form_line_reduction.eval_subst4]
      exact va _ ((form_line_reduction.mem_move_iff hSubst g _ f).1 p) ((hSubst N O f).2.2.1 _ _ q)
  rw [form_line_reduction.on_gen_subst_iff hSubst, hInvMulVec] at hResidue13
  obtain ⟨κ', h⟩ := JacobianTransfer.exists_nonzero_minor_subst _ x hSubst g⁻¹ hGSpec21
  exact ⟨hResidue13, _, κ', fun j => ⟨(form_line_reduction.mem_move_iff hSubst g _ _).1 (mG j).1, (hSubst N O _).2.2.1 _ _ (mG j).2⟩, h⟩
end ProjectiveVarieties2.W
