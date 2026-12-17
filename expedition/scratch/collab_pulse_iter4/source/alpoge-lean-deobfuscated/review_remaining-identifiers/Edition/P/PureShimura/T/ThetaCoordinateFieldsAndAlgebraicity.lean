/- Reading edition
Shows that an algebraic complex number is integral and rigid under nearby Galois
conjugates at almost all places. Coordinate values are algebraic over the base field, and
theta-coordinate ratios lie in any subfield containing them.
-/

import P.PureShimura.I.IdealPairsAndGeneralPositionLemmas
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.GeneralPos
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.Lattice3.Q (den_eq_one_iff_exists_int action_entry_compatible large_primes_valid_act bounded_mul6 theta_quotient_eq_of_compatible exists_values_of_fixed_ratios rational_action_one)
open PureShimura2.LT.A (B bracket_apply domainActionMatrix intToComplex action_mul6)
open PureShimura2.normProduct.RealRootApproximation (degreeBlock_le_iff2)
open PureShimura2.LinearGroup (weights5 queryKey int_cast_mulVec_rat intCastVec_injective exists_common_denominator_matrix IsKilledByAd correspondenceOfDatum sameValueAt_of_dvd sameValueAt_symm sameValueAt_trans dvd_mulVec_sub)
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace ratMatrixToComplex coprimeLevelSet inSomeLocalChart IsFixedByInertia)
open PureShimura2.Top.KernelBound (cancel_left_of_injective ker_ratCast_eq_bot injective_realCast_of_ker realCast_intToRat eq_map_of_mem_iff)

variable {N M p : ℕ} {D D' : Datum2} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {V : ValuationSubring ℂ} {x : T.X}
theorem algebraic_mem_and_galois_rigid {ζ : ℂ} (h : IsAlgebraic ℚ ζ) :
    HasBoundedProjectiveCoords fun _ v => ζ ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, v.V.valuation (σ ζ - ζ) < 1 → σ ζ = ζ := by
  obtain ⟨f, hAtZero3, e⟩ := id h
  refine valData_and (valData_mem h) (valData_mono_imp (valData_forall fun a : f.rootSet ℂ => valData_mem ((IsAlgebraic.sub ⟨f, Polynomial.mem_rootSet.1 a.2⟩ h).inv))
    fun p v _ k σ l => ((AsympMonotone.T.valuation_lt_one_iff5 v.V).1 l).elim sub_eq_zero.1 fun n => (n (k ⟨σ ζ, Polynomial.mem_rootSet.2 ⟨hAtZero3, ?_⟩⟩)).elim)
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ f).trans (by rw [e, map_zero])
theorem expTower (hTowerInput3 : ExistsJointDomainModels) (C : D.ThetaFamilyData) : ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D) (m : T.termModel), Is o 1 C 3 m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := hTowerInput3 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ =>
    ⟨Q.exists_height_of_iso h h (one_mul _) (one_mul _), three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem isAlgebraic_ev_of_inputs {k : TriBits} (r : m.CoordinatesIn k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic (AsympMonotone.T.isIntegral_of_valuation fun O h => m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) O
    (m.aLeM (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      (AsympMonotone.T.mem_valuation_subring_of_integral3 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.isIntegral_over_A_top f))
theorem exists_coord_valuation_eq_one (h : m.CoordinateFamily V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.mapSub.1.ne (by simpa using m.mapSub.2 _ k))
  have le := fun i => (V.valuation_le_one_iff _).2 (h.1 i)
  simp only [termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow] at u
  rw [← Finset.mul_prod_erase _ _ r] at u
  exact ⟨i, (pow_eq_one_iff.1 (eq_one_of_one_le_mul_left (pow_le_one' (le i) _)
    (Finset.prod_le_one' fun j _ => pow_le_one' (le j) _) u.ge)).resolve_right (Finsupp.mem_support_iff.1 r)⟩
theorem pr_smul3 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
section
variable (is : Is o 1 C 3 m) (h : m.CoordinateFamily V x)
include is h
theorem exists_lift_with_coords_in_subfield : ∃ x', m.CoordinateFamily V x' ∧ o.pr x' = o.pr x ∧ ∀ S : Subfield ℂ,
    (∀ i j, C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S) → ∀ i, T.ev x' (m.z i) ∈ S := by
  obtain ⟨i, u⟩ := exists_coord_valuation_eq_one h
  have n : T.ev x (m.z i) ≠ 0 := fun z => by simp [z] at u
  have u' : V.valuation ((Units.mk0 _ n)⁻¹ : ℂˣ).1 = 1 := by simp [u]
  refine ⟨(Units.mk0 _ n)⁻¹ • x, ⟨fun l => (m.hOneLeZ2 l _ x).symm.subst (motive := (· ∈ V))
    (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u'.le) 1) (h.1 l)), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.monomial_homogeneous c _ x)).trans
      (by rw [map_mul, map_pow, u', one_pow, one_mul, k.2])⟩⟩, pr_smul3 _ _, fun S r l => ?_⟩
  obtain ⟨_, ε, hVertical, -⟩ := is.hVertical
  obtain ⟨s, hVertical⟩ := hVertical x
  rw [show T.ev _ (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) from (m.hOneLeZ2 l _ x).trans (by simp [div_eq_inv_mul]), hVertical, hVertical,
    mul_div_mul_left _ _ fun z => by simp [hVertical, z] at u, ← Finset.prod_div_distrib, rational_action_one]
  exact prod_mem fun _ _ => r _ _
theorem theta_ratio_mem_of_coords_mem (S : Subfield ℂ) (r : ∀ i, T.ev x (m.z i) ∈ S) (i j) : C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S := by
  obtain ⟨l, u⟩ := exists_coord_valuation_eq_one h
  obtain ⟨_, ε, hVertical, -⟩ := is.hVertical
  obtain ⟨s, hVertical⟩ := hVertical x
  by_cases z : C.θ 3 (o.pr x) j = 0
  · simp [z]
  have := div_mem (r (ε.symm (Fin.cons i fun _ => j))) (r (ε.symm fun _ => j))
  rw [hVertical, hVertical, mul_div_mul_left _ _ fun z => by simp [hVertical, z] at u, rational_action_one] at this
  simpa [Fin.prod_univ_succ, pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ z)] using this
end

theorem triv (overflow_le_bucket_capacity : F.SpecialLieStructure) (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) (pc : LinearGroup.hasSizeBound) (sp : LinearGroup.BoundedSymplecticDiagonalization) {α z} (l : Top.HasCompatibleGaloisLift D D' α z) : ∃ d, 0 < d ∧
    ∀ (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) σ y u u' M, C.GaloisCompatibleData σ y y u → C'.GaloisCompatibleData σ (realMatrix α *ᵥ y + z) (realMatrix α *ᵥ y + z) u' → 0 < M →
      sameValueAt (M * d) (u' (M * d)) 1 → sameValueAt M (u M) 1 := by
  obtain ⟨⟨U, hU, ce, invLambdaPow⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := (α.mulVecLin ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e =>
    Subtype.ext (Submodule.disjoint_def.1 hU.disjoint _ x.2 ((ce _).2 (l.ker _ e))))
  obtain ⟨d, B, -, d0, hB, -⟩ := exists_common_denominator_matrix (LinearMap.toMatrix' (U.subtype ∘ₗ g)) 0
  have q : ∀ a A, matrixCentralizer a ∈ U → matrixCentralizer A = α *ᵥ matrixCentralizer a → B *ᵥ A = (d : ℤ) • a := fun a A u e => intCastVec_injective (by
    rw [int_cast_mulVec_rat, hB, smul_mulVec, e, castVec_zsmul, LinearMap.toMatrix'_mulVec]
    exact congrArg _ (congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, u⟩)))
  choose x x1 w hWidthBound e using fun i => Submodule.mem_sup.1 (hU.sup_eq_top.ge (Submodule.mem_top (x := matrixCentralizer (Pi.single i 1))))
  choose n a A n0 a1 a2 using fun i => LinearGroup.exists_common_denominator_vec (x i) (α *ᵥ x i)
  have n1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => n0 i
  refine ⟨d * ∏ i, n i, mul_pos d0 n1, fun C C' σ y u u' M m m' M0 c => ?_⟩
  have hPos13 := mul_pos M0 (mul_pos d0 n1)
  refine sameValueAt_trans (action_entry_compatible m M _ hPos13 (Dvd.intro _ rfl)) fun i j => ?_
  have hMemU : matrixCentralizer (a j) ∈ U := a1 j ▸ U.smul_mem _ (x1 j)
  have hCentralizerMul : matrixCentralizer (A j) = α *ᵥ matrixCentralizer (a j) := by rw [a1, a2, mulVec_smul]
  obtain ⟨b, A', hScaledLe, hTagCapacity, hFirstIndexCard, hConstructionCost⟩ := mul_eq_smul_one_of_reverse overflow_le_bucket_capacity height_bound_of_offdiag (pc D D' C C') (poly_indep_of_linear_indep l (invLambdaPow y (C.wf _ _ _ _ m).1).1) m m' hPos13 hMemU hCentralizerMul
  have hTestMem := (((C.wf _ _ _ _ m).2.2.2.2 _ hPos13 ((n j : ℤ) • Pi.single j 1 - a j)).2 ((ce _).1 (by
    rw [show matrixCentralizer (_ - a j) = matrixCentralizer _ - matrixCentralizer (a j) from funext fun _ => Int.cast_sub _ _, castVec_zsmul, a1, ← e, Int.cast_natCast, ← smul_sub,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (hWidthBound j))) i)
  have hDvdMulVec : ((M * (d * ∏ i, n i) : ℕ) : ℤ) ∣ (B *ᵥ (A j - A')) i := dvd_mulVec_apply B (fun s => by
    simpa using dvd_sub (hConstructionCost s) (dvd_mulVec_sub c (A j) s)) i
  rw [mulVec_sub, q _ _ hMemU hCentralizerMul, q _ _ hScaledLe hTagCapacity] at hDvdMulVec
  have hDvdProd := (Int.natCast_dvd_natCast.2 (mul_dvd_mul_left M (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (Finset.mem_univ j))))).trans
    (dvd_sub ((dvd_add hTestMem (hFirstIndexCard i)).mul_left d) hDvdMulVec)
  refine Int.dvd_of_mul_dvd_mul_right (a := (d * n j : ℕ)) (Nat.cast_ne_zero.2 (mul_pos d0 (n0 j)).ne') ?_
  convert hDvdProd using 1
  · push_cast; ring
  · simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, col_apply,
      one_apply, Pi.single_apply]
    push_cast; ring

theorem formallyUnramified_finiteType_of_generators : FinalSchemeStatementAssembly := by
  classical
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ overflow_le_bucket_capacity height_bound_of_offdiag hTowerInput3 hAux hIterContraction hAdjoint3 hEq hModelPeriods lm un S al D D' α z c 𝔱 l b
  obtain ⟨d, d0, hTriv⟩ := triv overflow_le_bucket_capacity height_bound_of_offdiag pc sp l
  obtain ⟨T, o, m, is⟩ := expTower hTowerInput3 (S.C D')
  obtain ⟨T₁, o₁, m₁, hIs⟩ := expTower hTowerInput3 (S.C D)
  obtain ⟨T', m', e, L, can, pl, -⟩ := lm D' _ 3 T o m three_pos dvd_rfl is D _ 3 T₁ o₁ m₁ three_pos dvd_rfl hIs α z l
  have z0 := ((S.C D).base 3 three_pos dvd_rfl).2
  have hOneLeZ2 := ((S.C D').base 3 three_pos dvd_rfl).2
  obtain ⟨N₀, hPos13, h⟩ := valData_mono_imp (R' := fun p v => ∀ M ∈ coprimeLevelSet D'.n p, IsFixedByInertia v (S.C D) M 0) (valData_and (valData_and (valData_and (algebraic_mem_and_galois_rigid z0) (algebraic_mem_and_galois_rigid hOneLeZ2))
    (valData_and (hModelPeriods D' _ 3 T o m three_pos dvd_rfl is).2 (hModelPeriods D _ 3 T₁ o₁ m₁ three_pos dvd_rfl hIs).2)) (valData_and (valData_and
      (valData_and (valData_of_large_primes (hAux T' m' can)) (valData_of_large_primes (hIterContraction T T' m m' L).1)) (valData_of_large_primes (hAdjoint3 T' m' (Finset.univ.image₂ (fun a i => L.lam a (m.z i)) .univ))))
        (valData_and (un S al D' c 𝔱 b).1 (valData_of_large_primes (large_primes_valid_act D'.n d0)))))
    fun p v hp ⟨⟨⟨hAtZero3, f1⟩, g, g₁⟩, ⟨⟨G', sl⟩, hAdjoint3⟩, un, ad⟩ M hM k σ y u hMemRoots hRecursiveStep hIsSetImage mk => by
      refine ⟨?_, fun x r _ i => ⟨_, (hMax2 v.V).optionIdx (fun i j => ?_) r i, ((congrArg (· * _) (pow_zero _)).trans (one_mul _)).symm⟩⟩
      swap
      · rw [ratMatrixCast_sub, ratCast_intCast_eq_complex, rat_cast_single_one]; exact sub_mem (intCast_mem _ _) (one_entry_mem _ i j)
      obtain ⟨x, rfl⟩ := o₁.im.1.ge ((S.C D).wf _ _ _ _ mk).1
      obtain ⟨t, pt⟩ := (g₁.2.1 x).1 hIsSetImage
      obtain ⟨x', hX, q, r⟩ := exists_lift_with_coords_in_subfield hIs pt
      rw [pr_smul3] at q r
      obtain ⟨w, rfl⟩ := e.x.surjective x'
      have ev : ∀ i, T'.ev w (m'.z i) = T₁.ev (e.x w) (m₁.z (e.κ i)) := fun i => by rw [e.hFinMod.1, (e.act w).2.2]
      have hEqApp := ((hEq T₁ T' m₁ m' e v.V p g₁.1 G').1 w).2 hX
      have rk : m'.CoordinatesIn k w := fun i => ev i ▸ r k.toSubfield hMemRoots _
      have fx := hAdjoint3 w k σ hEqApp rk hRecursiveStep fun i => ev i ▸ r (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) (theta_quotient_eq_of_compatible three_pos dvd_rfl
        (hAtZero3.2 σ (hRecursiveStep _ hAtZero3.1 (z0.tower_top k))) mk ((S.C D).wf _ _ _ _ mk).2.2.1) _
      obtain ⟨a, s, s1, s2⟩ := sl.2 w hEqApp
      have hEvEq : ∀ i, T.ev (s • L.l w) (m.z i) = T'.ev w (L.lam a (m.z i)) := fun i =>
        (m.hOneLeZ2 i s _).trans (by rw [(L.ev.2 a 1 _ (m.hOneLeZ2 i)).2, s1])
      have hProjEq : o.pr (s • L.l w) = realMatrix α *ᵥ o₁.pr x + z := by rw [pr_smul3, pl, q]
      obtain ⟨u', mk', -⟩ := exists_values_of_fixed_ratios three_pos dvd_rfl (f1.2 σ (hRecursiveStep _ f1.1 (hOneLeZ2.tower_top k))) (o.im.1.le ⟨_, rfl⟩)
        (theta_ratio_mem_of_coords_mem is s2 (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) fun i =>
          hEvEq i ▸ fx _ (Finset.mem_image₂_of_mem (Finset.mem_univ a) (Finset.mem_univ i)))
      exact hTriv _ _ σ _ u u' M mk (hProjEq ▸ mk') hM.1 (un _ (bounded_mul6 hM ad) ((algebraicClosure k ℂ).restrictScalars ℚ) σ _ u'
        (theta_ratio_mem_of_coords_mem is s2 (algebraicClosure k ℂ).toSubfield fun i => hEvEq i ▸ mem_algebraicClosure_iff.2 (isAlgebraic_ev_of_inputs rk _))
        (fun x r a => hRecursiveStep x r ((show IsAlgebraic (algebraicClosure k ℂ) x from a).restrictScalars k)) ((g.2.1 _).2 ⟨1, by rwa [one_smul]⟩) mk').1
  exact ⟨N₀, hPos13, fun p hp n v => h p hp n v.V v.lt v.lt⟩

end PureShimura2.Lattice3.GeneralPos
