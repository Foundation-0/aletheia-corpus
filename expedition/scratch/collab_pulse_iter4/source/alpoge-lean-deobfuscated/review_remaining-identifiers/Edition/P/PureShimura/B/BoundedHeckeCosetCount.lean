/- Reading edition
Proves integrality of transformed vectors when a determinant is a unit, bounds the degree
and height of the lattice determinant expression, and assembles a quantitative Hecke coset
count bound.
-/

import P.SpecialPoints.C.CongruenceOrbitSpansAndProjectors
import P.PureShimura.L.LatticeDeterminantIntegrality

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L PureShimuraBounds2.M.CongruenceOrbitProjectors
open PureShimuraBounds2 (flagWeightsSatisfy MonotoneWithAckermannLowerBound hxPolar)
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)
variable {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {p d d' R j : ℕ} {v : Place2 p} {g a : SquareMatrix D.n ℚ} {F : ℕ → ℕ}

theorem combined_reduction_quantitative (progression2 : PureShimuraBounds2.M.BoundedWeightEigenbasis F) (h : PureShimuraBounds2.M.AdmissibleData3 D c 𝔱 R) : ∃ (E E' : SquareMatrix D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ (∀ i j, flagWeightsSatisfy (F R) (E i j)) ∧
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ iSmulAd D.L (permutationTags c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : Place2 p) δ, IsPrimrecBoundedIndex v c 𝔱 δ → ∃ l : _ → ℂ, ratMatrixToComplex δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨e, al, k⟩ := progression2 D c 𝔱 R h
  have b := h.2.1
  clear h
  let E : SquareMatrix D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : SquareMatrix D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ iSmulAd D.L (permutationTags c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • permutationTags c) (Submodule.smul_mem _ _ (mem_rationalSpan_iff_forall_functional.2 fun φ =>
      mem_real_span_iff_rho_add_central.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [ad_smul, ← iSmulAd] at h
    have u := congrArg (· *ᵥ e i) (finalCost b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w hWidthBound periodVector3 using wt
  refine ⟨E, _, w, i, fun i j => al j i, hWidthBound, dg _ _ periodVector3, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  choose l h' using fun i => (k i).2 _ (homogeneous_rep_of_height h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (ratMatrixToComplex δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (complexify_action_mulVec δ _).symm.trans (congrArg permutationTags ((realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [ad_smul]; exact periodVector3 i) (h' i)⟩
theorem vector_integral_of_det_unit (ch : N.BoundedFrobeniusPrime) (m : c ∈ D.X) (hp : p.Prime) (hj : IsBoundedIsogeny D D d' a) (h : IsBoundedIsogeny D D d g) (r : MultiIndex2 (IsRootOfBoundedPoly v) (D.pm c))
    (i : relationArity (IsRootOfBoundedPoly v) (Complex.I • permutationTags c)) (hZero5 : MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex a)) (hFlatRep : MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex g⁻¹))
    (o : v.V.valuation (D.pm c * ratMatrixToComplex g⁻¹ * ratMatrixToComplex a * D.pm c + (1 - D.pm c) * ratMatrixToComplex g⁻¹ * ratMatrixToComplex a * (1 - D.pm c)).det = 1) :
    relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c (a⁻¹ * g)) := by
  obtain ⟨b, -, e, -⟩ := interp ch m (isogeny_trans (admissible_inv hj) h)
  rw [Matrix.mul_inv_rev, inv_inv_of_height hj, rat_cast_int_matrix_mulVec, ← mul_assoc] at e
  exact solve hp ((r.mul hFlatRep).mul hZero5) (((MultiIndex2.one2.sub2 r).mul hFlatRep).mul hZero5) r i b e o.not_lt
open MvPolynomial in
theorem lattice_expression_degree_le {k : ℕ} (t : ℂ) (q a : SquareMatrix D.n ℂ) (Ξ : Matrix (Fin D.n) (Fin k) ℂ) :
    (LatticeExpression D.L (C t) (q.map C) (a.map C) (Ξ.map C *ᵥ X) : MvPolynomial (Fin k) ℂ).totalDegree ≤ 2 * D.n := by
  have u : SymplecticGrowth 1 (ad D.L _ (-(Ξ.map C *ᵥ X : _ → MvPolynomial (Fin k) ℂ))) := ad_linear_polynomial_bound fun i => neg_mem
    (show ∑ l, C (Ξ i l) * X l ∈ _ from sum_mem fun l _ => by rw [C_mul']; exact Submodule.smul_mem _ _ (bracket_mem l))
  have z := fun q : SquareMatrix D.n ℂ => SymplecticGrowth.c (ι := Fin k) (k := 0) q
  have := ((((z q).mul ((SymplecticGrowth.one2.add u.up).add ((u.mul u).scaleChain t))).mul (z a)).mul (z q)).add
    (((SymplecticGrowth.one2.sub2 (z q)).mul (z a)).mul (SymplecticGrowth.one2.sub2 (z q))).up
  rw [← pow_two] at this
  simpa only [LatticeExpression, zero_add, add_zero, Fintype.card_fin] using totalDegree_le_of_mem_pow this.det
def SizeAtMost2 (F : ℕ → ℕ) (R j : ℕ) {l m : Type} (M : Matrix l m ℂ) : Prop := ∀ a b, flagWeightsSatisfy (F^[j] R) (M a b)
section
variable (inducedMap : MonotoneWithAckermannLowerBound F) (B : PureShimuraBounds2.ScaleAtLeast65536 R) {l m n : Type} {M M' : Matrix l m ℂ}
include inducedMap
theorem ground_iterate_mono_count {j' : ℕ} (h : j ≤ j' := by omega) : F^[j] R ≤ F^[j'] R := Function.monotone_iterate_of_id_le inducedMap.le_apply_self h R
theorem SizeAtMost2.up (h : SizeAtMost2 F R j M) {j' : ℕ} (e : j ≤ j' := by omega) : SizeAtMost2 F R j' M := fun a b => (h a b).up (ground_iterate_mono_count inducedMap e)
include B
theorem exists_model_with_given_periods (j : ℕ) : 65536 ≤ F^[j] R := le_trans B (ground_iterate_mono_count (j := 0) inducedMap)
theorem SizeAtMost2.add (h : SizeAtMost2 F R j M) (k : SizeAtMost2 F R j M') : SizeAtMost2 F R (j + 1) (M + M') := fun a b =>
  (PureShimuraBounds2.M.hDecodeBound (exists_model_with_given_periods inducedMap B j) (h a b) (k a b)).up (inducedMap.iter_le_of_le_nine.trans_eq (Function.iterate_succ_apply' F j R).symm)
theorem SizeAtMost2.sub2 (h : SizeAtMost2 F R j M) (k : SizeAtMost2 F R j M') : SizeAtMost2 F R (j + 1) (M - M') := fun a b =>
  (inducedMap.bounded_sub3 (h a b) (k a b) (exists_model_with_given_periods inducedMap B j)).up (Function.iterate_succ_apply' F j R).ge
variable [Fintype m] [DecidableEq m] (cd : Fintype.card m ≤ R)
omit [Fintype m] in
theorem SizeAtMost2.one2 : SizeAtMost2 F R j (1 : Matrix m m ℂ) := fun a b => by
  rw [one_apply]; split_ifs
  exacts [by simpa using PureShimuraBounds2.M.int_of_abs_le_one (K := ℂ) (exists_model_with_given_periods inducedMap B j) (c := 1) le_rfl, by simpa using PureShimuraBounds2.M.int_of_abs_le_one (K := ℂ) (exists_model_with_given_periods inducedMap B j) (c := 0) zero_le_one]
include cd
theorem SizeAtMost2.mul {N : Matrix m n ℂ} (h : SizeAtMost2 F R j M) (k : SizeAtMost2 F R j N) : SizeAtMost2 F R (j + 1) (M * N) := fun a b =>
  (inducedMap.bounded_matrix_mul h k (cd.trans (ground_iterate_mono_count (j := 0) inducedMap)) (exists_model_with_given_periods inducedMap B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem SizeAtMost2.inv2 {E E' : Matrix m m ℂ} (h : SizeAtMost2 F R j E) (e : E' * E = 1) : SizeAtMost2 F R (j + 1) E' := fun a b =>
  (inducedMap.bounded_inverse_entries h e (cd.trans (ground_iterate_mono_count (j := 0) inducedMap)) (exists_model_with_given_periods inducedMap B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem SizeAtMost2.det {E : Matrix m m ℂ} (h : SizeAtMost2 F R j E) : flagWeightsSatisfy (F^[j + 1] R) E.det :=
  (inducedMap.bounded_det2 h (cd.trans (ground_iterate_mono_count (j := 0) inducedMap)) (exists_model_with_given_periods inducedMap B j)).up (Function.iterate_succ_apply' F j R).ge
end
theorem lattice_expression_bounded (inducedMap : MonotoneWithAckermannLowerBound F) (B : PureShimuraBounds2.ScaleAtLeast65536 R) (n : D.n ≤ R) {q a : SquareMatrix D.n ℂ} (h : SizeAtMost2 F R 3 q) (k : SizeAtMost2 F R 2 a) (t : ℂ) :
    flagWeightsSatisfy (F^[8] R) (LatticeExpression D.L t q a 0) := by
  have cd : Fintype.card (Fin D.n) ≤ R := by simpa using n
  have r := (SizeAtMost2.one2 inducedMap B).sub2 inducedMap B h
  simpa [LatticeExpression, ad_zero] using (((((h.up inducedMap).mul inducedMap B cd (k.up inducedMap)).mul inducedMap B cd (h.up inducedMap)).add inducedMap B
    ((r.mul inducedMap B cd (k.up inducedMap)).mul inducedMap B cd (r.up inducedMap))).det inducedMap B cd :)
open MvPolynomial IsLocalRing in
theorem hecke_coset_count_bound_quant (ch : N.BoundedFrobeniusPrime) (t1 : DiagonalTorsionMultiplicative) (inducedMap : MonotoneWithAckermannLowerBound F) (tor : PureShimuraBounds2.M.ConditionalRationalTorsionBound F) (progression2 : PureShimuraBounds2.M.BoundedWeightEigenbasis F) (ce : PureShimuraBounds2.M.UnitDetCoveringMatrices F) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound F) :
    PureShimuraBounds2.M.HeckeCosetCountBound (hxPolar F) := fun D c 𝔱 M R z ⟨M0, hThreeDvdM, hM0DvdM⟩ => by
  classical
  have b := z.2.1
  have m : c ∈ D.X := b.1.1
  have hZBase := z.1.1
  have nR : D.n ≤ R := z.1.2.1.1
  have cn : Fintype.card (Fin D.n) ≤ R := by simpa using nR
  obtain ⟨E, E', w, i, hSizeBound, hWidthBound, e, hδ⟩ := combined_reduction_quantitative progression2 z
  replace hSizeBound : SizeAtMost2 F R 1 E := hSizeBound
  have hGraphMul := hSizeBound.inv2 inducedMap hZBase cn i
  obtain ⟨k, ε, hBranchLe, f⟩ := branchSelector i hWidthBound e m
  have qq : SizeAtMost2 F R 3 (D.pm c) := f ▸ SizeAtMost2.mul inducedMap hZBase (by simpa using (hBranchLe.trans ((Nat.div_le_self _ 2).trans (rank_le_width _))).trans nR)
    (fun _ _ => hSizeBound.up inducedMap (j' := 2) (by decide) _ _) fun _ _ => hGraphMul _ _
  obtain ⟨s₀, s1, s2, hS0Spec⟩ := ce D c 𝔱 R z
  let J := {x // x ∈ s₀}
  let a : J → {α // ∃ d, IsBoundedIsogeny D D d α} := fun j => ⟨j.1, (s2 _ j.2).2⟩
  have hSizeOne : ∀ j, SizeAtMost2 F R 1 (ratMatrixToComplex (a j).1) := fun j x y => PureShimuraBounds2.M.rat_cast_complex ((s2 _ j.2).1 x y)
  have hInvFamily := fun j => (hSizeOne j).inv2 inducedMap hZBase cn (inv_mul_cancel_of_height (a j).2.choose_spec)
  have hSubmatrixAlg : ∀ {S : Subring ℂ}, MultiIndex2 S E → MultiIndex2 S E' → MultiIndex2 S (E.submatrix id ε) ∧ MultiIndex2 S (E'.submatrix ε id) ∧ MultiIndex2 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ MultiIndex2.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => LatticeExpression D.L (C 2⁻¹) ((D.pm c).map C) ((ratMatrixToComplex (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = LatticeExpression D.L 2⁻¹ (D.pm c) (ratMatrixToComplex (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [map_apply3]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  refine PureShimuraBounds2.M.splitData_mono_imp (P := fun p v => ∀ j P, PureShimuraBounds2.M.ExpansionTermIndex (F^[j] R) P → j ≤ 99 → P p v)
    (fun p hp t V l l' s j P h k => PureShimuraBounds2.M.splitData_mono h (inducedMap.hMax2 j k) p hp t V l l' s) (fun p v hp U δ ty => ?_) le_rfl
  have T := U 1 _ (tor D c 𝔱 M R z M0 hM0DvdM) (by decide)
  have U' := U 1 _ (PureShimuraBounds2.M.valData_to_split hS0Spec) (by decide)
  have hDegreeLtP : M + Fintype.card J * (Finset.univ.sup fun j => (Q j).totalDegree) < p := by
    have hCore : PureShimuraBounds2.ScaleAtLeast65536 (F R) := exists_model_with_given_periods inducedMap hZBase 1
    exact U 2 _ (PureShimuraBounds2.M.splitData_mono (PureShimuraBounds2.M.splitData_gt _) ((PureShimuraBounds2.Setup6.ad hCore (PureShimuraBounds2.Setup6.standardProductBasis (hM0DvdM.trans (inducedMap.le_apply_self R))) (PureShimuraBounds2.Setup6.segmentProfile hCore (PureShimuraBounds2.Setup6.standardProductBasis (by simpa [J] using s1))
      ((Finset.sup_le fun j _ => lattice_expression_degree_le _ _ _ _).trans (PureShimuraBounds2.Setup6.segmentProfile (j := 0) hCore (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero hCore) (nR.trans (inducedMap.le_apply_self R)))))).trans inducedMap.iter_le_of_le_nine)) (by decide)
  have hRootMem : ∀ {x : ℂ}, flagWeightsSatisfy (F^[2] R) x → x ∈ IsRootOfBoundedPoly v := fun h => U 3 _ (PureShimuraBounds2.M.splitData_mono (fieldInput2.mem_reduction_domain h (exists_model_with_given_periods inducedMap hZBase 2))
    (max_le (ground_iterate_mono_count inducedMap) (Function.iterate_succ_apply' F 2 R).ge)) (by decide)
  have hClosedE : MultiIndex2 (IsRootOfBoundedPoly v) E := fun x y => hRootMem (hSizeBound.up inducedMap (by decide) x y)
  have hClosedEPrime : MultiIndex2 (IsRootOfBoundedPoly v) E' := fun x y => hRootMem (hGraphMul x y)
  have hTagRoot : relationArity (IsRootOfBoundedPoly v) (Complex.I • permutationTags c) := fun x => hRootMem ((inducedMap.bounded_mul4 (PureShimuraBounds2.K.P.height_bound_of_mul_fourth_pow_eq_one hZBase 1 (by decide) (by simp)) (complex_coordinate_bound z.2.2.1 x) hZBase).up
    (ground_iterate_mono_count (j := 1) inducedMap))
  have r2 : (2 : ℂ)⁻¹ ∈ IsRootOfBoundedPoly v := hRootMem (PureShimuraBounds2.K.P.height_bound_of_mul_fourth_pow_eq_one (exists_model_with_given_periods inducedMap hZBase 2) 16 le_rfl (by norm_num))
  have hZero5 : ∀ j, (MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex (a j).1) ∧ MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex (a j).1⁻¹)) ∧ v.V.valuation (LatticeExpression D.L 2⁻¹ (D.pm c) (ratMatrixToComplex (a j).1⁻¹) 0) = 1 := fun j =>
    ⟨⟨fun x y => hRootMem ((hSizeOne j).up inducedMap (by decide) x y), fun x y => hRootMem (hInvFamily j x y)⟩,
      U 8 _ (PureShimuraBounds2.M.splitData_valuation_eq_one (lattice_expression_bounded inducedMap hZBase nR qq (hInvFamily j) _) (interp ch m (a j).2.choose_spec).2.2.2) (by decide)⟩
  obtain ⟨hThetaBase, hThetaPair, reindex⟩ := hSubmatrixAlg hClosedE hClosedEPrime
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, hConj⟩ := conj i hWidthBound e hp (hClosedE.le lift_ring_le_valuation_subring) (hClosedEPrime.le lift_ring_le_valuation_subring) hk fl ul
  have := Nat.le_of_dvd M0 hThreeDvdM
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, admissible_one2 one_pos, admissible_one2 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 hk
    exact absoluteHeight_iff.2 ⟨hp.pos, h1, h2, h3, exists_int_matrix_eq_prime_smul hp hk c1, exists_int_matrix_eq_prime_smul hp (admissible_inv hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, eqv_of_dvd hThreeDvdM t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := tailWittPolynomial (v := v) hp
  have cm : ∀ {x}, x ∈ IsRootOfBoundedPoly v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, lift_ring_le_valuation_subring h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    lattice_expression_mem (cm r2) (fun _ _ => cm (reindex _ _)) (fun _ _ => cm ((hZero5 j).1.2 _ _)) (MultiIndex2.mul_vec_eq_of_cm_fixed_torsion (fun _ _ => cm (hThetaBase _ _)) fun x => ⟨X x, map_X ..⟩)
  have hResidueEval : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (LatticeExpression D.L 2⁻¹ (D.pm c) (ratMatrixToComplex (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, residue_eq_zero_iff10, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, hZBound, hZSpec⟩ := count2 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (hResidueEval j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (hZero5 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → SquareMatrix D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, IsBoundedIsogeny D D d (a' o)) ∧ MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex (a' o)) ∧ MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, admissible_one2 one_pos⟩, entries_mem_lift_of_coprime hp p.coprime_one_left (admissible_one2 one_pos), entries_mem_lift_of_coprime hp p.coprime_one_left (admissible_inv (admissible_one2 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, admissible_inv h⟩, (hZero5 j).1.2, (inv_inv_of_height h).symm ▸ (hZero5 j).1.1⟩
  let u := fun {ξ} (x : relationArity (IsRootOfBoundedPoly v) ξ) y => (⟨_, lift_ring_le_valuation_subring (hThetaPair.mul_vec_eq_of_cm_fixed_torsion x y)⟩ : v.V)
  let isGoodPair := fun β (z : Option J × _) => β ∈ SquareMatrix3.coprimeIntertwinedIsogenySet D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ IsBoundedIsogeny D D d η ∧ IsBoundedIsogeny D D d η' ∧ β * η = η' * δ ∧
    ∃ x : relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ SquareMatrix3.coprimeIntertwinedIsogenySet D p M δ, ∃ z ∈ Z, isGoodPair β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have hResidueZero := fun {ξ} (x : relationArity (IsRootOfBoundedPoly v) ξ) => hZSpec (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := hThetaPair.mul_vec_eq_of_cm_fixed_torsion x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff10]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (scaleChain t' v.lt)
    by_cases x : relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c (1 * η'))
    · exact ⟨_, (hResidueZero x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ : ∃ j, relationArity (IsRootOfBoundedPoly v) (residue_partition_sum_mem c ((a j).1⁻¹ * η')) := by
      obtain ⟨b, u, y⟩ := U' d η' o h'
      exact ⟨⟨b, u⟩, vector_integral_of_det_unit ch m hp (s2 b u).2.choose_spec h' reindex hTagRoot (hZero5 ⟨b, u⟩).1.1 (entries_mem_lift_of_coprime hp o (admissible_inv h')) y⟩
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (hResidueZero y).2 j ((hResidueEval j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ residue_partition_sum_mem c ((a j).1⁻¹ * η') = _ from (interp ch m (isogeny_trans r h')).1] at n
    exact (one_mul η').symm ▸ agreeOff ch m hp h' r reindex hTagRoot r2 (hZero5 j).1.2 y n
  have B : ∀ β β' z, isGoodPair β z → isGoodPair β' z → MultiIndex2 v.V.toSubring (ratMatrixToComplex (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, hRProp⟩ := ha z.1
    choose t t1 t2 using fun n => exists_p_mul_of_valuation_lt_one hp (sub_mem (hThetaPair.mul_vec_eq_of_cm_fixed_torsion x' n) (hThetaPair.mul_vec_eq_of_cm_fixed_torsion x n)) ((residue_eq_zero_iff10 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := target_matches ch m (isogeny_trans r g) (isogeny_trans r g') hk (lift_ring_le_valuation_subring r2) hConj (by
      rw [Matrix.mul_inv_rev, rat_cast_int_matrix_mulVec]; exact ((entries_mem_lift_of_coprime hp o (admissible_inv g)).mul hRProp).le lift_ring_le_valuation_subring) (rat_cast_int_matrix_mulVec .. ▸ (r1.mul (entries_mem_lift_of_coprime hp o' g')).le lift_ring_le_valuation_subring)
      (fun n => lift_ring_le_valuation_subring (x n)) (fun n => lift_ring_le_valuation_subring (x' n)) (by
        rw [neg_add_eq_sub, ← (interp ch m (isogeny_trans r g)).1, ← (interp ch m (isogeny_trans r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.mul_vec_eq_of_cm_fixed_torsion ((hThetaBase.le lift_ring_le_valuation_subring).mul_vec_eq_of_cm_fixed_torsion t1))
    have := (((entries_mem_lift_of_coprime hp o h).le lift_ring_le_valuation_subring).mul this).mul ((entries_mem_lift_of_coprime hp o' (admissible_inv h')).le lift_ring_le_valuation_subring)
    rwa [← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), admissible_inv_mul r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, admissible_mul_inv h, one_mul, mul_assoc, mul_assoc,
      admissible_mul_inv h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, isGoodPair β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (hZBound.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos hBranchLe)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, exists_mem_principalCongruence_eq_mul hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (eqv_trans r.1.2.1 (eqv_symm hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end PureShimura2.hwLe.natSmulCancels
