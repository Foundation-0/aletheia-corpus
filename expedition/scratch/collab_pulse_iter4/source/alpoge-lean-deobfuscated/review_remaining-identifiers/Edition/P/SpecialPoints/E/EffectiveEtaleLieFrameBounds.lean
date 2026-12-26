/- Reading edition
Bounds normalized frame equations, their derivatives and valuation ring solutions, then
combines these estimates to obtain effective étale lifts and Frobenius fixed lifts.
-/

import P.SpecialPoints.E.EtaleRingsOfNormalizedLieFrames
import P.SpecialPoints.S.ScaledIntegralPolynomialRepresentations
import P.SpecialPoints.S.SpecializationGraphsAndRootLifting

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.C.BoxRow
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 K K.P AlgebraicHeight
open normProduct (GradedPairingData)
open Ideal.Quotient (mk)
attribute [local irreducible] scale2
variable {c : Sc} {s : GradedPairingData} {σ τ B U U' : Type} [Fintype σ] [Fintype τ] [CommRing B] [CommRing U] [CommRing U'] {R m : ℕ} {ρ : σ → B}
  {P : isChartPlace B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {υ : τ → U} {φ : B →+* U} {J : Fin s.N → Fin s.N × Fin s.N}
  {S : Finset (SquareMatrix s.N ℚ)}

variable (P φ) in
def framePolynomialDiscrepancy (y : FrameVariable s → U) (z : Fin s.N → U) (Q : MvPolynomial (Fin s.N) ℤ) : U := eval z (hbStep (Int.castRingHom U) (hgZero2 y) Q - map φ (P.τ Q))
theorem map_frame_polynomial_discrepancy (ψ : U →+* U') (y z Q) : ψ (framePolynomialDiscrepancy P φ y z Q) = framePolynomialDiscrepancy P (ψ.comp φ) (ψ ∘ y) (ψ ∘ z) Q := by
  rw [framePolynomialDiscrepancy, map_eval, map_sub, substitute_map, MvPolynomial.map_map]; rfl
theorem frame_discrepancy_eq_eval_sub_sum (y z Q) : framePolynomialDiscrepancy P φ y z Q = aeval (hgZero2 y *ᵥ z) Q - ∑ e ∈ (P.τ Q).support, φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i := by
  rw [framePolynomialDiscrepancy, map_sub, eval_map, eval₂_eq' φ, hbStep, eval₂_comp_left, aeval_def]
  congr 2
  · exact RingHom.ext_int _ _
  · ext i; simp [mulVec, dotProduct]
theorem frame_matrix_entry (y : FrameVariable s → U) (i j) : hgZero2 y i j = y (some (i, j)) := rfl
theorem is_unit_of_prime_not_dvd {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (v : V.valuation p < 1) {M : ℤ} (h : ¬(p : ℤ) ∣ M) : IsUnit (M : V) := by
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).map (Int.castRingHom V)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u =>
    v.ne (by simpa using (V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right u)))
section
variable [r : levelPowerOperator c R 0] (scaleChain : Small2 s.L R)
include r scaleChain
theorem lie_dimension_bound : levelPowerOperator c s.N 0 := ⟨scaleChain.1.trans r.le⟩
theorem hPolar2 (i j k) : levelPowerOperator c (s.L.c i j k).natAbs 0 := ⟨(Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (scaleChain.2 i j k))).trans r.le⟩
variable [levelPowerOperator c (Fintype.card τ) 8] [levelPowerOperator c m 0]
theorem frame_determinant_bounds {g : SquareMatrix s.N U} (h : ∀ i j, logT c υ (g i j) 9) :
    (∀ i j, logT c υ (normalizationMatrix J g i j) 15) ∧ logT c υ (PureShimura2.killingMatrix2 s.L U).det 20 ∧ logT c υ (frameDeterminantProduct m J g) 25 := by
  have := lie_dimension_bound (c := c) scaleChain
  have := hPolar2 (c := c) scaleChain
  have a (i j : Fin s.N) : logT c υ (normalizationMatrix J g i j) 15 := by rw [normalizationMatrix, of_apply]; exact .of_dist_le2 15
  have b (i j : Fin s.N) : logT c υ (PureShimura2.killingMatrix2 s.L U i j) 15 := by
    rw [show PureShimura2.killingMatrix2 s.L U i j = ∑ p : Fin s.N × Fin s.N, (s.L.c i p.1 p.2 : U) * s.L.c j p.2 p.1 by
      simp [PureShimura2.killingMatrix2, trace, mul_apply, Fintype.sum_prod_type]]
    exact .of_dist_le2 15
  exact ⟨a, .of_dist_le2 20, by rw [frameDeterminantProduct]; exact .of_dist_le2 25⟩
variable (pd : boundedChartPresentation R ρ P 𝒬) (hρ : ∀ i, logT c υ (φ (ρ i)) 8) {n z : Fin s.N → U} {y : FrameVariable s → U} (hy : ∀ j, logT c υ (y j) 8)
include pd hρ
omit scaleChain in
theorem representation_bounds_under_map {a : B} (h : SubmoduleReindexing R ρ a) : logT c ρ a 8 ∧ logT c υ (φ a) 9 := by
  obtain ⟨f, p, rfl⟩ := h
  have := logT.budget (c := c) (υ := ρ) (j := 8) (n := ⟨pd.1.1.trans (le_affineLineGrading_of_le c R 8)⟩) p
  exact ⟨this, this.ev φ hρ⟩
include hy
theorem frame_equation_bound (hn : ∀ b, logT c υ (n b) 9) (i) : logT c υ (frameEquations P m J φ n y i) 30 := by
  have := lie_dimension_bound (c := c) scaleChain
  have := hPolar2 (c := c) scaleChain
  have := (frame_determinant_bounds (m := m) (J := J) (g := hgZero2 y) scaleChain fun i j => (hy _).up).2.2
  have (i : Fin s.N) := (representation_bounds_under_map pd hρ (pd.2.2.1 i).1).2
  have (i j k : Fin s.N) := (representation_bounds_under_map pd hρ ((pd.2.2.1 i).2 j k)).2
  rcases i with _ | b | ⟨_ | i, p⟩
  · rw [frameEquations]; exact .of_dist_le2 30
  · rw [frameEquations]; exact .of_dist_le2 30
  all_goals
    simp only [frameEquations, Matrix.sub_apply, mul_apply, hgZero2, of_apply, isChartPlace.ad, continuous_ad, PureShimura2.ad, intervalGrading, diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Function.comp]
    exact .of_dist_le2 30
theorem frame_polynomial_discrepancy_bound (hz : ∀ b, logT c υ (z b) 8) {Q} (q : Q ∈ 𝒬) (h : SizeAtMost2 R Q) : logT c υ (framePolynomialDiscrepancy P φ y z Q) 30 := by
  have := lie_dimension_bound (c := c) scaleChain
  have : logT c υ (aeval (hgZero2 y *ᵥ z) Q) 13 := logT.ev (.id U) (n := ⟨le_affineLineGrading_of_le c _ 12⟩) (.budget (n := ⟨le_affineLineGrading_of_le c _ 12⟩) h) fun t => by
    simp only [RingHom.id_apply, mulVec, dotProduct, hgZero2, of_apply]; exact .of_dist_le2 12
  have d := (pd.2.2.2 Q q).1.trans r.le
  have : levelPowerOperator c (P.τ Q).support.card 1 := ⟨(support_card_and_exponent_bounds (le_affineLineGrading_of_le c _ 0) d).trans (c.intStep 0 1)⟩
  have := logT.sum2 (c := c) (υ := υ) (t := (P.τ Q).support) (f := fun e => φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i) fun e u => by
    have := (representation_bounds_under_map pd hρ ((pd.2.2.2 Q q).2 e)).2
    have (i : Fin s.N) : levelPowerOperator c (e i) 0 := ⟨(monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ i).trans d)⟩
    exact .of_dist_le2 20
  rw [frame_discrepancy_eq_eval_sub_sum]
  exact .of_dist_le2 30
theorem frame_solution_derivative_bounds (h : frameEquations P m J φ n y = 0) {d : Derivation ℤ U U} (z : ∀ b, d (n b) = 0) {b a} (hd : ∀ j, d (φ (P.t j)) = if b = j then 1 else 0)
    (cn : natSmulCancels P φ (hgZero2 y) d a) : (∀ i, logT c υ (d (φ (ρ i))) 9) ∧ (∀ i, logT c υ (a i) 30) ∧ ∀ j, logT c υ (d (y j)) 50 := by
  have := lie_dimension_bound (c := c) scaleChain
  have := hPolar2 (c := c) scaleChain
  have hg (i j : Fin s.N) : logT c υ (hgZero2 y i j) 9 := (hy _).up
  obtain ⟨_, _, -⟩ := frame_determinant_bounds (m := m) (J := J) scaleChain hg
  have (i : Fin s.N) := (representation_bounds_under_map pd hρ (pd.2.2.1 i).1).2
  have (i j : Fin s.N) := (representation_bounds_under_map pd hρ (((pd.2.1 b).2.2 i).2 j)).2
  have e1 : P.localPairing φ d = (P.Γ b).map φ := by simp [isChartPlace.localPairing, hd]
  have d1 (i : σ) : logT c υ (d (φ (ρ i))) 9 := by
    rw [show d (φ (ρ i)) = φ (P.d b (ρ i)) by simp [cn.1 (ρ i), hd]]
    exact (representation_bounds_under_map pd hρ ((pd.2.1 b).2.1 i)).2
  have (i : Fin s.N) := logT.apply_derivation φ (n := ⟨le_affineLineGrading_of_le c _ 9⟩) (representation_bounds_under_map pd hρ (pd.2.2.1 i).1).1.up (fun t => (hρ t).up) d d1
  have u : y none * frameDeterminantProduct m J (hgZero2 y) = 1 := sub_eq_zero.1 (congrFun h none)
  have d2 (i : Fin s.N) : logT c υ (a i) 30 := by
    have e : a = (y none * (m * (2 * (PureShimura2.killingMatrix2 s.L U).det) * (hgZero2 y).det)) • (normalizationMatrix J (hgZero2 y)).adjugate *ᵥ normalizationMatrix J (hgZero2 y) *ᵥ a := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, mul_assoc, mul_assoc _ (hgZero2 y).det, ← frameDeterminantProduct, u, one_smul]
    rw [e, normalization_matrix_derivation (signMatrix h) z cn, e1]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_apply, Matrix.map_apply, Pi.sub_apply, Function.comp, frame_matrix_entry]
    exact .of_dist_le2 30
  have d3 (p : Fin s.N × Fin s.N) : logT c υ (d (y (some p))) 40 := by
    rw [show d (y (some p)) = (PureShimura2.ad s.L U a * hgZero2 y) p.1 p.2 - (hgZero2 y * P.localPairing φ d) p.1 p.2 from
      congrFun₂ (eq_sub_of_add_eq cn.2) p.1 p.2, e1, ad_mul_entry]
    simp only [mul_apply, Matrix.map_apply]
    exact .of_dist_le2 40
  refine ⟨d1, d2, Option.forall.2 ⟨?_, fun p => (d3 p).up⟩⟩
  have : levelPowerOperator c (Fintype.card (Fin s.N × Fin s.N)) 8 := ⟨le_affineLineGrading_of_le c _ 8⟩
  have : logT c υ (d (frameDeterminantProduct m J (hgZero2 y))) 44 := logT.apply_derivation (x := fun p => y (some p)) (.id U) (n := ⟨le_affineLineGrading_of_le c _ 40⟩)
    (frame_determinant_bounds (g := hgZero2 y) scaleChain fun i j => (logT.coord3 (υ := fun p => y (some p)) (i, j)).up).2.2.up (fun t => (hy _).up) d d3
  rw [d.leibniz_of_mul_eq_one u, smul_eq_mul]
  exact .of_dist_le2 50
end
theorem frame_solution_ring_bound {N : ℕ} (g : ScaleAtLeast65536 N) (l : R ≤ N) (scaleChain : Small2 s.L R) (pd : boundedChartPresentation R ρ P 𝒬) (ε : τ ≃ σ ⊕ FrameVariable s) {n : Fin s.N → ℕ} (hn : ∀ b, n b ≤ N) :
    BoundedGeneratingFamily (A 50 N) (Sum.elim (hShiftIndep3 P N J (.id B) (Nat.cast ∘ n) ∘ ρ) (frameCoordinate P N J (.id B) (Nat.cast ∘ n)) ∘ ε) := by
  classical
  have : levelPowerOperator (hcLe3 g) R 0 := ⟨l⟩
  have := lie_dimension_bound (c := hcLe3 g) scaleChain
  have : levelPowerOperator (hcLe3 g) (Fintype.card σ) 0 := ⟨pd.1.1.trans l⟩
  have : levelPowerOperator (hcLe3 g) (Fintype.card τ) 8 := ⟨(Fintype.card_congr ε).trans_le (le_affineLineGrading_of_le _ _ 8)⟩
  have (b : Fin s.N) : levelPowerOperator (hcLe3 g) (n b) 0 := ⟨hn b⟩
  have v (t) : logT (hcLe3 g) (Sum.elim (C ∘ ρ) X ∘ ε : _ → MvPolynomial (FrameVariable s) B) (Sum.elim (C ∘ ρ) X t) 8 := ε.apply_symm_apply t ▸ .coord3 _
  choose f f1 f2 using fun i => (frame_equation_bound (m := N) (J := J) (φ := C.comp (.id B)) (n := C ∘ Nat.cast ∘ n) (y := X) scaleChain pd
    (fun i => v (.inl i)) (fun j => v (.inr j)) (fun b => by simp only [Function.comp, map_natCast]; exact .of_dist_le2 9) i).toC
  refine ⟨le_affineLineGrading_of_le (hcLe3 g) _ 50, eq_top_iff.2 fun a _ => ?_, ?_⟩
  · rw [ε.surjective.range_comp]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C a =>
      change hShiftIndep3 P N J (.id B) (Nat.cast ∘ n) a ∈ _
      refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (pd.1.2.1.ge (Subring.mem_top a)))
      exact Set.range_subset_iff.2 fun i => Subring.subset_closure ⟨.inl i, rfl⟩
    | add p q u w => exact add_mem (u trivial) (w trivial)
    | mul_X p j u => exact mul_mem (u trivial) (Subring.subset_closure ⟨.inr j, rfl⟩)
  obtain ⟨Z, hDataZ⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have hZeroLocusBound : coeffBound2 (A 50 N) fun ξ : τ → ℂ => Z (ξ ∘ ε.symm ∘ .inl) ∧ ∀ i, eval ξ (f i) = 0 := by
    have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 g) (hDataZ ▸ pd.1.2.2 : coeffBound2 R Z)).comp
    have := fun i => Place2.eval_poly (s := hcLe3 g) (f1 i)
    exact predicate_bound_of_prod_unit (hcLe3 g) 50
  subst hDataZ
  convert hZeroLocusBound using 2 with ξ
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.comp (hShiftIndep3 ..), funext fun i => by simp⟩, fun i => Eq.trans ?_ ((f2 i (x.comp (mk _))).symm.trans
      ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))).trans (map_zero x)))⟩
    exact congrArg (eval · (f i)) (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)
  · rintro ⟨⟨x, e⟩, h⟩
    have w : Sum.elim (x ∘ ρ) (ξ ∘ ε.symm ∘ .inr) ∘ ε = ξ := funext fun t => by
      rw [← e, ← Sum.comp_elim, ← Sum.comp_elim, Sum.elim_inl_inr]; simp
    generalize ξ ∘ ε.symm ∘ .inr = y at w
    have a : (eval₂Hom x y).comp C = x := RingHom.ext (eval₂Hom_C x y)
    have b : eval₂Hom x y ∘ X = y := funext (eval₂Hom_X' x y)
    obtain ⟨θ, rfl, rfl⟩ := univ2 (P := P) (m := N) (J := J) (φ := .id B) (n := Nat.cast ∘ n) (y := y) x (funext fun i => by
      have := (map_frame_equations _ i).symm.trans (f2 i (eval₂Hom x y))
      rwa [← RingHom.comp_assoc, ← Function.comp_assoc, ← Function.comp_assoc _ _ ε, Sum.comp_elim, ← Function.comp_assoc _ _ ρ,
        ← RingHom.coe_comp, a, b, w, h] at this)
    exact ⟨θ, w.symm.trans (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)⟩
variable (g : ScaleAtLeast65536 R) (scaleChain : Small2 s.L R) (hQ : ∀ Q ∈ 𝒬, SizeAtMost2 R Q)
include g scaleChain hQ
theorem nz (h : ∀ δ ∈ S, ∀ i j, flagWeightsSatisfy R (δ i j)) {p : ℕ} (l : A 4 R < p) (k : Type) [Field k] [CharP k p] : PreservesNonzeroCoefficientNumerators 𝒬 S k := fun δ d Q q e u => by
  have := lie_dimension_bound (c := hcLe3 g) scaleChain
  have a : productCoeff ((hcLe3 g).affineLineGrading 2) (map (Int.castRingHom ℚ) Q) := permutation_expansion_mono ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hQ Q q).1,
    fun m => by rw [coeff_map]; exact of_int_cast_abs_le ((hQ Q q).2 m) (eq_zero_of_zsmul_eq_zero g)⟩ (le_affineLineGrading_of_le _ R 2)
  have b := FieldClosureComparison.productCoeff_sub (permutation_expansion_mono (boundedPoly_bind (f := δ.map C *ᵥ X) (le_affineLineGrading_of_le _ _ 2) (le_affineLineGrading_of_le _ _ 2) (eq_zero_of_zsmul_eq_zero ((hcLe3 g).exists_model_with_given_periods 2)) (fun t => permutation_expansion_mono (poly_bound_sum_monomials (le_affineLineGrading_of_le _ _ 1)
    fun j _ => permutation_expansion_mono (boundedPoly_mul (le_affineLineGrading_of_le (hcLe3 g) _ 0) (boundedPoly_C (h δ d t j)) (poly_bound_X (eq_zero_of_zsmul_eq_zero g) j) (eq_zero_of_zsmul_eq_zero g)) ((hcLe3 g).intStep 0 8)) ((hcLe3 g).intStep 1 4)) a)
    ((hcLe3 g).intStep 2 28)) (permutation_expansion_mono a (hcLe3 g).up) (eq_zero_of_zsmul_eq_zero ((hcLe3 g).exists_model_with_given_periods 3))
  rw [show bind₁ _ _ = _ from (substitute_eq_linearSubstitution δ Q).symm] at b
  have := ((everyAtom.algebraic_height_properties _ _ (height_bound_map (Rat.castHom ℂ) ((permutation_expansion_mono b ((hcLe3 g).intStep 3 8)).2 e))).2.2.2.2.2.2 _ rfl).2
  exact Rat.num_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff k p _).1 u) (this.trans_lt (Int.ofNat_lt.2 l)))
variable (pd : boundedChartPresentation R ρ P 𝒬)
include pd
theorem exists_bounded_frame_formula : ∃ Φ : (Fin s.N → Fin s.N × Fin s.N) → ((σ → ℂ) × (Fin s.N → ℂ)) × (FrameVariable s → ℂ) → Prop, (∀ J, coeffBound2 (A 50 R) (Φ J)) ∧
    ∀ J ε n y, MatchedBasic P J 𝒬 ε n y ↔ Φ J ((ε ∘ ρ, n), y) := by
  classical
  have := lie_dimension_bound (c := hcLe3 g) scaleChain
  have : levelPowerOperator (hcLe3 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have : levelPowerOperator (hcLe3 g) (Fintype.card (σ ⊕ Fin s.N ⊕ FrameVariable s ⊕ Fin s.N)) 8 := ⟨le_affineLineGrading_of_le _ _ 8⟩
  have v := logT.coord3 (c := hcLe3 g) (υ := (Sum.elim (C ∘ ρ) X : _ → MvPolynomial (Fin s.N ⊕ FrameVariable s ⊕ Fin s.N) B))
  choose f f1 f2 using fun J i => (frame_equation_bound (m := 1) (J := J) (φ := C) (n := X ∘ .inl) (y := X ∘ .inr ∘ .inl) scaleChain pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => (v (.inr _)).up) i).toC
  choose e e1 e2 using fun Q : 𝒬 => (frame_polynomial_discrepancy_bound (φ := C) (z := X ∘ .inr ∘ .inr) (y := X ∘ .inr ∘ .inl) scaleChain pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => v (.inr _)) Q.2 (hQ _ Q.2)).toC
  refine ⟨fun J p => ∀ z, (∀ i, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (f J i) = 0) ∧
    ∀ Q, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (e Q) = 0, fun J => ?_, fun J ε n y => ?_⟩
  · have := everyAtom.complex_equivalence_extension.hcLe3 g
    have := fun i => Place2.eval_poly (s := hcLe3 g) (f1 J i)
    have := fun Q => Place2.eval_poly (s := hcLe3 g) (e1 Q)
    exact predicate_bound_at_level (hcLe3 g) 50
  have a (w : Fin s.N ⊕ FrameVariable s ⊕ Fin s.N → ℂ) : (eval₂Hom ε w).comp C = ε ∧ eval₂Hom ε w ∘ X = w ∧
      Sum.elim (ε ∘ ρ) w = eval₂Hom ε w ∘ Sum.elim (C ∘ ρ) X :=
    ⟨RingHom.ext (eval₂Hom_C ε w), funext (eval₂Hom_X' ε w), funext fun t => by cases t <;> simp⟩
  simp only [(a _).2.2, ← f2, ← e2, map_frame_equations, map_frame_polynomial_discrepancy, ← Function.comp_assoc, (a _).1, (a _).2.1]
  exact ⟨fun h z => ⟨congrFun h.1, fun Q => (congrArg (eval z) (sub_eq_zero.2 (h.2.2 Q Q.2))).trans (map_zero _)⟩,
    fun h => ⟨funext (h 0).1, (signMatrix (funext (h 0).1)).1, fun Q q => sub_eq_zero.1 (MvPolynomial.funext fun z =>
      ((h z).2 ⟨Q, q⟩).trans (map_zero _).symm)⟩⟩
variable (defectIdeal : LatticeIndexBound) [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B] (hy : PointCountHypotheses P 𝒬 S)
include defectIdeal hy
theorem bounded_valuation_frame_solutions : Ab (A 91 R) fun _ V => ∀ x : B →+* V, ∃ J, ∃ n : Fin s.N → ℕ, (∀ t, n t ≤ A 64 R) ∧ ∃ y, (∀ j, y j ∈ V) ∧
    MatchedBasic P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨Φ, f1, f2⟩ := exists_bounded_frame_formula g scaleChain hQ pd
  have := lie_dimension_bound (c := hcLe3 g) scaleChain
  have : levelPowerOperator (hcLe3 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have f1 J := IsBoundedDefinable.of_dist_le2 (s := hcLe3 g) (R := (hcLe3 g).affineLineGrading 50) (f1 J)
  obtain ⟨M, M0, h⟩ := embedInterval hy (G := {n | ∀ t, n t ≤ A 64 R}) fun ε => by
    obtain ⟨J, b, hBCond, h⟩ := exists_witness_decomposition hy ε
    have := everyAtom.complex_equivalence_extension.hcLe3 g
    have := (f1 J).comp
    simp only [f2] at h ⊢
    exact ⟨J, exists_bounded_coeffs_det_ne_zero defectIdeal ((hcLe3 g).exists_model_with_given_periods 60) (le_affineLineGrading_of_le _ _ 60) (le_affineLineGrading_of_le _ _ 60) (S := fun p => ∃ y, Φ J (p, y)) (predicate_bound_at_level (hcLe3 g) 60) hBCond h⟩
  obtain ⟨Z, hDataZ⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have hWitnessBound : valuedInvariant (A 90 R) fun V (_ : Unit) => ∀ ξ, Z ξ → (∀ i, ξ i ∈ V) → ∃ J, ∃ n : Fin s.N → Fin ((hcLe3 g).affineLineGrading 64 + 1), ∃ y, (∀ j, y j ∈ V) ∧
      Φ J ((ξ, fun t => (n t).1), y) := by
    have := everyAtom.valuation_equivalence_extension.hcLe3 g
    have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 g) (hDataZ ▸ pd.1.2.2 : coeffBound2 R Z)).intCast_mulVec_eq.comp
    have := fun J => (f1 J).intCast_mulVec_eq.comp
    exact coordWeight (hcLe3 g) 90
  subst hDataZ
  intro p hp l V v x
  obtain ⟨J, n, y, u, w⟩ := everyAtom.equivariant_exponent_bounds _ _ ((hcLe3 g).exists_model_with_given_periods 90) hWitnessBound (fun b => by
    obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (b + M.natAbs + 1)
    have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    obtain ⟨V, v⟩ := Z.EqualityExpansion.exists_valuationSubring_of_prime (Int.castRingHom ℂ).injective_int (Ideal.span {(p : ℤ)})
    have v : V.valuation p < 1 := by simpa using (v p).2.2 (Ideal.mem_span_singleton_self _)
    refine ⟨p, hp, by omega, V, v, ?_⟩
    rintro _ ⟨x, rfl⟩ u
    obtain ⟨J, n, hn, y, u, w⟩ := h V (x.codRestrict V fun a => (Subring.closure_le (t := V.toSubring.comap x)).2
      (Set.range_subset_iff.2 u) (pd.1.2.1.ge trivial)) (is_unit_of_prime_not_dvd hp v fun d => by
        have := Nat.le_of_dvd (Int.natAbs_pos.2 M0) (Int.natCast_dvd.1 d); omega)
    exact ⟨J, fun t => ⟨n t, Nat.lt_succ_of_le (hn t)⟩, y, u, (f2 ..).1 w⟩) p hp (((hcLe3 g).up (j := 91)).trans_lt l) V v _ ⟨V.subtype.comp x, rfl⟩ fun i => (x _).2
  exact ⟨J, fun t => n t, fun t => Nat.le_of_lt_succ (n t).2, y, u, (f2 ..).2 w⟩
theorem exists_etale_extension_bounded_generators (hDomainAuto : Siegel2.F.domainAutomorphismProperties) (expDot : extendLie.IsEtaleCoordinates (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t)) {N p : ℕ} (hPos13 : 0 < N)
    (d : (A 91 R).factorial ∣ N) (hp : p.Prime) (u : ¬p ∣ N) (𝔪 : Ideal B) [𝔪.IsPrime] (h : (p : B) ∈ 𝔪) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : SquareMatrix s.N U) (n : ℕ) (υ : Fin n → U) (q : Ideal U), UniformResiduesBelowDepth s U ∧
      IsUnit (N : U) ∧ ι.Etale ∧ EquivariantBasisChanges P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ BoundedGeneratingFamily (A 70 N) υ ∧ (∀ i, SubmoduleReindexing (A 70 N) υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → natSmulCancels P ι g d a → (∀ i, SubmoduleReindexing (A 70 N) υ (d (υ i))) ∧ ∀ i, SubmoduleReindexing (A 70 N) υ (a i) := by
  obtain ⟨t, ht⟩ := (hDomainAuto Siegel2.F.AlgNumbers ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 s.m
  obtain ⟨ε, i⟩ := copyIndex expDot R.factorial_ne_zero (ht.restrictScalars (RingHom.injective_int _))
  obtain ⟨V, v⟩ := Z.EqualityExpansion.exists_valuationSubring_of_prime i 𝔪
  have vp : V.valuation p < 1 := map_natCast ε p ▸ (v p).2.2 h
  have l := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hPos13 d)
  have l' := (le_ack_iterate2 91 R).trans l
  have g' : ScaleAtLeast65536 N := g.trans l'
  obtain ⟨J, n, hn, y, hYMemV, y2⟩ := bounded_valuation_frame_solutions g scaleChain hQ pd defectIdeal hy p hp (lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)) V vp
    (ε.codRestrict V fun a => (v a).1)
  obtain ⟨e, η, e1, e2, hEtaCond, hEtaSpec⟩ := comp (m := N) hy expDot ((Nat.factorial_dvd_factorial (le_ack_iterate2 91 R)).trans d) _
    (Int.cast_natCast (R := V) N ▸ is_unit_of_prime_not_dvd hp vp (mt Int.natCast_dvd_natCast.1 u)) hYMemV y2
  let κ := (Fintype.equivFin (σ ⊕ FrameVariable s)).symm
  have hBoxOrth := presentation_bound_localize_idempotent defectIdeal ((hcLe3 g').exists_model_with_given_periods 50) (frame_solution_ring_bound (J := J) g' l' scaleChain pd κ fun b => (hn b).trans (((hcLe3 g).up (j := 91)).trans l)) e1
  have q := map_frame_solution (universal_frame_equations P N J (.id B) (Nat.cast ∘ n)) (algebraMap _ (Localization.Away e))
  have w := units_of_frame_determinant_product (signMatrix q).2.2
  have : levelPowerOperator (hcLe3 g') R 0 := ⟨l'⟩
  have := lie_dimension_bound (c := hcLe3 g') scaleChain
  have : levelPowerOperator (hcLe3 g') (Fintype.card σ) 0 := ⟨pd.1.1.trans l'⟩
  have : levelPowerOperator (hcLe3 g') (Fintype.card (Fin (Fintype.card (σ ⊕ FrameVariable s)))) 8 := ⟨le_affineLineGrading_of_le _ _ 8⟩
  have a (t) : logT (hcLe3 g') (algebraMap _ (Localization.Away e) ∘ Sum.elim (hShiftIndep3 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (frameCoordinate P N J (.id B) (Nat.cast ∘ n)) ∘ κ) (algebraMap _ _ (Sum.elim (hShiftIndep3 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (frameCoordinate P N J (.id B) (Nat.cast ∘ n)) t)) 8 := κ.apply_symm_apply t ▸ .coord3 _
  refine ⟨_, _, e2, _, _, _, _, (IsLocalRing.maximalIdeal V).comap η, w.2.1, w.1, extendLie.R.etale_comp2 (frame_structure_map_etale _ _ _ _ hy.ok)
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway e)), hEtaSpec, inferInstance, ?_, hBoxOrth, fun i => ((a (.inl i)).up (j := 69)).toSubmodule2,
    fun b d z o cn => ?_⟩
  · rw [Ideal.comap_comap, hEtaCond]
    exact Ideal.ext fun b => (V.valuation_lt_one_iff _).trans (v b).2
  obtain ⟨d1, d2, d3⟩ := frame_solution_derivative_bounds scaleChain pd (fun i => a (.inl i)) (fun j => a (.inr j)) q (fun b => by simp) o cn
  refine ⟨fun i => logT.toSubmodule2 (c := hcLe3 g') (j := 69) ?_, fun i => ((d2 i).up (j := 69)).toSubmodule2⟩
  obtain ⟨i | j, rfl⟩ := κ.symm.surjective i <;> simp only [Function.comp_apply (g := κ), Function.comp_apply (x := κ.symm _), κ.apply_symm_apply]
  exacts [(d1 i).up, (d3 j).up]
omit g scaleChain hQ pd hy in
theorem effective_etale_lifting_of_growth (hDomainAuto : Siegel2.F.domainAutomorphismProperties) {F : ℕ → ℕ} (inducedMap : MonotoneWithAckermannLowerBound F) : effectiveEtaleChartLifting (hxPolar F) := fun R σ B _ _ _ _ ρ g hBoxOrth s l H μ 𝒬 P sh ok pd ex expDot N hPos13 d => by
  classical
  have : Algebra.FiniteType ℤ B := ⟨⟨Finset.univ.image ρ, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_int, hBoxOrth.2.1]; rfl⟩⟩
  obtain ⟨S, s1, s2⟩ := sh.out
  have hy : PointCountHypotheses P 𝒬 S := ⟨ok, Ne.isUnit fun o => sh.standard_statement.2.1.killingMatrix2 ((map_eq_zero (Rat.castHom ℂ)).1
    ((map_det_killing_matrix _ _).trans (sh.standard_statement.1 ▸ o))), ex,
    fun ε g gi => exists_rational_defect_complex_points P H 𝒬 sh.standard_statement.1 sh.inv S s2 ε g gi (ex ε)⟩
  have d := (Nat.factorial_dvd_factorial (aLeM inducedMap (j := 91) (n := 99) (by omega) R)).trans d
  have c := @exists_etale_extension_bounded_generators _ _ _ _ _ _ _ _ _ _ g sh.sz.1 sh.sz.2.2.2.2 pd defectIdeal _ _ _ hy hDomainAuto expDot N
  refine ⟨fun p e hp u he k _ _ _ x hx => ?_, fun 𝔪 h u => ?_⟩
  · have := RingHom.ker_isPrime x
    obtain ⟨U, _, _, ι, G, -, -, q, un, -, hQCond, i, hICond, hISpec, -⟩ := c hPos13 d hp u (RingHom.ker x)
      ((map_natCast x p).trans (CharP.cast_eq_zero k p))
    obtain ⟨y, rfl, -⟩ := extendLie.R.exists_lift_with_ker_of_etale hQCond x hICond hISpec
    have l : A 91 R < p := lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)
    exact exists_frobenius_fixed_etale_lift hy hp he hx (invariantFrame_map i y) ⟨map_ofNat y 2 ▸ un.1.map y, map_det_killing_matrix s.L y ▸ un.2.map y⟩
      (nz g sh.sz.1 sh.sz.2.2.2.2 s1 (((hcLe3 g).up (i := 4) (j := 91)).trans_lt l) k)
      (sh.standard_statement.1 ▸ sh.lang p e k hp ((le_ack_iterate2 91 R).trans_lt l) he)
  let := Ideal.Quotient.field 𝔪
  obtain ⟨p, _⟩ := CharP.exists (B ⧸ 𝔪)
  obtain hp | rfl := CharP.char_is_prime_or_zero (B ⧸ 𝔪) p
  · have o : (p : B) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans (CharP.cast_eq_zero _ p))
    obtain ⟨U, _, _, ι, G, n, υ, q, -, a1, a2, a3, hConstructionCond, hConstructionRel, hConstructionBound, a7, hConstructionSpec⟩ := c hPos13 d hp
      (fun v => u (𝔪.mem_of_dvd (Nat.cast_dvd_cast v) o)) 𝔪 o
    have l := aLeM inducedMap (j := 70) (n := 99) (by omega) N
    have z {a : U} (h : SubmoduleReindexing (A 70 N) υ a) : SubmoduleReindexing (hxPolar F N) υ a := h.imp fun _ h =>
      ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Int.ofNat_le.2 l)⟩, h.2⟩
    exact ⟨U, _, ‹_›, ι, G, n, υ, q, a1, a2, a3, hConstructionCond, hConstructionRel, ⟨hConstructionBound.1.trans l, hConstructionBound.2.1, predicate_bound_mono hConstructionBound.2.2 l⟩, fun i => z (a7 i),
      fun b d a o cn => (hConstructionSpec b d a o cn).imp (fun h i => z (h i)) fun h i => z (h i)⟩
  · have := CharP.charP_to_charZero (B ⧸ 𝔪)
    have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P h => by
      rcases eq_or_ne P ⊥ with rfl | o
      · refine eq_bot_iff.2 fun x u => ?_
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 u x)
        exact show x = 0 by nlinarith [this.resolve_right (by nlinarith)]
      · have := h.isMaximal o
        exact Ideal.jacobson_eq_self_of_isMaximal
    have := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ 𝔪)
    exact absurd (isField_of_isIntegral_of_isField (algebraMap ℤ (B ⧸ 𝔪)).injective_int (Field.toIsField _)) Int.not_isField

end PureShimuraBounds2.C.BoxRow
