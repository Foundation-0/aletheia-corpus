/- Reading edition
Bounds algebraic conjugates and denominators, defines rational fixed spaces of isogenies,
and uses nonvanishing characteristic polynomial coefficients to find small integral
vectors attached to isolated fixed points with polynomial height bounds.
-/

import Mathlib
import P.PureShimura.A.ArithmeticPointBoundInputs
import P.PureShimura.S.SpecialPointsInProductDomains
import P.PureShimura.B.BasisSelectionForReductionBound
import P.PureShimura.R.RealLieAlgebraCharpolyEngel

set_option autoImplicit false

namespace PureShimura2.GeometricPointStabilizers
open Matrix
variable (S : Scheme2)

theorem algebraic_conj_bounded {α : ℂ} (h : IsAlgebraic ℚ α) : ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ α‖ ≤ C := by
  have hp : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
  obtain ⟨C, hC⟩ := ((Polynomial.rootSet_finite (minpoly ℚ α) ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨C, fun σ => hC ⟨σ α, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  have e := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at e
  exact e

theorem exists_denominator_integral4 {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have h' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have key : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • z) := by
    first
    | exact h'.exists_integral_multiple
    | exact IsAlgebraic.exists_integral_multiple h'
    | (obtain ⟨d, hd, hi⟩ := h'.exists_integral_multiple; exact ⟨d, hd, hi⟩)
    | (obtain ⟨x, d, hd, hx⟩ := hZsmul h'; exact ⟨d, hd, by rw [zsmul_eq_mul, mul_comm]; exact hx ▸ x.2⟩)
  obtain ⟨d, hd, hi⟩ := key
  exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩

theorem exists_bounded_special_point (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness) (D : Datum2) :
    ∃ (y : Vec2 D.n ℝ) (k : IntermediateField ℚ ℂ) (η : ℝ), (S.C D).Support2 k y ∧ (S.C D).HasIntegralHeightBound k y η := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have adm : D.IsAdmissibleExtension ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, PureShimura2.L.mem_realSpan_top⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (frameworkInput D).2.2 ⊤ D.y₀ adm⟩
  have cm : D.IsSpecialPoint y := hy.2
  have alg : ∀ i j, IsAlgebraic ℚ ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := fun i j =>
    mem_algebraicClosure_iff.1 (PureShimura2.LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs (S.C D) (by norm_num) (dvd_refl 3) cm i j)
  have isAlgebraic_int_image_of_algebraic : IsAlgebraic ℚ ((S.C D).ζ 3) := ((S.C D).base 3 (by norm_num) (dvd_refl 3)).2
  set T : Set ℂ := insert ((S.C D).ζ 3)
    (Set.range fun p : Fin ((S.C D).r 3) × Fin ((S.C D).r 3) => (S.C D).θ 3 y p.1 / (S.C D).θ 3 y p.2) with hStepAux3
  have hT : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact isAlgebraic_int_image_of_algebraic.isIntegral
    · exact (alg p.1 p.2).isIntegral
  haveI : Finite T := ((Set.finite_range _).insert _).to_subtype
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin hT
  have mem : ∀ i j, (S.C D).θ 3 y i / (S.C D).θ 3 y j ∈ IntermediateField.adjoin ℚ T := fun i j =>
    IntermediateField.subset_adjoin ℚ T (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have hBounds2 : (S.C D).Support2 (IntermediateField.adjoin ℚ T) y :=
    ⟨cm.1, fd, IntermediateField.subset_adjoin ℚ T (Set.mem_insert _ _), mem⟩
  refine ⟨y, IntermediateField.adjoin ℚ T, ?_⟩
  by_cases h0 : ∀ i, (S.C D).θ 3 y i = 0
  · refine ⟨0, hBounds2, le_refl _, 1, one_ne_zero, fun i => ?_⟩
    simp only [h0 i, mul_zero, map_zero, norm_zero, Real.exp_zero]
    exact ⟨zero_mem _, isIntegral_zero, fun _ => zero_le_one⟩
  push_neg at h0
  obtain ⟨j, hj⟩ := h0
  choose d hd hi using fun i => exists_denominator_integral4 (alg i j)
  set d0 : ℤ := ∏ i, d i with hdNonneg
  have hDZeroNe : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have hScaledThetaRatioIntegral : ∀ i, IsIntegral ℤ ((d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j)) := by
    intro i
    have e : (d0 : ℂ) = ((∏ i' ∈ Finset.univ.erase i, d i' : ℤ) : ℂ) * (d i : ℂ) := by
      rw [← Int.cast_mul, hdNonneg, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [e, mul_assoc]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i' ∈ Finset.univ.erase i, d i')).mul (hi i)
  choose C hC using fun i => algebraic_conj_bounded ((hScaledThetaRatioIntegral i).tower_top (A := ℚ)).isAlgebraic
  refine ⟨Real.log (1 + ∑ i, |C i|), hBounds2, Real.log_nonneg (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)]),
    (d0 : ℂ) / (S.C D).θ 3 y j, div_ne_zero (Int.cast_ne_zero.2 hDZeroNe) hj, fun i => ?_⟩
  have e : (d0 : ℂ) / (S.C D).θ 3 y j * (S.C D).θ 3 y i = (d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := by ring
  rw [e]
  refine ⟨(IntermediateField.adjoin ℚ T).mul_mem (intCast_mem _ _) (mem i j), hScaledThetaRatioIntegral i, fun σ => ?_⟩
  rw [Real.exp_log (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)])]
  have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  linarith [hC i σ]

def IsolatedFixedPointHeightBound : Prop := ∀ D : Datum2, SubdataAndModularForms.hasBoundedRepresentationData D → ∃ b : ℕ, ∀ (x : Vec2 D.n ℝ) (δ : SquareMatrix D.n ℚ) (N : ℕ), D.Hom D δ → Transfer4.Lower2 N δ →
  x ∈ D.X → (∀ y ∈ D.X, W.reindexRat δ y = y ↔ y = x) →
    ∃ t : Vec2 D.n ℤ, E.RationalSlTwoFrame D ⊤ t x ∧ |t ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ)

theorem lieCenter_bot_eq_top (D : Datum2) : D.lieCenter ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun hz => ?_
  rw [(Submodule.mem_bot ℚ).1 hz]
  simp [LinearMap.mem_ker, ad]

theorem special_points_of_inputs (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness) (fix_advice : IsolatedFixedPointHeightBound) : LinearDescentAssembly S := by
  intro combined_witness_bounds D cr
  obtain ⟨c, hc⟩ := combined_witness_bounds D cr
  obtain ⟨b, hb⟩ := fix_advice D cr
  obtain ⟨y, k, η, hBounds2, hh⟩ := exists_bounded_special_point S idealUnit frameworkInput inertia_of_inputs D
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    ⟨⌈(Module.finrank ℚ k : ℝ) + η + 3⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨(m + b) * c, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) hBounds2 hh ⟨PrimeFiltrationFamily.bot_compatible hBounds2.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [matrixCentralizer]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [lieCenter_bot_eq_top]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [lieCenter_bot_eq_top]; exact PureShimura2.L.mem_realSpan_top⟩ (by rw [lieCenter_bot_eq_top]; exact hp) ht
  obtain ⟨k', -, hfin, hFieldBound, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have hFinrankSumLePow : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hFinrankSumLePow c
  refine ⟨k', hFieldBound, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX

section fix_advice
variable {D : Datum2}

def fixedSpace (δ : SquareMatrix D.n ℚ) : RationalSubspace D.n := LinearMap.ker (δ - 1).mulVecLin

theorem mem_fixedSpace_iff2 {δ : SquareMatrix D.n ℚ} {v : Vec2 D.n ℚ} : v ∈ fixedSpace δ ↔ δ *ᵥ v = v := by
  simp [fixedSpace, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem mem_real_fixedSpace_iff {δ : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} : y ∈ project2 (fixedSpace δ) ↔ W.reindexRat δ y = y := by
  constructor
  · intro h
    have hle : project2 (fixedSpace δ) ≤ LinearMap.eqLocus (Transfer4.realMatrix δ).mulVecLin LinearMap.id := PureShimura2.L.realSpan_le_iff.2 fun v hWitness => by
      show Transfer4.realMatrix δ *ᵥ countable_algebraicClosure_rat v = countable_algebraicClosure_rat v
      have e : Transfer4.realMatrix δ *ᵥ countable_algebraicClosure_rat v = countable_algebraicClosure_rat (δ *ᵥ v) := by
        funext i
        simp [Transfer4.realMatrix, countable_algebraicClosure_rat, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [e, mem_fixedSpace_iff2.1 hWitness]
    exact hle h
  · intro h
    refine PureShimura2.L.mem_real_span_iff_rho_add_central.2 fun φ => mem_fixedSpace_iff2.2 ?_
    rw [← PureShimura2.L.functional_comp_realMatrix_mulVec]
    exact congrArg (φ ∘ ·) h

theorem castIntVec_zero : countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 := funext fun i => by simp [countable_algebraicClosure_rat]

theorem fullSpace_of_charpoly_nonvanishing (δ : SquareMatrix D.n ℚ) (x : Vec2 D.n ℝ) (hxp : x ∈ periodPoints2 D.L) (hxV : x ∈ project2 (fixedSpace δ)) (j₀ : ℕ)
    (hPrevVanish : ∀ j < j₀, ∀ a ∈ fixedSpace δ, MvPolynomial.eval a (charpolyCoeffPoly D.L j) = 0) (t : Vec2 D.n ℤ)
    (htV : E.RationalSlTwoFrame D (fixedSpace δ) t x) (hP : MvPolynomial.eval (matrixCentralizer t) (charpolyCoeffPoly D.L j₀) ≠ 0) : E.RationalSlTwoFrame D ⊤ t x := by
  refine ⟨Submodule.mem_top, fun a _ ha => ?_⟩
  have hAdMulVecZero : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := htV.2 _ htV.1 (PureShimura2.L.ad_mulVec_self _)
  have htx : ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t)) *ᵥ x = 0 := by rw [PureShimura2.L.ad_mul_vec_antisymm, hAdMulVecZero, neg_zero]
  have hCentralizerMem : countable_algebraicClosure_rat (matrixCentralizer t) ∈ project2 (fixedSpace δ) := PureShimura2.PrimeFiltrationFamily.mem_real_span_iff_rho_add_central htV.1
  have hCharpolyCoeffCast : ∀ j : ℕ, (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t))).charpoly.coeff j = ((ad D.L ℚ (matrixCentralizer t)).charpoly.coeff j : ℝ) := by
    intro j
    have e : ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t)) = (ad D.L ℚ (matrixCentralizer t)).map (Rat.castHom ℝ) :=
      (ad_map6 D.L (Rat.castHom ℝ) (matrixCentralizer t)).symm
    rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hP' : (ad D.L ℚ (matrixCentralizer t)).charpoly.coeff j₀ ≠ 0 := by
    rw [← aeval_charpolyCoeffPoly]
    first
    | exact hP
    | simpa [MvPolynomial.coe_aeval_eq_eval] using hP
    | simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval] using hP
  have hTrailingDegreeLe : ∀ a b : ℝ, (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t))).charpoly.natTrailingDegree ≤
      (ad D.L ℝ (a • countable_algebraicClosure_rat (matrixCentralizer t) + b • x)).charpoly.natTrailingDegree := by
    intro a b
    have h1 : (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer t))).charpoly.natTrailingDegree ≤ j₀ := by
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [hCharpolyCoeffCast]
      exact_mod_cast hP'
    refine h1.trans (Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun j hj => ?_)
    rw [← aeval_charpolyCoeffPoly]
    exact aeval_eq_zero_on_real_span _ _ (fun a' ha' => hPrevVanish j hj a' ha') _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hCentralizerMem) (Submodule.smul_mem _ _ hxV))
  refine ad_mulVec_zero_of_regular D.L (countable_algebraicClosure_rat (matrixCentralizer t)) x htx hxp.1 hTrailingDegreeLe (countable_algebraicClosure_rat a) ?_
  rw [PureShimura2.L.ad_mul_vec_antisymm, PureShimura2.PrimeFiltrationFamily.ad_rat_cast_real, ← PureShimura2.PrimeFiltrationFamily.rat_cast_mulVec_real, ha, castIntVec_zero, neg_zero]

noncomputable def charpolyDegreeSum (D : Datum2) : ℕ := ∑ j ∈ Finset.range (D.n + 1), (charpolyCoeffPoly D.L j).totalDegree

theorem eval_top_charpoly_coeff_ne_zero (D : Datum2) (a : Vec2 D.n ℚ) : MvPolynomial.eval a (charpolyCoeffPoly D.L D.n) ≠ 0 := by
  rw [show MvPolynomial.eval a (charpolyCoeffPoly D.L D.n) = MvPolynomial.aeval a (charpolyCoeffPoly D.L D.n) by
    first
    | rfl
    | simp [MvPolynomial.coe_aeval_eq_eval]]
  rw [aeval_charpolyCoeffPoly]
  have hm := Matrix.charpoly_monic (ad D.L ℚ a)
  have hd : (ad D.L ℚ a).charpoly.natDegree = D.n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 := hm.coeff_natDegree
  rw [hd] at h1
  rw [h1]
  exact one_ne_zero

theorem exists_small_full_vector (D : Datum2) : ∃ c : ℕ, ∀ (x : Vec2 D.n ℝ) (δ : SquareMatrix D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.reindexRat δ y = y ↔ y = x) → LinearGroup.SpannedByBounded (fixedSpace δ) B →
      ∃ t : Vec2 D.n ℤ, E.RationalSlTwoFrame D ⊤ t x ∧ ∀ i, |t i| ≤ (B + charpolyDegreeSum D + 2) ^ c := by
  classical
  obtain ⟨c, hc⟩ := PureShimura2.GeometricPointStabilizers.bigN.main3 D
  refine ⟨c, fun x δ B hδ hx hfix hBSpec => ?_⟩
  have hxV : x ∈ project2 (fixedSpace δ) := mem_real_fixedSpace_iff.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ fixedSpace δ, MvPolynomial.eval a (charpolyCoeffPoly D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, eval_top_charpoly_coeff_ne_zero D 0⟩
  have hMinSpec := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, eval_top_charpoly_coeff_ne_zero D 0⟩
  have hPrevVanish : ∀ j < Nat.find ex, ∀ a ∈ fixedSpace δ, MvPolynomial.eval a (charpolyCoeffPoly D.L j) = 0 := by
    intro j hj a ha
    by_contra hNonzero
    exact Nat.find_min ex hj ⟨a, ha, hNonzero⟩
  have hsub : D.Sub (fixedSpace δ) := fun u hu u' hu' => mem_fixedSpace_iff2.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, mem_fixedSpace_iff2.1 hu, mem_fixedSpace_iff2.1 hu'])
  have hIdealProp : D.TorsionMatrixCompatibility (fixedSpace δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ project2 (fixedSpace δ), ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u ∈ project2 (fixedSpace δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hWitness, rfl⟩ := hy
        rw [PureShimura2.PrimeFiltrationFamily.ad_rat_cast_real, ← PureShimura2.PrimeFiltrationFamily.rat_cast_mulVec_real]
        exact PureShimura2.PrimeFiltrationFamily.mem_real_span_iff_rho_add_central (hsub v hWitness u hu)
      | zero => simp [PureShimura2.L.ad_zero]
      | add y z _ _ hy hz =>
        rw [PureShimura2.L.ad_add, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [PureShimura2.L.ad_smul, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (charpolyCoeffPoly D.L (Nat.find ex)).totalDegree ≤ charpolyDegreeSum D :=
    Finset.single_le_sum (f := fun j => (charpolyCoeffPoly D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', hTSpec, hXAux, hWitnessBound⟩ := hc (fixedSpace δ) x B (charpolyDegreeSum D) _ hIdealProp hBSpec hκ hMinSpec
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (mem_real_fixedSpace_iff.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, fullSpace_of_charpoly_nonvanishing δ x' (connectedComponentIn_subset _ _ hx) hxV _ hPrevVanish t hTSpec hXAux, hWitnessBound⟩
end fix_advice

end PureShimura2.GeometricPointStabilizers
