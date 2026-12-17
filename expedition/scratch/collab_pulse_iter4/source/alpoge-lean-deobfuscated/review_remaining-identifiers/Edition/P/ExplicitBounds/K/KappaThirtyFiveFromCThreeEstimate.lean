/- Reading edition
Uses the C3 hypothesis and a contradiction argument involving a gap in a sequence to
derive the required estimate for κ35.
-/

import P.ExplicitBounds.F.FiltrationProductAndLogarithmicBounds
import P.ExplicitBounds.V.VectorHeightAndFrameNormProperties
import P.ExplicitBounds.F.FiltrationExponentialProductFormula
import P.ExplicitBounds.E.ExplicitSubspaceConstants
section

noncomputable section

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix FiltrationPlaceBounds

theorem kappa35_estimate_of_c3_bound {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : SecondMinkowskiBound C₃) : LargeGapForcesRigidWedge (wedgeRigidityConstant
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T fI fF hF a b x lam hMinima k hk hOneLeK hGapLe
  by_contra hNonzero
  set ω := wedge2 (initialFamily x k hk.le) with hExpDef
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hLiftEq
  set I₀ := initialSubsetIndex n k hk.le with hI₀
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨hLamPos, hmono⟩ := height_and_frame_norm_properties.2.2.2.2.2.2.2 K n R L T fI fF hF a b x lam hMinima
  have hLogDiscrNonneg : 0 ≤ Real.log |(discr K : ℝ)| := (height_and_frame_norm_properties.2.2.2.2.2.2.1 K n R L T).1
  have hXIntegral : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (hMinima.2 j).1.1 i
  have hLIntegral : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have hMemIffIntegral : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have hDetNeZero : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp hMinima.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have hMulSingleEqOmega : compoundMatrix k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← wedge_initial_basis hk.le, ← (compound_matrix_action_laws K n k X X).2.2, hExpDef]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have hOmegaNeZero : ω ≠ 0 := by
    intro h
    have h2 := congrFun (eq_zero_of_compound_mulVec_eq_zero hDetNeZero (hMulSingleEqOmega.trans h)) I₀
    simp at h2
  have hOmegaMem : ω ∈ wedgeRelationSpace L ω := mem_iff_dot_product_vanishing.mpr fun J hBound => hBound
  obtain ⟨ω₁, hOmegaOneMem, hω₁⟩ : ∃ ω₁ ∈ wedgeRelationSpace L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact hNonzero (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hOmegaMem)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hOmegaNeZero
  let φ : ({g : Fin k → Fin R // selectedWedge L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => selectedWedge L g.1) (fun _ => Pi.single c₀ 1)
  have hSpanRangeNeTop : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have hOmegaTwoMem : ω₂ ∈ wedgeRelationSpace L ω := Submodule.sub_mem _ hOmegaOneMem (Submodule.smul_mem _ _ hOmegaMem)
    have hOmegaCoordNeZero : ω c₀ ≠ 0 := hc₀
    have hOmegaTwoCoordZero : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hOmegaCoordNeZero, sub_self]
    have hOmegaTwoNeZero : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have hSpanDotOmegaTwoZero : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact mem_iff_dot_product_vanishing.mp hOmegaTwoMem g hg
        · simp [φ, single_dotProduct, hOmegaTwoCoordZero]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply hOmegaTwoNeZero
    funext l
    have := hSpanDotOmegaTwoZero (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have hFormCoordsMemS : ∀ (g : Fin k → Fin R) l, selectedWedge L g l ∈ S := fun g l =>
    det_mem_subring_of_entries_mem S _ fun a b => (hMemIffIntegral _).mpr (hLIntegral _ _)
  have hPhiCoordsMemS : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact hFormCoordsMemS g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have hInfiniteFormBound : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (selectedWedge L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := abs_det_le_factorial_bound_mul_prod (sum_bound_card w.1) (Matrix.of fun a b => L (g b) (minorIndices n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (FiltrationPlaceBounds.infinite_place_le_house2 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact hInfiniteFormBound w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, hyRelation, hyS, hyv⟩ := exists_bounded_nonzero_annihilator (Nat.choose_pos hk.le) φ hSpanRangeNeTop
  have hDotZeroTransfer : ∀ g : Fin k → Fin R, selectedWedge L g ⬝ᵥ ω = 0 → selectedWedge L g ⬝ᵥ y = 0 :=
    fun g hg => hyRelation (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using hyRelation (Sum.inr ())
  have hyIntegral : ∀ l, IsIntegral ℤ (y l) := fun l => (hMemIffIntegral _).mp (hyS S hPhiCoordsMemS l)
  set coeffBound : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with hLamPos5
  have hCoeffBoundNonneg : 0 ≤ coeffBound := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ coeffBound := fun w l =>
    hyv w.1 _ (sum_bound_card w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := compoundMatrix k (adjugate X) *ᵥ y with hDeltaDef
  obtain ⟨I, hINeBase, hDeltaINeZero⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have hDeltaSingleEq : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have hDetPowSmulEq : X.det ^ k • y = δ I₀ • ω := by
      have h1 : compoundMatrix k X *ᵥ δ = X.det ^ k • y := by
        have hAdjugateIdentity := compound_mul_compound_adjugate k X
        calc compoundMatrix k X *ᵥ δ = (compoundMatrix k X * compoundMatrix k (adjugate X)) *ᵥ y := by
              rw [hDeltaDef, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [hAdjugateIdentity, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = compoundMatrix k X *ᵥ δ := h1.symm
        _ = compoundMatrix k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ hDeltaSingleEq
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, hMulSingleEqOmega]
    have h2 := congrFun hDetPowSmulEq c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at hDetPowSmulEq
    exact hy0 ((smul_eq_zero.mp hDetPowSmulEq).resolve_left (pow_ne_zero _ hDetNeZero))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine det_mem_subring_of_entries_mem S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (hMemIffIntegral _).mpr (hXIntegral c r)
  have hDeltaIIntegral : IsIntegral ℤ (δ I) := by
    rw [← hMemIffIntegral, hDeltaDef]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (det_mem_subring_of_entries_mem S _ fun a b => hadj _ _) (hyS S hPhiCoordsMemS J)
  have hOmegaIntegral : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (hMemIffIntegral _).mp (det_mem_subring_of_entries_mem S _ fun a b => (hMemIffIntegral _).mpr (hXIntegral _ _))
  have hInfiniteDetNeZero : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (fI w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (fI w i) j)).mp (hF.1 w))).ne_zero
  have hFiniteDetNeZero : ∀ v ∈ T, (Matrix.of fun i j => L (fF v i) j).det ≠ 0 := fun v hWitness =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (fF v i) j)).mp (hF.2 v hWitness))).ne_zero
  have hPlaceBasePos : ∀ v : FinitePlace K, 0 < placeNorm2 v := fun v => by
    unfold placeNorm2
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have hInfiniteMulVecBound : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (fI w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (fI w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(hMinima.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((LocalFormMatrices.ofLinearForms L T fI fF).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((LocalFormMatrices.ofLinearForms L T fI fF).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (fI w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hFiniteMulVecBound : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (fF v i) j) *ᵥ x j) i) ≤ placeNorm2 v ^ (-(a v i : ℤ)) * 1 := by
    intro v hWitness i j
    rw [mul_one]
    exact (hMinima.2 j).1.2 v hWitness i
  have hinf := fun w : InfinitePlace K => weighted_wedge_coordinate_bound (sum_bound_card w.1)
    (fun m => Nat.cast_nonneg m) L (fI w) (hInfiniteDetNeZero w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) hLamPos (hInfiniteMulVecBound w) (Real.exp_pos h₁).le
    (fun r l => (FiltrationPlaceBounds.infinite_place_le_house2 w _).trans (hL r l).2) hk.le hOmegaNeZero y hDotZeroTransfer I
  choose wIndex hInfPlaceLe hJAux3 using hinf
  have hfin := fun (v : FinitePlace K) (hWitness : v ∈ T) => weighted_wedge_coordinate_bound
    (sum_bound_one_of_ultrametric v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (fF v) (hFiniteDetNeZero v hWitness) x
    (fun i => placeNorm2 v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (hPlaceBasePos v) _)
    (fun _ => one_pos) (hFiniteMulVecBound v hWitness) zero_le_one (fun r l => finite_place_le_one_of_is_integral4 v (hLIntegral r l))
    hk.le hOmegaNeZero y hDotZeroTransfer I
  choose! vIndex hFinPlaceLe hPosVal using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => hLamPos j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (minorIndices n k I b))⁻¹ with hρ
  have hRhoNonneg : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (hLamPos _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (hLamPos _).le))
  have hChooseCastPos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set factorialFactor : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with hDeltaPos6
  have hFactorialFactorPos : 0 < factorialFactor := by rw [hDeltaPos6]; positivity
  have hCoeffBoundPos : 0 < coeffBound := by rw [hLamPos5]; positivity
  have hInfiniteDetDeltaBound : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (fI w i) j).det ^ k * w (δ I) *
        w (selectedWedge L (fun a => fI w (minorIndices n k (wIndex w) a)) ⬝ᵥ ω) ≤
      factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ := fun w =>
    (hJAux3 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) hCoeffBoundNonneg) (mul_nonneg hFactorialFactorPos.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) hRhoNonneg)
  have hFiniteDetDeltaBound : ∀ v ∈ T,
      v (Matrix.of fun i j => L (fF v i) j).det ^ k * v (δ I) *
        v (selectedWedge L (fun a => fF v (minorIndices n k (vIndex v) a)) ⬝ᵥ ω) ≤
      (∏ i, placeNorm2 v ^ (-(a v i : ℤ))) ^ k := by
    intro v hWitness
    have hFiniteSupYLeOne : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => finite_place_le_one_of_is_integral4 v (hyIntegral l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, placeNorm2 v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (hPlaceBasePos v) _).le) _
    refine (hPosVal v hWitness).trans ?_
    calc _ = (∏ i, placeNorm2 v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, placeNorm2 v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left hFiniteSupYLeOne hP0
      _ = _ := mul_one _
  have hPlaceProdEstimate := place_product_le_of_local_bounds (k := k) T
    (fun w => w (Matrix.of fun i j => L (fI w i) j).det) (fun w => w (δ I))
    (fun w => w (selectedWedge L (fun a => fI w (minorIndices n k (wIndex w) a)) ⬝ᵥ ω))
    (fun w => factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ)
    (fun v => v (Matrix.of fun i j => L (fF v i) j).det) (fun v => v (δ I))
    (fun v => v (selectedWedge L (fun a => fF v (minorIndices n k (vIndex v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, placeNorm2 v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    hInfiniteDetDeltaBound hFiniteDetDeltaBound
  have hU : (∏ w : InfinitePlace K,
        (factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, placeNorm2 v ^ (-(a v i : ℤ))) ^ k =
      factorialFactor ^ d * coeffBound ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (logVolume (LocalFormMatrices.ofLinearForms L T fI fF) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ) ^ w.mult =
        (factorialFactor * coeffBound * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (factorialFactor * coeffBound * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, exp_filtration_eq_place_product]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T fI fF hF a b x lam hMinima
  have hLamProdExpBound : (∏ j, lam j) ^ d * Real.exp (logVolume (LocalFormMatrices.ofLinearForms L T fI fF) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * heightDiscriminantBound K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := one_le_partial_prod_of_integral hDeltaINeZero hDeltaIIntegral (house_nonneg (δ I))
      (fun w => FiltrationPlaceBounds.infinite_place_le_house2 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set detBound : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with hDenPos5
  have hOneLeDetBound : 1 ≤ detBound := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have hGroupedDetProd : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => fI w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => fF v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
          w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (fF v i) j).det) *
        detBound ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have hFilteredProdNonneg : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
          w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (fF v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases hNonzero : (Finset.univ.filter fun w => fI w = γ).Nonempty ∨
        (T.filter fun v => fF v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases hNonzero with ⟨w, hw⟩ | ⟨v, hWitness⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact hInfiniteDetNeZero w
        · rw [Finset.mem_filter] at hWitness
          rw [← hWitness.2]
          exact hFiniteDetNeZero v hWitness.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (hMemIffIntegral _).mp (det_mem_subring_of_entries_mem S _ fun i j => (hMemIffIntegral _).mpr (hLIntegral _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ detBound := fun w =>
        (abs_det_le_factorial_bound_mul_prod (sum_bound_card w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (FiltrationPlaceBounds.infinite_place_le_house2 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [hDenPos5]))
      have h1 := one_le_partial_prod_of_integral hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => fI w = γ) (T.filter fun v => fF v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
            w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (fF v i) j).det :=
        Finset.prod_congr rfl fun v hWitness => by rw [(Finset.mem_filter.mp hWitness).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((prod_pow_mult_le_pow_finrank hOneLeDetBound _).trans_eq (by rw [hd])) hFilteredProdNonneg)
    · rw [not_or] at hNonzero
      rw [Finset.not_nonempty_iff_eq_empty.mp hNonzero.1, Finset.not_nonempty_iff_eq_empty.mp hNonzero.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ hOneLeDetBound
  have hDetProdGrouping := place_product_le_of_fiber_bounds fI T fF (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (fI w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (fF v i) j).det) hGroupedDetProd (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at hDetProdGrouping
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have hOneLeCTwo : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨hPolyRel, hAffineHeightNonneg⟩ := height_and_frame_norm_properties.2.2.1 K _ ω hOmegaNeZero
  have hdCastNeZero : (d : ℝ) ≠ 0 := hDPos.ne'
  have hLogHeightEq : Real.log (relativeMultiplicativeHeight ω) = (d : ℝ) * absoluteLogProjectiveHeight ω := by
    rw [absoluteLogProjectiveHeight, hd]
    field_simp
  have hOneLeRelativeHeight : 1 ≤ relativeMultiplicativeHeight ω := by
    have h0 : 0 ≤ Real.log (relativeMultiplicativeHeight ω) := by rw [hLogHeightEq]; exact mul_nonneg hDPos.le hAffineHeightNonneg
    exact (Real.log_nonneg_iff hPolyRel).mp h0
  have hGroupedFormProd : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (minorIndices n k (wIndex w) a)) = γ),
          infiniteNorm2 w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => fF v (minorIndices n k (vIndex v) a)) = γ), finiteNorm2 v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (minorIndices n k (wIndex w) a)) = γ),
          w (selectedWedge L (fun a => fI w (minorIndices n k (wIndex w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => fF v (minorIndices n k (vIndex v) a)) = γ),
          v (selectedWedge L (fun a => fF v (minorIndices n k (vIndex v) a)) ⬝ᵥ ω)) * (c₂ ^ d * relativeMultiplicativeHeight ω) := by
    intro γ
    by_cases hNonzero : (Finset.univ.filter fun w => (fun a => fI w (minorIndices n k (wIndex w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => fF v (minorIndices n k (vIndex v) a)) = γ).Nonempty
    · have hFormDotOmegaNeZero : selectedWedge L γ ⬝ᵥ ω ≠ 0 := by
        rcases hNonzero with ⟨w, hw⟩ | ⟨v, hWitness⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact hInfPlaceLe w
        · rw [Finset.mem_filter] at hWitness
          rw [← hWitness.2]
          exact hFinPlaceLe v hWitness.1
      have hInfiniteDotBound : ∀ w : InfinitePlace K, w (selectedWedge L γ ⬝ᵥ ω) ≤ c₂ * infiniteNorm2 w ω := by
        intro w
        have h := sum_bound_card w.1 (Fin (n.choose k)) (fun l => selectedWedge L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infiniteNorm2 w ω)
          (mul_nonneg (by positivity) (FiltrationPlaceBounds.infinite_norm_nonneg w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (hInfiniteFormBound w γ l) (infinite_place_apply_le_infinite_norm w ω l) (apply_nonneg _ _) (by positivity))
        calc w (selectedWedge L γ ⬝ᵥ ω) = w.1 (∑ l, selectedWedge L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infiniteNorm2 w ω := by rw [Fintype.card_fin, hc₂]; ring
      have hFiniteDotBound : ∀ v : FinitePlace K, v (selectedWedge L γ ⬝ᵥ ω) ≤ finiteNorm2 v ω := by
        intro v
        have h := sum_bound_one_of_ultrametric v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => selectedWedge L γ l * ω l) (finiteNorm2 v ω) (FiltrationPlaceBounds.finite_norm_nonneg v ω) (fun l => by
            rw [map_mul]
            calc v.1 (selectedWedge L γ l) * v.1 (ω l) ≤ 1 * finiteNorm2 v ω :=
                  mul_le_mul (finite_place_le_one_of_is_integral4 v ((hMemIffIntegral _).mp (hFormCoordsMemS γ l)))
                      (finite_place_apply_le_finite_norm v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = finiteNorm2 v ω := one_mul _)
        calc v (selectedWedge L γ ⬝ᵥ ω) = v.1 (∑ l, selectedWedge L γ l * ω l) := rfl
          _ ≤ 1 * finiteNorm2 v ω := h
          _ = finiteNorm2 v ω := one_mul _
      have h1 := partial_norm_prod_le_scalar_height hOmegaNeZero hFormDotOmegaNeZero (by linarith) hInfiniteDotBound hFiniteDotBound
        (Finset.univ.filter fun w => (fun a => fI w (minorIndices n k (wIndex w) a)) = γ)
        (T.filter fun v => (fun a => fF v (minorIndices n k (vIndex v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (minorIndices n k (wIndex w) a)) = γ),
            w (selectedWedge L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (minorIndices n k (wIndex w) a)) = γ),
            w (selectedWedge L (fun a => fI w (minorIndices n k (wIndex w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => fF v (minorIndices n k (vIndex v) a)) = γ),
            v (selectedWedge L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => fF v (minorIndices n k (vIndex v) a)) = γ),
            v (selectedWedge L (fun a => fF v (minorIndices n k (vIndex v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v hWitness => by rw [(Finset.mem_filter.mp hWitness).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((prod_pow_mult_le_pow_finrank hOneLeCTwo _).trans_eq (by rw [hd])) hPolyRel.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at hNonzero
      rw [Finset.not_nonempty_iff_eq_empty.mp hNonzero.1, Finset.not_nonempty_iff_eq_empty.mp hNonzero.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeCTwo) hOneLeRelativeHeight
  have hFormProdGrouping := place_product_le_of_fiber_bounds (fun w => fun a => fI w (minorIndices n k (wIndex w) a)) T
    (fun v => fun a => fF v (minorIndices n k (vIndex v) a)) (fun w => infiniteNorm2 w ω)
    (fun w => w (selectedWedge L (fun a => fI w (minorIndices n k (wIndex w) a)) ⬝ᵥ ω)) (fun v => finiteNorm2 v ω)
    (fun v => v (selectedWedge L (fun a => fF v (minorIndices n k (vIndex v) a)) ⬝ᵥ ω)) hGroupedFormProd
    (fun w => FiltrationPlaceBounds.infinite_norm_nonneg w ω) (fun v => FiltrationPlaceBounds.finite_norm_nonneg v ω)
  have hOmegaPlaceEstimate := height_le_partial_prod_of_integral hOmegaNeZero hOmegaIntegral T
  have hLamRatioPos : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (hLamPos _) (hLamPos _)
  have hRhoMulRatioLeOne : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have hSelectedLamProdPos : 0 < ∏ b, lam (minorIndices n k I b) := Finset.prod_pos fun b _ => hLamPos _
    have hl := hLamPos ⟨k - 1, by omega⟩
    have h := initial_prod_gap_le_of_noninitial hLamPos hmono hk hOneLeK hINeBase
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (minorIndices n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos hSelectedLamProdPos hl)).mpr h
  have hDotPlaceProdNonneg : 0 ≤ (∏ w : InfinitePlace K,
        w (selectedWedge L (fun a => fI w (minorIndices n k (wIndex w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (selectedWedge L (fun a => fF v (minorIndices n k (vIndex v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (fF v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hLamProdExpNonneg : 0 ≤ (∏ j, lam j) ^ d * Real.exp (logVolume (LocalFormMatrices.ofLinearForms L T fI fF) a b) := by positivity
  have hCombinedProdEstimate := log_bound_of_product_estimates hPolyRel hLamRatioPos hFactorialFactorPos
      hCoeffBoundPos hRhoNonneg hLamProdExpNonneg (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < detBound) hDotPlaceProdNonneg hD0 hOmegaPlaceEstimate
        hFormProdGrouping hΔ hDetProdGrouping
    (hPlaceProdEstimate.trans_eq hU) hLamProdExpBound hRhoMulRatioLeOne
  rw [Real.log_exp] at hCombinedProdEstimate
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hCombinedProdEstimate
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (fI w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := filtration_log_terms_le hk.le hR1 hh₁
  rw [← hDeltaPos6, ← hLamPos5, ← hc₂, ← hDenPos5] at hconst
  have hs : 1 + h₁ ≤ heightDiscriminantBound K h₁ := by unfold heightDiscriminantBound; linarith
  have hConstNonneg : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have hdMulConstLe := mul_le_mul_of_nonneg_left hconst hDPos.le
  have hdMulScaledLe := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hConstNonneg) hDPos.le
  have hRPowKLeRPowN : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have hPowMulHeightLe := mul_le_mul_of_nonneg_right hRPowKLeRPowN (mul_nonneg hDPos.le hAffineHeightNonneg)
  have hCThreeHeightNonneg : 0 ≤ (C₃ n R d : ℝ) * heightDiscriminantBound K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold heightDiscriminantBound; linarith)
  have hOneLeDReal : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have hkLeDMulN : (k : ℝ) ≤ d * n := by
    have hkCastLeN : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := hkCastLeN
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right hOneLeDReal (Nat.cast_nonneg n)
  have hkMulHeightLe := mul_le_mul_of_nonneg_right hkLeDMulN hCThreeHeightNonneg
  have hGapCast := hGapLe
  push_cast [wedgeRigidityConstant] at hGapCast
  have hdMulGapLt := mul_lt_mul_of_pos_left hGapCast hDPos
  have hdMulHeightNonneg := mul_nonneg hDPos.le hAffineHeightNonneg
  rw [hLogHeightEq] at hCombinedProdEstimate
  linarith [hCombinedProdEstimate, hdMulConstLe, hdMulScaledLe, hPowMulHeightLe, hkMulHeightLe, hdMulGapLt, hdMulHeightNonneg]

end ArithBounds.SubspaceTheorem2
