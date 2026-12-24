/- Reading edition
Transfers local logarithmic Jacobian bounds to an atlas chart with a canonical divisor and
an optional normal-crossings boundary divisor, using specialization quotient evaluation
and monotonicity bounds for the third growth iterate.
-/

module
public import P.Arithmetic.A.AtlasToPairConstruction
public import P.Arithmetic.A.AtlasSizeAndEvaluationMonotonicity
public import P.Arithmetic.C.CanonicalDivisorValuationBound
public import P.Arithmetic.G.GrowthIterateArithmetic
public import P.Arithmetic.B.BigSectionValuationFacts

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
  ArithmeticCore.V.SchemeSetting2 Variety2

variable {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}

private theorem div_mem_and_val_div4 {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) {n : ℕ}
    {K F : Type} [Field K] [CharZero K] [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y)
    {z : RationalPoint2 K F} {g : ℕ} (hz : ContainsAlgebraicElementsOfSize (G g) y z) {a b : K} (ha : AlgOfSize2 g y a)
    (hb : AlgOfSize2 g y b) (ha0 : a ≠ 0) (hbNe18 : b ≠ 0) :
    a / b ∈ z.A ∧ z.val (a / b) = z.val a / z.val b := by
  obtain ⟨hAValNe, -, -, -⟩ := val_inv_of_alg_of_size_ne_zero hG hS hy hz ha ha0
  obtain ⟨-, hBValInv, hbv, -⟩ := val_inv_of_alg_of_size_ne_zero hG hS hy hz hb hbNe18
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem hAValNe hBValInv, by rw [val_mul_of_mem z hAValNe hBValInv, hbv, div_eq_mul_inv]⟩

private theorem le_third_iterate_bounds {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    g ≤ thirdIterate G g ∧ G (G g) ≤ thirdIterate G g ∧ G (G (G g)) ≤ thirdIterate G g ∧
      G g ≤ G (thirdIterate G g) := by
  obtain ⟨h1, h2, -⟩ := growth_aux_bounds hG (fun _ _ => 0) g 0
  have h3 := succ_le_growth4 hG (G (G g))
  exact ⟨by omega, by omega, h2, hG.1 (by omega)⟩

theorem atlas_truncated_log_jacobian_bound (kaehlerRank : KaehlerRankEqDim) (hFE : DetPairingExists) (hCF : AffineCanonicalFormIntegral)
    {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) (placeLogJacobian : PlaceTruncatedLogJacobianBound G) {g : ℕ}
    (𝒜 : V.Atlas2 q s) (h𝒜 : 𝒜.Size2 g) (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hDual15 : ∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) {K : V.Divisor2} {φ κ : V.K}
    {i : Fin (q + 1)} (hK : K.IsDivisorOf2 (φ • wedge2 𝒜.τ)) (hφ : AlgOfSize2 g 𝒜.τ φ)
    (hκ : 𝒜.IsEquation2 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1) {F : Type} [Field F] [NumberField F]
    (z : RationalPoint2 V.K F) (hz : ContainsAlgebraicElementsOfSize (G (thirdIterate G g)) 𝒜.τ z) (w : IndexSet F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (factorialPNat (thirdIterate G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize2 (G (thirdIterate G g)) 𝒜.τ (u l)) ∧
      (atlasPair 𝒜 shiftDerivation).logJacobian2 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) ≤
        Real.log (w.norm (z.val ((atlasPair 𝒜 shiftDerivation).logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) +
          Real.log (w.bound (factorialPNat (G (thirdIterate G g)))) := by
  obtain ⟨hg1, hGLe22, -, hThird17⟩ := le_third_iterate_bounds hG g
  have hPhiNe9 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hKappaNe10 : κ ≠ 0 := ne_zero_of_isEquationOn hU hκ.1
  have hsize : AlgOfSize2 (G (G g)) 𝒜.τ (κ / φ) :=
    (alg_of_size_div_and_mul hG hS 𝒜.independent hκ.2 hφ hφ).1
  have hValEq14 :=
    (div_mem_and_val_div4 hG hS 𝒜.independent (containsBoundedElements_anti hThird17 hz) hκ.2 hφ hKappaNe10 hPhiNe9).2
  obtain ⟨u, hu, hIndexJ, hle⟩ :=
    placeLogJacobian (thirdIterate G g) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) s (𝒜.t i) (κ / φ)
    (atlas_pair_bounded h𝒜 (growth_aux_bounds hG (fun _ _ => 0) g 0).1 shiftDerivation)
    (atlas_pair_admissible 𝒜 shiftDerivation hDual15)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => alg_of_size_mono2 hg1 (h𝒜.2 i j))
    (alg_of_size_mono2 hGLe22 hsize)
    (fun O hO => exists_jacobian_valuation_ge_one hFE kaehlerRank hCF 𝒜 shiftDerivation hDual15 hK hκ.1 hU O hO) F z w
    hz hb
  refine ⟨u, hu, hIndexJ, ?_⟩
  rw [← hValEq14]
  exact hle

theorem atlas_log_divisor_jacobian_bound {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) (hAtlas2 : AtlasLogDerivFrame G)
    (hLogJac3 : LogJacobianWitnessTransfer G) {g : ℕ} (𝒜 : V.Atlas2 q s) (h𝒜 : 𝒜.Size2 g)
    (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hDual15 : ∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0)
    {K D : V.Divisor2} {φ κ h : V.K} {i : Fin (q + 1)} (hK : K.IsDivisorOf2 (φ • wedge2 𝒜.τ))
    (hφ : AlgOfSize2 g 𝒜.τ φ) (hκ : 𝒜.IsEquation2 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (hD : D.IsNormalCrossings2)
    (hh : 𝒜.IsEquation2 g D i h) {F : Type} [Field F] [NumberField F] (z : RationalPoint2 V.K F)
    (hz : ContainsAlgebraicElementsOfSize (G (thirdIterate G g)) 𝒜.τ z) (w : IndexSet F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (factorialPNat (thirdIterate G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize2 (thirdIterate G g) 𝒜.τ (u l)) ∧
      (atlasPair 𝒜 shiftDerivation).logJacobian2 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ * z.val h)) ≤
        Real.log (w.norm (z.val ((atlasPair 𝒜 shiftDerivation).logJacobian2 u))) +
          Real.log (w.bound (factorialPNat (G (thirdIterate G g)))) := by
  obtain ⟨hg1, hGLe22, hgBound, hThird17⟩ := le_third_iterate_bounds hG g
  have hPhiNe9 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hKappaNe10 : κ ≠ 0 := ne_zero_of_isEquationOn hU hκ.1
  have hhNeZero : h ≠ 0 := ne_zero_of_isEquationOn hU hh.1
  have hGoodAll := containsBoundedElements_anti hThird17 hz
  have hsize : AlgOfSize2 (G (G (G g))) 𝒜.τ (κ / φ * h) :=
    (alg_of_size_div_and_mul hG hS 𝒜.independent hκ.2 hφ hh.2).2
  obtain ⟨witness, hq⟩ := div_mem_and_val_div4 hG hS 𝒜.independent hGoodAll hκ.2 hφ hKappaNe10 hPhiNe9
  obtain ⟨hValH, -, -, -⟩ := val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hGoodAll hh.2 hhNeZero
  have hValEq14 : z.val (κ / φ * h) = z.val κ / z.val φ * z.val h := by
    rw [val_mul_of_mem z witness hValH, hq]
  have hfr : HasLogDerivFrame (thirdIterate G g) 𝒜.τ shiftDerivation (𝒜.t i) (κ / φ * h) :=
    has_log_deriv_frame_mono (by have := succ_le_growth4 hG (G g); omega)
      (hAtlas2 g k V q s 𝒜 shiftDerivation K D φ κ h i h𝒜 hDual15 hU hK hκ.1 hD hh)
  obtain ⟨u, hu, hIndexJ, hle⟩ :=
    hLogJac3 (thirdIterate G g) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) s (𝒜.t i) (κ / φ * h)
    (atlas_pair_bounded h𝒜 (growth_aux_bounds hG (fun _ _ => 0) g 0).1 shiftDerivation)
    (atlas_pair_admissible 𝒜 shiftDerivation hDual15)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => alg_of_size_mono2 hg1 (h𝒜.2 i j))
    (alg_of_size_mono2 hgBound hsize) hfr F z w hz hb
  refine ⟨u, hu, hIndexJ, ?_⟩
  rw [← hValEq14]
  exact hle

end ArithmeticCore.Complete2.AtlasInequalityTransfer
