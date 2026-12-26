/- Reading edition
Constructs retracted derivations and evaluates composed Kähler derivations, then uses a
valuation-lattice retraction hypothesis to produce dual derivations maximizing the
valuative size of a logarithmic Jacobian determinant over a finite subset.
-/

import P.Arithmetic.V.ValuationDeterminantsAndDualDerivations
import P.Arithmetic.D.DerivationsFromTranscendenceBases
import P.Arithmetic.R.RationalValuationCharacters
import P.Arithmetic.K.KaehlerDifferentialsOfTranscendenceBases
import P.Arithmetic.A.AugmentedLogLatticeIntegrality
import P.Arithmetic.V.ValuationExtensionLinearAlgebra

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation

open Matrix

noncomputable def retractedDerivation {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k) ∘ₗ (δ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k K L).toLinearMap)
    fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe, smul_eq_mul]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem retract_derivation_apply {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) (x : K) :
    retractedDerivation φ δ x = φ (δ (algebraMap K L x)) := rfl

theorem differential_eq_sum_of_mem_span {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} (σ : Fin p → F)
    (D₀ : Fin p → Derivation k F F) (hDualBasis7 : ∀ a b, D₀ a (σ b) = if a = b then 1 else 0) {y : F}
    (hy : KaehlerDifferential.D k F y ∈ Submodule.span F (Set.range fun a => KaehlerDifferential.D k F (σ a))) :
    KaehlerDifferential.D k F y = ∑ a, D₀ a y • KaehlerDifferential.D k F (σ a) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  have hwa : ∀ b, D₀ b y = w b := by
    intro b
    have := congrArg (D₀ b).liftKaehlerDifferential hw
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, hDualBasis7, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this.symm
  rw [← hw]
  exact Finset.sum_congr rfl fun a _ => by rw [hwa]

private theorem compDer_apply {k L : Type} [Field k] [Field L] [Algebra k L]
    (f : Ω[L⁄k] →ₗ[L] L) (δ : Derivation k L Ω[L⁄k]) (x : L) : f.compDer δ x = f (δ x) := rfl

theorem exists_maximal_jacobian_derivation (hR : ExistsLogPairRetraction) {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (O : ValuationSubring K) (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E) (T : Finset K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hτ : IsTranscendenceBasis k τ) :
    ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
      (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ logJacobian4 D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
        O.valuation (logJacobian4 D z) ≤ O.valuation (logJacobian4 D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
          (∀ i, O.valuation (z i) = 1) → O.valuation (logJacobian4 D z) < O.valuation (logJacobian4 D u)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set ι := algebraMap K L with hι
  obtain ⟨valSubring, hValSubring⟩ := exists_valuation_subring_extension3 (L := L) O
  have hBaseMem : ∀ a : k, algebraMap k L a ∈ valSubring := fun a => by
    rw [IsScalarTower.algebraMap_apply k K L]; exact (hValSubring _).mpr (hk a)
  have hQ : ∀ q : ℚ, (q : L) ∈ valSubring := fun q => by simpa using hBaseMem (q : k)
  have hRatMem : ∀ q : ℚ, (q : K) ∈ O := fun q => by simpa using hk (q : k)
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (y : F), y ≠ 0 → (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)),
      not_le]
  have hIotaNe : ∀ x : K, x ≠ 0 → ι x ≠ 0 := fun x hx => (map_ne_zero ι).mpr hx
  have hValIff2 : ∀ x : K, valSubring.valuation (ι x) < 1 ↔ O.valuation x < 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [key valSubring _ (hIotaNe x hx), key O _ hx, ← map_inv₀, hValSubring]
  have hv1 : ∀ x : K, valSubring.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, valSubring.valuation_le_one_iff, O.valuation_le_one_iff, hValSubring, hValIff2]
  have hRatVal : ∀ q : ℚ, q ≠ 0 → valSubring.valuation (q : L) = 1 := by
    intro q hq
    refine le_antisymm ((valSubring.valuation_le_one_iff _).mpr (hQ q)) (not_lt.mp fun h => ?_)
    rw [key valSubring _ (by exact_mod_cast hq)] at h
    exact h (by simpa using hQ q⁻¹)
  obtain ⟨l, hl, u0, huZeroMem, huZeroNe2, hu0Spec⟩ : ∃ l : L → ℚ, IsValuationCharacter valSubring l ∧ ∃ u0 : K, u0 ∈ E ∧ u0 ≠ 0 ∧
      ((∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1) → l (ι u0) ≠ 0) := by
    by_cases h : ∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1
    · obtain ⟨y, hyMem2, hy0, hy1⟩ := h
      obtain ⟨l, hl, hlSpec⟩ := exists_rational_valuation_character_ne_zero valSubring (hIotaNe y hy0) (by rwa [Ne, hv1])
      exact ⟨l, hl, y, hyMem2, hy0, fun _ => hlSpec⟩
    · exact ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, 1, E.one_mem, one_ne_zero,
        fun h' => absurd h' h⟩
  set tauMap : Fin p → L := fun a => ι (τ a : K) with hTau8
  have hTauIndependent : AlgebraicIndependent k tauMap :=
    hτ.1.map' (f := (IsScalarTower.toAlgHom k K L).comp E.val) ((algebraMap K L).injective.comp Subtype.val_injective)
  obtain ⟨diffCoeffs, hDL⟩ := exists_dual_derivations4 tauMap hTauIndependent
  set liftedField : IntermediateField k L := E.map (IsScalarTower.toAlgHom k K L) with hLiftEq32
  have hMemImage4 : ∀ y, y ∈ liftedField ↔ ∃ x ∈ E, ι x = y := fun y => by simp [hLiftEq32, hι]
  set g : L → Fin p → L := fun y a => diffCoeffs a y / y with hg
  have hDiffExpand : ∀ y ∈ liftedField, logDifferential2 k y = ∑ a, g y a • KaehlerDifferential.D k L (tauMap a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (hMemImage4 y).mp hy
    rw [logDifferential2, differential_eq_sum_of_mem_span tauMap diffCoeffs hDL (kaehler_d_mem_span_transcendence E τ hτ hx), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_smul, hg, hι, div_eq_inv_mul]
  obtain ⟨r, hr1, hrSpec⟩ := hR k L valSubring l liftedField (T.image ι) hBaseMem hl
  have hr0 : ∀ c, r (0, c) = (0, c) := fun c => by simpa using hr1 1 liftedField.one_mem c
  set nonzeroT := T.filter (· ≠ 0) with hSpecialization
  obtain ⟨augSupport, hAugSupport, hLiftSpec11⟩ := exists_finite_support_augmented valSubring l liftedField
    (nonzeroT.image fun z => r (logDifferential2 k (ι z), (l (ι z) : L))) (by
      simp only [Finset.mem_image, hSpecialization, Finset.mem_filter]
      rintro _ ⟨z, ⟨hMemFilter6, hZNonneg3⟩, rfl⟩
      exact hrSpec _ (Finset.mem_image_of_mem _ hMemFilter6) (hIotaNe z hZNonneg3))
  set Y : Finset L := augSupport ∪ Finset.univ.image tauMap ∪ {ι u0} with hY
  have hYE : ∀ y ∈ Y, y ∈ liftedField ∧ y ≠ 0 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
    rcases hy with (hy | ⟨a, rfl⟩) | rfl
    · exact hAugSupport hy
    · exact ⟨(hMemImage4 _).mpr ⟨_, (τ a).2, rfl⟩, hTauIndependent.ne_zero a⟩
    · exact ⟨(hMemImage4 _).mpr ⟨_, huZeroMem, rfl⟩, hIotaNe _ huZeroNe2⟩
  have hDetNe : (Matrix.of fun a i => g (tauMap i) a).det ≠ 0 := by
    have : (Matrix.of fun a i => g (tauMap i) a) = Matrix.diagonal fun i => (tauMap i)⁻¹ := by
      ext a i
      simp only [hg, of_apply, hDL, diagonal_apply]
      split_ifs with h
      · subst h; simp [div_eq_inv_mul]
      · simp
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hTauIndependent.ne_zero i)
  obtain ⟨pivot, hBasisMem4, hDetNe2, hPivotSpec⟩ := exists_pivot_with_integral_coords valSubring Y g
    ⟨tauMap, fun i => by simp [hY], hDetNe⟩
  choose! e he hNegOne2 using hPivotSpec
  set G : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (pivot i) a with hG
  have hInvMul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hDetNe2)
  set κ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i => ∑ a, G⁻¹ i a • (diffCoeffs a).liftKaehlerDifferential with hκ
  have hKappaEq : ∀ i y, κ i (logDifferential2 k y) = ∑ a, G⁻¹ i a * g y a := by
    intro i y
    simp only [hκ, LinearMap.sum_apply, LinearMap.smul_apply, logDifferential2, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, hg, div_eq_inv_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hKappaDual : ∀ i j, κ i (logDifferential2 k (pivot j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hKappaEq]
    have := congrFun (congrFun hInvMul i) j
    simpa [Matrix.mul_apply, hG, Matrix.one_apply] using this
  have hKappaEval : ∀ y ∈ Y, ∀ i, κ i (logDifferential2 k y) = e y i := by
    intro y hy i
    rw [hKappaEq, hNegOne2 y hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ a, G⁻¹ i a * (e y j * g (pivot j) a) = e y j * (G⁻¹ * G) i j := by
      intro j
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hG, of_apply]; ring
    simp only [h1, hInvMul, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hrel : ∀ y ∈ Y, logDifferential2 k y = ∑ i, e y i • logDifferential2 k (pivot i) := by
    intro y hy
    have hu : ∀ i, logDifferential2 k (pivot i) = ∑ a, g (pivot i) a • KaehlerDifferential.D k L (tauMap a) :=
      fun i => hDiffExpand _ (hYE _ (hBasisMem4 i)).1
    rw [hDiffExpand y (hYE y hy).1]
    simp_rw [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (hNegOne2 y hy) a
    simpa [Finset.sum_apply, mul_comm] using this
  have hV : ∀ y ∈ Y, valSubring.valuation (∑ i, e y i * (l (pivot i) : L) - l y) < 1 := by
    intro y hy
    have := valuation_log_combination_lt_one hR valSubring l hBaseMem hl (ι := Option (Fin p)) (fun o => o.elim y pivot)
      (fun o => by cases o <;> simp [(hYE _ hy).2, (hYE _ (hBasisMem4 _)).2])
      (fun o => o.elim (-1) (e y)) (fun o => by cases o <;> simp [he y hy, valSubring.neg_mem _ valSubring.one_mem])
      (by simp [Fintype.sum_option, hrel y hy])
    simpa [Fintype.sum_option, sub_eq_neg_add] using this
  have hIotaUZeroMem : ι u0 ∈ Y := by simp [hY]
  set s : L := (((l (ι u0))⁻¹ : ℚ) : L) with hs
  set ℓ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i =>
    κ i ∘ₗ (LinearMap.fst L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) -
      (s * κ i (logDifferential2 k (ι u0))) • (LinearMap.snd L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) with hℓ
  have hEllEqKappa : ∀ y ∈ liftedField, ∀ i, ℓ i (KaehlerDifferential.D k L y) = κ i (KaehlerDifferential.D k L y) := by
    intro y hy i
    simp [hℓ, hr1 y hy 0]
  have hEllDiag : ∀ i j, ℓ i (KaehlerDifferential.D k L (pivot j)) = if i = j then pivot j else 0 := by
    intro i j
    rw [hEllEqKappa _ (hYE _ (hBasisMem4 j)).1]
    have hD : KaehlerDifferential.D k L (pivot j) = pivot j • logDifferential2 k (pivot j) := by
      rw [logDifferential2, smul_smul, mul_inv_cancel₀ (hYE _ (hBasisMem4 j)).2, one_smul]
    rw [hD, map_smul, hKappaDual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hN : ∀ w ∈ augmentedLogLattice k valSubring l (↑augSupport : Set L), (∀ i, κ i w.1 ∈ valSubring) ∧ w.2 ∈ valSubring ∧
      valSubring.valuation (∑ i, κ i w.1 * (l (pivot i) : L) - w.2) < 1 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, ⟨hyMem, hy0⟩, rfl⟩ | ⟨c, hc, rfl⟩
      · have hMemY : y ∈ Y := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp hyMem))
        refine ⟨fun i => ?_, hQ _, ?_⟩
        · rw [hKappaEval y hMemY i]; exact he y hMemY i
        · simp only [hKappaEval y hMemY]; exact hV y hMemY
      · refine ⟨fun i => by simp, (valSubring.valuation_le_one_iff _).mp (le_of_lt hc), by simpa using hc⟩
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      refine ⟨fun i => by simpa using add_mem (h₁.1 i) (h₂.1 i), add_mem h₁.2.1 h₂.2.1, ?_⟩
      have : ∑ i, κ i (w₁ + w₂).1 * (l (pivot i) : L) - (w₁ + w₂).2 =
          (∑ i, κ i w₁.1 * l (pivot i) - w₁.2) + (∑ i, κ i w₂.1 * l (pivot i) - w₂.2) := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁.2.2 h₂.2.2)
    | smul a w _ h =>
      have h1 : (a • w).1 = (a : L) • w.1 := by rw [Prod.smul_fst, ← algebraMap_smul L a w.1]; rfl
      have h2 : (a • w).2 = (a : L) * w.2 := by rw [Prod.smul_snd]; rfl
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [h1, map_smul, smul_eq_mul]; exact mul_mem a.2 (h.1 i)
      · rw [h2]; exact mul_mem a.2 h.2.1
      · have : ∑ i, κ i (a • w).1 * (l (pivot i) : L) - (a • w).2 =
            (a : L) * (∑ i, κ i w.1 * l (pivot i) - w.2) := by
          simp only [h1, h2, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((valSubring.valuation_le_one_iff _).mpr a.2)) h.2.2
  have hEllFormula : ∀ z i, ℓ i (logDifferential2 k (ι z)) = κ i (r (logDifferential2 k (ι z), (l (ι z) : L))).1 -
      s * κ i (logDifferential2 k (ι u0)) * ((r (logDifferential2 k (ι z), (l (ι z) : L))).2 - l (ι z)) := by
    intro z i
    have hRZeroSplit : r (logDifferential2 k (ι z), 0) = r (logDifferential2 k (ι z), (l (ι z) : L)) - (0, (l (ι z) : L)) := by
      rw [← hr0, ← map_sub]; simp
    simp [hℓ, hRZeroSplit]
  have hCoeffsMem : ∀ z ∈ nonzeroT, (∀ i, κ i (r (logDifferential2 k (ι z), (l (ι z) : L))).1 ∈ valSubring) ∧
      (r (logDifferential2 k (ι z), (l (ι z) : L))).2 ∈ valSubring ∧
      valSubring.valuation (∑ i, κ i (r (logDifferential2 k (ι z), (l (ι z) : L))).1 * (l (pivot i) : L) -
        (r (logDifferential2 k (ι z), (l (ι z) : L))).2) < 1 :=
    fun z hz => hN _ (hLiftSpec11 _ (Finset.mem_image_of_mem _ hz))
  have hEllIntegral : ∀ z ∈ nonzeroT, ∀ i, ℓ i (logDifferential2 k (ι z)) ∈ valSubring := by
    intro z hz i
    obtain ⟨h1, h2, -⟩ := hCoeffsMem z hz
    rw [hEllFormula]
    refine sub_mem (h1 i) (mul_mem (mul_mem (hQ _) ?_) (sub_mem h2 (hQ _)))
    rw [hKappaEval _ hIotaUZeroMem]; exact he _ hIotaUZeroMem i
  have hValuationCondition2 : l (ι u0) ≠ 0 → ∀ z ∈ nonzeroT,
      valSubring.valuation (∑ i, ℓ i (logDifferential2 k (ι z)) * (l (pivot i) : L) - l (ι z)) < 1 := by
    intro hValueNe2 z hz
    obtain ⟨h1, h2, h3⟩ := hCoeffsMem z hz
    set x := r (logDifferential2 k (ι z), (l (ι z) : L)) with hx
    have hScaleInv : s * (l (ι u0) : L) = 1 := by
      rw [hs, Rat.cast_inv]; exact inv_mul_cancel₀ (by exact_mod_cast hValueNe2)
    have hSumDiff : ∑ i, ℓ i (logDifferential2 k (ι z)) * (l (pivot i) : L) - l (ι z) =
        (∑ i, κ i x.1 * l (pivot i) - x.2) - s * (x.2 - l (ι z)) * (∑ i, e (ι u0) i * l (pivot i) - l (ι u0)) := by
      simp only [hEllFormula, hKappaEval _ hIotaUZeroMem, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ i, s * e (ι u0) i * (x.2 - l (ι z)) * (l (pivot i) : L) =
          s * (x.2 - l (ι z)) * ∑ i, e (ι u0) i * l (pivot i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      linear_combination ((l (ι z) : L) - x.2) * hScaleInv
    rw [hSumDiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) (hV _ hIotaUZeroMem)
    exact (valSubring.valuation_le_one_iff _).mpr (mul_mem (hQ _) (sub_mem h2 (hQ _)))
  set S : Finset L := nonzeroT.biUnion fun z => insert (∑ i, ℓ i (logDifferential2 k (ι z)) * (l (pivot i) : L))
    (Finset.univ.image fun i => ℓ i (logDifferential2 k (ι z))) with hS
  obtain ⟨φ, hφ1, hPhiSpec⟩ := exists_linear_retraction_preserving_values O valSubring hValSubring S
  have hPhiLeftInv : ∀ x : K, φ (ι x) = x := fun x => by
    rw [hι, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  set derivFamily : Fin p → Derivation k K K := fun i => retractedDerivation φ ((ℓ i).compDer (KaehlerDifferential.D k L)) with hDerivDual
  set D₀ : Fin p → Derivation k K K := fun a => retractedDerivation φ (diffCoeffs a) with hDualBasis7
  have hu : ∀ j, ∃ x ∈ E, ι x = pivot j := fun j => (hMemImage4 _).mp (hYE _ (hBasisMem4 j)).1
  choose u hEval60 hIotaU using hu
  have hu0 : ∀ j, u j ≠ 0 := fun j h => (hYE _ (hBasisMem4 j)).2 (by rw [← hIotaU, h, map_zero])
  have hDerivU : ∀ i j, derivFamily i (u j) = if i = j then u j else 0 := by
    intro i j
    simp only [hDerivDual, retract_derivation_apply, compDer_apply, ← hι, hIotaU, hEllDiag]
    split_ifs
    · rw [← hIotaU, hPhiLeftInv]
    · simp
  have hDerivTau2 : ∀ a b, D₀ a (τ b : K) = if a = b then 1 else 0 := by
    intro a b
    simp only [hDualBasis7, retract_derivation_apply, ← hι]
    have := hDL a b
    simp only [hTau8] at this
    rw [this]
    split_ifs
    · exact hφ1
    · simp
  have hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a : K) * D₀ a (u j) := by
    intro Δ j
    have hTauSpec := kaehler_d_mem_span_transcendence (L := K) E τ hτ (hEval60 j)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hTauSpec
    have h2 := congrArg Δ.liftKaehlerDifferential (differential_eq_sum_of_mem_span (fun a => (τ a : K)) D₀ hDerivTau2 hTauSpec)
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, mul_comm] using h2
  obtain ⟨D, hDerivSpec, hDerivProp, hDz⟩ := exists_dual_derivations_jacobian_factor (fun a => (τ a : K)) D₀ u hu0 hE derivFamily hDerivU
  have hLogDerivEq : ∀ z ∈ nonzeroT, ∀ i, derivFamily i z / z = φ (ℓ i (logDifferential2 k (ι z))) := by
    intro z hz i
    have hZNonneg3 : z ≠ 0 := (Finset.mem_filter.mp hz).2
    simp only [hDerivDual, retract_derivation_apply, compDer_apply, ← hι]
    have hD : KaehlerDifferential.D k L (ι z) = ι z • logDifferential2 k (ι z) := by
      rw [logDifferential2, smul_smul, mul_inv_cancel₀ (hIotaNe z hZNonneg3), one_smul]
    rw [hD, map_smul, smul_eq_mul, hι, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hZNonneg3]
  refine ⟨u, D, hEval60, hDerivSpec, hDerivProp, fun z hz => ?_⟩
  set A : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => derivFamily a (z i) / z i with hA
  have hDetEq : logJacobian4 derivFamily z = A.det := rfl
  have hEntriesMem : ∀ a i, A a i ∈ O := by
    intro a i
    by_cases h0 : z i = 0
    · simp [hA, h0]
    · have hMemFilter6 : z i ∈ nonzeroT := Finset.mem_filter.mpr ⟨hz i, h0⟩
      simp only [hA, of_apply, hLogDerivEq _ hMemFilter6]
      refine (hPhiSpec _ ?_).1 (hEllIntegral _ hMemFilter6 a)
      simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z i, hMemFilter6, Or.inr ⟨a, rfl⟩⟩
  have hpos : 0 < O.valuation (logJacobian4 D u) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hDerivProp)
  rw [hDz z, map_mul]
  refine ⟨mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (hDetEq ▸ det_mem_valuation_subring10 O A hEntriesMem)), fun hui hzu => ?_⟩
  obtain ⟨i0, hIndexWitness⟩ := hui
  have hValueNe2 : l (ι u0) ≠ 0 := hu0Spec ⟨u i0, hEval60 i0, hu0 i0, hIndexWitness⟩
  have hq : (fun i => l (pivot i)) ≠ 0 := by
    intro h0
    have := hV _ hIotaUZeroMem
    simp only [show ∀ i, l (pivot i) = 0 from fun i => congrFun h0 i, Rat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_sub, Valuation.map_neg] at this
    rw [hRatVal _ hValueNe2] at this
    exact lt_irrefl _ this
  refine mul_lt_of_lt_one_right hpos ?_
  rw [hDetEq]
  refine det_valuation_lt_one_of_rational_relation O hRatMem A hEntriesMem (fun i => l (pivot i)) hq fun j => ?_
  have hZNonneg3 : z j ≠ 0 := fun h => by
    have := hzu j
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hMemFilter6 : z j ∈ nonzeroT := Finset.mem_filter.mpr ⟨hz j, hZNonneg3⟩
  have hsum : ∑ i, (l (pivot i) : K) * A i j = φ (∑ i, ℓ i (logDifferential2 k (ι (z j))) * (l (pivot i) : L)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, of_apply, hLogDerivEq _ hMemFilter6]
    rw [mul_comm _ ((l (pivot i) : ℚ) : L), show ((l (pivot i) : ℚ) : L) = ι ((l (pivot i) : ℚ) : K) by simp [hι], hι,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hsum]
  refine (hPhiSpec _ ?_).2 ?_
  · simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨z j, hMemFilter6, Or.inl rfl⟩
  · have := hValuationCondition2 hValueNe2 (z j) hMemFilter6
    have hLzj : l (ι (z j)) = 0 := hl.2 _ ((hv1 _).mpr (hzu j))
    simpa [hLzj] using this

end ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation
