/- Reading edition
Combines conditional curve estimates and a numerical bound on two auxiliary sizes to
derive a result for a lifted growth function.
-/

module
public import P.Consequences.C.CopyEvaluationHeightAuxiliaryLemmas
import P.Consequences.I.IntegerPolynomialDegreeAndNormBounds

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData Finset

private lemma phi_add_aux_size_le {a d g e phiSize Uc : ℕ} (hΦ : phiSize ≤ a * (4 * d + 1) + (2 * g + 1) + g + e)
    (hU : Uc ≤ g * (a * (4 * d + 1)) + g * (2 * g + 1) + g * g + 2 + g) :
    phiSize + Uc ≤ (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) + g ^ 2 + 2 := by
  have h1 : (g + 1) * (a * (4 * d + 1)) ≤ (3 * g + 3) * (a * (4 * d + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h2 : (2 * g + 2) * 2 ≤ (2 * g + 2) * (4 * d + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 3 * g ^ 2 + 5 * g + 3 ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) := by
    have : (3 * g + 3) * ((2 * g + 2) * 2) ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) :=
      Nat.mul_le_mul_left _ h2
    nlinarith
  have h3 : e ≤ (3 * g + 3) * e := Nat.le_mul_of_pos_left _ (by omega)
  have hExpand : (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) = (3 * g + 3) * (a * (4 * d + 2)) +
      (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) + (3 * g + 3) * e := by ring
  have hsum : phiSize + Uc ≤ (g + 1) * (a * (4 * d + 1)) + (3 * g ^ 2 + 5 * g + 3) + e := by
    have : (g + 1) * (a * (4 * d + 1)) = g * (a * (4 * d + 1)) + a * (4 * d + 1) := by ring
    have : g * (2 * g + 1) + g * g = 3 * g ^ 2 + g := by ring
    omega
  omega

open CopyEvaluationBounds in
public theorem lifted_curve_bound_of_aux_estimates : DerivativeAndSpecializationAssembly := by
  unfold DerivativeAndSpecializationAssembly LocalBoundsAssembly LocalBoundsReduction
  intro hInv hSizeG hDegreeWitness hBalancedBounds hValuationData hInput hPowerInput3 hPow hSpecialization11 hWeightedLogSumBound hDual hDualAux4 hExcludedExists
  intro hPG hPGAux hB hDetermined hExpMul hTLe hFAux hIndepDet hGAux2 hGAuxAlt G G' hLift hComparison hCoverData hFlow hFH hHC hExists
  unfold LocalSpecializationBoundsData
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j hSizeAux hH hq hPBound hIdx hM
  classical
  have hBasisBound5 : BoundedSmoothModel 𝓑 P₀ y g H := sized_mono_height hSizeAux hH
  have hGProp : Good G := hLift.1
  obtain ⟨hlt, -, -, -, -, -⟩ := hB G hGProp
  obtain ⟨specData⟩ := hDetermined F K hSizeAux.saturated_of_lift_base 𝓑.D (𝓑.Index2 ⊕ Empty)
  obtain ⟨chartPoint, hzBound⟩ := hExpMul F K 𝓑.D (𝓑.Index2 ⊕ Empty) specData (Sum.elim q Empty.elim) (by
    rintro (b | e) f hf
    · exact (hq b).1 f hf
    · exact e.elim)
  set k' : ℕ := 2 ^ Fintype.card 𝓑.Index2 * (k + 1) - 1 with hk'
  set D₀ : ℕ := G (g + k') with hGLeD
  set D₁ : ℕ := G (g + D₀) with hDBound
  have hD0Pos : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.2 (by
    have := hlt (g + k'); omega)
  have hBound : InvariantHomogeneousSystem ⊥ (D₁.factorial ^ 2) (hankelPowerFamily specData chartPoint D₀ D₁) :=
    hPowerInput3 hTLe G hFlow F K 𝓑 P₀ y g D₀ H q specData chartPoint hBasisBound5 hq hPBound hzBound hD0Pos
  obtain ⟨Γ, hGammaCard, hGammaRep, hGammaSpec10⟩ := hHC F K 𝓑 P₀ y g H q specData chartPoint hBasisBound5 hq hPBound hzBound
  obtain ⟨e₀, he₀, D, hDSpec10, hDBound20, hφ⟩ :=
    hDegreeWitness hBalancedBounds hTLe G hFlow F K 𝓑 P₀ y g D₀ H q specData chartPoint hBasisBound5 hq hPBound hzBound hIdx hD0Pos
  set specPoly : MvPolynomial 𝓑.Index2 F := projectiveForm2 chartPoint (taylorHankelDet specData e₀ D) with hMem208
  set φ : K := MvPolynomial.aeval 𝓑.s specPoly with hPhiEq4
  set p : ℕ := D₁.factorial ^ 2 / D ^ 2 with hp
  have hDPos : 1 ≤ D := hD0Pos.trans hDSpec10
  have hDSqMul : D ^ 2 * p = D₁.factorial ^ 2 :=
    Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.dvd_factorial hDPos hDBound20) 2)
  have hHomog : specPoly.IsHomogeneous (D ^ 2) := projective_form_homogeneous chartPoint ((hTLe F K 𝓑 Empty specData).2 e₀ D).1
  have hPowMemFamily : specPoly ^ p ∈ hankelPowerFamily specData chartPoint D₀ D₁ := by
    unfold hankelPowerFamily
    exact Finset.mem_image.2 ⟨(e₀, D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he₀),
      Finset.mem_Icc.2 ⟨hDSpec10, hDBound20⟩⟩, rfl⟩
  obtain ⟨witness, hExcludedCard, hExcludedSpec, hLast⟩ :=
    hExcludedExists hBalancedBounds hTLe G G' hLift hComparison F K 𝓑 P₀ y g H q specData chartPoint hBasisBound5 hq hPBound hzBound
  set L : ℕ := 4 * D₁ with hL
  set g'' : ℕ := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
    D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) with hgDef7
  set gVal : ℕ := G g'' with hGLe24
  set N : ℕ := 2 ^ gVal * L.factorial ^ gVal with hN
  have hCardBound : Fintype.card 𝓑.Index2 ≤ g := hSizeAux.card_le
  obtain ⟨hConstZero, hMinors, hEtale, hWittRing, hSubstDeriv, hDerivDescent⟩ := weight_test_cost_bound hB hLift g k (Fintype.card 𝓑.Index2) hCardBound
  have hGrowthLe8 : G (g + D₁) + 2 * g + 1 ≤ G' (g + k) := hWittRing
  have hHNonneg : 0 ≤ H := by
    obtain ⟨b₀⟩ := hIdx
    exact (ht_nonneg5 _).trans ((hq b₀).2.2 𝓑.t (Or.inl rfl)).2
  have hPowerFamilyCard : (hankelPowerFamily specData chartPoint D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
    unfold hankelPowerFamily
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg1 : D₁.factorial ^ 2 + (hankelPowerFamily specData chartPoint D₀ D₁).card + Fintype.card 𝓑.Index2 ≤ g'' := by
    rw [hgDef7]; omega
  have hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'' := by rw [hgDef7]; omega
  have hMg : Fintype.card M + Fintype.card 𝓑.Index2 ≤ g'' := by rw [hgDef7]; omega
  have hKPrime : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.Index2 * ((k : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ Fintype.card 𝓑.Index2 * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hk']; push_cast [Nat.cast_sub h1]; ring
  have hkk' : k ≤ k' := by
    rw [hk']
    have : k + 1 ≤ 2 ^ Fintype.card 𝓑.Index2 * (k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  set gammaDerivatives : Finset K := (Γ ×ˢ Finset.range (L + 1)).image fun pair21 => 𝓑.D^[pair21.2] pair21.1 with hGammaAux7
  set cs : Finset F := Finset.univ.image (fun b => residueValue (q b) 𝓑.t) ∪
    (Finset.range (Fintype.card 𝓑.Index2 + 1)).image (fun e : ℕ => (e : F)) with hcs
  set shiftSet : Finset K := cs.image fun c => 𝓑.t - algebraMap F K c with hTs
  have hZeroMemCs : (0 : F) ∈ cs := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by simp⟩)
  set coeffSet : Finset K := specPoly.support.image fun β => algebraMap F K (specPoly.coeff β) with hCs
  set testFunctions : Finset K := gammaDerivatives ∪ shiftSet ∪ Finset.univ.image 𝓑.s ∪ coeffSet with hTestDef
  set Φ : Fin testFunctions.card → K := fun f => (testFunctions.equivFin.symm f : K) with hΦ
  have hSurj : ∀ f, f ∈ testFunctions → ∃ f', Φ f' = f := fun f hf => ⟨testFunctions.equivFin ⟨f, hf⟩, by simp [hΦ]⟩
  have hPhiMem12 : ∀ f', Φ f' ∈ testFunctions := fun f' => (testFunctions.equivFin.symm f').2
  set hh : M → P.L := fun i => P.x (.inr i) φ ^ p with hHeightBound3
  set chartValues : Finset P.L := (Finset.univ ×ˢ gammaDerivatives.filter (· ≠ 0)).image fun pair19 => P.x (.inr pair19.1) pair19.2
  set shiftValues : Finset P.L := (Finset.univ ×ˢ shiftSet).image fun pair19 => P.x (.inr pair19.1) pair19.2
  set diffValues : Finset P.L := ((Finset.univ : Finset (M × M)).filter fun pair20 => pair20.1 ≠ pair20.2).image
    fun pair20 => P.x (.inr pair20.1) 𝓑.t - P.x (.inr pair20.2) 𝓑.t
  set basisDet : P.L := (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det with hDetNonzero
  set 𝒰 : Finset P.L := chartValues ∪ shiftValues ∪ diffValues ∪ {basisDet, 1} ∪ Finset.univ.image hh with h𝒰
  set Ξ : M → Finset P.L := fun i =>
    ((Γ ×ˢ Finset.range L).filter fun pair21 => 𝓑.D^[pair21.2 + 1] pair21.1 ≠ 0).image
      (fun pair21 => P.x (.inr i) (𝓑.D^[pair21.2] pair21.1)) ∪ shiftSet.image (P.x (.inr i)) with hFiltrationRelation
  refine ⟨testFunctions.card, Φ, Γ, 𝒰, witness, Ξ, hh, D₁.factorial ^ 2, N, ∅, ?_, ?_, ?_, ?_, ?_, hExcludedCard, hExcludedSpec, ?_, ?_,
    by positivity, by positivity, ?_, by simp, ?_⟩
  ·
    have hGPrimeBound : (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) := hMinors
    have hDerivativeCard : gammaDerivatives.card ≤ G g * (4 * D₁ + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul hGammaCard (by rw [hL])
    have hCsCard : cs.card ≤ 2 * g + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun b => residueValue (q b) 𝓑.t).card ≤ g :=
        Finset.card_image_le.trans (by simpa using hCardBound)
      have h2 : ((Finset.range (Fintype.card 𝓑.Index2 + 1)).image fun e : ℕ => (e : F)).card ≤ g + 1 :=
        Finset.card_image_le.trans (by simpa using hCardBound)
      omega
    have hShiftCard : shiftSet.card ≤ 2 * g + 1 := Finset.card_image_le.trans hCsCard
    have hSCard : (Finset.univ.image 𝓑.s).card ≤ g := Finset.card_image_le.trans (by simpa using hCardBound)
    have hCoeffCard : coeffSet.card ≤ (D₁ ^ 2 + 1) ^ g := by
      refine Finset.card_image_le.trans ((card_support_le_of_homogeneous hHomog).trans ?_)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left hDBound20 2) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hCardBound)
    have hTestCard : testFunctions.card ≤ G g * (4 * D₁ + 1) + (2 * g + 1) + g + (D₁ ^ 2 + 1) ^ g := by
      rw [hTestDef]
      have := Finset.card_union_le (gammaDerivatives ∪ shiftSet ∪ Finset.univ.image 𝓑.s) coeffSet
      have := Finset.card_union_le (gammaDerivatives ∪ shiftSet) (Finset.univ.image 𝓑.s)
      have := Finset.card_union_le gammaDerivatives shiftSet
      omega
    have hUc : 𝒰.card ≤ g * (G g * (4 * D₁ + 1)) + g * (2 * g + 1) + g * g + 2 + g := by
      have e1 : chartValues.card ≤ g * (G g * (4 * D₁ + 1)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM ((Finset.card_filter_le _ _).trans hDerivativeCard)
      have e2 : shiftValues.card ≤ g * (2 * g + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM hShiftCard
      have hPairCard : diffValues.card ≤ g * g := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul hM hM
      have hPairSetCard : ({basisDet, 1} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have hImageCard : (Finset.univ.image hh).card ≤ g := Finset.card_image_le.trans (by simpa using hM)
      rw [h𝒰]
      have := Finset.card_union_le (chartValues ∪ shiftValues ∪ diffValues ∪ {basisDet, 1}) (Finset.univ.image hh)
      have := Finset.card_union_le (chartValues ∪ shiftValues ∪ diffValues) {basisDet, 1}
      have := Finset.card_union_le (chartValues ∪ shiftValues) diffValues
      have := Finset.card_union_le chartValues shiftValues
      omega
    exact (phi_add_aux_size_le hTestCard hUc).trans hGPrimeBound
  ·
    intro f'
    have hf := hPhiMem12 f'
    generalize Φ f' = f at hf ⊢
    have hLinearBound3 : 2 * g + 1 ≤ G' (g + k) := by omega
    have hOneLe30 : (1 : ℝ) ≤ G' (g + k) := by exact_mod_cast (by omega : 1 ≤ G' (g + k))
    have hHeightScale2 : ∀ {a : ℝ}, a ≤ H → a ≤ (G' (g + k) : ℝ) * (1 + H) := fun ha => le_mul_one_add_of_le2 ha hHNonneg hOneLe30
    simp only [hTestDef, Finset.mem_union] at hf
    rcases hf with ((hf | hf) | hf) | hf
    ·
      obtain ⟨⟨f₀, m⟩, hfm, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hf₀, hm⟩ := Finset.mem_product.1 hfm
      rw [Finset.mem_range] at hm
      have hgLeG : g ≤ G g := (hlt g).le
      have hOneLeG : (1 : ℝ) ≤ G g := by exact_mod_cast (by have := hlt g; omega : 1 ≤ G g)
      have hDegreeBound : DegreeLe2 P₀ (G g) := ⟨hSizeAux.degree.1.trans hgLeG, fun i => (hSizeAux.degree.2 i).trans hgLeG⟩
      have hHeightBound : height2 P₀ ≤ G g * (1 + H) := le_mul_one_add_of_le2 (hSizeAux.height_le.trans hH) hHNonneg hOneLeG
      have hR := hSizeG hInv F K P₀ 𝓑.t y f₀ 𝓑.D (G g) (G g * (1 + H)) hSizeAux.model 𝓑.hTrans4 hDegreeBound hHeightBound
        (hGammaRep f₀ hf₀) m
      simp only at hR
      set R : ℕ := arithmeticBound^[4] (G g + 1) with hRDef
      have hm' : m + 1 ≤ 4 * D₁ + 1 := by rw [hL] at hm; omega
      have hCompBound : R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) := hEtale
      have hRmBound : R * (m + 1) ≤ G' (g + k) := by
        calc R * (m + 1) ≤ R * (4 * D₁ + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hm'
          _ ≤ R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := hCompBound
      exact degree_compatible_mono hR hRmBound (weighted_log_bound_le hHNonneg hm' hCompBound)
    ·
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
      have hHtLe : ht c ≤ H ⊔ (g : ℝ) := by
        rcases Finset.mem_union.1 hc with hc | hc
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact le_sup_of_le_left ((hq b).2.2 𝓑.t (Or.inl rfl)).2
        · obtain ⟨e', hOneLeE4, rfl⟩ := Finset.mem_image.1 hc
          rw [Finset.mem_range] at hOneLeE4
          refine le_sup_of_le_right ((ht_natCast_le e').trans ?_)
          exact_mod_cast (by omega : e' ≤ g)
      refine degree_compatible_mono (degreeCompatible_param_sub_const 𝓑.t y c hHtLe) (by omega) ?_
      refine sup_le (hHeightScale2 le_rfl) ?_
      exact le_mul_one_add_of_le (by exact_mod_cast (by omega : g ≤ G' (g + k))) (Nat.cast_nonneg _) hHNonneg
    ·
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      have h1 := degreeCompatible_param_pow_mul hHNonneg (hBasisBound5.basis a.1).2 (a.2 : ℕ)
      have hIdxLe : (a.2 : ℕ) ≤ g := by
        have := a.2.2; have := hSizeAux.hSuccDegreeLePow a.1; omega
      exact degree_compatible_mono h1 (by omega) (hHeightScale2 le_rfl)
    ·
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hf
      have hβ := hFH F K 𝓑 P₀ y g H q specData chartPoint hBasisBound5 hq hPBound hzBound e₀ he₀ D β
      refine degree_compatible_mono (represents_const 𝓑.t y _ hβ) (Nat.zero_le _) ?_
      have hIndepDet : G (g + D) ≤ G' (g + k) := (hGProp.1 (by omega : g + D ≤ g + D₁)).trans (by omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIndepDet) (by linarith)
  · exact hGammaCard.trans hDerivDescent
  · intro f hf
    refine ⟨hSurj f ?_, degree_compatible_mono (hGammaRep f hf) hDerivDescent ?_⟩
    · simp only [hTestDef, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, 0), Finset.mem_product.2
        ⟨hf, Finset.mem_range.2 (Nat.succ_pos _)⟩, rfl⟩)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDerivDescent) (by linarith)
  ·
    have hPolyBounds3 : PolynomialBoundProperties := polynomial_bound_properties
    have hOneLe30 : 1 ≤ G' (g + k) := by omega
    have hFactorialBound3 : D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) := hSubstDeriv
    set W : M × Fin testFunctions.card → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hCast2
    have hW : ∀ i f (hf : f ∈ testFunctions), W (i, testFunctions.equivFin ⟨f, hf⟩) = P.x (.inr i) f := fun i f hf => by
      simp [hCast2, hΦ]
    have hinj : ∀ i, Function.Injective (P.x (.inr i)) := fun i => (P.x (.inr i)).toRingHom.injective
    have hNonzero2 : ∀ i f (hf : f ∈ testFunctions), f ≠ 0 → P.x (.inr i) f ≠ 0 ∧
        QuotOfSize2 (G' (g + k)) W (P.x (.inr i) f) := fun i f hf hNe74 => by
      refine ⟨(map_ne_zero_iff _ (hinj i)).2 hNe74, ?_⟩
      have h := quotOfSize_of_bounded W (MvPolynomial.X (i, testFunctions.equivFin ⟨f, hf⟩))
        ((hPolyBounds3 _ Empty 1 0 0 0).2.2.1 (i, testFunctions.equivFin ⟨f, hf⟩))
      rw [MvPolynomial.aeval_X, hW] at h
      exact quotOfSize_mono2 h hOneLe30
    have hTMem : 𝓑.t - algebraMap F K 0 ∈ testFunctions := by
      simp only [hTestDef, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨0, hZeroMemCs, rfl⟩)))
    intro u hu
    simp only [h𝒰, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((((hu | hu) | hu) | hu | hu) | hu)
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      obtain ⟨hf, hNe74⟩ := Finset.mem_filter.1 hf
      exact hNonzero2 i f (by simp only [hTestDef, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hf))) hNe74
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      refine hNonzero2 i f (by simp only [hTestDef, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hf))) ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      refine sub_ne_zero.2 fun h => 𝓑.transcendental ?_
      rw [h]; exact isAlgebraic_algebraMap c
    · obtain ⟨⟨i, l⟩, hiMem, rfl⟩ := Finset.mem_image.1 hu
      have hil : i ≠ l := (Finset.mem_filter.1 hiMem).2
      refine ⟨copies_param_sub_ne_zero hIndepDet 𝓑 P (fun h => hil (Sum.inr_injective h)), ?_⟩
      have hb := (hPolyBounds3 (M × Fin testFunctions.card) Empty 1 1 (MvPolynomial.X (i, testFunctions.equivFin ⟨_, hTMem⟩))
        (-MvPolynomial.X (l, testFunctions.equivFin ⟨_, hTMem⟩))).2.2.2.2.2.1 ((hPolyBounds3 _ Empty 1 0 0 0).2.2.1 _)
        ((hPolyBounds3 _ Empty 1 1 (MvPolynomial.X (l, testFunctions.equivFin ⟨_, hTMem⟩)) 0).2.2.2.2.1
          ((hPolyBounds3 _ Empty 1 0 0 0).2.2.1 _))
      have h := quotOfSize_mono2 (quotOfSize_of_bounded W _ hb) (by omega : 1 + 1 ≤ G' (g + k))
      rw [map_add, map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hW, hW, ← sub_eq_add_neg,
        map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero, sub_zero, sub_zero] at h
      exact h
    · rw [hu]
      refine ⟨copy_basis_det_ne_zero hIndepDet hFAux 𝓑 P j, ?_⟩
      have hs : ∀ b, 𝓑.s b ∈ testFunctions := fun b => by simp [hTestDef]
      have hb := (hPolyBounds3 (M × Fin testFunctions.card) 𝓑.Index2 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun b c => MvPolynomial.X (j c, testFunctions.equivFin ⟨_, hs b⟩))
        (fun b c => (hPolyBounds3 _ Empty 1 0 0 0).2.2.1 _)
      have h := quotOfSize_mono2 (g' := G' (g + k)) (quotOfSize_of_bounded W _ hb) (by
        have : Fintype.card 𝓑.Index2 * (1 + Fintype.card 𝓑.Index2) ≤ g * (g + 1) := by
          rw [add_comm 1]; exact Nat.mul_le_mul hCardBound (by omega)
        omega)
      have he : (Matrix.of fun b c => MvPolynomial.X (j c, testFunctions.equivFin ⟨_, hs b⟩)).map
          (MvPolynomial.aeval (R := ℤ) W) = Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b) := by
        ext b c; simp [hW]
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he] at h
      exact h
    · rw [hu]
      refine ⟨one_ne_zero, ?_⟩
      have hb := (hPolyBounds3 (M × Fin testFunctions.card) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      have h := quotOfSize_mono2 (g' := G' (g + k)) (quotOfSize_of_bounded W _ hb) (Nat.zero_le _)
      simpa using h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ (hinj i)).2 hφ), ?_⟩
      obtain ⟨a₀⟩ := hIdx
      have hs : ∀ b, 𝓑.s b ∈ testFunctions := fun b => by simp [hTestDef]
      have hConstMem9 : ∀ β ∈ specPoly.support, algebraMap F K (specPoly.coeff β) ∈ testFunctions := fun β hβ => by
        simp only [hTestDef, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨β, hβ, rfl⟩)
      let indexMap : (𝓑.Index2 →₀ ℕ) → M × Fin testFunctions.card := fun β =>
        if h : β ∈ specPoly.support then (i, testFunctions.equivFin ⟨_, hConstMem9 β h⟩) else (i, testFunctions.equivFin ⟨_, hs a₀⟩)
      have h := quotOfSize_pow_aeval_homogeneous hPolyBounds3 (P.x (.inr i)) 𝓑.s specPoly hHomog W (fun a => (i, testFunctions.equivFin ⟨_, hs a⟩)) indexMap
        (fun a => hW i _ _) (fun β hβ => by simp only [indexMap, dif_pos hβ]; exact hW i _ _) p
      refine quotOfSize_mono2 h ?_
      have hp1 : p ≤ D₁.factorial ^ 2 := Nat.div_le_self _ _
      have hDSqLe : D ^ 2 ≤ D₁ ^ 2 := Nat.pow_le_pow_left hDBound20 2
      have hCardPow : (D ^ 2 + 1) ^ Fintype.card 𝓑.Index2 ≤ (D₁ ^ 2 + 1) ^ g :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hCardBound)
      have hcd : Fintype.card 𝓑.Index2 * D ^ 2 ≤ g * D₁ ^ 2 := Nat.mul_le_mul hCardBound hDSqLe
      calc p * (1 + Fintype.card 𝓑.Index2 * D ^ 2 + (D ^ 2 + 1) ^ Fintype.card 𝓑.Index2)
          ≤ D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ G' (g + k) := by omega
  ·
    intro i u hu
    simp only [hFiltrationRelation, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hu
    rcases hu with ⟨⟨f, m⟩, ⟨⟨hf, hm⟩, hm1⟩, rfl⟩ | ⟨f, hf, rfl⟩
    · have hm0 : 𝓑.D^[m] f ≠ 0 := fun h0 => hm1 (by rw [Function.iterate_succ_apply', h0, map_zero])
      have hmem : ∀ m', m' ≤ L → 𝓑.D^[m'] f ≠ 0 → P.x (.inr i) (𝓑.D^[m'] f) ∈ 𝒰 := fun m' hm' h0 => by
        have hPairMem12 : (i, 𝓑.D^[m'] f) ∈ (Finset.univ ×ˢ gammaDerivatives.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m'), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, h0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, hPairMem12, rfl⟩))))
      refine ⟨hmem m hm.le hm0, ?_, copy_mem_sub_self P _ _⟩
      simp only [P.pdOnVars, ↓reduceIte]
      rw [← Function.iterate_succ_apply' 𝓑.D m f]
      exact hmem (m + 1) hm hm1
    · have hInU4 : P.x (.inr i) f ∈ 𝒰 := by
        have hPairMem12 : (i, f) ∈ (Finset.univ ×ˢ shiftSet) := Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, hPairMem12, rfl⟩))))
      refine ⟨hInU4, ?_, copy_mem_sub_self P _ _⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [P.pdOnVars, ↓reduceIte, map_sub, 𝓑.hTrans4, Derivation.map_algebraMap, sub_zero, map_one]
      simp [h𝒰]
  · intro i; simp [h𝒰]
  · exact hConstZero
  ·
    intro x z hx hz hU
    haveI : Nonempty M := ⟨j (Classical.arbitrary _)⟩
    have hTestMem : ∀ i, ∀ f ∈ testFunctions, f ∈ (x i).1 := fun i f hf => by
      obtain ⟨f', rfl⟩ := hSurj f hf; exact (hx i).2.2 f'
    have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a =>
      hTestMem i _ (by simp [hTestDef])
    have hstab : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1 := fun i => (hx i).2.1.1
    have hValNe : ∀ i f, f ∈ (x i).1 → P.x (.inr i) f ∈ 𝒰 → residueValue (x i) f ≠ 0 := fun i f hf hu => by
      have h := hz.mem (.inr i) f hf
      simp only [Sum.elim_inr] at h
      rw [← h.2]; exact hU _ hu
    have hDetNe : (Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)).det ≠ 0 := by
      have hm : ∀ b c, (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)) b c ∈ z.A := fun b c => by
        have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
        simp only [Sum.elim_inr] at h
        exact h.1
      have hd := hU basisDet (by simp [h𝒰])
      rw [hDetNonzero, (det_mem_and_val_det3 z _ hm).2] at hd
      convert hd using 2
      ext b c
      have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
      simp only [Sum.elim_inr] at h
      simp [h.2]
    have hAbsBound : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ), (∀ i, ∀ f ∈ Γ, w (residueValue (x i) f) ≤ ν) →
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) → (∀ i, 0 < μ i) →
        ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (residueValue (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
          residueValue (x i) (𝓑.D^[m] f) ≠ 0 ∧
            w (residueValue (x i) (𝓑.D^[m + 1] f) / residueValue (x i) (𝓑.D^[m] f)) ≤ μ i := by
      intro w μ ν hΛ hMapXiB hμ i f hf
      have hIterMem : ∀ m ≤ L, 𝓑.D^[m] f ∈ testFunctions := fun m hm => by
        simp only [hTestDef, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_product.2
          ⟨hf, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩, rfl⟩)))
      refine ⟨hTestMem i f (by simpa using hIterMem 0 (Nat.zero_le _)), hΛ i f hf, fun m hm hm0 => ?_⟩
      have hmem : 𝓑.D^[m] f ∈ (x i).1 := hTestMem i _ (hIterMem m hm.le)
      have hIterU : P.x (.inr i) (𝓑.D^[m] f) ∈ 𝒰 := by
        have hPairMem12 : (i, 𝓑.D^[m] f) ∈ (Finset.univ ×ˢ gammaDerivatives.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, hm0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, hPairMem12, rfl⟩))))
      have hNonzero : residueValue (x i) (𝓑.D^[m] f) ≠ 0 := hValNe i _ hmem hIterU
      refine ⟨hNonzero, ?_⟩
      by_cases h1 : 𝓑.D^[m + 1] f = 0
      · have : residueValue (x i) (𝓑.D^[m + 1] f) = 0 := by
          rw [h1]
          have h0 := ((hBalancedBounds F K).1 (x i)).choose_spec.2.1 0
          simpa using h0
        rw [this, zero_div, map_zero]; exact (hμ i).le
      · have hu : P.x (.inr i) (𝓑.D^[m] f) ∈ Ξ i := by
          simp only [hFiltrationRelation, Finset.mem_union]
          exact Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hf, Finset.mem_range.2 hm⟩, h1⟩, rfl⟩)
        have := hMapXiB i _ hu
        rwa [val_logDerivative_copy hz i hmem (hstab i _ hmem) hNonzero, ← Function.iterate_succ_apply' 𝓑.D m f] at this
    have hValOne : ∀ i, residueValue (x i) 1 = 1 := fun i => by
      have h1 := ((hBalancedBounds F K).1 (x i)).choose_spec.2.1 1
      simpa using h1
    have hTs : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        ∀ i (c : F), c ∈ cs → residueValue (x i) 𝓑.t ≠ c ∧ w (residueValue (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ hMapXiB i c hc
      have hShiftMem : 𝓑.t - algebraMap F K c ∈ shiftSet := Finset.mem_image.2 ⟨c, hc, rfl⟩
      have hmem : 𝓑.t - algebraMap F K c ∈ (x i).1 := hTestMem i _ (by
        simp only [hTestDef, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hShiftMem)))
      have hValueSubConst : residueValue (x i) (𝓑.t - algebraMap F K c) = residueValue (x i) 𝓑.t - c := by
        obtain ⟨ψ, hψ, hc', -⟩ := (hBalancedBounds F K).1 (x i)
        have ht : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have hConstMem9 : algebraMap F K c ∈ (x i).1 := (x i).2.1 c
        have e := hψ (⟨_, ht⟩ - ⟨_, hConstMem9⟩)
        rw [map_sub, hψ, hψ, hc'] at e
        exact e.symm
      have hInU4 : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ 𝒰 := by
        have hPairMem12 : (i, 𝓑.t - algebraMap F K c) ∈ (Finset.univ ×ˢ shiftSet) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, hShiftMem⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, hPairMem12, rfl⟩))))
      have hNonzero := hValNe i _ hmem hInU4
      have hne' := hNonzero
      rw [hValueSubConst] at hne'
      refine ⟨sub_ne_zero.1 hne', ?_⟩
      have hu : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ Ξ i := by
        simp only [hFiltrationRelation, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨_, hShiftMem, rfl⟩)
      have hb := hMapXiB i _ hu
      have hD1 : 𝓑.D (𝓑.t - algebraMap F K c) = 1 := by
        rw [map_sub, 𝓑.hTrans4, Derivation.map_algebraMap, sub_zero]
      rw [val_logDerivative_copy hz i hmem (hstab i _ hmem) hNonzero, hValueSubConst, hD1, hValOne, one_div] at hb
      exact hb
    have hValueMemCs : ∀ b, residueValue (q b) 𝓑.t ∈ cs := fun b =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    have hNatCastMemCs : ∀ e ≤ Fintype.card 𝓑.Index2, ((e : ℕ) : F) ∈ cs := fun e he =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (Nat.lt_succ_of_le he), rfl⟩)
    have hWeightedBound2 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) →
        ∀ i (c : F), (∃ l ≠ i, c = residueValue (x l) 𝓑.t) ∨ (∃ j, c = residueValue (q j) 𝓑.t) ∨
          (∃ e ≤ Fintype.card 𝓑.Index2, c = (e : ℕ)) → residueValue (x i) 𝓑.t ≠ c ∧ w (residueValue (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ hMapXiB hd i c hc
      rcases hc with ⟨l, hl, rfl⟩ | ⟨b, rfl⟩ | ⟨e, he, rfl⟩
      · have hti : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have htMem : 𝓑.t ∈ (x l).1 := ((hx l).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have h1 := hz.mem (.inr i) _ hti
        have h2 := hz.mem (.inr l) _ htMem
        simp only [Sum.elim_inr] at h1 h2
        have hsub : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = residueValue (x i) 𝓑.t - residueValue (x l) 𝓑.t := by
          rw [val_sub6 z h1.1 h2.1, h1.2, h2.2]
        have hDiffMem : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ 𝒰 := by
          have hPairMem12 : (i, l) ∈ (Finset.univ : Finset (M × M)).filter fun pair20 => pair20.1 ≠ pair20.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hl h.symm⟩
          simp only [h𝒰, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, hPairMem12, rfl⟩)))
        have hNonzero := hU _ hDiffMem
        rw [hsub] at hNonzero
        refine ⟨sub_ne_zero.1 hNonzero, ?_⟩
        have := hd i l hl
        rwa [hsub] at this
      · exact hTs w μ hMapXiB i _ (hValueMemCs b)
      · exact hTs w μ hMapXiB i _ (hNatCastMemCs e he)
    obtain ⟨c, m, e, hSpec, hb⟩ := nonarch_inverse_eval_bound hPG hWeightedLogSumBound hSpecialization11 hBalancedBounds hPow hGAux2 hGAuxAlt hTLe hDual G hGProp.1 hExists 𝓑 y H
      q specData chartPoint Γ g k k' D₀ D₁ g'' gVal hGammaSpec10 le_rfl hD0Pos hKPrime hBound hg1 hg2 le_rfl M P j hM hMg x z
      (fun i => (hx i).2.1) hz hsx hDetNe
    have hLambdaOneLe : 1 ≤ gVal := Nat.one_le_iff_ne_zero.2 (by have := hlt g''; omega)
    have hFactDvd : L.factorial ∣ N := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    refine ⟨c, m, e, hSpec, fun w μ hw hμ => ⟨fun ν hν _ hΛ hMapXiB => ⟨fun i => ?_, fun hd a i => ?_⟩,
      fun hna hS1 hN1 hLast2 => ⟨fun i => ?_, ?_⟩⟩⟩
    ·
      obtain ⟨θ, hThetaLe, hGAux, hThetaCoeff, hThetaMulLower⟩ := hWeightedLogSumBound F w L gVal hw
      have hCardUnit : Fintype.card Unit ≤ g := by
        have := Fintype.card_pos (α := 𝓑.Index2); simp; omega
      obtain ⟨S, hS, hSetSpec6⟩ := subst_form_coeff_mem_restriction hPG hSpecialization11 hBalancedBounds hPow hGAux2 hGAuxAlt hTLe G hGProp.1 𝓑 q specData chartPoint Γ g k' D₀ D₁
        hGammaSpec10 le_rfl hD0Pos Unit (fun _ => x i) hCardUnit (fun _ => hstab i) w (fun _ => μ i) ν θ
        (fun _ => hμ i) hν hThetaLe hGAux hThetaCoeff (fun _ => hAbsBound w μ ν hΛ hMapXiB hμ i) (by
          intro u c hc
          rcases hc with ⟨l, hl, -⟩ | ⟨b, rfl⟩ | ⟨e', hOneLeE4, rfl⟩
          · exact absurd (Subsingleton.elim l u) hl
          · exact hTs w μ hMapXiB i _ (hValueMemCs b)
          · exact hTs w μ hMapXiB i _ (hNatCastMemCs e' hOneLeE4))
      have hThetaBound18 := abs_aeval_pow_le_of_restriction w S (μ i) ν θ (fun α ρ l a => hS α ρ l a) hHomog
        (fun a => residueValue (x i) (𝓑.s a)) (hSetSpec6 _ hPowMemFamily)
      have hValCoord : ∀ a, z.val (coordinateValue P (.inr i) a) = residueValue (x i) (𝓑.s a) := fun a => by
        have h := hz.mem (.inr i) _ (hsx i a)
        simp only [Sum.elim_inr] at h
        exact h.2
      have hValPow : z.val (hh i) = MvPolynomial.aeval (fun a => residueValue (x i) (𝓑.s a)) specPoly ^ p := by
        simp only [hHeightBound3]
        rw [val_pow_aeval_copy hBalancedBounds hz i (hsx i) specPoly p]
        simp_rw [hValCoord]
      rw [hValPow, map_pow]
      rw [map_pow, hDSqMul] at hThetaBound18
      have hThetaPow : θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) ≤ θ ^ gVal :=
        pow_le_pow_right₀ hThetaLe (hg2.trans (hlt g'').le)
      have hρ : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) ≤ ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
      have hν' : ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hν hρ
      have hMuPow : 0 ≤ μ i ^ (D₁.factorial ^ 2) := pow_nonneg (hμ i).le _
      have hNuPow : 0 ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := hThetaBound18
        _ ≤ (max 1 (w (N : F)) * max 1 (w (N : F)⁻¹)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) := by
            gcongr
            · exact hThetaPow.trans (by simpa [hN] using hThetaMulLower)
    · exact (hb w μ hw hμ).1 ν hν (hAbsBound w μ ν hΛ hMapXiB hμ) (hWeightedBound2 w μ hMapXiB hd) a i
    ·
      have hFactAbs : w (L.factorial : F) = 1 := abs_natCast_eq_one_of_dvd w hna hFactDvd hN1
      have hc1 : ∀ β, w (specPoly.coeff β) ≤ 1 := fun β =>
        hLast w L hna hS1 hFactAbs e₀ he₀ D β (by rw [hL]; omega)
      have := abs_val_pow_aeval_le hBalancedBounds hz i (hsx i) w hna hHomog hc1 (hμ i).le (hLast2 i) p
      rwa [hDSqMul] at this
    · have hFactAbs : w (L.factorial : F) = 1 := abs_natCast_eq_one_of_dvd w hna hFactDvd hN1
      exact (hb w μ hw hμ).2 hna (fun e' hOneLeE4 D' β hD' => hLast w L hna hS1 hFactAbs e' hOneLeE4 D' β (by rw [hL]; omega))
        hLast2

end ArithmeticResults.Curves2
