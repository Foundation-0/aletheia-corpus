/- Reading edition
Combines continuous normalization of configurations, local section lifting, and weighted
pointwise estimates to bound square-integrable sections after adding the canonical weight.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} {n d : ℕ}

private lemma polydisc_eq_pi_ball (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) :
    polydisc basePoint32 ρ = univ.pi fun i => ball (basePoint32 i) (ρ i) := by
  ext ζ
  simp [polydisc, dist_eq_norm]

private lemma is_open_polydisc (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) : IsOpen (polydisc basePoint32 ρ) := by
  rw [polydisc_eq_pi_ball]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma convex_polydisc (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) : Convex ℝ (polydisc basePoint32 ρ) := by
  rw [polydisc_eq_pi_ball]
  exact convex_pi fun i _ => convex_ball _ _

private lemma polydisc_subset_ball_two_mul {basePoint32 c : ComplexVec n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : basePoint32 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : polydisc basePoint32 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - basePoint32 i) + (basePoint32 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - basePoint32 i‖ + ‖basePoint32 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma injective_of_discriminant_ne_zero {y : ComplexVec d} (h : pairwiseDiffProduct y ≠ 0) : Function.Injective y := by
  intro i j hij
  by_contra hNonzero
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hNonzero, Finset.mem_univ j⟩) (by rw [hij, sub_self]))

private lemma norm_support_product (a : Fin n → ℕ) (ζ : ComplexVec n) :
    ‖supportProduct a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [supportProduct, norm_prod, Finset.prod_filter]

private lemma coord_ne_zero_of_support_product_ne_zero {a : Fin n → ℕ} {ζ : ComplexVec n} (h : supportProduct a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma monomial_ne_zero_of_support_ne_zero {a : Fin n → ℕ} {ζ : ComplexVec n} (h : ∀ i, 0 < a i → ζ i ≠ 0) :
    ∏ i, ζ i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases Nat.eq_zero_or_pos (a i) with hi | hi
    · simp [hi]
    · exact pow_ne_zero _ (h i hi)

private def normalizeFirstTwo (Y : ComplexVec (d + 2)) : ComplexVec (d + 2) := fun j => (Y j - Y 0) / (Y 1 - Y 0)

private lemma fin_one_ne_zero : (1 : Fin (d + 2)) ≠ 0 := by simp

private lemma normalize_vector_injective {Y : ComplexVec (d + 2)} (h : Function.Injective Y) :
    Function.Injective (normalizeFirstTwo Y) := by
  have hDiffNe : Y 1 - Y 0 ≠ 0 := sub_ne_zero.2 (h.ne fin_one_ne_zero)
  intro i j hij
  apply h
  have hij' : (Y i - Y 0) / (Y 1 - Y 0) = (Y j - Y 0) / (Y 1 - Y 0) := hij
  rwa [div_left_inj' hDiffNe, sub_left_inj] at hij'

private lemma normalize_vector_eq_of_smul {y Y : ComplexVec (d + 2)} {l : Fin (d + 2)} (h : y = y l • Y) (h0 : y 0 = 0)
    (h1 : y 1 = 1) : normalizeFirstTwo Y = y := by
  have hYScale : ∀ j, y j = y l * Y j := fun j => by
    have hj := congrFun h j
    rwa [Pi.smul_apply, smul_eq_mul] at hj
  have e1 : y l * Y 1 = 1 := by rw [← hYScale, h1]
  have hl : y l ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have hY0 : Y 0 = 0 := (mul_eq_zero.1 (by rw [← hYScale, h0])).resolve_left hl
  have hY1Ne : Y 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  funext j
  simp only [normalizeFirstTwo, hY0, sub_zero]
  rw [hYScale j, div_eq_iff hY1Ne]
  linear_combination (-Y j) * e1

private lemma continuous_on_normalize_vector {O : Set (ComplexVec n)} {Y : ComplexVec n → ComplexVec (d + 2)} (hY : ContinuousOn Y O)
    (hinj : ∀ ζ ∈ O, Function.Injective (Y ζ)) : ContinuousOn (fun ζ => normalizeFirstTwo (Y ζ)) O := by
  have hc : ∀ j, ContinuousOn (fun ζ => Y ζ j) O := fun j => (continuous_apply j).comp_continuousOn hY
  refine continuousOn_pi.2 fun j => ?_
  exact ((hc j).sub (hc 0)).div ((hc 1).sub (hc 0)) fun ζ hζ => sub_ne_zero.2 ((hinj ζ hζ).ne fin_one_ne_zero)

private lemma norm_sq_le_of_chart_lift [TopologicalSpace X] {X' : Type} [TopologicalSpace X'] (lift : ConfigurationSectionLifting)
    {U : BranchedDomain X n} {T : LocalChart3 X n} {y : X → ComplexVec (d + 2)} {κ φ : X → ℝ} {a : Fin n → ℕ} {π : X' → X} {e : ℕ}
    {f : X' → ℂ} {M C canonicalConst : ℝ} (hT : T.Adapted2 U) (hcover : T.V.IsCoveringOfDegree π e) (hlift : HasConfigurationCoverLift y π)
    (hy : ∀ x, y x 0 = 0 ∧ y x 1 = 1) (hmono : T.HasMonomialComparison y a)
    (hcan : ∀ ζ ∈ T.regularLocus, T.J (T.ι ζ) / supportProduct a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / supportProduct a ζ‖ ^ 2)| ≤ canonicalConst) (hC : 0 ≤ C * M)
    (hbound : ∀ (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) (τ : ComplexVec n → X'), (∀ i, 0 < ρ i) → basePoint32 ∈ T.regularLocus →
      polydisc basePoint32 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).IsLocalSection (polydisc basePoint32 ρ ∩ T.regularLocus) τ →
      (∀ ζ ∈ polydisc basePoint32 ρ ∩ T.regularLocus, π (τ ζ) = T.ι ζ) →
        ‖f (τ basePoint32)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι basePoint32)) * ‖T.J (T.ι basePoint32)‖ ^ 2)
    {z : X'} (hz : π z ∈ T.V.Ω) (hball : T.V.p (π z) ∈ ball T.c T.r) (hι : T.ι (T.V.p (π z)) = π z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp canonicalConst * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) * Real.exp (κ (π z) + φ (π z)) := by
  have hCover65 := hT.1.1
  obtain ⟨-, hr, hTSpec⟩ := hT
  set basePoint32 := T.V.p (π z)
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have hRLeR : T.r ≤ R := by linarith
  set s := T.r / R with hsDef
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 hRLeR
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : basePoint32 ∈ T.regularLocus := ⟨ball_subset_ball (by linarith) hball, hCover65.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan basePoint32 hdom
  have hGridNonzero : supportProduct a basePoint32 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖basePoint32 i‖ ≤ R := by
    intro i
    have h1 : ‖basePoint32 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖basePoint32 i‖ = ‖(basePoint32 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖basePoint32 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖basePoint32 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have hRhoPos : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (coord_ne_zero_of_support_product_ne_zero hGridNonzero h)
    · exact one_pos
  have hRhoLe : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖basePoint32 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [hsDef]; field_simp
    · linarith
  have hRhoLeNorm : ∀ i, 0 < a i → ρ i ≤ ‖basePoint32 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : polydisc basePoint32 ρ ⊆ ball T.c (2 * T.r) := polydisc_subset_ball_two_mul hr hball hRhoLe
  have hO : ∀ ζ ∈ polydisc basePoint32 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [hRhoLeNorm i hi]
  obtain ⟨l, Y, hMonoL, hYMono, hYSpec, hYProp⟩ := hmono
  have hinj : ∀ ζ ∈ polydisc basePoint32 ρ, Function.Injective (Y ζ) := by
    intro ζ hζ
    refine injective_of_discriminant_ne_zero fun hg => ?_
    have h1 := (hYProp ζ (hsub hζ)).2.1
    rw [hg, norm_zero, mul_zero] at h1
    exact monomial_ne_zero_of_support_ne_zero (hO ζ hζ) (norm_le_zero_iff.1 h1)
  have hCoverSet : T.V.IsLocalSection {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} T.ι :=
    ⟨(is_open_polydisc basePoint32 ρ).inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
      hTSpec.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩, fun ξ hξ => hTSpec.2.2 ξ ⟨hsub hξ.1, hξ.2⟩⟩
  have hFilterEq : {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} = polydisc basePoint32 ρ ∩ T.regularLocus := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hsub h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  have hmem : basePoint32 ∈ polydisc basePoint32 ρ := fun i => by simpa using hRhoPos i
  obtain ⟨τ, hτ, hTauSpec, hTauProp⟩ := lift n (d + 2) e X X' T.V y π (polydisc basePoint32 ρ) T.ι (fun ζ => normalizeFirstTwo (Y ζ)) basePoint32 z hcover
    hlift (is_open_polydisc basePoint32 ρ) (convex_polydisc basePoint32 ρ) hCoverSet (continuous_on_normalize_vector (hYMono.mono hsub) hinj)
    (fun ζ hζ => ⟨normalize_vector_injective (hinj ζ hζ),
      fun hΔ => normalize_vector_eq_of_smul (hYSpec ζ ⟨hsub hζ, hΔ⟩) (hy _).1 (hy _).2⟩) hmem hdom.2 hι.symm
  rw [hFilterEq] at hτ
  have hB := hbound basePoint32 ρ τ hRhoPos hdom hsub hτ fun ζ hζ => hTauProp ζ hζ.1 hζ.2.2
  rw [hTauSpec, hι] at hB
  rw [hι] at hκ hl
  have hProdRhoSq : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖supportProduct a basePoint32‖ ^ 2 := by
    rw [norm_support_product, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have hJSqLe : ‖T.J (π z)‖ ^ 2 ≤ Real.exp (κ (π z) + canonicalConst) * ‖supportProduct a basePoint32‖ ^ 2 := by
    have hpos : 0 < ‖T.J (π z) / supportProduct a basePoint32‖ ^ 2 := by positivity
    have hLogLe : Real.log (‖T.J (π z) / supportProduct a basePoint32‖ ^ 2) ≤ κ (π z) + canonicalConst := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 hLogLe
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖supportProduct a basePoint32‖ ^ 2 := by positivity
  have hNormBound54 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp canonicalConst * Real.exp (κ (π z) + φ (π z)) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖supportProduct a basePoint32‖ ^ 2 ≤
        C * M * Real.exp canonicalConst * Real.exp (κ (π z) + φ (π z)) * ‖supportProduct a basePoint32‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖supportProduct a basePoint32‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [hProdRhoSq]; ring
        _ ≤ C * M * Real.exp (φ (π z)) * ‖T.J (π z)‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ (π z)) * (Real.exp (κ (π z) + canonicalConst) * ‖supportProduct a basePoint32‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hJSqLe (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp canonicalConst * Real.exp (κ (π z) + φ (π z)) * ‖supportProduct a basePoint32‖ ^ 2 := by
          rw [show κ (π z) + φ (π z) = φ (π z) + κ (π z) by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have hRatioPow : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [hsDef, ← inv_pow, inv_div]
  rw [hRatioPow, mul_assoc (C * M * Real.exp canonicalConst), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hNormBound54

theorem sections_absorbed_by_canonical_shift : SectionAbsorptionReduction := by
  intro hBase common lift bound comb n d N c X _ U y κ T σ a hU hy hA v X' _ π e hπ hlift f hf
  obtain ⟨hfhol, hfzero, hfBound⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  have hComb := comb n d N c X U y κ T σ a hU hy hA
  have hφc : ContinuousOn (U.integerWeightCombination y κ v) U.Ω := (hComb v).2.1
  have hKappaCont : ContinuousOn κ U.Ω := by
    have h := (hComb (0, 0, 1)).2.1
    convert h using 1
    funext x
    simp [BranchedDomain.integerWeightCombination]
  set M : ℝ≥0 := ((U.pull π).mass2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.integerWeightCombination y κ v (π z)))).toNNReal
    with hMDef
  have hM : ((U.pull π).mass2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.integerWeightCombination y κ v (π z)))) ≤ M := by
    rw [hMDef]
    exact (ENNReal.coe_toNNReal hfBound.ne).ge
  have hSB := fun γ => bound n X U (T γ) (U.integerWeightCombination y κ v) hU (hA.covers.1 γ) hφc ((hComb v).2.2 γ)
  choose boundConst4 hConstPos9 hBoundProp2 using hSB
  choose canonicalConst hGammaBound16 using hA.canonical
  set K : Fin N → ℝ := fun γ => boundConst4 γ * M * Real.exp (canonicalConst γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with hKDef
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hA.covers.1 γ).2.1
    have := hConstPos9 γ
    positivity
  have hNormBound54 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + U.integerWeightCombination y κ v (π z)) := by
    intro z hz hZCond
    obtain ⟨γ, hb, hι⟩ := hA.covers.2 (π z) hz hZCond
    have hcover : (T γ).V.IsCoveringOfDegree π e :=
      ((hBase.change n X U (T γ).V (T γ).J hU (hA.covers.1 γ).1).2.2.2 X' π e hπ).1
    have h := norm_sq_le_of_chart_lift lift (hA.covers.1 γ) hcover hlift (fun x => (hy.2.1 x).2) (hA.monomial γ)
      (hGammaBound16 γ) (mul_nonneg (hConstPos9 γ) M.2)
      (fun basePoint32 ρ τ h1 h2 h3 h4 h5 => hBoundProp2 γ X' π e f M basePoint32 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (hZCond γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have hCover65 := (hBase.cover n X X' U π e hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (hBase.hAddition3 n X' (U.pull π) hCover65).2.2.2.2.2.1 f hfhol
  have hPiCont : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have hProdCont : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + U.integerWeightCombination y κ v (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((hKappaCont.comp hPiCont fun _ hz => hz).add (hφc.comp hPiCont fun _ hz => hz)).rexp
  have hCommon := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X' π e hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (hCommon hz) (((hfc.norm.pow 2) z hz).mono hsub) ((hProdCont z hz).mono hsub)
    fun z' hz' => hNormBound54 z' hz'.1 hz'.2

end ArithmeticCore.MilnorWood2.ArithmeticModel
