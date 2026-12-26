/- Reading edition
Controls the weight of a renamed Witt polynomial multiplied by zeroth coordinate powers
and uses its evaluation formula to derive an adapted rescaling identity.
-/

import P.Vojta.C.CombinedFrameCoefficientBounds

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar
    ArithmeticCore.UniformSelection.Approximation3 ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open Fintype (card)
open ArithmeticCore.V.FourPointHypotheses.AdaptedRescalingRepresentation

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def adaptedRescalingPoly {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : CoordPolynomial K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    CoordPolynomial K fun _ : SystemVarIndex ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma X_pow_mem_weight_at_most_of_level_zero {ι : Type} {K : Type} [Field K] (v : CoordIndex fun _ : ι => m + 1)
    (hWitness : v.1.2 = 0) (a : ℕ) :
    (X v : CoordPolynomial K fun _ : ι => m + 1) ^ a ∈ weightAtMost p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [mem_weightAtMost_iff]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : CoordIndex (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * coordWeight p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, hWitness, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma prod_X_pow_mem_weight_at_most_of_level_zero {ι κ : Type} {K : Type} [Field K] (v : κ → CoordIndex fun _ : ι => m + 1)
    (hWitness : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : CoordPolynomial K fun _ : ι => m + 1) ^ b j) ∈
      weightAtMost p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [mem_weightAtMost_iff]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : CoordPolynomial K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [indexWeight]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mul_mem_weightAtMost (X_pow_mem_weight_at_most_of_level_zero (p := p) (K := K) (v j) (hWitness j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma rename_mem_weight_at_most_of_injective {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : CoordPolynomial K fun _ : ι => m + 1} (hR : R ∈ weightAtMost p _ K 1 γ) :
    (rename (fun v : CoordIndex (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      CoordIndex fun _ : ζ => m + 1)) R : CoordPolynomial K fun _ : ζ => m + 1) ∈ weightAtMost p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := mem_weightAtMost_iff.1 hR
  refine mem_weightAtMost_iff.2 ?_
  have hinj : Function.Injective (fun v : CoordIndex (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      CoordIndex fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [indexWeight]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma adapted_rescaling_poly_mem_weight_at_most {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : CoordPolynomial K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ weightAtMost p _ K 1 γ) :
    adaptedRescalingPoly (m := m) c a b R₀ ∈ weightAtMost p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : CoordPolynomial K fun _ : SystemVarIndex ι r' r => m + 1) ∈ weightAtMost p _ K 1 0 := by
    rw [mem_weightAtMost_iff]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [indexWeight]
  have h1 := mul_mem_weightAtMost (mul_mem_weightAtMost (mul_mem_weightAtMost hC (X_pow_mem_weight_at_most_of_level_zero (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : SystemVarIndex ι r' r => m + 1) rfl a))
    (prod_X_pow_mem_weight_at_most_of_level_zero (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      CoordIndex fun _ : SystemVarIndex ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (rename_mem_weight_at_most_of_injective (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma ev_adapted_rescaling_poly {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : CoordPolynomial K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : CoordinateFamily p (SystemVarIndex ι r' r) S) :
    ev K _ z (adaptedRescalingPoly (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold adaptedRescalingPoly
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact AuxiliaryTheory.CoordinateModels.WittPolynomials.ev_X z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact AuxiliaryTheory.CoordinateModels.WittPolynomials.ev_X z _
  · exact aeval_rename _ _ _

private lemma mem_weight_at_most_of_le18 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : CoordPolynomial K dep} (h : R ∈ weightAtMost p dep K ω γ) (hγ : γ ≤ γ') : R ∈ weightAtMost p dep K ω γ' := by
  rw [mem_weightAtMost_iff] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma rescaling_identity_of_mul_eq {F : Type} [Field F] {chartValue b U E invE n1 nFactor nProduct X
    normalizedP pDenominator pProduct rhsFactor chartMultiplier : F}
    (hR : U * (chartMultiplier * chartValue) = X * rhsFactor) (hMp : chartMultiplier * pProduct = E * nFactor) (hEMulInv : E * invE = 1)
    (h12 : n1 * nFactor = nProduct) (hP : normalizedP * pDenominator = pProduct) (hβ : b * nProduct * U = X * pDenominator)
    (hNonzero : U * E * nFactor * pDenominator ≠ 0) : chartValue = b * (invE * n1 * normalizedP * rhsFactor) := by
  apply mul_left_cancel₀ hNonzero
  linear_combination (-(U * pDenominator * chartValue)) * hMp + (pDenominator * pProduct) * hR -
    (U * nFactor * n1 * normalizedP * pDenominator * b * rhsFactor) * hEMulInv - (U * b * rhsFactor * normalizedP * pDenominator) * h12 -
    (U * b * rhsFactor * nProduct) * hP - (pProduct * rhsFactor) * hβ

end Section

private lemma sum_mul_div_eq_mul_sum {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem adapted_rescaling_of_leading_form_bounds : AdaptedRescalingFromLeadingFormBounds := by
  intro hInv hNO hSpec hCReal p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ hJac hx hA hν
    hSpanning θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨hQNonneg, hQBound, hImageLe, hLogQ⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := exists_specialization_root x Q hQNonneg
  have hT := adapted_substitution_ne_zero_of_ne_zero hInv Q x A ν w hx hw hA hSpanning hP
  set T := ratio_scalar_descends p m (adaptedMatrix x ν) (coordinateSubmodule p m w (shift p m x Q)) with hTDef
  obtain ⟨I, hI, hIMax⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => slotDegree p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → adaptedMatrix x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, slotDegree p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := exists_support_of_substitution _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold coordinateSubmodule at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := exists_coeff_bound_le x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (hQBound c hc l))
  have hper : ∀ k : Fin r, slotDegree p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' hNonzero
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact hNonzero (by simp [adaptedMatrix, hl]))
    simpa using this
  have hSumDegLe : ∑ i, slotDegree p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (evalWittPolynomial p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have hNOInst := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w hImageLe
    (fun i j _ => by rw [hρ i]) hJac htan hw I hI
  have hInrDegLower : ∀ j : Fin r, l' * p ^ m ≤ slotDegree p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => slotDegree p I (.inr k))
      (Finset.mem_univ j)
    have hEraseInrDegLe : ∑ k ∈ Finset.univ.erase j, slotDegree p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have hWeightLe : indexWeight p 1 I ≤ θ := by
    rw [AdaptedRescalingRepresentation.indexWeight_eq_sum, div_le_iff₀ hpos]
    exact_mod_cast hSumDegLe
  refine ⟨adaptedCoeff (p := p) (m := m) K σ r' r w Q I, adaptedCoeff_mem_weightAtMost D w Q hQBound I, ?_, ?_⟩
  · rw [ev_adaptedCoeff]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ hCond he₀
  obtain ⟨R₀, hR₀, hRProp⟩ := hCReal p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (hLogQ e ε N hCond) hWeightLe
  refine ⟨adaptedRescalingPoly (m := m) ((e₀ : K)⁻¹ ^ (∑ i, slotDegree p I i)) (θ * p ^ m - ∑ a, slotDegree p I (.inl a))
    (fun j => slotDegree p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine mem_weight_at_most_of_le18 (adapted_rescaling_poly_mem_weight_at_most _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, slotDegree p I (.inl a) + ∑ j, (slotDegree p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (slotDegree p I (.inr j) - l' * p ^ m) ≤ ∑ j, slotDegree p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, slotDegree p I (.inr j) ≤ ∑ i, slotDegree p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, slotDegree p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have hDegRatioLe : (((θ * p ^ m - ∑ a, slotDegree p I (.inl a) +
        ∑ j, (slotDegree p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at hDegRatioLe ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy hxExt hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', CoordinateFamily.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have hShiftMap : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := evalWitt_algHom (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : RationalPairAbove p m w (shift p m x' Q) := hShiftMap ▸ interval_lift_map _ hw
  have hwI := linear_subst_weight_bound (p := p) (m := m) (adaptedMatrix x ν) w _ I hI
  have hR := hRProp Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := hxExt
  choose leftBaseCoeffs hLeftCoeffs using hA1
  choose rightBaseCoeffs rightPrimeCoeffs rightCoeffs hEntryOne hcNonzeroAux hRightCoeffs using hA2
  set E : Ω' := (e₀ : Ω') with hEDef6
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * rightPrimeCoeffs j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * rightCoeffs j i / π₀ (some j)) a) b
  let coeffMat : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * leftBaseCoeffs a' k) (fun j => E * rightBaseCoeffs j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (adaptedMatrix x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * coeffMat k a := by
    funext l a
    have hxCoeffZero : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', CoordinateFamily.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := hLeftCoeffs a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * leftBaseCoeffs a k) := by
        rw [← h]
        field_simp
      rw [hxCoeffZero, hY]
      simp only [Fintype.sum_sum_type, adaptedMatrix, M, coeffMat, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := hRightCoeffs j l
      simp only at h
      have hPiSomeNeZero : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * rightBaseCoeffs j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * rightPrimeCoeffs j a +
            Sum.elim (fun _ => 0) (rightCoeffs j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [hxCoeffZero, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, adaptedMatrix, M, coeffMat]
        simp only [sum_mul_div_eq_mul_sum]
        ring
      · simp [Fintype.sum_sum_type, adaptedMatrix, M, coeffMat]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sum_mul_div_eq_mul_sum]
        ring
  have hTermProp : ratio_scalar_descends p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (coordinateSubmodule p m w (shift p m x' Q)) =
      ratio_scalar_descends p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, hShiftMap, ← coordinateSubmodule_map,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw hA
        Ω' _ coeffMat, hTDef, map_witt_substitution, linearSubstitution_comp]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, hcNonzeroAux j i (by rw [Fin.lt_def]; omega)]
  have hMapSpec := triangular_derivative_sum hSpec (T.map (algebraMap Ω Ω')) I M
    (fun I' h => hIMax I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [hTermProp, hMapSpec, MvPolynomial.coeff_map] at hR
  have hBetaCoeffPow := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at hBetaCoeffPow
  rw [ev_adaptedCoeff, ev_adapted_rescaling_poly]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at hBetaCoeffPow
  have hPiNeZero : ∀ o, π₀ o ≠ 0 := hπ
  have hSumInlDegLe : ∑ a, slotDegree p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ hSumDegLe
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ slotDegree p I i) * ∏ j, π₀ (some j) ^ slotDegree p I (.inr j) =
      E ^ (∑ i, slotDegree p I i) * π₀ none ^ (∑ a, slotDegree p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ slotDegree p I (.inr j) * π₀ (some j) ^ slotDegree p I (.inr j) =
        E ^ slotDegree p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, hEntryOne, mul_one]
      field_simp [hPiNeZero (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine rescaling_identity_of_mul_eq hR hMp (E := E ^ (∑ i, slotDegree p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, slotDegree p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel hSumInlDegLe]) ?_ hBetaCoeffPow ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (slotDegree p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ slotDegree p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (hInrDegLower j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (hPiNeZero none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => hPiNeZero (some j)

end ArithmeticCore.V.FourPointHypotheses
