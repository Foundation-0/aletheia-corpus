/- Reading edition
Combines valuation and interpolation bounds to construct a common negative threshold for
two normalized families formed from differential minors and cubic correction terms.
-/

import P.Arithmetic.O.OcticApproximateDerivativeEstimates
import P.Arithmetic.P.PairedFamilyMaximumPrinciple

noncomputable section
namespace ArithmeticCore.GaussNorm.NormalizedMinorFamilies
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.CoverLemmas ArithmeticCore.GaussNorm.ComplexDegreeBound ArithmeticCore.GaussNorm.OcticDerivativeEstimates

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem place_const_eq_one7 {u : Valuation F Γ} (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (ι c) = 1 :=
  eq_of_dim_and_order_eq ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, dim_one15])
    (by rw [hu.2, valuation_order_one5])

theorem dim_max_one_base_value (S : DirectionalValuationSystem 2 K F D) {t : F} (ht : t ≠ 0) : size2 (max 1 (S.projectedUnitValuation t)) = max 0 (size2 (S.projectedUnitValuation t)) := by
  have hTNe : S.projectedUnitValuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.projectedUnitValuation t) 1 with h | h
  · rw [max_eq_left h, dim_one15, max_eq_left (dim_nonpos_of_le_one hTNe h)]
  · have := EdgeMaximumPrinciple.dim_le_of_le18 one_ne_zero hTNe h
    rw [dim_one15] at this
    rw [max_eq_right h, max_eq_right this]

theorem order_max_one_base_value (S : DirectionalValuationSystem 2 K F D) (t : F) : secondaryOrder (max 1 (S.projectedUnitValuation t)) = 0 := by
  rcases le_total (S.projectedUnitValuation t) 1 with h | h
  · rw [max_eq_left h, valuation_order_one5]
  · rw [max_eq_right h, S.real2]

theorem base_bound_of_interp_nonpos (S : DirectionalValuationSystem 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : adjustedDim S g t k ≤ 0) :
    S.projectedUnitValuation g ≤ max 1 (S.projectedUnitValuation t) ^ k := by
  have hBaseNe : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hMaxNe2 : max 1 (S.projectedUnitValuation t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold adjustedDim at h
  have l : size2 (S.projectedUnitValuation g) ≤ size2 (max 1 (S.projectedUnitValuation t) ^ k) := by rw [dim_pow hMaxNe2, dim_max_one_base_value S ht]; linarith
  refine (le_iff_dim_lt_or_eq_and_order_ge2 hBaseNe (pow_ne_zero _ hMaxNe2)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [valuation_order_pow14 hMaxNe2, order_max_one_base_value, mul_zero, S.real2]⟩

section exists_neg_threshold_minor_families
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {pairing_radical_bound : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

theorem div_algebra_map_mem {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / ι c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem exists_neg_threshold_minor_families (C : Complex 2 K F D base pairing_radical_bound) (core : Core C) (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation)
    (hs : BaseHypotheses D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : twoPowNeg (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {yCoord5 shift17 : F} (hy0 : yCoord5 ∈ degreeBounded K (a 1) 3)
    (hy1 : shift17 ∈ degreeBounded K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, normalizedDigitCombo D a la i j ∈ base) (hyb : yCoord5 ∈ base ∧ shift17 ∈ base)
    (hT : ∀ δ, a 1 ∈ pairing_radical_bound δ ∧ (a 1)⁻¹ ∈ pairing_radical_bound δ ∧ ι (8 * κ / π) ∈ pairing_radical_bound δ ∧ (∀ i, a i ∈ pairing_radical_bound δ) ∧
      (∀ i j, normalizedDigitCombo D a la i j ∈ pairing_radical_bound δ) ∧ (ι κ * PencilCoords.weightedLogDerivMinor D δ a 3 / ι la - yCoord5) / ι π ∈ pairing_radical_bound δ ∧
      (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π ∈ pairing_radical_bound δ) :
    ∃ θ < 0, EdgeMaximumPrinciple.StructuralData C (fun δ => (ι κ * PencilCoords.weightedLogDerivMinor D δ a 3 / ι la - yCoord5) / ι π) (a 1) 3 θ ∧
      EdgeMaximumPrinciple.StructuralData C (fun δ => (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π) (a 1) 3 θ := by
  have n := hs.matched3.ne
  have hNOne := n 1
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.matched3.bracket_ne_zero 1 3 (by decide) (by
    rw [derivativeBracket, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have hCoordLeMax : ∀ z i, (C.S z).projectedUnitValuation (a i) ≤ max 1 ((C.S z).projectedUnitValuation (a 1)) := fun z i => by
    have := adjusted_dim_nonpos C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (gaErr hs i)
      (fun x hx => dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 (n i)) (gauss_coord_le_one (C.S x) hx hs i)) z
    simpa using base_bound_of_interp_nonpos (C.S z) 1 (n i) hNOne this
  have bp : ∀ z i j, (C.S z).projectedUnitValuation (normalizedDigitCombo D a la i j) ≤ max 1 ((C.S z).projectedUnitValuation (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show normalizedDigitCombo D a la i i = 0 by simp [normalizedDigitCombo, derivativeBracket]]; rw [Valuation.map_zero]; exact zero_le'
    have p0 : normalizedDigitCombo D a la i j ≠ 0 := div_ne_zero (hs.matched3.bracket_ne_zero j i (Ne.symm hij)) hla
    have := adjusted_dim_nonpos C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (normalized_bracket_mem_degree_two hs i j)
      (fun x hx => dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact base_bound_of_interp_nonpos (C.S z) 2 p0 hNOne this
  have hPlaceLe2 : ∀ u : Valuation F Γ, IsGeometricValuation K u → u (ι κ) ≤ 1 := fun u hu => by
    have := degreeBounded.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have hMem3_2 : ∀ δ, (fun δ => (ι κ * PencilCoords.weightedLogDerivMinor D δ a 3 / ι la - yCoord5) / ι π) δ ∈ pairing_radical_bound δ ∧ a 1 ∈ pairing_radical_bound δ ∧
      (a 1)⁻¹ ∈ pairing_radical_bound δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have hMem1_2 : ∀ δ, (fun δ => (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π) δ ∈ pairing_radical_bound δ ∧ a 1 ∈ pairing_radical_bound δ ∧
      (a 1)⁻¹ ∈ pairing_radical_bound δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have hSubalgebra2 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (ι κ * PencilCoords.weightedLogDerivMinor D δ a 3 / ι la - yCoord5) / ι π) δ ∈ R := fun R hR δ hRBound16 => by
    have hm := minor_and_octic_delta_mem R δ hRBound16 (fun i => hR _ (hab i)) 3
    exact div_algebra_map_mem (R.sub_mem (div_algebra_map_mem (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have hSubalgebra : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π) δ ∈ R := fun R hR δ hRBound16 => by
    have hm := minor_and_octic_delta_mem R δ hRBound16 (fun i => hR _ (hab i)) 1
    show (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π ∈ R
    rw [show -(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) = -(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) * (a 1)⁻¹ / ι la by ring]
    exact div_algebra_map_mem (R.sub_mem (div_algebra_map_mem (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have hValuationProp2 : ∀ (δ : F → F) (u : Valuation F Γ), IsGeometricValuation K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (ι κ * PencilCoords.weightedLogDerivMinor D δ a 3 / ι la - yCoord5) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨hFirstConj, -⟩ := minor_pair_cubic_place_bound hs δ u hu hδ
    show u ((ι κ * PencilCoords.weightedLogDerivMinor D δ a 3 / ι la - yCoord5) / ι π) ≤ _
    rw [map_div₀, place_const_eq_one7 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, place_const_eq_one7 hu hs.ne, div_one, u.map_mul]
    calc u (ι κ) * u (PencilCoords.weightedLogDerivMinor D δ a 3) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (hPlaceLe2 u hu) hFirstConj
      _ = max 1 (u (a 1)) ^ 3 := by rw [place_const_eq_one7 hu hs.ne, one_mul, one_mul]
  have hValuationProp : ∀ (δ : F → F) (u : Valuation F Γ), IsGeometricValuation K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := minor_pair_cubic_place_bound hs δ u hu hδ
    show u ((-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π) ≤ _
    rw [show -(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) = -(ι κ * (PencilCoords.weightedLogDerivMinor D δ a 1 / a 1)) / ι la by ring]
    rw [map_div₀, place_const_eq_one7 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, place_const_eq_one7 hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u (ι κ) * u (PencilCoords.weightedLogDerivMinor D δ a 1 / a 1) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (hPlaceLe2 u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [place_const_eq_one7 hu hs.ne, one_mul, one_mul]
  by_cases hKappa20 : κ = 0
  · subst hKappa20
    refine ⟨-1, by norm_num, ⟨hMem3_2, hSubalgebra2, hValuationProp2, fun z d => Or.inl ?_⟩, ⟨hMem1_2, hSubalgebra, hValuationProp, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have hEightNe : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have hRatioNe : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero hEightNe hKappa20) hπ
  have hcc : ∀ z, size2 ((C.S z).projectedUnitValuation (ι (8 * κ / π))) = size2 ((C.S C.root).projectedUnitValuation (ι (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        size2 ((C.S y).projectedUnitValuation (ι (8 * κ / π))) = size2 ((C.S C.root).projectedUnitValuation (ι (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := size2 ((C.S C.root).projectedUnitValuation (ι (8 * κ / π))) with hθ
  have hCoeffValNe : ∀ z, (C.S z).projectedUnitValuation (ι (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hRatioNe)
  have hThetaNeg : θ < 0 := by
    have hMuFourth : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (dyadic_scale_pos2 _).le hμ 4
      rwa [dyadic_scale_pow_eq_half_pow _ 4 1 (by norm_num), pow_one] at this
    have hNormEight : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), hNormEight]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have hRoot := valuation_lt_of_norm_lt (hN C.root) lt
    rw [map_one, Valuation.map_one] at hRoot
    rcases (dim_nonpos_of_le_one (hCoeffValNe _) hRoot.le).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_of_dim_and_order_eq (hCoeffValNe _) one_ne_zero (by rw [h, dim_one15]) (by rw [(C.S C.root).real2, valuation_order_one5])) hRoot.ne
  have hEightNeF : (8 : F) ≠ 0 := by rw [← map_ofNat ι 8]; exact (map_ne_zero _).2 hEightNe
  have hScaleEq20 : ∀ (z : C.V) (x m : F), x = ι (8 * κ / π) * (m / ι (8 * la)) →
      (C.S z).projectedUnitValuation m ≤ (C.S z).projectedUnitValuation (ι (8 * la)) * max 1 ((C.S z).projectedUnitValuation (a 1)) ^ 3 →
      (C.S z).projectedUnitValuation x = 0 ∨ size2 ((C.S z).projectedUnitValuation x) ≤ θ + (3 : ℕ) * max 0 (size2 ((C.S z).projectedUnitValuation (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have hMaxNe : max 1 ((C.S z).projectedUnitValuation (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hEightLaNe : (C.S z).projectedUnitValuation (ι (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero hEightNe hs.ne))
    have b : (C.S z).projectedUnitValuation x ≤ (C.S z).projectedUnitValuation (ι (8 * κ / π)) * max 1 ((C.S z).projectedUnitValuation (a 1)) ^ 3 := by
      rw [hx, (C.S z).projectedUnitValuation.map_mul, map_div₀ (C.S z).projectedUnitValuation]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 hEightLaNe), mul_comm]; exact hm
    have := EdgeMaximumPrinciple.dim_le_of_le18 ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (hCoeffValNe z) (pow_ne_zero _ hMaxNe)) b
    rw [dim_mul20 (hCoeffValNe z) (pow_ne_zero _ hMaxNe), dim_pow hMaxNe, dim_max_one_base_value (C.S z) hNOne, hcc z] at this
    exact this
  refine ⟨θ, hThetaNeg, ⟨hMem3_2, hSubalgebra2, hValuationProp2, fun z d => ?_⟩, ⟨hMem1_2, hSubalgebra, hValuationProp, fun z d => ?_⟩⟩
  · have hMinorVar := (minor_pair_cubic_variation_bound (C.S z) hs _ (le_max_left _ _) (hCoordLeMax z) (bp z) d).1
    refine hScaleEq20 z _ _ ?_ hMinorVar
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have hMinorVar := (minor_pair_cubic_variation_bound (C.S z) hs _ (le_max_left _ _) (hCoordLeMax z) (bp z) d).2
    have e := hScaleEq20 z (-((fun δ => (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π) ((C.S z).δ d) -
      (fun δ => (-(ι κ * PencilCoords.weightedLogDerivMinor D δ a 1) / (a 1 * ι la) - shift17) / ι π) (C.S z).δ0)) _ ?_ hMinorVar
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end exists_neg_threshold_minor_families

end ArithmeticCore.GaussNorm.NormalizedMinorFamilies
