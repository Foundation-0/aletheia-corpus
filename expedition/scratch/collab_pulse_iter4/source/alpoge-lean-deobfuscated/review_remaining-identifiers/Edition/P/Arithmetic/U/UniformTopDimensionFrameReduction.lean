/- Reading edition
Combines valuation estimates, coordinate permutations and dimension comparisons to
establish the frame reduction for uniform top dimension under the translation, choice and
selection hypotheses.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace frame_reduction_uniform_top_dimension

theorem dim_coe5 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [size2, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem valuation_order_coe5 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [secondaryOrder, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem dim_mul22 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, dim_coe5, dim_coe5, dim_coe5, toAdd_mul]
  rfl

theorem dim_inv {x : Γ} (hx : x ≠ 0) : size2 x⁻¹ = -size2 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, dim_coe5, dim_coe5, toAdd_inv]
  rfl

theorem lt_of_dim_lt2 {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [dim_coe5, dim_coe5] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem dim_le_of_le3 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (lt_of_dim_lt2 hx (not_le.mp c)))

theorem dim_max {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (max x y) = max (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (dim_le_of_le3 hx h)]
  · rw [max_eq_left h, max_eq_left (dim_le_of_le3 hy h)]

theorem max_eq_zero_iff {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def SameZeroAndDim (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ size2 x = size2 y

theorem SameZeroAndDim.refl2 (x : Γ) : SameZeroAndDim x x := ⟨Iff.rfl, rfl⟩

theorem SameZeroAndDim.symm {x y : Γ} (h : SameZeroAndDim x y) : SameZeroAndDim y x := ⟨h.1.symm, h.2.symm⟩

theorem SameZeroAndDim.trans {x y z : Γ} (h : SameZeroAndDim x y) (h' : SameZeroAndDim y z) : SameZeroAndDim x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem SameZeroAndDim.mul {x y x' y' : Γ} (h : SameZeroAndDim x x') (h' : SameZeroAndDim y y') : SameZeroAndDim (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [dim_mul22 hx hy, dim_mul22 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem SameZeroAndDim.inv2 {x x' : Γ} (h : SameZeroAndDim x x') : SameZeroAndDim x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [dim_inv hx, dim_inv (mt h.1.mpr hx), h.2]

theorem SameZeroAndDim.div7 {x y x' y' : Γ} (h : SameZeroAndDim x x') (h' : SameZeroAndDim y y') : SameZeroAndDim (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.inv2

theorem SameZeroAndDim.pow {x x' : Γ} (h : SameZeroAndDim x x') (n : ℕ) : SameZeroAndDim (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact SameZeroAndDim.refl2 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem SameZeroAndDim.max {x y x' y' : Γ} (h : SameZeroAndDim x x') (h' : SameZeroAndDim y y') : SameZeroAndDim (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [max_eq_zero_iff, max_eq_zero_iff, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [dim_max hx hy, dim_max (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem SameZeroAndDim.finset_sup4 {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, SameZeroAndDim (f i) (g i)) :
    SameZeroAndDim (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact SameZeroAndDim.refl2 _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem dim_max_eq_of_packed {x y c : Γ} (h : SameZeroAndDim x y) : size2 (max x c) = size2 (max y c) := by
  have := (h.max (SameZeroAndDim.refl2 c)).2
  exact this

theorem packed_valuation_of_extension {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) : SameZeroAndDim (S.w d g) (S.projectedUnitValuation g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem eq_of_dim_eq_of_valuation_order_eq3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : size2 x = size2 y) (h2 : secondaryOrder x = secondaryOrder y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [dim_coe5, dim_coe5] at h1
  rw [valuation_order_coe5, valuation_order_coe5, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem valuation_dim_eq_of_specialization {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine eq_of_dim_eq_of_valuation_order_eq3 (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.real2]
  have := S.const d 2
  rwa [map_ofNat] at this

end frame_reduction_uniform_top_dimension

namespace frame_reduction_uniform_top_dimension

theorem valuation_order_mul28 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, valuation_order_coe5, valuation_order_coe5, valuation_order_coe5, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem valuation_order_inv2 {x : Γ} (hx : x ≠ 0) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, valuation_order_coe5, valuation_order_coe5, toAdd_inv]
  rfl

theorem dim_lt_of_lt_of_valuation_order_zero {x y : Γ} (hx : x ≠ 0) (h0x : secondaryOrder x = 0) (hyAux15 : secondaryOrder y = 0) (h : x < y) :
    size2 x < size2 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (dim_le_of_le3 hx h.le) with h' | h'
  · exact h'
  · exact absurd (eq_of_dim_eq_of_valuation_order_eq3 hx hy h' (h0x.trans hyAux15.symm)) h.ne

theorem packed_le_transfer {x y x' y' : Γ} (hx : SameZeroAndDim x x') (hy : SameZeroAndDim y y') (hy0 : y ≠ 0)
    (h : size2 x < size2 y) : x' < y' :=
  lt_of_dim_lt2 (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, SameZeroAndDim (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem packed_coordinate_norm : SameZeroAndDim (maxCoordValuation w a) (maxCoordValuation w' a) := SameZeroAndDim.finset_sup4 _ fun i _ => hw (a i)

theorem packed_derivative_norm : SameZeroAndDim (normalizedBracketSup D w a) (normalizedBracketSup D w' a) :=
  (SameZeroAndDim.finset_sup4 _ fun _ _ => hw _).div7 ((packed_coordinate_norm hw a).pow 2)

theorem packed_normalized_derivative : SameZeroAndDim (normalizedBracketPairMax D w a) (normalizedBracketPairMax D w' a) :=
  ((hw _).max (hw _)).div7 ((packed_coordinate_norm hw a).pow 2)

theorem packed_coordinate_bound : SameZeroAndDim (pairMaxRatio w a) (pairMaxRatio w' a) := by
  unfold pairMaxRatio
  refine SameZeroAndDim.div7 ?_ (packed_coordinate_norm hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have hFirstZero := h1.1.mp e1
      rw [e1, hFirstZero, min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have hSecondZero := h2.1.mp e2
      rw [e2, hSecondZero, min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have hNormNe11 := mt h2.1.mpr e2
    rcases lt_trichotomy (size2 (max (w (a 0)) (w (a 1)))) (size2 (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (lt_of_dim_lt2 e2 l).le,
        min_eq_left (packed_le_transfer h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (lt_of_dim_lt2 e1 l).le,
        min_eq_right (packed_le_transfer h2 h1 e1 l).le, h2.2]

theorem packed_quadratic_norm : SameZeroAndDim (firstPairMaxRatio w a) (firstPairMaxRatio w' a) := ((hw _).max (hw _)).div7 (packed_coordinate_norm hw a)

theorem packed_auxiliary_norm : SameZeroAndDim (normalizedOcticDifference w a) (normalizedOcticDifference w' a) := (hw _).div7 ((packed_coordinate_norm hw a).pow 8)

theorem packed_dominance_transfer_bound : SameZeroAndDim (normalizedFirstMinor D w a) (normalizedFirstMinor D w' a) := (hw _).div7 ((packed_coordinate_norm hw a).pow 2)

theorem packed_combined_generator (k : Fin 4) : SameZeroAndDim (normalizedCubicMinor D w δ a k) (normalizedCubicMinor D w' δ a k) :=
  (hw _).div7 ((packed_coordinate_norm hw a).pow 3)

theorem packed_c_var : SameZeroAndDim (normalizedCubicMinorSup D w δ a) (normalizedCubicMinorSup D w' δ a) := SameZeroAndDim.finset_sup4 _ fun k _ => packed_combined_generator D hw δ a k

theorem packed_derivative_bound : SameZeroAndDim (octicPairingBoundTerm D w a) (octicPairingBoundTerm D w' a) :=
  (((packed_derivative_norm D hw a).pow 4).mul ((packed_auxiliary_norm hw a).pow 2)).div7
    (((packed_quadratic_norm hw a).pow 4).mul ((packed_auxiliary_norm hw a).max ((hw 4).mul ((packed_quadratic_norm hw a).pow 8))))

end
end frame_reduction_uniform_top_dimension

namespace frame_reduction_uniform_top_dimension

def SmallPrimaryBound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  primaryBoundSquared D w δ b ≤ (w 2 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) ^ 2

theorem secondary_bound_eq_ite {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    secondaryBound D w δ b = if SmallPrimaryBound D w δ b then normalizedBracketPairMax D w b * normalizedBracketSup D w b else chartBoundSup D w δ b := by
  unfold secondaryBound; exact if_congr Iff.rfl rfl rfl

theorem selection_coordinate_identity {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : selectedColumn a ζ (0, false) = a := by
  simp [selectedColumn, swapPairsIf, reorderCoordinates]

theorem swap_pairs_apply3 {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    swapPairs3 b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem swap_pairs_index_involutive (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem coordinate_norm_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [swap_pairs_apply3]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (swapPairs3 b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [swap_pairs_apply3, swap_pairs_index_involutive] at this
    exact this

theorem derivative_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    derivativeBracket D (swapPairs3 b) i j =
      derivativeBracket D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [derivativeBracket, swap_pairs_apply3]

theorem derivative_norm_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : normalizedBracketSup D w (swapPairs3 b) = normalizedBracketSup D w b := by
  unfold normalizedBracketSup
  rw [coordinate_norm_swap_pairs]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [derivative_swap_pairs]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [derivative_swap_pairs, swap_pairs_index_involutive] at this
    exact this

theorem quadratic_bound_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : normalizedBracketPairMax D w (swapPairs3 b) = normalizedBracketPairMax D w b := by
  unfold normalizedBracketPairMax
  rw [coordinate_norm_swap_pairs, show derivativeBracket D (swapPairs3 b) 0 1 = derivativeBracket D b 2 3 from rfl,
    show derivativeBracket D (swapPairs3 b) 2 3 = derivativeBracket D b 0 1 from rfl, max_comm]

theorem generator_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    normalizedBracketPairMax D w (swapPairsIf s b) * normalizedBracketSup D w (swapPairsIf s b) = normalizedBracketPairMax D w b * normalizedBracketSup D w b := by
  cases s
  · rfl
  · show normalizedBracketPairMax D w (swapPairs3 b) * normalizedBracketSup D w (swapPairs3 b) = _
    rw [quadratic_bound_swap_pairs, derivative_norm_swap_pairs]

theorem c_var_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    SameZeroAndDim (normalizedBracketPairMax D (S.w d) (selectedColumn a ζ (i, s)) * normalizedBracketSup D (S.w d) (selectedColumn a ζ (i, s)))
      (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a ζ (i, s0)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i, s0))) := by
  unfold selectedColumn
  rw [generator_swap_pairs, generator_swap_pairs]
  exact (packed_normalized_derivative D (packed_valuation_of_extension S d) _).mul (packed_derivative_norm D (packed_valuation_of_extension S d) _)

theorem permuted_coordinate_apply {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    kleinFourPermute k (swapPairs3 b) = kleinFourPermute (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem permuted_coordinate_involutive {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    kleinFourPermute k b = kleinFourPermute (k + 2) (swapPairs3 b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem derivative_permuted_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    chartBoundSup D w δ (selectedColumn a ζ (i, s)) = chartBoundSup D w δ (selectedColumn a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => chartBound5 D w δ (kleinFourPermute k (swapPairsIf true (reorderCoordinates ζ i a)))) =
      Finset.univ.sup (fun k => chartBound5 D w δ (kleinFourPermute k (swapPairsIf false (reorderCoordinates ζ i a))))
    simp only [swapPairsIf, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [permuted_coordinate_apply]
      exact Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k (reorderCoordinates ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [permuted_coordinate_involutive]
      exact Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k (swapPairs3 (reorderCoordinates ζ i a))))
        (Finset.mem_univ _)

theorem val_eq_one_of_pow_eight_eq_neg_one3 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd hMulLe33 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd hMulLe33 (one_lt_pow₀ h (by norm_num)).ne'

theorem valuation_pair_le_norm {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (selectedColumn a ζ q i) ≤ maxCoordValuation w a := by
  have hle : ∀ j, w (a j) ≤ maxCoordValuation w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [selectedColumn, swapPairsIf, reorderCoordinates, swapPairs3, hζ, hle]

theorem valuation_quadratic_le_norm_sq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (hNonzero : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : firstPairMaxRatio w (selectedColumn a ζ q) < 1) :
    w (selectedColumn a ζ q 0) < maxCoordValuation w a ∧ w (selectedColumn a ζ q 1) < maxCoordValuation w a := by
  have hb : maxCoordValuation w (selectedColumn a ζ q) ≤ maxCoordValuation w a := Finset.sup_le fun i _ => valuation_pair_le_norm w a ζ hζ q i
  have hM : 0 < maxCoordValuation w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNonzero 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (selectedColumn a ζ q 0) ≤ maxCoordValuation w (selectedColumn a ζ q) :=
    Finset.le_sup (f := fun i => w (selectedColumn a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (selectedColumn a ζ q 1) ≤ maxCoordValuation w (selectedColumn a ζ q) :=
    Finset.le_sup (f := fun i => w (selectedColumn a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : maxCoordValuation w (selectedColumn a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < maxCoordValuation w (selectedColumn a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem coordinate_norm_ne_zero {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem derivative_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : NondegenerateSolution D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < maxCoordValuation w a) : False := by
  obtain ⟨hPermZero2, -, hSupEq15⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have hValA : w (a hPermZero2) = maxCoordValuation w a := hSupEq15.symm
  have hk : hPermZero2 = k := by
    by_contra c; exact absurd hValA (h hPermZero2 c).ne
  subst hk
  have e := hs.eq
  have key : w (a hPermZero2 ^ 8) < maxCoordValuation w a ^ 8 := by
    fin_cases hPermZero2 <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (coordinate_norm_ne_zero w (h 1 (by decide)))
        (coordinate_norm_ne_zero w (h 2 (by decide)))) (coordinate_norm_ne_zero           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (coordinate_norm_ne_zero w (h 0 (by decide)))
        (coordinate_norm_ne_zero w (h 3 (by decide)))) (coordinate_norm_ne_zero           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (coordinate_norm_ne_zero w (h 0 (by decide)))
        (coordinate_norm_ne_zero w (h 3 (by decide)))) (coordinate_norm_ne_zero           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (coordinate_norm_ne_zero w (h 1 (by decide)))
        (coordinate_norm_ne_zero w (h 2 (by decide)))) (coordinate_norm_ne_zero           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [hValA] at key
  exact lt_irrefl _ key

theorem derivative_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : NondegenerateSolution D a)
    (q q' : Fin 3 × Bool) (h : firstPairMaxRatio w (selectedColumn a ζ q) < 1) (h' : firstPairMaxRatio w (selectedColumn a ζ q') < 1) : q = q' := by
  have hw := val_eq_one_of_pow_eight_eq_neg_one3 w ζ hζ
  obtain ⟨h0, h1⟩ := valuation_quadratic_le_norm_sq w a ζ hw hs.ne q h
  obtain ⟨hFirstNorm, hEighthPowEq⟩ := valuation_quadratic_le_norm_sq w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [selectedColumn, swapPairsIf, reorderCoordinates, swapPairs3, hw] at h0 h1 hFirstNorm hEighthPowEq <;>
    try rfl
  all_goals first
    | (exfalso; refine derivative_coordinate_bound w a hs 0 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine derivative_coordinate_bound w a hs 1 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine derivative_coordinate_bound w a hs 2 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine derivative_coordinate_bound w a hs 3 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)

theorem normalized_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) : secondaryOrder (maxCoordValuation S.projectedUnitValuation b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (b i))
  show secondaryOrder (Finset.univ.sup fun i => S.projectedUnitValuation (b i)) = 0
  rw [hi]
  exact S.real2 _

theorem derivative_norm_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (h0 : firstPairMaxRatio S.projectedUnitValuation b ≠ 0) : secondaryOrder (firstPairMaxRatio S.projectedUnitValuation b) = 0 := by
  have hN : maxCoordValuation S.projectedUnitValuation b ≠ 0 := by
    intro e; apply h0; unfold firstPairMaxRatio; rw [e, div_zero]
  have hM : max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) ≠ 0 := by
    intro e; apply h0; unfold firstPairMaxRatio; rw [e, zero_div]
  have hOrdMaxZero : secondaryOrder (max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1))) = 0 := by
    rcases max_choice (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) with e | e <;> rw [e] <;> exact S.real2 _
  unfold firstPairMaxRatio
  rw [div_eq_mul_inv, valuation_order_mul28 hM (inv_ne_zero hN), valuation_order_inv2 hN, hOrdMaxZero, normalized_pair_bound S b]
  simp

theorem generator_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : firstPairMaxRatio S.projectedUnitValuation b < 1) : firstPairMaxRatio (S.w d) b < 1 := by
  have hs : SameZeroAndDim (firstPairMaxRatio (S.w d) b) (firstPairMaxRatio S.projectedUnitValuation b) := packed_quadratic_norm (fun g => packed_valuation_of_extension S d g) b
  by_cases h0 : firstPairMaxRatio S.projectedUnitValuation b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : secondaryOrder (1 : Γ) = 0 := by simpa using S.real2 1
  have hl := dim_lt_of_lt_of_valuation_order_zero h0 (derivative_norm_bound S b h0) h1 h
  exact packed_le_transfer hs.symm (SameZeroAndDim.refl2 1) one_ne_zero hl

theorem combined_generator_le_c_var {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedRowDerivativeMinor D a (fun i => y i + φ * D (a i) + e i) k = deletedRowDerivativeMinor D a y k + deletedRowDerivativeMinor D a e k := by
  simp only [deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem deleted_row_minor_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D a e k = e (k.succAbove 2) * derivativeBracket D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * derivativeBracket D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * derivativeBracket D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem quadratic_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (deletedRowDerivativeMinor D a e k) ≤
      c * maxCoordValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
  rw [deleted_row_minor_eq]
  have hM : ∀ i s t, w (e i * derivativeBracket D a s t) ≤
      c * maxCoordValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem specialization_generator_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) b k - scaledDeletedRowMinor D S.δ0 b k) ≤ S.projectedUnitValuation 8 * (normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.projectedUnitValuation (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : scaledDeletedRowMinor D (S.δ d) b k - scaledDeletedRowMinor D S.δ0 b k =
      4 * deletedRowDerivativeMinor D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold scaledDeletedRowMinor; rw [hcol, combined_generator_le_c_var]; ring
  have hAux8 := quadratic_derivative_bound D S.projectedUnitValuation b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.projectedUnitValuation 2) k hφ'
  have hMulLe33 : S.projectedUnitValuation 8 = S.projectedUnitValuation 4 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, hMulLe33, mul_assoc]
  refine mul_le_mul_right (hAux8.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : maxCoordValuation S.projectedUnitValuation b = 0
  · simp [h0]
  · apply le_of_eq
    unfold normalizedBracketSup
    rw [show maxCoordValuation S.projectedUnitValuation b ^ 3 = maxCoordValuation S.projectedUnitValuation b ^ 2 * maxCoordValuation S.projectedUnitValuation b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem size_max_sup_eq_of_pointwise {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, size2 (max (f i) c) = size2 (max (g i) c)) :
    size2 (max (s.sup f) c) = size2 (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (max_eq_zero_iff.mp m).2
    rw [e, e, dim_max (n _) (n _), dim_max (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem generator_sup_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, size2 (max (chartBound5 D w δ (kleinFourPermute k b)) c) = size2 (max (chartBound5 D w' δ' (kleinFourPermute k b)) c)) :
    size2 (max (chartBoundSup D w δ b) c) = size2 (max (chartBoundSup D w' δ' b) c) :=
  size_max_sup_eq_of_pointwise _ _ _ hc fun k _ => h k

theorem normalized_generator_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) : secondaryOrder (maxCoordValuation S.projectedUnitValuation c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.projectedUnitValuation (c i)
  unfold maxCoordValuation; rw [e]; exact S.real2 _

theorem specialization_sup_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = maxCoordValuation (S.w d) c) : S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation c := by
  have hs := packed_coordinate_norm (packed_valuation_of_extension S d) c
  by_cases h0 : c i = 0
  · have e : maxCoordValuation (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.projectedUnitValuation (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have hBlockScale : maxCoordValuation S.projectedUnitValuation c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ i)) zero_le)
  refine eq_of_dim_eq_of_valuation_order_eq3 n0 hBlockScale ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.real2, normalized_generator_bound]

theorem max_mul_val_eq_of_mul_val_sub_le {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have hWitness : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at hWitness
      exact (mul_le_mul_right hWitness r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at hWitness
      exact (mul_le_mul_right hWitness r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem max_mul_val_eq_of_val_sub_lt {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem derivative_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (localFactor2 localOffset : F)
    (h : maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (localFactor2 - localOffset) ≤ x0) :
    size2 (max (maxCoordValuation (S.w d) c * S.w d localFactor2) x0) = size2 (max (maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation localOffset) x0) := by
  rw [dim_max_eq_of_packed ((packed_coordinate_norm (packed_valuation_of_extension S d) c).mul (packed_valuation_of_extension S d localFactor2)),
    max_mul_val_eq_of_mul_val_sub_le S.projectedUnitValuation localFactor2 localOffset _ x0 h]

theorem derivative_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = maxCoordValuation (S.w d) c ↔ S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c)
    (t2 : S.w d (c 2) = maxCoordValuation (S.w d) c ↔ S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c)
    (hA : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c → maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c) ≤ x0)
    (hB : S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c) ≤ x0)
    (hB' : S.projectedUnitValuation (c 0) ≠ maxCoordValuation S.projectedUnitValuation c → S.projectedUnitValuation (c 2) ≠ maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) ![c 0, c 2, c 1, c 3] -
      secondChartExpression D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    size2 (max (chartBound5 D (S.w d) (S.δ d) c) x0) = size2 (max (chartBound5 D S.projectedUnitValuation S.δ0 c) x0) := by
  unfold chartBound5
  by_cases e0 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c
  · rw [if_pos e0, if_pos (t0.mpr e0)]; exact derivative_product_bound S d c x0 _ _ (hA e0)
  rw [if_neg e0, if_neg (mt t0.mp e0)]
  by_cases e2 : S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c
  · rw [if_pos e2, if_pos (t2.mpr e2)]; exact derivative_product_bound S d c x0 _ _ (hB e2)
  rw [if_neg e2, if_neg (mt t2.mp e2)]
  exact derivative_product_bound S d c x0 _ _ (hB' e0 e2)

theorem max_mul_right_factor (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem sub_sq_factorization {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem valuation_sub_sq_bound {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← max_mul_right_factor, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem derivative_sub_sq_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c) :
    maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c) ≤
      S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 0) := by
  by_cases hn : maxCoordValuation S.projectedUnitValuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c =
      (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) *
        ((scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) + 2 * scaledDeletedRowMinor D S.δ0 c 0) / c 0 ^ 7 := by
    unfold firstChartExpression; rw [← sub_sq_factorization]; ring
  have hm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 0) = normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 0 * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
    unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) ≤
      S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
    rw [mul_assoc]; exact specialization_generator_bound S d c 0
  have hp := valuation_sub_sq_bound S.projectedUnitValuation _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < maxCoordValuation S.projectedUnitValuation c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc maxCoordValuation S.projectedUnitValuation c * (S.projectedUnitValuation ((scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) *
        ((scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) + 2 * scaledDeletedRowMinor D S.δ0 c 0)) / maxCoordValuation S.projectedUnitValuation c ^ 7)
      ≤ maxCoordValuation S.projectedUnitValuation c * (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c *
          max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 0) *
          (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3) / maxCoordValuation S.projectedUnitValuation c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have hPowSplit20 : maxCoordValuation S.projectedUnitValuation c ^ 7 = maxCoordValuation S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hPowSplit20]
        ac_rfl

theorem normalized_sub_sq_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c) :
    maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c) ≤
      S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2) := by
  by_cases hn : maxCoordValuation S.projectedUnitValuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c = c 0 ^ 7 *
      ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) *
        ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) + 2 * scaledDeletedRowMinor D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold secondChartExpression; rw [← sub_sq_factorization]; ring
  have hm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 2) = normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
    unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) ≤
      S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
    rw [mul_assoc]; exact specialization_generator_bound S d c 2
  have hp := valuation_sub_sq_bound S.projectedUnitValuation _ _ _ _ _ hu hm
  have h0 : S.projectedUnitValuation (c 0) ≤ maxCoordValuation S.projectedUnitValuation c :=
    Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < maxCoordValuation S.projectedUnitValuation c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc maxCoordValuation S.projectedUnitValuation c * (S.projectedUnitValuation (c 0) ^ 7 * S.projectedUnitValuation ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) *
        ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) + 2 * scaledDeletedRowMinor D S.δ0 c 2)) / maxCoordValuation S.projectedUnitValuation c ^ 14)
      ≤ maxCoordValuation S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 7 * (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c *
          max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2) *
          (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3)) / maxCoordValuation S.projectedUnitValuation c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have hNormPowShift : maxCoordValuation S.projectedUnitValuation c ^ 14 =
            maxCoordValuation S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 7 * (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hNormPowShift]
        ac_rfl

theorem sup_fin_four_eq_max3 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem max_coord_valuation_klein_four_permute2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordValuation w (kleinFourPermute k c) = maxCoordValuation w c := by
  fin_cases k <;> simp [kleinFourPermute, swapPairs3, maxCoordValuation, sup_fin_four_eq_max3] <;> ac_rfl


theorem valuation_pair_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = maxCoordValuation w a) :
    ∃ j, j ≠ k ∧ w (a j) = maxCoordValuation w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < maxCoordValuation w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = maxCoordValuation w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < maxCoordValuation w a ^ 8 → w y < maxCoordValuation w a ^ 8 → w t < maxCoordValuation w a ^ 8 →
      w (x + y - t) < maxCoordValuation w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hkCases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem valuation_pair_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (hKNeL2 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < maxCoordValuation w a) :
    w (a k) = maxCoordValuation w a ∧ w (a l) = maxCoordValuation w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = maxCoordValuation w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := valuation_pair_sum_bound w a heq t ht'
  have mem : ∀ m, w (a m) = maxCoordValuation w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem valuation_four_coordinates_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : firstPairMaxRatio w b < 1) : w (b 0) < maxCoordValuation w b ∧ w (b 1) < maxCoordValuation w b := by
  have h0 : 0 < maxCoordValuation w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [firstPairMaxRatio, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem derivative_four_term_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : firstPairMaxRatio S.projectedUnitValuation c < 1)
    (j : Fin 4) : S.w d (c j) = maxCoordValuation (S.w d) c ↔ S.projectedUnitValuation (c j) = maxCoordValuation S.projectedUnitValuation c := by
  have cls : ∀ v : Valuation F Γ, firstPairMaxRatio v c < 1 →
      v (c 0) < maxCoordValuation v c ∧ v (c 1) < maxCoordValuation v c ∧ v (c 2) = maxCoordValuation v c ∧ v (c 3) = maxCoordValuation v c := by
    intro v hWitness
    obtain ⟨hZeroLt, l1⟩ := valuation_four_coordinates_bound v c hb hWitness
    obtain ⟨e2, hValFactor⟩ := valuation_pair_difference_bound v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact hZeroLt
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨hZeroLt, l1, e2, hValFactor⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (generator_coordinate_bound S d c h)
  obtain ⟨hFirstEq12, hbOne2, hbTwo3, hbThree⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e hFirstEq12.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e hbOne2.ne⟩
  · exact ⟨fun _ => hbTwo3, fun _ => a2⟩
  · exact ⟨fun _ => hbThree, fun _ => a3⟩

theorem derivative_pair_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : firstPairMaxRatio S.projectedUnitValuation c < 1)
    (k i : Fin 4) :
    S.w d (kleinFourPermute k c i) = maxCoordValuation (S.w d) (kleinFourPermute k c) ↔ S.projectedUnitValuation (kleinFourPermute k c i) = maxCoordValuation S.projectedUnitValuation (kleinFourPermute k c) := by
  rw [max_coord_valuation_klein_four_permute2, max_coord_valuation_klein_four_permute2]
  have key := derivative_four_term_bound S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem derivative_pair_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedRowDerivativeMinor D a (fun i => y i + φ * D (a i) + e i) k = deletedRowDerivativeMinor D a y k + deletedRowDerivativeMinor D a e k := by
  simp only [deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem normalized_derivative_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D a e k = e (k.succAbove 2) * derivativeBracket D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * derivativeBracket D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * derivativeBracket D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem normalized_derivative_sub_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) b k - scaledDeletedRowMinor D S.δ0 b k) ≤ S.projectedUnitValuation 8 * max (max
      (S.projectedUnitValuation (b (k.succAbove 2)) * S.projectedUnitValuation (derivativeBracket D b (k.succAbove 0) (k.succAbove 1)))
      (S.projectedUnitValuation (b (k.succAbove 1)) * S.projectedUnitValuation (derivativeBracket D b (k.succAbove 0) (k.succAbove 2))))
      (S.projectedUnitValuation (b (k.succAbove 0)) * S.projectedUnitValuation (derivativeBracket D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.projectedUnitValuation (e i) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : scaledDeletedRowMinor D (S.δ d) b k - scaledDeletedRowMinor D S.δ0 b k = 4 * deletedRowDerivativeMinor D b e k := by
    unfold scaledDeletedRowMinor; rw [hcol, derivative_pair_difference_bound]; ring
  have term : ∀ i s t, S.projectedUnitValuation (e i * derivativeBracket D b s t) ≤
      S.projectedUnitValuation 2 * (S.projectedUnitValuation (b i) * S.projectedUnitValuation (derivativeBracket D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, normalized_derivative_sum_bound]
  have hMulLe33 : S.projectedUnitValuation 8 = S.projectedUnitValuation 4 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  rw [hMulLe33, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace SpecializationEstimates

theorem generator_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (localFactor2 localOffset : F) (h : maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (localFactor2 - localOffset) ≤ x0 ∨ S.projectedUnitValuation (localFactor2 - localOffset) < S.projectedUnitValuation localOffset) :
    size2 (max (maxCoordValuation (S.w d) c * S.w d localFactor2) x0) = size2 (max (maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation localOffset) x0) := by
  rw [dim_max_eq_of_packed ((packed_coordinate_norm (packed_valuation_of_extension S d) c).mul (packed_valuation_of_extension S d localFactor2))]
  rcases h with h | h
  · rw [max_mul_val_eq_of_mul_val_sub_le S.projectedUnitValuation localFactor2 localOffset _ x0 h]
  · rw [max_mul_val_eq_of_val_sub_lt S.projectedUnitValuation localFactor2 localOffset _ x0 h]

theorem c_var_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c) ≤ x0 ∨
        S.projectedUnitValuation (firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c) < S.projectedUnitValuation (firstChartExpression D S.δ0 c))
    (hB : S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c) ≤ x0 ∨
        S.projectedUnitValuation (secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c) < S.projectedUnitValuation (secondChartExpression D S.δ0 c))
    (hB' : S.projectedUnitValuation (c 1) = maxCoordValuation S.projectedUnitValuation c → S.projectedUnitValuation (c 3) = maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) ![c 0, c 2, c 1, c 3] -
          secondChartExpression D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.projectedUnitValuation (secondChartExpression D (S.δ d) ![c 0, c 2, c 1, c 3] - secondChartExpression D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.projectedUnitValuation (secondChartExpression D S.δ0 ![c 0, c 2, c 1, c 3]))
    (hDegMul : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c → S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (firstChartExpression D S.δ0 c - secondChartExpression D S.δ0 c) ≤ x0)
    (hMax013 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c → S.projectedUnitValuation (c 1) = maxCoordValuation S.projectedUnitValuation c → S.projectedUnitValuation (c 3) = maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (firstChartExpression D S.δ0 c - secondChartExpression D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (hSmallZero : S.projectedUnitValuation (c 0) < maxCoordValuation S.projectedUnitValuation c → S.projectedUnitValuation (c 1) = maxCoordValuation S.projectedUnitValuation c → S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c →
      S.projectedUnitValuation (c 3) = maxCoordValuation S.projectedUnitValuation c →
      maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D S.δ0 c - secondChartExpression D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    size2 (max (chartBound5 D (S.w d) (S.δ d) c) x0) = size2 (max (chartBound5 D S.projectedUnitValuation S.δ0 c) x0) := by
  have hValLeMax : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ maxCoordValuation v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold chartBound5
  by_cases d0 : S.w d (c 0) = maxCoordValuation (S.w d) c
  · have a0 := specialization_sup_bound S d c 0 d0
    rw [if_pos d0, if_pos a0]
    exact generator_max_bound S d c x0 _ _ (hA a0)
  rw [if_neg d0]
  by_cases d2 : S.w d (c 2) = maxCoordValuation (S.w d) c
  · have a2 := specialization_sup_bound S d c 2 d2
    rw [if_pos d2, generator_max_bound S d c x0 _ _ (hB a2)]
    by_cases a0 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c
    · rw [if_pos a0, max_mul_val_eq_of_mul_val_sub_le S.projectedUnitValuation _ _ _ x0 (hDegMul a0 a2)]
    · rw [if_neg a0, if_pos a2]
  rw [if_neg d2]
  obtain ⟨d1, d3⟩ := valuation_pair_difference_bound (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (hValLeMax _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (hValLeMax _ 2) d2
    · exact absurd rfl h3
  have a1 := specialization_sup_bound S d c 1 d1
  have a3 := specialization_sup_bound S d c 3 d3
  rw [generator_max_bound S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c
  · rw [if_pos a0, max_mul_val_eq_of_mul_val_sub_le S.projectedUnitValuation _ _ _ x0 (hMax013 a0 a1 a3)]
  rw [if_neg a0]
  by_cases a2 : S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c
  · rw [if_pos a2,
      max_mul_val_eq_of_mul_val_sub_le S.projectedUnitValuation _ _ _ x0 (hSmallZero (lt_of_le_of_ne (hValLeMax _ 0) a0) a1 a2 a3)]
  rw [if_neg a2]

theorem sup_comp_surjective {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem generator_sup_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    maxCoordValuation w (c ∘ σ) = maxCoordValuation w c ∧ normalizedBracketSup D w (c ∘ σ) = normalizedBracketSup D w c := by
  have h1 : maxCoordValuation w (c ∘ σ) = maxCoordValuation w c :=
    sup_comp_surjective σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold normalizedBracketSup
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact sup_comp_surjective _ hs (fun q => w (derivativeBracket D c q.1 q.2))

theorem c_var_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (scaledDeletedRowMinor D δ (c ∘ σ) k) = w (scaledDeletedRowMinor D δ c (σ k))) :
    normalizedCubicMinorSup D w δ (c ∘ σ) = normalizedCubicMinorSup D w δ c := by
  unfold normalizedCubicMinorSup
  have h1 := (generator_sup_reindex D w c σ hσ).1
  have : normalizedCubicMinor D w δ (c ∘ σ) = fun k => normalizedCubicMinor D w δ c (σ k) := by
    funext k
    simp only [normalizedCubicMinor, h1, hm]
  rw [this]
  exact sup_comp_surjective σ hσ (normalizedCubicMinor D w δ c)

theorem valuation_eq_of_strict_dominance2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem derivative_dominance_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (scaledDeletedRowMinor D δ (c ∘ σ) k) = w (scaledDeletedRowMinor D δ c (σ k)) := by
  apply valuation_eq_of_strict_dominance2
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem normalized_dominance_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDeletedRowMinor D δ ![c 0, c 2, c 1, c 3] 0 = -scaledDeletedRowMinor D δ c 0 := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem dominance_bound_le_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordValuation w (kleinFourPermute k c) = maxCoordValuation w c ∧ normalizedBracketSup D w (kleinFourPermute k c) = normalizedBracketSup D w c ∧
      normalizedCubicMinorSup D w δ (kleinFourPermute k c) = normalizedCubicMinorSup D w δ c) ∧
    maxCoordValuation w ![c 0, c 2, c 1, c 3] = maxCoordValuation w c ∧ normalizedBracketSup D w ![c 0, c 2, c 1, c 3] = normalizedBracketSup D w c ∧
      normalizedCubicMinorSup D w δ ![c 0, c 2, c 1, c 3] = normalizedCubicMinorSup D w δ c ∧ firstChartExpression D δ ![c 0, c 2, c 1, c 3] = firstChartExpression D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, kleinFourPermute k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      kleinFourPermute k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have hAllEq4 : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      maxCoordValuation w (c ∘ σ) = maxCoordValuation w c ∧ normalizedBracketSup D w (c ∘ σ) = normalizedBracketSup D w c ∧ normalizedCubicMinorSup D w δ (c ∘ σ) = normalizedCubicMinorSup D w δ c :=
    fun σ hσ => ⟨(generator_sup_reindex D w c σ (hsurj σ hσ)).1,
      (generator_sup_reindex D w c σ (hsurj σ hσ)).2,
      c_var_reindex D w δ c σ (hsurj σ hσ) (derivative_dominance_bound D w δ c σ hσ)⟩
  have hPermEq4 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := hAllEq4 ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← hPermEq4] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact hAllEq4 σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold firstChartExpression
    rw [normalized_dominance_bound]
    simp only [derivativeBracket, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem generator_dominance_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c) ≤ x0) :
    S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c k ≤ normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c :=
    Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem specialization_dominance_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c) ≤ x0) :
    (S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c → maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c) ≤ x0) ∧
    (S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c → maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c) ≤ x0) ∧
    (S.projectedUnitValuation (c 1) = maxCoordValuation S.projectedUnitValuation c → maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) ![c 0, c 2, c 1, c 3] -
      secondChartExpression D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (derivative_sub_sq_bound S d c h0).trans (generator_dominance_bound S c 0 x0 h),
    fun h2 => (normalized_sub_sq_bound S d c h2).trans (generator_dominance_bound S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := dominance_bound_le_max D S.projectedUnitValuation S.δ0 c
  have h2' : S.projectedUnitValuation (![c 0, c 2, c 1, c 3] 2) = maxCoordValuation S.projectedUnitValuation ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := normalized_sub_sq_bound S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : normalizedCubicMinor D S.projectedUnitValuation S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem four_coordinate_expansion {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 hValFactor : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {firstCombo hComboEq2 comboOneTwo thirdCombo comboTwoThree m0 crossTerm7 H y K G : F}
    (hComboZeroOneLe : firstCombo = a0 * d1 - a1 * d0) (hDetDef : hComboEq2 = a0 * d3 - a3 * d0)
    (hCrossOneTwo : comboOneTwo = a1 * d2 - a2 * d1) (hCrossOneThree : thirdCombo = a1 * d3 - a3 * d1)
    (hComboLe7 : comboTwoThree = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (hValFactor * comboOneTwo - e2 * thirdCombo + e1 * comboTwoThree))
    (hMinorTwoLe : crossTerm7 = 4 * (hValFactor * firstCombo - e1 * hComboEq2 + e0 * thirdCombo))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * hValFactor - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * thirdCombo * comboTwoThree) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * crossTerm7 ^ 2 + thirdCombo * (a2 ^ 8 * a3 * firstCombo + (a0 ^ 8 - a1 ^ 8) * a0 * thirdCombo)) =
      2 * (a2 ^ 7 * m0 * (H - y) * thirdCombo + H * y * thirdCombo ^ 2 - (K + G) * thirdCombo ^ 2) -
        H ^ 2 * thirdCombo ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * crossTerm7 = (H - y) * thirdCombo := by
    subst hComboZeroOneLe hDetDef hCrossOneTwo hCrossOneThree hComboLe7 hm0 hMinorTwoLe hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * hValFactor - 4 * d3 * e1) * h0 +
      (-4 * a1 * hValFactor + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * comboTwoThree - a0 ^ 7 * a2 ^ 8 * a3 * firstCombo -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * thirdCombo = -K * thirdCombo := by
    subst hComboZeroOneLe hCrossOneThree hComboLe7 hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have hYSq : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * crossTerm7 - (H - y) * thirdCombo) * r1 + thirdCombo * r2 +
    (-thirdCombo ^ 2) * hYSq

theorem translation_coordinate_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNonzero : ∀ j, c j ≠ 0) (h0 : w (c 0) = maxCoordValuation w c) (h2' : w (c 2) = maxCoordValuation w c) :
    maxCoordValuation w c * w (firstChartExpression D δ c - secondChartExpression D δ c) ≤ w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hNormNe12 : maxCoordValuation w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hMaxPos : (0 : Γ) < maxCoordValuation w c := zero_lt_iff.mpr hNormNe12
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (derivativeBracket D c i j) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2 := by
    intro i j
    have e : normalizedBracketSup D w c * maxCoordValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) := by
      unfold normalizedBracketSup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNormNe12)]
    have h1 : w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (scaledDeletedRowMinor D δ c k) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3 := by
    intro k
    have h1 : normalizedCubicMinor D w δ c k ≤ normalizedCubicMinorSup D w δ c := Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ k)
    have e : w (scaledDeletedRowMinor D δ c k) = normalizedCubicMinor D w δ c k * maxCoordValuation w c ^ 3 := by
      unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hNormNe12)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : scaledDeletedRowMinor D δ c 0 = 4 * (δ (c 3) * derivativeBracket D c 1 2 - δ (c 2) * derivativeBracket D c 1 3 +
      δ (c 1) * derivativeBracket D c 2 3) := by
    unfold scaledDeletedRowMinor; rw [normalized_derivative_sum_bound]; rfl
  have hMinorTwoLe : scaledDeletedRowMinor D δ c 2 = 4 * (δ (c 3) * derivativeBracket D c 0 1 - δ (c 1) * derivativeBracket D c 0 3 +
      δ (c 0) * derivativeBracket D c 1 3) := by
    unfold scaledDeletedRowMinor; rw [normalized_derivative_sum_bound]; rfl
  obtain ⟨H, hH2⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, hY2⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', hK2⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, hGDef11⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := four_coordinate_expansion (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (firstCombo := derivativeBracket D c 0 1)
    (hComboEq2 := derivativeBracket D c 0 3) (comboOneTwo := derivativeBracket D c 1 2) (thirdCombo := derivativeBracket D c 1 3) (comboTwoThree := derivativeBracket D c 2 3)
    rfl rfl rfl rfl rfl hm0 hMinorTwoLe hH2 hY2 hK2 hGDef11
  have hHLe18 : w H ≤ w 2 * maxCoordValuation w c ^ 8 := by rw [hH2]; exact (hR K F w δ h2 hap).1 c heq
  have hPow4Le : ∀ i, w (c i ^ 4) ≤ maxCoordValuation w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have hPow8Le2 : ∀ i, w (c i ^ 8) ≤ maxCoordValuation w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have hPowEight6 : maxCoordValuation w c ^ 8 = maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4 := by rw [← pow_add]
  have hSixteenEq : maxCoordValuation w c ^ 16 = maxCoordValuation w c ^ 8 * maxCoordValuation w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ maxCoordValuation w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (hPow4Le 0) (hPow4Le 3)) (hPow4Le 1)) (hPow4Le 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordValuation w c ^ 4 := w.map_sub_le (hPow4Le 0) (hPow4Le 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordValuation w c ^ 4 := w.map_sub_le (hPow4Le 0) (hPow4Le 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ maxCoordValuation w c ^ 8 := by
    rw [map_mul, hPowEight6]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ maxCoordValuation w c ^ 8 := by
    rw [hY2]
    refine w.map_add_le hPQ ?_
    rw [map_mul, hPowEight6]; exact mul_le_mul' hS (hPow4Le 3)
  have hProdBound18 : w K' ≤ maxCoordValuation w c ^ 16 := by
    rw [hK2, map_mul, hSixteenEq]
    exact mul_le_mul' (w.map_sub_le (hPow8Le2 0) (hPow8Le2 1)) (w.map_sub_le (hPow8Le2 0) (hPow8Le2 2))
  have hGLe : w G ≤ maxCoordValuation w c ^ 16 := by
    rw [hGDef11]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hSixteenEq]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, hPowEight6]; exact mul_le_mul' hS (hPow4Le 3)
      · rw [map_mul, hPowEight6]; exact mul_le_mul' (hPow4Le 0) (w.map_add_le (hPow4Le 1) (hPow4Le 2))
    · rw [map_mul, hSixteenEq]; exact mul_le_mul' (hPow8Le2 3) hyb
  have hHLe : w H ≤ maxCoordValuation w c ^ 8 := hHLe18.trans (mul_le_of_le_one_left' h21)
  have hHSubYLe : w (H - y) ≤ maxCoordValuation w c ^ 8 := w.map_sub_le hHLe hyb
  have hKG : w (K' + G) ≤ maxCoordValuation w c ^ 16 := w.map_add_le hProdBound18 hGLe
  have hU : w (c 2 ^ 7 * scaledDeletedRowMinor D δ c 0) ≤
      maxCoordValuation w c ^ 7 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (derivativeBracket D c 1 3 ^ 2) ≤ (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 * (H - y) * derivativeBracket D c 1 3 + H * y * derivativeBracket D c 1 3 ^ 2 -
      (K' + G) * derivativeBracket D c 1 3 ^ 2) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * maxCoordValuation w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU hHSubYLe) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hHLe hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 * (H - y) * derivativeBracket D c 1 3 + H * y * derivativeBracket D c 1 3 ^ 2 -
      (K' + G) * derivativeBracket D c 1 3 ^ 2) - H ^ 2 * derivativeBracket D c 1 3 ^ 2) ≤
      w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * maxCoordValuation w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (derivativeBracket D c 1 3 ^ 2)
          ≤ (w 2 * maxCoordValuation w c ^ 8) ^ 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' hHLe18 2) hp2
        _ = w 2 * (w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * maxCoordValuation w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * maxCoordValuation w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : firstChartExpression D δ c - secondChartExpression D δ c = (2 * (c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 * (H - y) * derivativeBracket D c 1 3 +
      H * y * derivativeBracket D c 1 3 ^ 2 - (K' + G) * derivativeBracket D c 1 3 ^ 2) - H ^ 2 * derivativeBracket D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold firstChartExpression secondChartExpression octicDifference
    rw [div_sub_div _ _ (pow_ne_zero 7 (hNonzero 0)) (pow_ne_zero 14 (hNonzero 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos hMaxPos 7) (pow_pos hMaxPos 14))]
  calc maxCoordValuation w c * w (2 * (c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 * (H - y) * derivativeBracket D c 1 3 +
        H * y * derivativeBracket D c 1 3 ^ 2 - (K' + G) * derivativeBracket D c 1 3 ^ 2) - H ^ 2 * derivativeBracket D c 1 3 ^ 2)
      ≤ maxCoordValuation w c * (w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * maxCoordValuation w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * (maxCoordValuation w c ^ 7 * maxCoordValuation w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem four_variable_factorization {F : Type} [Field F] (x0 x1 xTwo4 xThree m1 crossTerm7 H firstCombo comboZeroTwo hComboEq2 thirdCombo comboTwoThree : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : xTwo4 ≠ 0) (h3 : xThree ≠ 0)
    (hLinearRelation4 : x0 ^ 7 * hComboEq2 = x1 ^ 7 * thirdCombo + xTwo4 ^ 7 * comboTwoThree)
    (hWeightedIdentity : x0 ^ 7 * xThree * firstCombo = x1 * xTwo4 ^ 7 * comboTwoThree - (x0 ^ 8 - x1 ^ 8) * thirdCombo)
    (hSquareHalfLe : x0 ^ 7 * xThree * comboZeroTwo = xTwo4 * x1 ^ 7 * thirdCombo - (x0 ^ 8 - xTwo4 ^ 8) * comboTwoThree)
    (hM : x1 ^ 7 * crossTerm7 + xTwo4 ^ 7 * m1 = H * hComboEq2) :
    (x0 ^ 7 * crossTerm7 ^ 2 + thirdCombo * (xTwo4 ^ 8 * xThree * firstCombo + (x0 ^ 8 - x1 ^ 8) * x0 * thirdCombo)) / xTwo4 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + comboTwoThree * (x1 ^ 8 * xThree * comboZeroTwo + (x0 ^ 8 - xTwo4 ^ 8) * x0 * comboTwoThree)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - xTwo4 ^ 8)) * hComboEq2 * (xTwo4 ^ 7 * comboTwoThree - x1 ^ 7 * thirdCombo) +
        2 * H * (crossTerm7 * thirdCombo * x1 ^ 14 - m1 * comboTwoThree * xTwo4 ^ 14)) / (x1 ^ 14 * xTwo4 ^ 14) := by
  have e1 : m1 = (H * hComboEq2 - x1 ^ 7 * crossTerm7) / xTwo4 ^ 7 := by
    field_simp
    linear_combination hM
  have hCrossEq2 : hComboEq2 = (x1 ^ 7 * thirdCombo + xTwo4 ^ 7 * comboTwoThree) / x0 ^ 7 := by
    field_simp
    linear_combination hLinearRelation4
  have hSuccZeroOne : firstCombo = (x1 * xTwo4 ^ 7 * comboTwoThree - (x0 ^ 8 - x1 ^ 8) * thirdCombo) / (x0 ^ 7 * xThree) := by
    field_simp
    linear_combination hWeightedIdentity
  have hSolveEq : comboZeroTwo = (xTwo4 * x1 ^ 7 * thirdCombo - (x0 ^ 8 - xTwo4 ^ 8) * comboTwoThree) / (x0 ^ 7 * xThree) := by
    field_simp
    linear_combination hSquareHalfLe
  subst e1
  subst hCrossEq2
  subst hSuccZeroOne
  subst hSolveEq
  field_simp
  ring

theorem valuation_sum_of_dominance {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem valuation_sub_of_dominance {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem translation_dominance_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNonzero : ∀ j, c j ≠ 0) (h0 : w (c 0) < maxCoordValuation w c) (h1 : w (c 1) = maxCoordValuation w c)
    (h2' : w (c 2) = maxCoordValuation w c) :
    maxCoordValuation w c * w (secondChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : maxCoordValuation w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (hNonzero 1)
  have hTwoLe2 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hPowLe82 : ∀ i, w (c i ^ 4) ≤ maxCoordValuation w c ^ 4 := fun i => valuation_sub_of_dominance w (hci i) 4
  have hComboLe8 : ∀ i j, w (derivativeBracket D c i j) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : normalizedBracketSup D w c * maxCoordValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) := by
      simp only [normalizedBracketSup]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (scaledDeletedRowMinor D δ c k) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3 := by
    intro k
    have h : normalizedCubicMinor D w δ c k ≤ normalizedCubicMinorSup D w δ c := Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ k)
    have e : normalizedCubicMinor D w δ c k * maxCoordValuation w c ^ 3 = w (scaledDeletedRowMinor D δ c k) := by
      simp only [normalizedCubicMinor]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have hSeventhPower2 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    norm_num at h
    linear_combination h
  have hLinearRelation4 : c 0 ^ 7 * derivativeBracket D c 0 3 = c 1 ^ 7 * derivativeBracket D c 1 3 + c 2 ^ 7 * derivativeBracket D c 2 3 := by
    simp only [derivativeBracket]
    linear_combination D (c 3) * heq - c 3 * hSeventhPower2
  have hWeightedIdentity : c 0 ^ 7 * c 3 * derivativeBracket D c 0 1 =
      c 1 * c 2 ^ 7 * derivativeBracket D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * derivativeBracket D c 1 3 := by
    simp only [derivativeBracket]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * hSeventhPower2
  have hSquareHalfLe : c 0 ^ 7 * c 3 * derivativeBracket D c 0 2 =
      c 2 * c 1 ^ 7 * derivativeBracket D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * derivativeBracket D c 2 3 := by
    simp only [derivativeBracket]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * hSeventhPower2
  have hM : c 1 ^ 7 * scaledDeletedRowMinor D δ c 2 + c 2 ^ 7 * scaledDeletedRowMinor D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        derivativeBracket D c 0 3 := by
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * hSeventhPower2
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have hRelBound8 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at hRelBound8
  have key : secondChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * derivativeBracket D c 0 3 *
          (c 2 ^ 7 * derivativeBracket D c 2 3 - c 1 ^ 7 * derivativeBracket D c 1 3) +
        2 * H * (scaledDeletedRowMinor D δ c 2 * derivativeBracket D c 1 3 * c 1 ^ 14 - scaledDeletedRowMinor D δ c 1 * derivativeBracket D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : secondChartExpression D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDeletedRowMinor D δ c 1 ^ 2 + derivativeBracket D c 2 3 *
        (c 1 ^ 8 * c 3 * derivativeBracket D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * derivativeBracket D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : secondChartExpression D δ c = (c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 ^ 2 + derivativeBracket D c 1 3 *
        (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * derivativeBracket D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact four_variable_factorization (c 0) (c 1) (c 2) (c 3) (scaledDeletedRowMinor D δ c 1) (scaledDeletedRowMinor D δ c 2) H (derivativeBracket D c 0 1)
      (derivativeBracket D c 0 2) (derivativeBracket D c 0 3) (derivativeBracket D c 1 3) (derivativeBracket D c 2 3) (hNonzero 0) (hNonzero 1) (hNonzero 2) (hNonzero 3)
      hLinearRelation4 hWeightedIdentity hSquareHalfLe hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at hRelBound8
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize hNormDef3 : maxCoordValuation w c = N at *
  generalize hTermData : max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) = T at *
  generalize hPDef22 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize hQDef4 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize hGDef11 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := hPDef22 ▸ w.map_sub_le (hPowLe82 0) (hPowLe82 1)
  have hQ : w Q ≤ N ^ 4 := hQDef4 ▸ w.map_sub_le (hPowLe82 0) (hPowLe82 2)
  have hG : w G ≤ N ^ 4 :=
    hGDef11 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (hPowLe82 0) (hPowLe82 3)) (hPowLe82 1)) (hPowLe82 2)
  have hSumLe64 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((valuation_sum_of_dominance w hP hQ).trans_eq (by rw [← pow_add]))
      ((valuation_sum_of_dominance w hG (hPowLe82 3)).trans_eq (by rw [← pow_add]))
  generalize hYDef11 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := hRelBound8
  have hHLe18 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' hTwoLe2)) hSumLe64
  have hDataZ : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (valuation_sum_of_dominance w (valuation_sum_of_dominance w (valuation_sum_of_dominance w hP hQ) hG) (hPowLe82 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (valuation_sum_of_dominance w hSumLe64 (valuation_sub_of_dominance w (hPowLe82 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (valuation_sum_of_dominance w (valuation_sum_of_dominance w hP hQ)
        (w.map_add_le (valuation_sum_of_dominance w (hPowLe82 1) hQ) (valuation_sum_of_dominance w (hPowLe82 2) hP))).trans_eq
        (by simp only [← pow_add])
    have hMulLeftLe : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (valuation_sum_of_dominance w (valuation_sum_of_dominance w (valuation_sum_of_dominance w
        (valuation_sum_of_dominance w hTwoLe2 hP) hQ) (hPowLe82 1)) (hPowLe82 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) hMulLeftLe
  have hDiscriminantBound : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := valuation_sub_of_dominance w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hTwoLe2)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            valuation_sum_of_dominance w (valuation_sum_of_dominance w le_rfl hr) hSumLe64
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hTwoLe2)
    · exact valuation_sum_of_dominance w le_rfl hDataZ
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * derivativeBracket D c 0 3 *
          (c 2 ^ 7 * derivativeBracket D c 2 3 - c 1 ^ 7 * derivativeBracket D c 1 3) +
        2 * H * (scaledDeletedRowMinor D δ c 2 * derivativeBracket D c 1 3 * c 1 ^ 14 - scaledDeletedRowMinor D δ c 1 * derivativeBracket D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (valuation_sum_of_dominance w (valuation_sum_of_dominance w hDiscriminantBound (hComboLe8 0 3))
        (w.map_sub_le (valuation_sum_of_dominance w (valuation_sub_of_dominance w (hci 2) 7) (hComboLe8 2 3))
          (valuation_sum_of_dominance w (valuation_sub_of_dominance w (hci 1) 7) (hComboLe8 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (valuation_sum_of_dominance w (valuation_sum_of_dominance w le_rfl hHLe18)
        (w.map_sub_le
          (valuation_sum_of_dominance w (valuation_sum_of_dominance w (hmi 2) (hComboLe8 1 3))
            (valuation_sub_of_dominance w (hci 1) 14))
          (valuation_sum_of_dominance w (valuation_sum_of_dominance w (hmi 1) (hComboLe8 2 3))
            (valuation_sub_of_dominance w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * derivativeBracket D c 0 3 *
          (c 2 ^ 7 * derivativeBracket D c 2 3 - c 1 ^ 7 * derivativeBracket D c 1 3) +
        2 * H * (scaledDeletedRowMinor D δ c 2 * derivativeBracket D c 1 3 * c 1 ^ 14 - scaledDeletedRowMinor D δ c 1 * derivativeBracket D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem scaled_pair_identity {F : Type} [Field F] [CharZero F] (a b s ρ p centerTerm leftTerm2 rightTerm2 shiftTerm2 : F)
    (hab : a + b = s * p) (hs : s = ρ - (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ^ 2 / 2)
    (h1 : centerTerm ^ 2 + shiftTerm2 ^ 2 = leftTerm2 ^ 2 + rightTerm2 ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (centerTerm ^ 2 - leftTerm2 ^ 2) * (rightTerm2 ^ 2 - centerTerm ^ 2)) =
      2 * (a * p * ρ - a * p * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) +
        p ^ 2 * ρ * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) -
        p ^ 2 * ((centerTerm - leftTerm2) ^ 2 * (centerTerm - rightTerm2) ^ 2 + (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2 +
          ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) * shiftTerm2 ^ 2 +
          (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * ((centerTerm - leftTerm2) * rightTerm2 + (centerTerm - rightTerm2) * leftTerm2) +
          2 * (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * leftTerm2 * rightTerm2)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * centerTerm ^ 2 - 4 * p * centerTerm * leftTerm2 - 4 * p * centerTerm * rightTerm2 +
      4 * p * centerTerm * shiftTerm2 + p * leftTerm2 ^ 2 + 4 * p * leftTerm2 * rightTerm2 - 4 * p * leftTerm2 * shiftTerm2 + p * rightTerm2 ^ 2 -
      4 * p * rightTerm2 * shiftTerm2 + 7 * p * shiftTerm2 ^ 2) / 4) * h1

theorem four_variable_square_identity {F : Type} [Field F] [CharZero F]
    (x0 x1 xTwo4 xThree d0 d1 d2 d3 derivZero2 g1 g2 reduce_last_normalized_ratio_eq_one m0 crossTerm7 ρ : F)
    (h1 : x0 ^ 8 + xThree ^ 8 = x1 ^ 8 + xTwo4 ^ 8)
    (h2 : x0 ^ 7 * d0 + xThree ^ 7 * d3 = x1 ^ 7 * d1 + xTwo4 ^ 7 * d2)
    (hm0 : m0 = 4 * (reduce_last_normalized_ratio_eq_one * (x1 * d2 - xTwo4 * d1) - g2 * (x1 * d3 - xThree * d1) +
      g1 * (xTwo4 * d3 - xThree * d2)))
    (hMinorTwoLe : crossTerm7 = 4 * (reduce_last_normalized_ratio_eq_one * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - xThree * d0) +
      derivZero2 * (x1 * d3 - xThree * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * derivZero2 + xThree ^ 7 * reduce_last_normalized_ratio_eq_one - x1 ^ 7 * g1 - xTwo4 ^ 7 * g2) +
      (x0 ^ 4 + xThree ^ 4 - x1 ^ 4 - xTwo4 ^ 4) ^ 2 / 2) :
    xTwo4 ^ 14 * (m0 ^ 2 + x1 * xTwo4 * (x1 * d3 - xThree * d1) * (xTwo4 * d3 - xThree * d2)) -
      x0 ^ 7 * (x0 ^ 7 * crossTerm7 ^ 2 + (x1 * d3 - xThree * d1) * (xTwo4 ^ 8 * xThree * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - xThree * d1))) =
      2 * ((xTwo4 ^ 7 * m0) * (x1 * d3 - xThree * d1) * ρ - (xTwo4 ^ 7 * m0) * (x1 * d3 -
          xThree * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (xTwo4 ^ 4)) + ((x0 ^ 4) + (xThree ^ 4) -
          (x1 ^ 4) - (xTwo4 ^ 4)) * (xThree ^ 4)) +
        (x1 * d3 - xThree * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (xTwo4 ^ 4)) + ((x0 ^ 4) +
            (xThree ^ 4) - (x1 ^ 4) - (xTwo4 ^ 4)) * (xThree ^ 4)) -
        (x1 * d3 - xThree * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (xTwo4 ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (xTwo4 ^ 4)) * ((x0 ^ 4) + (xThree ^ 4) - (x1 ^ 4) -
            (xTwo4 ^ 4)) * (xThree ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (xTwo4 ^ 4)) + ((x0 ^ 4) + (xThree ^ 4) - (x1 ^ 4) -
              (xTwo4 ^ 4)) * (xThree ^ 4)) * (xThree ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (xTwo4 ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (xTwo4 ^ 4) +
              ((x0 ^ 4) - (xTwo4 ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (xTwo4 ^ 4)) * (x1 ^ 4) * (xTwo4 ^ 4))) -
      (x1 * d3 - xThree * d1) ^ 2 * ρ ^ 2 := by
  have hab : xTwo4 ^ 7 * m0 + x0 ^ 7 * crossTerm7 =
      4 * (x0 ^ 7 * derivZero2 + xThree ^ 7 * reduce_last_normalized_ratio_eq_one - x1 ^ 7 * g1 - xTwo4 ^ 7 * g2) * (x1 * d3 - xThree * d1) := by
    subst hm0 hMinorTwoLe
    linear_combination 4 * (g1 * xThree - reduce_last_normalized_ratio_eq_one * x1) * h2 + 4 * (d1 * reduce_last_normalized_ratio_eq_one - d3 * g1) * h1
  have hq : x1 * xTwo4 ^ 15 * (xTwo4 * d3 - xThree * d2) - x0 ^ 7 * xTwo4 ^ 8 * xThree * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - xThree * d1) =
      (x1 * d3 - xThree * d1) * (x0 ^ 8 - x1 ^ 8) * (xTwo4 ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * xTwo4 ^ 8 * xThree) * h2 - (d3 * x1 * xTwo4 ^ 8) * h1
  have hEighthPowEq : (x0 ^ 4) ^ 2 + (xThree ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (xTwo4 ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * derivZero2 + xThree ^ 7 * reduce_last_normalized_ratio_eq_one - x1 ^ 7 * g1 - xTwo4 ^ 7 * g2) =
      ρ - (x0 ^ 4 + xThree ^ 4 - x1 ^ 4 - xTwo4 ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← scaled_pair_identity _ _ _ ρ _ _ _ _ _ hab hs hEighthPowEq]
  linear_combination (x1 * d3 - xThree * d1) * hq

theorem valuation_scaled_pair_bound2 {F : Type} [Field F] (w : Valuation F Γ) (centerTerm leftTerm2 rightTerm2 shiftTerm2 : F)
    (h : centerTerm ^ 2 + shiftTerm2 ^ 2 = leftTerm2 ^ 2 + rightTerm2 ^ 2) (h0 : w centerTerm ≤ 1) (h2 : w rightTerm2 ≤ 1) (h3 : w shiftTerm2 ≤ 1) :
    w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ≤ max (w (centerTerm - leftTerm2)) (w 2) := by
  have key : (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ^ 2 =
      2 * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) := lt_of_le_of_lt zero_le hc
  have hP : w (centerTerm - leftTerm2) < w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (centerTerm - rightTerm2) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) ≤
      w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ≤
      w 2 * w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have hSumLe : w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr hSumLe)

theorem valuation_square_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have hWitness : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hWitness]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem valuation_square_of_dominance {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem valuation_product_of_dominance {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact valuation_square_of_dominance w hy hx

theorem valuation_mixed_term_bound {F : Type} [Field F] (w : Valuation F Γ) (a p ρ centerTerm leftTerm2 rightTerm2 shiftTerm2 : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w centerTerm ≤ 1) (h1 : w leftTerm2 ≤ 1)
    (h2 : w rightTerm2 ≤ 1) (h3 : w shiftTerm2 ≤ 1) (hP : w (centerTerm - leftTerm2) ≤ M) (he : w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ≤ M)
    (hTwoMLt : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) +
          p ^ 2 * ρ * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) -
          p ^ 2 * ((centerTerm - leftTerm2) ^ 2 * (centerTerm - rightTerm2) ^ 2 + (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * (centerTerm + shiftTerm2 - leftTerm2 -
              rightTerm2) * shiftTerm2 +
            ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) * shiftTerm2 ^ 2 +
            (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * ((centerTerm - leftTerm2) * rightTerm2 + (centerTerm - rightTerm2) * leftTerm2) +
            2 * (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * leftTerm2 * rightTerm2)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := hTwoMLt.trans hM
  have hP1 : w (centerTerm - leftTerm2) ≤ 1 := hP.trans hM
  have hR : w (centerTerm - rightTerm2) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) ≤ 1 := he.trans hM
  have hPR : w ((centerTerm - leftTerm2) * (centerTerm - rightTerm2)) ≤ M := valuation_square_of_dominance w hP hR
  have hS : w ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (valuation_square_of_dominance w he h3))
  have hS1 : w ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((centerTerm - leftTerm2) ^ 2 * (centerTerm - rightTerm2) ^ 2 + (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2 +
      ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) * shiftTerm2 ^ 2 +
      (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * ((centerTerm - leftTerm2) * rightTerm2 + (centerTerm - rightTerm2) * leftTerm2) + 2 * (centerTerm - leftTerm2) * (centerTerm -
               rightTerm2) * leftTerm2 * rightTerm2) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine valuation_square_of_dominance w ?_ (hsq _ hR)
      rw [pow_two]; exact valuation_square_of_dominance w hP hP1
    · exact valuation_square_of_dominance w (valuation_square_of_dominance w hPR he1) h3
    · exact valuation_square_of_dominance w hS (hsq _ h3)
    · refine valuation_square_of_dominance w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine valuation_square_of_dominance w (valuation_square_of_dominance w ?_ h1) h2
      rw [mul_assoc]; exact valuation_product_of_dominance w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have hBound5 : w (a * p * ρ - a * p * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) +
      p ^ 2 * ρ * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) - p ^ 2 * ((centerTerm -
      leftTerm2) ^ 2 * (centerTerm - rightTerm2) ^ 2 +
      (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2 + ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 -
               rightTerm2) * shiftTerm2) * shiftTerm2 ^ 2 + (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * ((centerTerm - leftTerm2) * rightTerm2 + (centerTerm - rightTerm2) * leftTerm2) +
      2 * (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * leftTerm2 * rightTerm2)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans hTwoMLt)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 -
          rightTerm2) * shiftTerm2) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl hBound5
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans hTwoMLt)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]

theorem scaled_product_identity {F : Type} [Field F] (u a p ρ centerTerm leftTerm2 rightTerm2 shiftTerm2 : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) +
        p ^ 2 * ρ * ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) -
        p ^ 2 * ((centerTerm - leftTerm2) ^ 2 * (centerTerm - rightTerm2) ^ 2 + (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2 +
          ((centerTerm - leftTerm2) * (centerTerm - rightTerm2) + (centerTerm + shiftTerm2 - leftTerm2 - rightTerm2) * shiftTerm2) * shiftTerm2 ^ 2 +
          (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * ((centerTerm - leftTerm2) * rightTerm2 + (centerTerm - rightTerm2) * leftTerm2) +
          2 * (centerTerm - leftTerm2) * (centerTerm - rightTerm2) * leftTerm2 * rightTerm2)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((centerTerm / u ^ 4) - (leftTerm2 / u ^ 4)) * ((centerTerm / u ^ 4) -
          (rightTerm2 / u ^ 4)) + ((centerTerm / u ^ 4) + (shiftTerm2 / u ^ 4) - (leftTerm2 / u ^ 4) -
          (rightTerm2 / u ^ 4)) * (shiftTerm2 / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((centerTerm / u ^ 4) - (leftTerm2 / u ^ 4)) * ((centerTerm / u ^ 4) -
              (rightTerm2 / u ^ 4)) + ((centerTerm / u ^ 4) + (shiftTerm2 / u ^ 4) - (leftTerm2 / u ^ 4) -
              (rightTerm2 / u ^ 4)) * (shiftTerm2 / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((centerTerm / u ^ 4) - (leftTerm2 / u ^ 4)) ^ 2 * ((centerTerm / u ^ 4) - (rightTerm2 / u ^ 4)) ^ 2 +
              ((centerTerm / u ^ 4) - (leftTerm2 / u ^ 4)) * ((centerTerm / u ^ 4) - (rightTerm2 / u ^ 4)) * ((centerTerm / u ^ 4) +
              (shiftTerm2 / u ^ 4) - (leftTerm2 / u ^ 4) - (rightTerm2 / u ^ 4)) * (shiftTerm2 / u ^ 4) +
            (((centerTerm / u ^ 4) - (leftTerm2 / u ^ 4)) * ((centerTerm / u ^ 4) - (rightTerm2 / u ^ 4)) + ((centerTerm / u ^ 4) +
                (shiftTerm2 / u ^ 4) - (leftTerm2 / u ^ 4) - (rightTerm2 / u ^ 4)) * (shiftTerm2 / u ^ 4)) * (shiftTerm2 / u ^ 4) ^ 2 +
            ((centerTerm / u ^ 4) - (leftTerm2 / u ^ 4)) * ((centerTerm / u ^ 4) - (rightTerm2 / u ^ 4)) * (((centerTerm / u ^ 4) -
                (leftTerm2 / u ^ 4)) * (rightTerm2 / u ^ 4) + ((centerTerm / u ^ 4) - (rightTerm2 / u ^ 4)) * (leftTerm2 / u ^ 4)) +
            2 * ((centerTerm / u ^ 4) - (leftTerm2 / u ^ 4)) * ((centerTerm / u ^ 4) -
                (rightTerm2 / u ^ 4)) * (leftTerm2 / u ^ 4) * (rightTerm2 / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem translation_product_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D w δ c) (he : ¬ firstPairMaxRatio w c < 1) :
    (maxCoordValuation w c * w (firstChartExpression D δ c - secondChartExpression D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (octicPairingBoundTerm D w c) ((w 2 * normalizedBracketSup D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, hNonzero, -, -⟩ := hs
  have hDataZ : firstPairMaxRatio w (swapPairs3 c) = 1 ∧ normalizedOcticDifference w c < 1 ∧ normalizedBracketPairMax D w c < normalizedBracketSup D w c ∧ normalizedCubicMinorSup D w δ c < normalizedBracketSup D w c := by
    have h := hr
    unfold IsAdmissibleBlock at h
    rwa [if_neg he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := hDataZ
  have hle : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have hNormPos26 : 0 < maxCoordValuation w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (hNonzero 0))) (hle 0)
  have hnz : maxCoordValuation w c ≠ 0 := hNormPos26.ne'
  have hMaxLowEq : max (w (c 0)) (w (c 1)) = maxCoordValuation w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [firstPairMaxRatio, div_lt_one₀ hNormPos26]; exact h)
  have hMaxHighEq : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    have hA : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := max_coord_valuation_klein_four_permute2 w c 2
    have e1 : firstPairMaxRatio w (swapPairs3 c) = max (w (c 2)) (w (c 3)) / maxCoordValuation w c := by
      rw [firstPairMaxRatio, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation w c ^ 8 := by
    have h := hnb
    unfold normalizedOcticDifference octicDifference at h
    rwa [div_lt_one₀ (pow_pos hNormPos26 8)] at h
  obtain ⟨h0, h1⟩ := valuation_square_sum_bound w _ _ _ hMaxLowEq hbe
  have hDiffLt : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := valuation_square_sum_bound w _ _ _ hMaxHighEq hDiffLt
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have hMulLe33 := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at hMulLe33
    linear_combination (1 / 8 : F) * hMulLe33
  have hm0 : scaledDeletedRowMinor D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [scaledDeletedRowMinor, normalized_derivative_sum_bound]; rfl
  have hMinorTwoLe : scaledDeletedRowMinor D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [scaledDeletedRowMinor, normalized_derivative_sum_bound]; rfl
  obtain ⟨ρ, hRho⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * maxCoordValuation w c ^ 8 := by rw [hRho]; exact (hR K F w δ h2 hap).1 c heq
  have hE := four_variable_square_identity (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (scaledDeletedRowMinor D δ c 0) (scaledDeletedRowMinor D δ c 2) ρ heq hd hm0 hMinorTwoLe hRho
  have c0 : c 0 ≠ 0 := hNonzero 0
  have c2 : c 2 ≠ 0 := hNonzero 2
  have hdiff : firstChartExpression D δ c - secondChartExpression D δ c = (c 2 ^ 14 * (scaledDeletedRowMinor D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold firstChartExpression secondChartExpression octicDifference derivativeBracket
    field_simp
  rw [hE, scaled_product_identity (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : maxCoordValuation w c * w (firstChartExpression D δ c - secondChartExpression D δ c) =
      w (2 * ((c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : maxCoordValuation w c ^ 7 * maxCoordValuation w c ^ 14 = maxCoordValuation w c * maxCoordValuation w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (maxCoordValuation w c * maxCoordValuation w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have hCrossOneThree : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (scaledDeletedRowMinor D δ c 0) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
    have hmn : normalizedCubicMinor D w δ c 0 ≤ normalizedCubicMinorSup D w δ c := Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ 0)
    have e : w (scaledDeletedRowMinor D δ c 0) = normalizedCubicMinor D w δ c 0 * maxCoordValuation w c ^ 3 := by
      unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * scaledDeletedRowMinor D δ c 0 / c 0 ^ 10) ≤ normalizedBracketSup D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos hNormPos26 10)]
    calc maxCoordValuation w c ^ 7 * w (scaledDeletedRowMinor D δ c 0) ≤ maxCoordValuation w c ^ 7 * (normalizedBracketSup D w c * maxCoordValuation w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = normalizedBracketSup D w c * maxCoordValuation w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ normalizedBracketSup D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos hNormPos26 2)]; exact hCrossOneThree
  have hRhoDivLe : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos hNormPos26 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos hNormPos26 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have hRatioOne : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have hScaledBound20 := valuation_scaled_pair_bound2 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := valuation_mixed_term_bound w _ _ _ _ _ _ _ (normalizedBracketSup D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' hRhoDivLe
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) hScaledBound20 (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : firstPairMaxRatio w c = 1 := by rw [firstPairMaxRatio, hMaxLowEq, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, hRatioOne, mul_one]; exact hc
    have hOEq : normalizedOcticDifference w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold normalizedOcticDifference octicDifference
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have hProductEq12 : octicPairingBoundTerm D w c = normalizedBracketSup D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold octicPairingBoundTerm
      rw [hem, hOEq, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [hProductEq12, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem derivative_scaled_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * scaledDeletedRowMinor D δ c 1 = c 1 ^ 7 * scaledDeletedRowMinor D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * derivativeBracket D c 2 3 := by
  have hSuccOneZero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hSuccOneOne : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hSuccOneTwo : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hZeroSuccZero : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hSuccZeroOne : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hSolveEq : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    hSuccOneZero, hSuccOneOne, hSuccOneTwo, hZeroSuccZero, hSuccZeroOne, hSolveEq]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem derivative_mixed_term_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    secondChartExpression D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDeletedRowMinor D δ c 1 ^ 2 + derivativeBracket D c 2 3 *
      (c 1 ^ 8 * c 3 * derivativeBracket D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * derivativeBracket D c 2 3)) / c 1 ^ 14 := by
  have hTwoSuccZero : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hTwoSuccOne : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hTwoSuccTwo : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hSuccOneZero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hSuccOneOne : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hSuccOneTwo : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [secondChartExpression, octicDifference, scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, hTwoSuccZero, hTwoSuccOne, hTwoSuccTwo, hSuccOneZero, hSuccOneOne, hSuccOneTwo]

theorem normalized_product_bound2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (firstChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3]) =
      -(derivativeBracket D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * scaledDeletedRowMinor D δ c 0 + derivativeBracket D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := derivative_scaled_pair_bound D δ c heq hd
  rw [derivative_mixed_term_bound, firstChartExpression]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := scaledDeletedRowMinor D δ c 0
  set m1 := scaledDeletedRowMinor D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + derivativeBracket D c 2 3 * (c 1 ^ 8 * c 3 * derivativeBracket D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * derivativeBracket D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + derivativeBracket D c 2 3 * (c 1 ^ 8 * c 3 * derivativeBracket D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * derivativeBracket D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [derivativeBracket] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem specialization_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have hMulLe33 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hMulLe33
  linear_combination h

theorem valuation_scaled_square_bound {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (hTwoQ : w 2 * u ≤ Q) (hQLe24 : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have hDoubleEq2 : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG hDoubleEq2 hrel
  have hABLe : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have hAELe : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have hSumLe3 : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have hDiffLe10 : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) hAELe
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, hDoubleEq2]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans hTwoQ) (not_le.mpr hlt)
  have hValLe45 : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ hAELe
    · rw [map_mul]; exact mul_le_mul' hDiffLe10 hd
  have hTwoSqLe : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left hTwoQ u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans hTwoSqLe) hValLe45
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * hDoubleEq2
  rw [hK]
  have hTwoGLe : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (hValLe45.trans (mul_le_mul_left hQLe24 u)) _
  have hProdLe4 : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel hTwoGLe)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hTwoQ u) u) u) _
  have hProdBound18 : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ hABLe) hAELe) hAELe
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ hAELe) hSumLe3) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' hValLe45 hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) hAELe) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) hAELe) (Valuation.map_add_le _ hABLe hAELe)
  refine Valuation.map_add_le _ hProdLe4 ?_
  rw [map_mul]; exact mul_le_mul_right hProdBound18 _

theorem normalize_seventh_power_product (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem normalize_quadratic_scale_product (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem collect_sixteenth_power_factors (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem normalize_double_quadratic_product (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem expand_scaled_product_square (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem rewrite_scaled_product_of_sq_eq (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem split_eighth_power_product (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem translation_scaled_product_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D w δ c) (he : ¬ firstPairMaxRatio w c < 1) :
    (maxCoordValuation w c * w (firstChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (octicPairingBoundTerm D w c) ((w 2 * normalizedBracketSup D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hNonzero := hs.ne
  have heq := hs.eq
  have hd := specialization_product_bound D c heq
  have hk := normalized_product_bound2 D δ c heq hd (hNonzero 0) (hNonzero 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [IsAdmissibleBlock, if_neg he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (hNonzero i)
  have hNormPos26 : 0 < maxCoordValuation w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < maxCoordValuation w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k hNormPos26.ne')
  have hRatioEq22 : firstPairMaxRatio w c = 1 :=
    le_antisymm ((div_le_one₀ hNormPos26).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = maxCoordValuation w c := (div_eq_one_iff_eq hNormPos26.ne').mp hRatioEq22
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation w c ^ 8 := by
    have h := hnb
    rwa [normalizedOcticDifference, octicDifference, div_lt_one₀ (hnk 8)] at h
  have hC0Max : w (c 0) = maxCoordValuation w c := by
    by_contra h
    have hlt : w (c 0) < maxCoordValuation w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = maxCoordValuation w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have hMulLe33 : w (c 0 ^ 8 - c 1 ^ 8) = maxCoordValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd hMulLe33 hbe.ne
  have hC1Max : w (c 1) = maxCoordValuation w c := by
    by_contra h
    have hlt : w (c 1) < maxCoordValuation w c := lt_of_le_of_ne (hle 1) h
    have hMulLe33 : w (c 0 ^ 8 - c 1 ^ 8) = maxCoordValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, hC0Max]
      rw [Valuation.map_pow, Valuation.map_pow, hC0Max]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd hMulLe33 hbe.ne
  have hComboLe8 : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    intro i j
    rw [normalizedBracketSup, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (scaledDeletedRowMinor D δ c 0) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
    have h : normalizedCubicMinor D w δ c 0 ≤ normalizedBracketSup D w c :=
      (Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [normalizedCubicMinor, div_le_iff₀ (hnk 3)] at h
  have hTwoLe2 : w 2 ≤ 1 := h2.le
  have hPowLe82 : ∀ i, w (c i ^ 4) ≤ maxCoordValuation w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * maxCoordValuation w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have hTwoQ : w 2 * maxCoordValuation w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have hQLe24 : Q ≤ maxCoordValuation w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (hPowLe82 0) (hPowLe82 1)) ?_
    calc w 2 * maxCoordValuation w c ^ 4 ≤ 1 * maxCoordValuation w c ^ 4 := mul_le_mul_left hTwoLe2 _
      _ = maxCoordValuation w c ^ 4 := one_mul _
  have hRhoBound : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := valuation_scaled_square_bound w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (hPowLe82 0) (hPowLe82 1) (hPowLe82 2) (hPowLe82 3) hTwoLe2 hPQ hTwoQ hQLe24 hRhoBound
  have hValEqual : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [hValEqual] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = normalizedBracketSup D w c := ⟨_, rfl⟩
  rw [← hT] at hComboLe8 hm0
  have hA : w (2 * c 1 ^ 7 * H * scaledDeletedRowMinor D δ c 0) ≤ w 2 * T * Q * maxCoordValuation w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, hC1Max]
    calc w 2 * maxCoordValuation w c ^ 7 * w H * w (scaledDeletedRowMinor D δ c 0) ≤
          w 2 * maxCoordValuation w c ^ 7 * (Q * maxCoordValuation w c ^ 4) * (T * maxCoordValuation w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * maxCoordValuation w c ^ 14 := normalize_seventh_power_product _ _ _ _
  have hB : w (derivativeBracket D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * maxCoordValuation w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * maxCoordValuation w c ^ 2 * (w 2 * (Q * maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4 * maxCoordValuation w c ^ 4)) :=
          mul_le_mul' (hComboLe8 2 3) hX
      _ = w 2 * T * Q * maxCoordValuation w c ^ 14 := normalize_quadratic_scale_product _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (firstChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3])) ≤
      T * maxCoordValuation w c ^ 2 * (w 2 * T * Q * maxCoordValuation w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (hComboLe8 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, hC0Max, hC1Max] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (firstChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : maxCoordValuation w c * x * maxCoordValuation w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc maxCoordValuation w c ^ 16 * (maxCoordValuation w c * x * maxCoordValuation w c ^ 4) = maxCoordValuation w c ^ 7 * maxCoordValuation w c ^ 14 * x :=
          collect_sixteenth_power_factors _ _
      _ ≤ T * maxCoordValuation w c ^ 2 * (w 2 * T * Q * maxCoordValuation w c ^ 14) := hY
      _ = maxCoordValuation w c ^ 16 * (w 2 * T * T * Q) := normalize_double_quadratic_product _ _ _ _
  have hsq : (maxCoordValuation w c * x) ^ 2 * maxCoordValuation w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (maxCoordValuation w c * x) ^ 2 * maxCoordValuation w c ^ 8 = (maxCoordValuation w c * x * maxCoordValuation w c ^ 4) ^ 2 := by
          rw [mul_pow _ (maxCoordValuation w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * maxCoordValuation w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), expand_scaled_product_square]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have hTwoMulLt2 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, hC1Max]; exact hc
    have hDiffSquare : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left hTwoMulLt2]
    have hUnitRatioScaled : normalizedOcticDifference w c * maxCoordValuation w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [normalizedOcticDifference, octicDifference, div_mul_cancel₀ _ (hnk 8).ne', hDiffSquare]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have hNormNe13 : normalizedOcticDifference w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hUnitRatioScaled
      exact mul_ne_zero hP0 hP0 hUnitRatioScaled.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have hFourLeRatio : w 4 ≤ normalizedOcticDifference w c := by
      rw [normalizedOcticDifference, octicDifference, le_div_iff₀ (hnk 8), h4, hDiffSquare, split_eighth_power_product]
      exact mul_le_mul' hc.le hc.le
    have hProductEq12 : octicPairingBoundTerm D w c = T ^ 4 * normalizedOcticDifference w c := by
      rw [octicPairingBoundTerm, hRatioEq22, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left hFourLeRatio, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ hNormNe13]
    rw [rewrite_scaled_product_of_sq_eq _ _ _ _ _ hUnitRatioScaled, ← hProductEq12]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem scaled_generator_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : scaledDeletedRowMinor D δ (swapPairs3 c) 0 = scaledDeletedRowMinor D δ c 2 := by
  unfold scaledDeletedRowMinor
  congr 1
  simp [deletedRowDerivativeMinor, swapPairs3, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem valuation_scaled_sum_bound3 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : maxCoordValuation w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem scaled_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) ≤
      S.projectedUnitValuation 8 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
  have hn := valuation_scaled_sum_bound3 S.projectedUnitValuation c hb
  have hle : ∀ i, S.projectedUnitValuation (c i) ≤ maxCoordValuation S.projectedUnitValuation c := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ i)
  have hComboLe8 : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
    intro i j
    unfold normalizedBracketSup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.projectedUnitValuation (derivativeBracket D c 0 1) = normalizedFirstMinor D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
    unfold normalizedFirstMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = firstPairMaxRatio S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c := by
    unfold firstPairMaxRatio; rw [div_mul_cancel₀ _ hn]
  have hValFactor : maxCoordValuation S.projectedUnitValuation c ^ 3 = maxCoordValuation S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := pow_succ' (maxCoordValuation S.projectedUnitValuation c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.projectedUnitValuation (c i) * S.projectedUnitValuation (derivativeBracket D c j l) ≤
      max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
    intro i hi j l
    have hc : S.projectedUnitValuation (c i) ≤ firstPairMaxRatio S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.projectedUnitValuation (c i) * S.projectedUnitValuation (derivativeBracket D c j l)
        ≤ (firstPairMaxRatio S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c) * (normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) := mul_le_mul' hc (hComboLe8 j l)
      _ = firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3 := by rw [hValFactor]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have hProdLe3 : S.projectedUnitValuation (c 3) * S.projectedUnitValuation (derivativeBracket D c 0 1) ≤
      max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
    calc S.projectedUnitValuation (c 3) * S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ maxCoordValuation S.projectedUnitValuation c * (normalizedFirstMinor D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = normalizedFirstMinor D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 3 := by rw [hValFactor]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := normalized_derivative_sub_bound S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le hProdLe3 (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem scaled_dominance_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.projectedUnitValuation (c 0) = maxCoordValuation S.projectedUnitValuation c)
    (hu : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) ≤ S.projectedUnitValuation 8 * E * maxCoordValuation S.projectedUnitValuation c ^ 3)
    (hm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 0) = M * maxCoordValuation S.projectedUnitValuation c ^ 3) :
    maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c) ≤
      S.projectedUnitValuation 8 * E * max (S.projectedUnitValuation 8 * E) (S.projectedUnitValuation 2 * M) := by
  by_cases hn : maxCoordValuation S.projectedUnitValuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : firstChartExpression D (S.δ d) c - firstChartExpression D S.δ0 c =
      (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) *
        ((scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) + 2 * scaledDeletedRowMinor D S.δ0 c 0) / c 0 ^ 7 := by
    unfold firstChartExpression; rw [← sub_sq_factorization]; ring
  have hp := valuation_sub_sq_bound S.projectedUnitValuation _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < maxCoordValuation S.projectedUnitValuation c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc maxCoordValuation S.projectedUnitValuation c * (S.projectedUnitValuation ((scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) *
        ((scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) + 2 * scaledDeletedRowMinor D S.δ0 c 0)) / maxCoordValuation S.projectedUnitValuation c ^ 7)
      ≤ maxCoordValuation S.projectedUnitValuation c * (S.projectedUnitValuation 8 * E * max (S.projectedUnitValuation 8 * E) (S.projectedUnitValuation 2 * M) *
          (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3) / maxCoordValuation S.projectedUnitValuation c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have hPowSplit20 : maxCoordValuation S.projectedUnitValuation c ^ 7 = maxCoordValuation S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hPowSplit20]
        ac_rfl

theorem scaled_c_var_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.projectedUnitValuation (c 2) = maxCoordValuation S.projectedUnitValuation c)
    (hu : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) ≤ S.projectedUnitValuation 8 * E * maxCoordValuation S.projectedUnitValuation c ^ 3) :
    maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c) ≤
      S.projectedUnitValuation 8 * E * max (S.projectedUnitValuation 8 * E) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2) := by
  by_cases hn : maxCoordValuation S.projectedUnitValuation c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : secondChartExpression D (S.δ d) c - secondChartExpression D S.δ0 c = c 0 ^ 7 *
      ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) *
        ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) + 2 * scaledDeletedRowMinor D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold secondChartExpression; rw [← sub_sq_factorization]; ring
  have hm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 2) = normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
    unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := valuation_sub_sq_bound S.projectedUnitValuation _ _ _ _ _ hu hm
  have h0 : S.projectedUnitValuation (c 0) ≤ maxCoordValuation S.projectedUnitValuation c :=
    Finset.le_sup (f := fun j => S.projectedUnitValuation (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < maxCoordValuation S.projectedUnitValuation c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc maxCoordValuation S.projectedUnitValuation c * (S.projectedUnitValuation (c 0) ^ 7 * S.projectedUnitValuation ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) *
        ((scaledDeletedRowMinor D (S.δ d) c 2 - scaledDeletedRowMinor D S.δ0 c 2) + 2 * scaledDeletedRowMinor D S.δ0 c 2)) / maxCoordValuation S.projectedUnitValuation c ^ 14)
      ≤ maxCoordValuation S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 7 * (S.projectedUnitValuation 8 * E *
          max (S.projectedUnitValuation 8 * E) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2) *
          (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3)) / maxCoordValuation S.projectedUnitValuation c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have hNormPowShift : maxCoordValuation S.projectedUnitValuation c ^ 14 =
            maxCoordValuation S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 7 * (maxCoordValuation S.projectedUnitValuation c ^ 3 * maxCoordValuation S.projectedUnitValuation c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hNormPowShift]
        ac_rfl

theorem scaled_specialization_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (he : firstPairMaxRatio S.projectedUnitValuation c < 1) (x0 : Γ)
    (h1 : S.projectedUnitValuation 64 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ≤ x0)
    (h2 : S.projectedUnitValuation 16 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    size2 (max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) x0) =
      size2 (max (chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) x0) := by
  have hb := hs.ne 0
  have hn := valuation_scaled_sum_bound3 S.projectedUnitValuation c hb
  obtain ⟨hZeroLt, l1⟩ := valuation_four_coordinates_bound S.projectedUnitValuation c hb he
  obtain ⟨e2, hValFactor⟩ := valuation_pair_difference_bound S.projectedUnitValuation c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact hZeroLt
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := scaled_derivative_bound S d c hb
  have t := derivative_pair_sum_bound S d c hs.eq hb he
  set E := max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) with hE
  have hfin : S.projectedUnitValuation 8 * E * max (S.projectedUnitValuation 8 * E) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2) ≤ x0 := by
    have hSixtyFour2 : S.projectedUnitValuation 64 = S.projectedUnitValuation 8 * S.projectedUnitValuation 8 := by rw [← map_mul]; norm_num
    have hBaseSixteen : S.projectedUnitValuation 16 = S.projectedUnitValuation 8 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.projectedUnitValuation 8 * E) (S.projectedUnitValuation 2 * normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [hBaseSixteen]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [hSixtyFour2, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have hPermZero2 : kleinFourPermute 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [hPermZero2] at t0 t2 ⊢
    refine derivative_difference_bound S d c x0 t0 t2 (fun h => absurd h hZeroLt.ne)
      (fun _ => (scaled_c_var_bound S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have hbTwoEq : kleinFourPermute 2 c = swapPairs3 c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [hbTwoEq] at t0 t2 ⊢
    have nb : maxCoordValuation S.projectedUnitValuation (swapPairs3 c) = maxCoordValuation S.projectedUnitValuation c := max_coord_valuation_klein_four_permute2 S.projectedUnitValuation c 2
    have hFirstNorm : S.projectedUnitValuation (swapPairs3 c 0) = maxCoordValuation S.projectedUnitValuation (swapPairs3 c) := by rw [nb]; exact e2
    have hu' : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) (swapPairs3 c) 0 - scaledDeletedRowMinor D S.δ0 (swapPairs3 c) 0) ≤
        S.projectedUnitValuation 8 * E * maxCoordValuation S.projectedUnitValuation (swapPairs3 c) ^ 3 := by
      rw [scaled_generator_bound, scaled_generator_bound, nb]; exact hu
    have hm' : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (swapPairs3 c) 0) =
        normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 * maxCoordValuation S.projectedUnitValuation (swapPairs3 c) ^ 3 := by
      rw [scaled_generator_bound, nb]; unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine derivative_difference_bound S d (swapPairs3 c) x0 t0 t2
      (fun _ => (scaled_dominance_bound S d (swapPairs3 c) E _ hFirstNorm hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) hZeroLt.ne) (fun h _ => absurd hFirstNorm h)

theorem cube_eq_mul_sq (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem product_bound_of_scaled_bounds {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [cube_eq_mul_sq]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem mul_self_lt_mul_self2 {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem bound_of_scaled_fourth_power {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem bound_of_fourth_power_and_mu_le {a E M x0 mu r B : Γ} (hMuLe11 : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl hMuLe11) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem valuation_power_product_bound {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (hMuLe11 : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have hValSixtyFour : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have hSixteenEq : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have hPowEight6 : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := valuation_sub_sq_bound v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [hSixteenEq]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le hMuLe11
          _ = v 64 * E ^ 2 := by rw [hValSixtyFour, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have hPowSplit20 : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), hPowSplit20]
          ac_rfl
  · right
    push Not at hA
    have hO2 := hO hA
    have hValNe32 : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at hO2
      exact absurd hO2 (not_lt_of_ge zero_le)
    have hFourELt : v 4 * E < M := by
      have hMulLe2 : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le hMuLe11
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le hMulLe2
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [hPowEight6, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right hFourELt hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have hAddLe : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have hOLt : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact hO2
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left hOLt, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr hValNe32)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hAddLe) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem derivative_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (localFactor2 localOffset : F)
    (h : maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation (localFactor2 - localOffset) ≤ x0 ∨ S.projectedUnitValuation (localFactor2 - localOffset) < S.projectedUnitValuation localOffset) :
    size2 (max (maxCoordValuation (S.w d) c * S.w d localFactor2) x0) = size2 (max (maxCoordValuation S.projectedUnitValuation c * S.projectedUnitValuation localOffset) x0) := by
  rcases h with h | h
  · exact derivative_product_bound S d c x0 _ _ h
  · rw [dim_max_eq_of_packed ((packed_coordinate_norm (packed_valuation_of_extension S d) c).mul (packed_valuation_of_extension S d localFactor2)),
      Valuation.map_eq_of_sub_lt S.projectedUnitValuation h]

theorem normalized_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (he : firstPairMaxRatio w c < 1) :
    w (c 0) < maxCoordValuation w c ∧ w (c 1) < maxCoordValuation w c ∧ w (c 2) = maxCoordValuation w c ∧ w (c 3) = maxCoordValuation w c := by
  obtain ⟨hZeroLt, l1⟩ := valuation_four_coordinates_bound w c (hs.ne 0) he
  obtain ⟨e2, hValFactor⟩ := valuation_pair_difference_bound w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact hZeroLt
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨hZeroLt, l1, e2, hValFactor⟩

theorem generator_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : maxCoordValuation w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * maxCoordValuation w c) ∧ w (c 0) ≤ firstPairMaxRatio w c * maxCoordValuation w c ∧ w (c 1) ≤ firstPairMaxRatio w c * maxCoordValuation w c ∧
    (∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2) ∧
    w (derivativeBracket D c 1 0) ≤ normalizedFirstMinor D w c * maxCoordValuation w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = firstPairMaxRatio w c * maxCoordValuation w c := by
    unfold firstPairMaxRatio; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold normalizedBracketSup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 := by unfold derivativeBracket; ring
    unfold normalizedFirstMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem c_var_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (he : firstPairMaxRatio S.projectedUnitValuation c < 1) (x0 : Γ)
    (h2 : S.projectedUnitValuation 2 < 1)
    (h1 : S.projectedUnitValuation 64 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ≤ x0)
    (h4 : S.projectedUnitValuation 256 * firstPairMaxRatio S.projectedUnitValuation c ^ 7 * normalizedBracketSup D S.projectedUnitValuation c *
      max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 3 ≤ x0 ^ 2) :
    maxCoordValuation S.projectedUnitValuation (kleinFourPermute 1 c) * S.projectedUnitValuation (secondChartExpression D (S.δ d) (kleinFourPermute 1 c) - secondChartExpression D S.δ0 (kleinFourPermute 1 c)) ≤ x0 ∨
      S.projectedUnitValuation (secondChartExpression D (S.δ d) (kleinFourPermute 1 c) - secondChartExpression D S.δ0 (kleinFourPermute 1 c)) <
        S.projectedUnitValuation (secondChartExpression D S.δ0 (kleinFourPermute 1 c)) := by
  obtain ⟨hZeroLt, -, -, hValFactor⟩ := normalized_fourth_power_bound S.projectedUnitValuation c hs he
  have hn : maxCoordValuation S.projectedUnitValuation c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hZeroLt)
  obtain ⟨hCoordBound22, hFirstEq12, hbOne2, bp, hbp⟩ := generator_fourth_power_bound D S.projectedUnitValuation c hn
  rw [max_coord_valuation_klein_four_permute2]
  obtain ⟨b, hb⟩ : ∃ b, b = kleinFourPermute 1 c := ⟨_, rfl⟩
  rw [← hb]
  have hPermZero2 : b 0 = c 1 := by rw [hb]; rfl
  have hbOneEq : b 1 = c 0 := by rw [hb]; rfl
  have hbTwoEq : b 2 = c 3 := by rw [hb]; rfl
  have hbThreeEq : b 3 = c 2 := by rw [hb]; rfl
  have firstCombo : derivativeBracket D b 0 1 = derivativeBracket D c 1 0 := by rw [hb]; rfl
  have hComboEq2 : derivativeBracket D b 0 3 = derivativeBracket D c 1 2 := by rw [hb]; rfl
  have thirdCombo : derivativeBracket D b 1 3 = derivativeBracket D c 0 2 := by rw [hb]; rfl
  set n := maxCoordValuation S.projectedUnitValuation c with hnd
  set E := max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) with hE
  have T1 : S.projectedUnitValuation (c 2) * S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ E * n ^ 3 :=
    product_bound_of_scaled_bounds (hCoordBound22 2) hbp (by rw [one_mul]; exact le_max_left _ _)
  have hBound160 : S.projectedUnitValuation (c 0) * S.projectedUnitValuation (derivativeBracket D c 1 2) ≤ E * n ^ 3 :=
    product_bound_of_scaled_bounds hFirstEq12 (bp 1 2) (le_max_right _ _)
  have hProdLe40 : S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 0 2) ≤ E * n ^ 3 :=
    product_bound_of_scaled_bounds hbOne2 (bp 0 2) (le_max_right _ _)
  have hdm := normalized_derivative_sub_bound S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, hbThreeEq, firstCombo, hbOneEq, hComboEq2, hPermZero2, thirdCombo] at hdm
  have hu : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) b 2 - scaledDeletedRowMinor D S.δ0 b 2) ≤ S.projectedUnitValuation 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 hBound160) hProdLe40))
  have hComparison38 : secondChartExpression D (S.δ d) b - secondChartExpression D S.δ0 b = b 0 ^ 7 *
      ((scaledDeletedRowMinor D (S.δ d) b 2 - scaledDeletedRowMinor D S.δ0 b 2) *
        ((scaledDeletedRowMinor D (S.δ d) b 2 - scaledDeletedRowMinor D S.δ0 b 2) + 2 * scaledDeletedRowMinor D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold secondChartExpression; ring
  have hChartEq4 : secondChartExpression D S.δ0 b = (b 0 ^ 7 * scaledDeletedRowMinor D S.δ0 b 2 ^ 2 +
      derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * derivativeBracket D b 1 3)) / b 2 ^ 14 := rfl
  rw [hComparison38, hChartEq4]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hRatioEq22 : firstPairMaxRatio S.projectedUnitValuation c ≤ 1 := he.le
  have hRatioPowLe2 : (S.projectedUnitValuation (c 1) / n) ^ 7 ≤ firstPairMaxRatio S.projectedUnitValuation c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr hbOne2) 7
  have hq : S.projectedUnitValuation (b 0 ^ 7) = (S.projectedUnitValuation (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, hPermZero2, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.projectedUnitValuation (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, hbTwoEq, hValFactor]
  have hm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 2) = S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine valuation_power_product_bound S.projectedUnitValuation h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (hRatioPowLe2.trans (pow_le_one₀ zero_le hRatioEq22)) hu hm h1 fun hx => ?_
  have hSixteenSq : S.projectedUnitValuation 16 * S.projectedUnitValuation 16 = S.projectedUnitValuation 256 := by rw [← map_mul]; norm_num
  have hX0SqBound : S.projectedUnitValuation 16 * S.projectedUnitValuation 16 * firstPairMaxRatio S.projectedUnitValuation c ^ 7 * normalizedBracketSup D S.projectedUnitValuation c * E ^ 3 ≤ x0 ^ 2 := by
    rw [hSixteenSq]; exact h4
  have hlt := bound_of_fourth_power_and_mu_le hRatioPowLe2 hX0SqBound hx
  have hbe : S.projectedUnitValuation (octicDifference b) ≤ n ^ 8 := by
    unfold octicDifference
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, hPermZero2]; exact pow_le_pow_left₀ zero_le ((hCoordBound22 _).trans (one_mul n).le) 8
    · rw [map_pow, hbOneEq]; exact pow_le_pow_left₀ zero_le ((hCoordBound22 _).trans (one_mul n).le) 8
  have hsum : S.projectedUnitValuation (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * derivativeBracket D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, hbTwoEq, hValFactor, hbThreeEq, firstCombo, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, hPermZero2, thirdCombo, mul_assoc]
      exact mul_le_mul' hbe hProdLe40
  have hP : S.projectedUnitValuation (derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * derivativeBracket D b 1 3)) ≤
      normalizedBracketSup D S.projectedUnitValuation c * E * n ^ 13 := by
    rw [map_mul]
    calc S.projectedUnitValuation (derivativeBracket D b 1 3) * S.projectedUnitValuation (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * derivativeBracket D b 1 3)
        ≤ normalizedBracketSup D S.projectedUnitValuation c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [thirdCombo]; exact bp 0 2) hsum
      _ = normalizedBracketSup D S.projectedUnitValuation c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.projectedUnitValuation (b 0 ^ 7) * S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 2) ^ 2 =
      (S.projectedUnitValuation (c 1) / n) ^ 7 * (S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem dominance_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : NondegenerateSolution D c)
    (he : firstPairMaxRatio S.projectedUnitValuation c < 1) (x0 : Γ) (h2 : S.projectedUnitValuation 2 < 1)
    (h1 : S.projectedUnitValuation 64 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ≤ x0)
    (h3 : S.projectedUnitValuation 256 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 4 ≤ x0 ^ 2) :
    maxCoordValuation S.projectedUnitValuation (kleinFourPermute 3 c) * S.projectedUnitValuation (firstChartExpression D (S.δ d) (kleinFourPermute 3 c) - firstChartExpression D S.δ0 (kleinFourPermute 3 c)) ≤ x0 ∨
      S.projectedUnitValuation (firstChartExpression D (S.δ d) (kleinFourPermute 3 c) - firstChartExpression D S.δ0 (kleinFourPermute 3 c)) <
        S.projectedUnitValuation (firstChartExpression D S.δ0 (kleinFourPermute 3 c)) := by
  obtain ⟨hZeroLt, -, -, hValFactor⟩ := normalized_fourth_power_bound S.projectedUnitValuation c hs he
  have hn : maxCoordValuation S.projectedUnitValuation c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hZeroLt)
  obtain ⟨hCoordBound22, hFirstEq12, hbOne2, bp, hbp⟩ := generator_fourth_power_bound D S.projectedUnitValuation c hn
  rw [max_coord_valuation_klein_four_permute2]
  obtain ⟨b, hb⟩ : ∃ b, b = kleinFourPermute 3 c := ⟨_, rfl⟩
  rw [← hb]
  have hPermZero2 : b 0 = c 3 := by rw [hb]; rfl
  have hbOneEq : b 1 = c 2 := by rw [hb]; rfl
  have hbTwoEq : b 2 = c 1 := by rw [hb]; rfl
  have hbThreeEq : b 3 = c 0 := by rw [hb]; rfl
  have comboOneTwo : derivativeBracket D b 1 2 = derivativeBracket D c 2 1 := by rw [hb]; rfl
  have thirdCombo : derivativeBracket D b 1 3 = derivativeBracket D c 2 0 := by rw [hb]; rfl
  have comboTwoThree : derivativeBracket D b 2 3 = derivativeBracket D c 1 0 := by rw [hb]; rfl
  set n := maxCoordValuation S.projectedUnitValuation c with hnd
  set E := max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) with hE
  have T1 : S.projectedUnitValuation (c 2) * S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ E * n ^ 3 :=
    product_bound_of_scaled_bounds (hCoordBound22 2) hbp (by rw [one_mul]; exact le_max_left _ _)
  have hBound160 : S.projectedUnitValuation (c 0) * S.projectedUnitValuation (derivativeBracket D c 2 1) ≤ E * n ^ 3 :=
    product_bound_of_scaled_bounds hFirstEq12 (bp 2 1) (le_max_right _ _)
  have hProdLe40 : S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 2 0) ≤ E * n ^ 3 :=
    product_bound_of_scaled_bounds hbOne2 (bp 2 0) (le_max_right _ _)
  have hdm := normalized_derivative_sub_bound S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, hbThreeEq, comboOneTwo, hbTwoEq, thirdCombo, hbOneEq, comboTwoThree] at hdm
  have hu : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) b 0 - scaledDeletedRowMinor D S.δ0 b 0) ≤ S.projectedUnitValuation 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le hBound160 hProdLe40) T1))
  have hComparison38 : firstChartExpression D (S.δ d) b - firstChartExpression D S.δ0 b = 1 *
      ((scaledDeletedRowMinor D (S.δ d) b 0 - scaledDeletedRowMinor D S.δ0 b 0) *
        ((scaledDeletedRowMinor D (S.δ d) b 0 - scaledDeletedRowMinor D S.δ0 b 0) + 2 * scaledDeletedRowMinor D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold firstChartExpression; ring
  have hChartEq4 : firstChartExpression D S.δ0 b = (1 * scaledDeletedRowMinor D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) / b 0 ^ 7 := by
    unfold firstChartExpression; ring
  rw [hComparison38, hChartEq4]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.projectedUnitValuation (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.projectedUnitValuation (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, hPermZero2, hValFactor]
  have hm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 0) = S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine valuation_power_product_bound S.projectedUnitValuation h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have hSixteenSq : S.projectedUnitValuation 16 * S.projectedUnitValuation 16 = S.projectedUnitValuation 256 := by rw [← map_mul]; norm_num
  have hX0SqGe : S.projectedUnitValuation 16 * S.projectedUnitValuation 16 * E ^ 4 ≤ x0 ^ 2 := by rw [hSixteenSq]; exact h3
  have hAux10 := bound_of_scaled_fourth_power hX0SqGe (by rwa [one_mul] at hx)
  have hMulLt : E * n ^ 3 < S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right hAux10 hn3
  rw [← hm] at hMulLt
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, hbOneEq, hbTwoEq, thirdCombo, comboTwoThree]
  calc S.projectedUnitValuation (c 2) * S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 2 0) * S.projectedUnitValuation (derivativeBracket D c 1 0)
      = (S.projectedUnitValuation (c 2) * S.projectedUnitValuation (derivativeBracket D c 1 0)) * (S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 hProdLe40
    _ < S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 0) * S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 b 0) := mul_self_lt_mul_self2 hMulLt

theorem specialization_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : NondegenerateSolution D c) (he : firstPairMaxRatio S.projectedUnitValuation c < 1) (x0 : Γ)
    (h1 : S.projectedUnitValuation 64 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ≤ x0)
    (h3 : S.projectedUnitValuation 256 * max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.projectedUnitValuation 256 * firstPairMaxRatio S.projectedUnitValuation c ^ 7 * normalizedBracketSup D S.projectedUnitValuation c *
      max (normalizedFirstMinor D S.projectedUnitValuation c) (firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    size2 (max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) x0) =
      size2 (max (chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) x0) := by
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, hValFactor⟩ := normalized_fourth_power_bound S.projectedUnitValuation c hs he
  rcases hk with rfl | rfl
  · have t0 := derivative_pair_sum_bound S d c hs.eq (hs.ne 0) he 1 0
    have t2 := derivative_pair_sum_bound S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.projectedUnitValuation (kleinFourPermute 1 c 0) = maxCoordValuation S.projectedUnitValuation (kleinFourPermute 1 c) := by
      rw [max_coord_valuation_klein_four_permute2]; exact l1.ne
    have y2 : S.projectedUnitValuation (kleinFourPermute 1 c 2) = maxCoordValuation S.projectedUnitValuation (kleinFourPermute 1 c) := by
      rw [max_coord_valuation_klein_four_permute2]; exact hValFactor
    unfold chartBound5
    rw [if_neg n0, if_neg (mt t0.mp n0), if_pos y2, if_pos (t2.mpr y2)]
    exact derivative_fourth_power_bound S d _ x0 _ _ (c_var_fourth_power_bound S d c hs he x0 h2 h1 h4)
  · have t0 := derivative_pair_sum_bound S d c hs.eq (hs.ne 0) he 3 0
    have hFirstMax6 : S.projectedUnitValuation (kleinFourPermute 3 c 0) = maxCoordValuation S.projectedUnitValuation (kleinFourPermute 3 c) := by
      rw [max_coord_valuation_klein_four_permute2]; exact hValFactor
    unfold chartBound5
    rw [if_pos hFirstMax6, if_pos (t0.mpr hFirstMax6)]
    exact derivative_fourth_power_bound S d _ x0 _ _ (dominance_fourth_power_bound S d c hs he x0 h2 h1 h3)

theorem valuation_square_product_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hMulLe33, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hMulLe33, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem le_of_square_le_square (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem generator_square_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (derivativeBracket D a j i) = w (derivativeBracket D a i j) := by
  rw [show derivativeBracket D a j i = -derivativeBracket D a i j by unfold derivativeBracket; ring, Valuation.map_neg]

theorem c_var_square_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : NondegenerateSolution D c) (k : Fin 4) : NondegenerateSolution D (kleinFourPermute k c) := by
  obtain ⟨heq, hNonzero, ⟨hOrderOne11, hNeSub, hNeqSum⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [kleinFourPermute, swapPairs3] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [kleinFourPermute, swapPairs3, hNonzero]
  · fin_cases k
    · exact ⟨hOrderOne11, hNeSub, hNeqSum⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => hOrderOne11 h.symm, fun h => hNeSub (by linear_combination heq + h),
        fun h => hNeqSum (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => hOrderOne11 (by linear_combination heq + h), fun h => hNeSub h.symm,
        fun h => hNeqSum (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => hOrderOne11 (by linear_combination heq - h),
        fun h => hNeSub (by linear_combination heq - h),
        fun h => hNeqSum (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [kleinFourPermute, swapPairs3] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem valuation_quartic_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (octicDifference (kleinFourPermute k c)) = w (octicDifference c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem specialization_square_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : normalizedBracketPairMax D w (kleinFourPermute k c) = normalizedBracketPairMax D w c := by
  unfold normalizedBracketPairMax
  rw [max_coord_valuation_klein_four_permute2]
  congr 1
  fin_cases k
  · rfl
  · show max (w (derivativeBracket D c 1 0)) (w (derivativeBracket D c 3 2)) = max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3))
    rw [generator_square_bound D w c 0 1, generator_square_bound D w c 2 3]
  · show max (w (derivativeBracket D c 2 3)) (w (derivativeBracket D c 0 1)) = max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3))
    exact max_comm _ _
  · show max (w (derivativeBracket D c 3 2)) (w (derivativeBracket D c 1 0)) = max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3))
    rw [generator_square_bound D w c 2 3, generator_square_bound D w c 0 1, max_comm]

theorem translation_square_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : NondegenerateSolution D c) (hr : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c) (he : ¬ firstPairMaxRatio S.projectedUnitValuation c < 1)
    (hnd : ¬ SmallPrimaryBound D S.projectedUnitValuation S.δ0 c) (X : Γ) (hX : primaryBoundSquared D S.projectedUnitValuation S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    size2 (max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (S.projectedUnitValuation 2 * X)) := by
  have h2 : S.projectedUnitValuation 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.projectedUnitValuation (c i) ≤ maxCoordValuation S.projectedUnitValuation c := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ i)
  have hnpos : 0 < maxCoordValuation S.projectedUnitValuation c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : maxCoordValuation S.projectedUnitValuation c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold IsAdmissibleBlock at hr'
  rw [if_neg he] at hr'
  obtain ⟨hEm, hnb, hnn, hjm⟩ := hr'
  have hMaxLowEq : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = maxCoordValuation S.projectedUnitValuation c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold firstPairMaxRatio; rw [div_lt_one₀ hnpos]; exact hlt
  have hMaxEq2 : maxCoordValuation S.projectedUnitValuation (swapPairs3 c) = maxCoordValuation S.projectedUnitValuation c := max_coord_valuation_klein_four_permute2 S.projectedUnitValuation c 2
  have hMaxHighEq : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = maxCoordValuation S.projectedUnitValuation c := by
    unfold firstPairMaxRatio at hEm
    rw [hMaxEq2] at hEm
    exact (div_eq_one_iff_eq hn).mp hEm
  have hUnitRatioLe : S.projectedUnitValuation (c 0 ^ 8 - c 1 ^ 8) < maxCoordValuation S.projectedUnitValuation c ^ 8 := by
    unfold normalizedOcticDifference at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := valuation_square_product_bound S.projectedUnitValuation _ _ _ hMaxLowEq hUnitRatioLe
  have hDiff23Lt : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) < maxCoordValuation S.projectedUnitValuation c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, hValFactor⟩ := valuation_square_product_bound S.projectedUnitValuation _ _ _ hMaxHighEq hDiff23Lt
  have hAllEq4 : ∀ i, S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact hValFactor
  have hem : firstPairMaxRatio S.projectedUnitValuation c = 1 := by unfold firstPairMaxRatio; rw [hMaxLowEq, div_self hn]
  have hAdmissible89 : (S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation c ^ 2) ^ 2 < X ^ 2 := by
    unfold SmallPrimaryBound at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have hSqLe : S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation c ^ 2 ≤ X := le_of_square_le_square _ _ hAdmissible89.le
  have hProductEq12 : octicPairingBoundTerm D S.projectedUnitValuation c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold primaryBoundSquared
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hEightLeTwo : S.projectedUnitValuation 8 ≤ S.projectedUnitValuation 2 := by
    have e : S.projectedUnitValuation 8 = S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * S.projectedUnitValuation 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨hBlockNorm, hDomMid, hDomLast⟩ := (dominance_bound_le_max D S.projectedUnitValuation S.δ0 c).1 k
  have hNormNe13 : maxCoordValuation S.projectedUnitValuation (kleinFourPermute k c) ≠ 0 := by rw [hBlockNorm]; exact hn
  have hPermAllMax : ∀ i, S.projectedUnitValuation (kleinFourPermute k c i) = maxCoordValuation S.projectedUnitValuation (kleinFourPermute k c) := by
    intro i
    rw [hBlockNorm]
    fin_cases k <;> fin_cases i <;> exact hAllEq4 _
  have emb : firstPairMaxRatio S.projectedUnitValuation (kleinFourPermute k c) = 1 := by
    unfold firstPairMaxRatio; rw [hPermAllMax 0, hPermAllMax 1, max_self, div_self hNormNe13]
  have hNotLt : ¬ firstPairMaxRatio S.projectedUnitValuation (kleinFourPermute k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have hPermScaleOne : firstPairMaxRatio S.projectedUnitValuation (swapPairs3 (kleinFourPermute k c)) = 1 := by
    have hA : maxCoordValuation S.projectedUnitValuation (swapPairs3 (kleinFourPermute k c)) = maxCoordValuation S.projectedUnitValuation (kleinFourPermute k c) :=
      max_coord_valuation_klein_four_permute2 S.projectedUnitValuation (kleinFourPermute k c) 2
    have hM : max (S.projectedUnitValuation (swapPairs3 (kleinFourPermute k c) 0)) (S.projectedUnitValuation (swapPairs3 (kleinFourPermute k c) 1)) =
        maxCoordValuation S.projectedUnitValuation (kleinFourPermute k c) := by
      show max (S.projectedUnitValuation (kleinFourPermute k c 2)) (S.projectedUnitValuation (kleinFourPermute k c 3)) = _
      rw [hPermAllMax 2, hPermAllMax 3, max_self]
    unfold firstPairMaxRatio
    rw [hA, hM, div_self hNormNe13]
  have permRatio : normalizedOcticDifference S.projectedUnitValuation (kleinFourPermute k c) = normalizedOcticDifference S.projectedUnitValuation c := by
    unfold normalizedOcticDifference; rw [valuation_quartic_bound S.projectedUnitValuation c heq k, hBlockNorm]
  have hInsep : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (kleinFourPermute k c) := by
    unfold IsAdmissibleBlock
    rw [if_neg hNotLt]
    refine ⟨hPermScaleOne, permRatio ▸ hnb, ?_, ?_⟩
    · rw [specialization_square_bound, hDomMid]; exact hnn
    · rw [hDomLast, hDomMid]; exact hjm
  have posb : octicPairingBoundTerm D S.projectedUnitValuation (kleinFourPermute k c) = octicPairingBoundTerm D S.projectedUnitValuation c := by
    unfold octicPairingBoundTerm; rw [hDomMid, permRatio, emb, hem]
  have hMatched16 := c_var_square_bound c hs k
  have hBound3 : S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation (kleinFourPermute k c) *
      max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation (kleinFourPermute k c)) (S.projectedUnitValuation 2 * normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) ≤
      S.projectedUnitValuation 2 * X := by
    rw [hDomMid, hDomLast]
    calc S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c)
        ≤ S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * (S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' hEightLeTwo le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.projectedUnitValuation 8 * (S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.projectedUnitValuation 2 * X := mul_le_mul' hEightLeTwo hSqLe
  obtain ⟨hDomFirst, hOffsetBound, hCenterCondition⟩ := specialization_dominance_bound S d (kleinFourPermute k c) (S.projectedUnitValuation 2 * X) hBound3
  have hMaxLe : max (octicPairingBoundTerm D S.projectedUnitValuation (kleinFourPermute k c)) ((S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation (kleinFourPermute k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, hDomMid]; exact max_le hProductEq12 hAdmissible89.le
  have hProdLe : maxCoordValuation S.projectedUnitValuation (kleinFourPermute k c) *
      S.projectedUnitValuation (firstChartExpression D S.δ0 (kleinFourPermute k c) - secondChartExpression D S.δ0 (kleinFourPermute k c)) ≤ S.projectedUnitValuation 2 * X := by
    refine le_of_square_le_square _ _ ((translation_product_bound hR D S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 _ hMatched16 hInsep hNotLt).trans ?_)
    rw [mul_pow (S.projectedUnitValuation 2) X]; exact mul_le_mul' le_rfl hMaxLe
  have hProdLe2 : maxCoordValuation S.projectedUnitValuation (kleinFourPermute k c) * S.projectedUnitValuation (firstChartExpression D S.δ0 (kleinFourPermute k c) -
      secondChartExpression D S.δ0 ![kleinFourPermute k c 0, kleinFourPermute k c 2, kleinFourPermute k c 1, kleinFourPermute k c 3]) ≤ S.projectedUnitValuation 2 * X := by
    refine le_of_square_le_square _ _ ((translation_scaled_product_bound hR D S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 _ hMatched16 hInsep hNotLt).trans ?_)
    rw [mul_pow (S.projectedUnitValuation 2) X]; exact mul_le_mul' le_rfl hMaxLe
  exact c_var_max_bound S d (kleinFourPermute k c) hMatched16.eq (S.projectedUnitValuation 2 * X) (fun h => Or.inl (hDomFirst h))
    (fun h => Or.inl (hOffsetBound h)) (fun h _ => Or.inl (hCenterCondition h)) (fun _ _ => hProdLe) (fun _ _ _ => hProdLe2)
    (fun h => absurd (hPermAllMax 0) h.ne)

theorem sq_le_of_fourth_le_sq {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem specialization_of_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : NondegenerateSolution D c) (k : Fin 4) :
    (kleinFourPermute k c 0 ^ 8 + kleinFourPermute k c 3 ^ 8 = kleinFourPermute k c 1 ^ 8 + kleinFourPermute k c 2 ^ 8) ∧
      ∀ j, kleinFourPermute k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [kleinFourPermute, swapPairs3] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [kleinFourPermute, swapPairs3, n]

theorem admissible_of_translation_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : NondegenerateSolution D c) (X : Γ) (hX : max (normalizedBracketSup D S.projectedUnitValuation c) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    size2 (max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (S.projectedUnitValuation 2 * X)) := by
  obtain ⟨heq, hNonzero⟩ := specialization_of_fourth_power_bound hs k
  set c' := kleinFourPermute k c with hc'
  have hM := sq_le_of_fourth_le_sq hX
  obtain ⟨hnA, hep, hjm⟩ := (dominance_bound_le_max D S.projectedUnitValuation S.δ0 c).1 k
  obtain ⟨-, hMaxBound10, sep, hSepBound, hDominance2⟩ := dominance_bound_le_max D S.projectedUnitValuation S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.projectedUnitValuation 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have hEightLeTwo : S.projectedUnitValuation 8 ≤ S.projectedUnitValuation 2 := by
    have hPowEight6 : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [hPowEight6, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have hTwoLt13 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (normalizedBracketSup D S.projectedUnitValuation c) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c) with hMDef
  have hbound : ∀ y : Γ, y ≤ S.projectedUnitValuation 2 * max (normalizedBracketSup D S.projectedUnitValuation c') (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c') ^ 2 →
      y ≤ S.projectedUnitValuation 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c' * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c') (S.projectedUnitValuation 2 * normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c') ≤
      S.projectedUnitValuation 2 * X := by
    rw [hep, hjm]
    have a1 : S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c ≤ M :=
      (mul_le_of_le_one_left' (hEightLeTwo.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c) ≤ S.projectedUnitValuation 2 * M :=
      max_le ((mul_le_mul_left hEightLeTwo _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c * max (S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation c) (S.projectedUnitValuation 2 * normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c)
        ≤ M * (S.projectedUnitValuation 2 * M) := mul_le_mul' a1 a2
      _ = S.projectedUnitValuation 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.projectedUnitValuation 2 * X := mul_le_mul_right hM _
  obtain ⟨hDomFirst, hOffsetBound, hCenterCondition⟩ := specialization_dominance_bound S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine c_var_max_bound S d c' heq _ (fun h => Or.inl (hDomFirst h)) (fun h => Or.inl (hOffsetBound h))
    (fun h _ => Or.inl (hCenterCondition h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (translation_coordinate_bound hR D S.projectedUnitValuation S.δ0 hTwoLt13 S.generatorPencil2 c' heq hNonzero h0 h2)
  · intro h0 h1 _
    have := translation_coordinate_bound hR D S.projectedUnitValuation S.δ0 hTwoLt13 S.generatorPencil2 ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [hNonzero])
      (by simpa [hMaxBound10] using h0) (by simpa [hMaxBound10] using h1)
    rw [hMaxBound10, sep, hSepBound, hDominance2] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (translation_dominance_bound hR D S.projectedUnitValuation S.δ0 hTwoLt13 S.generatorPencil2 c' heq hNonzero h0 h1 h2)

theorem eq_one_of_pow_eight_eq_one {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem le_of_sq_le_sq3 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem lt_of_sq_lt_sq {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem normalized_bracket_sup_eq_of_unit_scaled_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    normalizedBracketSup D w b = normalizedBracketSup D w a := by
  have hComboLe8 : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D a (σ i) (σ j)) := by
    intro i j
    have e : derivativeBracket D b i j = u i * u j * derivativeBracket D a (σ i) (σ j) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hWitness : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : maxCoordValuation w b = maxCoordValuation w a := by
    unfold maxCoordValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hWitness i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (hWitness j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (hComboLe8 q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := hComboLe8 i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold normalizedBracketSup
  rw [hn, hs]

theorem normalized_bracket_sup_selected_column2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have hUnitVal11 : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact normalized_bracket_sup_eq_of_unit_scaled_reindex D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [selectedColumn, swapPairsIf, reorderCoordinates])
  · exact normalized_bracket_sup_eq_of_unit_scaled_reindex D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [selectedColumn, swapPairsIf, reorderCoordinates, swapPairs3])
  · exact normalized_bracket_sup_eq_of_unit_scaled_reindex D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [selectedColumn, swapPairsIf, reorderCoordinates])
  · exact normalized_bracket_sup_eq_of_unit_scaled_reindex D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [selectedColumn, swapPairsIf, reorderCoordinates, swapPairs3])
  · exact normalized_bracket_sup_eq_of_unit_scaled_reindex D w a _ _ ![0, 3, 2, 1] (by decide) hUnitVal11 d2
      (by intro i; fin_cases i <;> simp [selectedColumn, swapPairsIf, reorderCoordinates])
  · exact normalized_bracket_sup_eq_of_unit_scaled_reindex D w a _ _ ![2, 1, 0, 3] (by decide) hUnitVal11 d2
      (by intro i; fin_cases i <;> simp [selectedColumn, swapPairsIf, reorderCoordinates, swapPairs3])

theorem scaled_bound_of_factor_le_one (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have hPowLeOne : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have reduce_last_normalized_ratio_eq_one : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (hPowLeOne 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, reduce_last_normalized_ratio_eq_one, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (hPowLeOne 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (hPowLeOne 2) h2)
      _ = t * X := by rw [one_mul]
  · have hPowSplit20 : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl hPowSplit20) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := reduce_last_normalized_ratio_eq_one

theorem specialization_of_scaled_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hX : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hq : (IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ∧
        selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ∧
        ¬ SmallPrimaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) ∨
      ¬ ∃ q', IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q')) :
    S.projectedUnitValuation 64 * max (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))
        (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2 ≤
      S.projectedUnitValuation 2 * X ∧
    S.projectedUnitValuation 16 * max (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))
        (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) *
        normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) 2 ≤ S.projectedUnitValuation 2 * X ∧
    S.projectedUnitValuation 256 * max (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))
        (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 4 ≤
      (S.projectedUnitValuation 2 * X) ^ 2 ∧
    S.projectedUnitValuation 256 * firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 7 * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) *
        max (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))
          (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 3 ≤
      (S.projectedUnitValuation 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.projectedUnitValuation (algebraMap K F z) = 1 :=
    eq_one_of_pow_eight_eq_one (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := normalized_bracket_sup_selected_column2 D S.projectedUnitValuation a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.projectedUnitValuation 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have hSixtyFour2 : S.projectedUnitValuation 64 = S.projectedUnitValuation 2 ^ 6 := by rw [← map_pow]; norm_num
  have hBaseSixteen : S.projectedUnitValuation 16 = S.projectedUnitValuation 2 ^ 4 := by rw [← map_pow]; norm_num
  have h256 : S.projectedUnitValuation 256 = S.projectedUnitValuation 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := selectedColumn a (algebraMap K F z) q with hbDef
  have hpe : normalizedFirstMinor D S.projectedUnitValuation b ≤ normalizedBracketSup D S.projectedUnitValuation b := by
    unfold normalizedFirstMinor normalizedBracketSup
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.projectedUnitValuation 2 * max (normalizedFirstMinor D S.projectedUnitValuation b) (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 ≤ X ∧
      S.projectedUnitValuation 2 * (max (normalizedFirstMinor D S.projectedUnitValuation b) (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) * normalizedCubicMinor D S.projectedUnitValuation S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold IsAdmissibleBlock at hr
      rw [if_pos he] at hr
      have hE : max (normalizedFirstMinor D S.projectedUnitValuation b) (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) = firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b :=
        max_eq_right hr.1.le
      unfold SmallPrimaryBound at hnd
      have hlt : S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 < X :=
        lt_of_sq_lt_sq ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have hNonzero : ∃ q', firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold selectedPrimaryBoundSquared at hX
      rw [dif_neg hno, dif_pos hNonzero] at hX
      have hc : hNonzero.choose = q := derivative_pair_bound S.projectedUnitValuation a _ hζ hs _ _ hNonzero.choose_spec he
      rw [hc] at hX
      change max (normalizedFirstMinor D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinor D S.projectedUnitValuation S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := le_of_sq_le_sq3 hX
      rw [← hep] at hM
      have hnr : ¬ IsAdmissibleBlock D S.projectedUnitValuation S.δ0 b := fun h => hno ⟨q, h⟩
      unfold IsAdmissibleBlock at hnr
      rw [if_pos he] at hnr
      have hsq : max (normalizedFirstMinor D S.projectedUnitValuation b) (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 ≤ X := by
        rcases le_or_gt (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) (normalizedFirstMinor D S.projectedUnitValuation b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b ≤ normalizedCubicMinor D S.projectedUnitValuation S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : normalizedCubicMinor D S.projectedUnitValuation S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (normalizedFirstMinor D S.projectedUnitValuation b) (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b)) (normalizedCubicMinor D S.projectedUnitValuation S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [hSixtyFour2, hBaseSixteen, h256]
  exact scaled_bound_of_factor_le_one _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end SpecializationEstimates


theorem admissible_specialization_of_selection (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q')) ∧
        (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q') →
      ¬ SmallPrimaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q')) :
    size2 (max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) (S.projectedUnitValuation 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.projectedUnitValuation 2 < 1 := S.small
  have hBaseChoice := hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) h2 S.generatorPencil2 hζ hs
  have hx0 : S.projectedUnitValuation 2 * X ≠ 0 := mul_ne_zero ((S.projectedUnitValuation.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, size2 (max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k c)) (S.projectedUnitValuation 2 * X))) →
      size2 (max (chartBoundSup D (S.w d) (S.δ d) c) (S.projectedUnitValuation 2 * X)) =
        size2 (max (chartBoundSup D S.projectedUnitValuation S.δ0 c) (S.projectedUnitValuation 2 * X)) :=
    fun c h => generator_sup_bound D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have hSmallBlock : ∀ q' : Fin 3 × Bool, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q') < 1 →
      ((IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q') ∧
        selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q') ∧
        ¬ SmallPrimaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q'')) →
      size2 (max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q')) (S.projectedUnitValuation 2 * X)) =
        size2 (max (chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q')) (S.projectedUnitValuation 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, hDimLe19, hDimNeg2, hL1Spec⟩ := SpecializationEstimates.specialization_of_scaled_bound S a z X hz hs hB.2.2.1 q' he hc
    have hMatched2 := (hBaseChoice q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact SpecializationEstimates.scaled_specialization_bound S d _ hMatched2 he _ l1 hDimLe19 k hk
    · exact SpecializationEstimates.specialization_fourth_power_bound S d _ hMatched2 he _ l1 hDimNeg2 hL1Spec k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨hValNe32, hExclusion2⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), chartBoundSup D w δ (selectedColumn a (algebraMap K F z) (i, t)) =
        chartBoundSup D w δ (selectedColumn a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [derivative_permuted_coordinate D w δ a _ i t, derivative_permuted_coordinate D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((hBaseChoice (i, s)).2 hr).1
    have hNd := hnd (i, s) hr
    by_cases he : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1
    · exact hSmallBlock (i, s) he (Or.inl ⟨hr, hxz, hNd⟩)
    · have hz2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => SpecializationEstimates.translation_square_bound hR S d _ (hBaseChoice (i, s)).1 hr he hNd X hz2 k
  · exact hSmallBlock (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hValNe32
    rw [selection_coordinate_identity]
    have hx : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
        max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
      unfold selectedPrimaryBoundSquared
      rw [dif_neg hno, dif_neg (fun ⟨q', h⟩ => hExclusion2 q' h)]
    have hMaxPowLe : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => SpecializationEstimates.admissible_of_translation_bound hR S d a hs X hMaxPowLe k

theorem sup_comp_equiv {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def swapPairsPerm : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem swap_pairs_eq_comp_perm3 {F : Type} (b : Fin 4 → F) :
    swapPairs3 b = fun i => b (swapPairsPerm i) := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_involutive2 {F : Type} (b : Fin 4 → F) : swapPairs3 (swapPairs3 b) = b := by
  funext i; fin_cases i <;> rfl

theorem valuation_sup_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by
  rw [swap_pairs_eq_comp_perm3]
  exact sup_comp_equiv swapPairsPerm (fun i => w (b i))

theorem derivative_bound_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    normalizedBracketSup D w (swapPairs3 b) = normalizedBracketSup D w b := by
  unfold normalizedBracketSup
  rw [valuation_sup_swap_pairs, swap_pairs_eq_comp_perm3]
  congr 1
  exact sup_comp_equiv (Equiv.prodCongr swapPairsPerm swapPairsPerm)
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))

theorem dominance_bound_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    normalizedBracketSup D w (swapPairsIf s b) = normalizedBracketSup D w b := by
  cases s
  · simp [swapPairsIf]
  · simpa [swapPairsIf] using derivative_bound_swap_pairs D w b

theorem admissible_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    normalizedBracketSup D w (selectedColumn a ζ (i, t)) = normalizedBracketSup D w (selectedColumn a ζ (i, t')) :=
  (dominance_bound_swap_pairs D w (reorderCoordinates ζ i a) t).trans (dominance_bound_swap_pairs D w (reorderCoordinates ζ i a) t').symm

theorem selection_swap_pairs_identity {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : selectedColumn a ζ (i, t') = swapPairs3 (selectedColumn a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [selectedColumn, swapPairsIf, swap_pairs_involutive2]

theorem valuation_selection_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    firstPairMaxRatio w b ≤ 1 := by
  unfold firstPairMaxRatio
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem selection_norm_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : maxCoordValuation w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ maxCoordValuation w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem selection_bound_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : firstPairMaxRatio w b ≠ 0 := by
  unfold firstPairMaxRatio
  refine div_ne_zero ?_ (selection_norm_swap_pairs w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem specialization_selection_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : derivativeBracket D b 0 1 ≠ 0) :
    normalizedBracketSup D w b ≠ 0 := by
  unfold normalizedBracketSup
  refine div_ne_zero ?_ (pow_ne_zero 2 (selection_norm_swap_pairs w b h))
  have h1 : w (derivativeBracket D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (derivativeBracket D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem dim_eq_of_order_comparison {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x = size2 y) : SameZeroAndDim x y :=
  ⟨iff_of_false hx hy, h⟩

theorem specialization_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : NondegenerateSolution D a)
    (i : Fin 3) (t t' : Bool) (hTNe14 : t ≠ t') (h : IsAdmissibleBlock D w δ (selectedColumn a ζ (i, t)))
    (h' : IsAdmissibleBlock D w δ (selectedColumn a ζ (i, t'))) : firstPairMaxRatio w (selectedColumn a ζ (i, t)) = 1 := by
  have fl : selectedColumn a ζ (i, t') = swapPairs3 (selectedColumn a ζ (i, t)) := selection_swap_pairs_identity a ζ i t t' hTNe14
  by_cases hl : firstPairMaxRatio w (selectedColumn a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : firstPairMaxRatio w (selectedColumn a ζ (i, t')) < 1
    · exact hTNe14 (congrArg Prod.snd (derivative_pair_bound w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [IsAdmissibleBlock, if_neg hl', fl, swap_pairs_involutive2] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [IsAdmissibleBlock, if_neg hl, ← fl] at h
    rw [IsAdmissibleBlock, if_neg (by rw [h.1]; exact lt_irrefl 1), fl, swap_pairs_involutive2] at h'
    exact h'.1

theorem selection_dim_of_choice (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : NondegenerateSolution D a) (i : Fin 3) (t : Bool) (h : IsAdmissibleBlock D w δ (selectedColumn a ζ (i, t))) :
    (∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q) ∧ SmallPrimaryBound D w δ (selectedColumn a ζ q)) ↔ SmallPrimaryBound D w δ (selectedColumn a ζ (i, t)) := by
  have hC3 := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((hC3 (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : primaryBoundSquared D w δ (selectedColumn a ζ (i, t')) = primaryBoundSquared D w δ (selectedColumn a ζ (i, t)) :=
      ((hC3 (i, t')).2 hr).1.symm.trans ((hC3 (i, t)).2 h).1
    have hep : normalizedBracketSup D w (selectedColumn a ζ (i, t')) = normalizedBracketSup D w (selectedColumn a ζ (i, t)) := admissible_swap_pairs D w a ζ i t' t
    have hem : firstPairMaxRatio w (selectedColumn a ζ (i, t')) = firstPairMaxRatio w (selectedColumn a ζ (i, t)) := by
      by_cases hTNe14 : t' = t
      · rw [hTNe14]
      · rw [specialization_dim_comparison w δ a ζ hζ hs i t' t hTNe14 hr h,
          specialization_dim_comparison w δ a ζ hζ hs i t t' (Ne.symm hTNe14) h hr]
    unfold SmallPrimaryBound at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem valuation_order_mul_eq_zero {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [secondaryOrder]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [secondaryOrder]
  rw [valuation_order_mul28 h1 h2, hx, hy, add_zero]

theorem valuation_order_inv_eq_zero {x : Γ} (hx : secondaryOrder x = 0) : secondaryOrder x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [secondaryOrder]
  rw [valuation_order_inv2 h1, hx, neg_zero]

theorem valuation_order_div_eq_zero {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact valuation_order_mul_eq_zero hx (valuation_order_inv_eq_zero hy)

theorem valuation_order_pow_eq_zero {x : Γ} (hx : secondaryOrder x = 0) (n : ℕ) : secondaryOrder (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := valuation_order_mul28 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact valuation_order_mul_eq_zero ih hx

theorem valuation_order_max_eq_zero {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem valuation_order_sup_eq_zero {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, secondaryOrder (f i) = 0) :
    secondaryOrder (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [secondaryOrder]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact valuation_order_max_eq_zero (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem generator_order_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : derivativeBracket D b 0 1 ≠ 0) :
    normalizedBracketPairMax D w b ≠ 0 := by
  unfold normalizedBracketPairMax
  refine div_ne_zero ?_ (pow_ne_zero 2 (selection_norm_swap_pairs w b h))
  have h1 : w (derivativeBracket D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem c_var_order_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (hb : NondegenerateSolution D b)
    (h : size2 (primaryBoundSquared D S.projectedUnitValuation S.δ0 b) = size2 ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2)) :
    primaryBoundSquared D S.projectedUnitValuation S.δ0 b = (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2 := by
  have hw := S.real2
  have hA : secondaryOrder (maxCoordValuation S.projectedUnitValuation b) = 0 := valuation_order_sup_eq_zero _ fun i _ => hw _
  have hnn : secondaryOrder (normalizedBracketPairMax D S.projectedUnitValuation b) = 0 :=
    valuation_order_div_eq_zero (valuation_order_max_eq_zero (hw _) (hw _)) (valuation_order_pow_eq_zero hA 2)
  have hep : secondaryOrder (normalizedBracketSup D S.projectedUnitValuation b) = 0 :=
    valuation_order_div_eq_zero (valuation_order_sup_eq_zero _ fun i _ => hw _) (valuation_order_pow_eq_zero hA 2)
  have hem : secondaryOrder (firstPairMaxRatio S.projectedUnitValuation b) = 0 := valuation_order_div_eq_zero (valuation_order_max_eq_zero (hw _) (hw _)) hA
  have hnb : secondaryOrder (normalizedOcticDifference S.projectedUnitValuation b) = 0 := valuation_order_div_eq_zero (hw _) (valuation_order_pow_eq_zero hA 8)
  have hpos : secondaryOrder (octicPairingBoundTerm D S.projectedUnitValuation b) = 0 :=
    valuation_order_div_eq_zero (valuation_order_mul_eq_zero (valuation_order_pow_eq_zero hep 4) (valuation_order_pow_eq_zero hnb 2))
      (valuation_order_mul_eq_zero (valuation_order_pow_eq_zero hem 4)
        (valuation_order_max_eq_zero hnb (valuation_order_mul_eq_zero (hw _) (valuation_order_pow_eq_zero hem 8))))
  have hz : secondaryOrder (primaryBoundSquared D S.projectedUnitValuation S.δ0 b) = 0 := by
    unfold primaryBoundSquared
    refine valuation_order_max_eq_zero (valuation_order_max_eq_zero (valuation_order_pow_eq_zero
      (valuation_order_mul_eq_zero hnn hep) 2) hpos) ?_
    split_ifs
    · exact valuation_order_pow_eq_zero (hw _) 2
    · simp [secondaryOrder]
  have hr : secondaryOrder ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2) = 0 :=
    valuation_order_pow_eq_zero (valuation_order_mul_eq_zero (hw _) (valuation_order_pow_eq_zero
      (valuation_order_mul_eq_zero hem hep) 2)) 2
  have hp : derivativeBracket D b 0 1 ≠ 0 := hb.bracket_ne_zero 0 1 (by decide)
  have nz : primaryBoundSquared D S.projectedUnitValuation S.δ0 b ≠ 0 := by
    have h1 : (normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (generator_order_eq_zero D _ b (hb.ne 0) hp)
        (specialization_selection_swap_pairs D _ b (hb.ne 0) hp))
    have h2 : (normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 ≤ primaryBoundSquared D S.projectedUnitValuation S.δ0 b := by
      unfold primaryBoundSquared; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have hStageNe : (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (selection_bound_swap_pairs _ b (hb.ne 0))
        (specialization_selection_swap_pairs D _ b (hb.ne 0) hp))))
  exact eq_of_dim_eq_of_valuation_order_eq3 nz hStageNe h (hz.trans hr.symm)

def SpecializationDimensionBound : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), DyadicOcticApproximationBounds → Choice → SelectionNondegeneracy → z ^ 8 = -1 →
    NondegenerateSolution D a → IsGlobalPrimaryBound S a (algebraMap K F z) X →
    IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (q.1, t0)) →
    primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (q.1, t0)) =
      (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (q.1, t0)) *
        normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) →
    ¬ SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) →
    size2 (primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) =
      size2 ((S.w d 2 * (firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) *
        normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2) →
    size2 (max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) *
        normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) q)) (S.projectedUnitValuation 2 * X))

theorem frame_reduction_of_dimension_bound (hSpecDimBound : SpecializationDimensionBound) (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hNotIff : ¬ ((∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ∧
        SmallPrimaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) ↔
      (∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ∧
        SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)))) :
    size2 (max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) := by
  set ζ := algebraMap K F z with hZetaDef2
  have hζ : ζ ^ 8 = -1 := by rw [hZetaDef2, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hDirTwoLt : S.w d 2 < 1 := by rw [valuation_dim_eq_of_specialization S d]; exact S.small
  have hBaseChoice := hC K F D S.projectedUnitValuation S.δ0 a ζ S.small S.generatorPencil2 hζ hs
  have hDirChoice2 := hC K F D (S.w d) (S.δ d) a ζ hDirTwoLt (S.ap d) hζ hs
  have hSelectNe := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, hValNe32⟩ := h0
  obtain ⟨s1, hs1⟩ := (hSelectNe.2 d).2.2 i0 ⟨t0, hValNe32⟩
  have e0 := ((hBaseChoice (i0, t0)).2 hValNe32).2.1
  have hDirData := ((hDirChoice2 (i0, s1)).2 hs1).2.1
  have x0 := ((hBaseChoice (i0, t0)).2 hValNe32).1
  have hDirFirst := ((hDirChoice2 (i0, s1)).2 hs1).1
  rw [selection_dim_of_choice hC S.projectedUnitValuation S.δ0 a ζ S.small S.generatorPencil2 hζ hs i0 t0 hValNe32,
    selection_dim_of_choice hC (S.w d) (S.δ d) a ζ hDirTwoLt (S.ap d) hζ hs i0 s1 hs1] at hNotIff
  unfold SmallPrimaryBound at hNotIff
  have hMatched : NondegenerateSolution D (selectedColumn a ζ (i0, t0)) := (hBaseChoice (i0, t0)).1
  have hMatchedBlock : NondegenerateSolution D (selectedColumn a ζ (i0, s1)) := (hDirChoice2 (i0, s1)).1
  have hDimEq3 : size2 (primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ (i0, s1))) =
      size2 (primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i0, t0))) := by
    rw [← x0, ← hDirFirst]; exact (hSelectNe.2 d).2.1
  have hBaseBoundNe : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i0, t0)) ≠ 0 := x0 ▸ hSelectNe.1
  have hLocalBoundNe : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ (i0, s1)) ≠ 0 := hDirFirst ▸ (hSelectNe.2 d).1
  have sZ := dim_eq_of_order_comparison hLocalBoundNe hBaseBoundNe hDimEq3
  have lem : size2 (firstPairMaxRatio (S.w d) (selectedColumn a ζ (i0, s1))) = size2 (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (packed_quadratic_norm (packed_valuation_of_extension S d) _).2
    · have firstWeightFlags : selectedColumn a ζ (i0, s1) = swapPairs3 (selectedColumn a ζ (i0, t0)) :=
        selection_swap_pairs_identity a ζ i0 t0 s1 (Ne.symm hst)
      have secondWeightFlags : selectedColumn a ζ (i0, t0) = swapPairs3 (selectedColumn a ζ (i0, s1)) :=
        selection_swap_pairs_identity a ζ i0 s1 t0 hst
      have key : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i0, t0)) = 1 ∧ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i0, s1)) = 1 := by
        by_cases hl : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i0, t0)) < 1
        · exfalso
          have hGenBound7 := generator_coordinate_bound S d _ hl
          by_cases hl' : firstPairMaxRatio (S.w d) (selectedColumn a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (derivative_pair_bound (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' hGenBound7))
          · have r := hs1
            rw [IsAdmissibleBlock, if_neg hl', ← secondWeightFlags] at r
            rw [r.1] at hGenBound7
            exact lt_irrefl 1 hGenBound7
        · have r := hValNe32
          rw [IsAdmissibleBlock, if_neg hl, ← firstWeightFlags] at r
          exact ⟨le_antisymm (valuation_selection_swap_pairs _ _) (not_lt.mp hl), r.1⟩
      rw [(packed_quadratic_norm (packed_valuation_of_extension S d) _).2, key.1, key.2]
  have hDimEq : size2 (normalizedBracketSup D (S.w d) (selectedColumn a ζ (i0, s1))) = size2 (normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i0, t0))) := by
    rw [(packed_derivative_norm D (packed_valuation_of_extension S d) _).2, admissible_swap_pairs D S.projectedUnitValuation a ζ i0 s1 t0]
  have hBaseSelect := selection_bound_swap_pairs S.projectedUnitValuation _ (hMatched.ne 0)
  have hSwap2 := selection_bound_swap_pairs (S.w d) _ (hMatchedBlock.ne 0)
  have hSelectNe2 := specialization_selection_swap_pairs D S.projectedUnitValuation _ (hMatched.ne 0) (hMatched.bracket_ne_zero 0 1 (by decide))
  have hLocalSwap := specialization_selection_swap_pairs D (S.w d) _ (hMatchedBlock.ne 0) (hMatchedBlock.bracket_ne_zero 0 1 (by decide))
  have hTwoValNeZero2 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : SameZeroAndDim (S.w d 2) (S.projectedUnitValuation 2) := by rw [valuation_dim_eq_of_specialization S d]; exact SameZeroAndDim.refl2 _
  have hStages2 := (s2.mul (((dim_eq_of_order_comparison hSwap2 hBaseSelect lem).mul
    (dim_eq_of_order_comparison hLocalSwap hSelectNe2 hDimEq)).pow 2)).pow 2
  have hBaseSqNe : (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i0, t0)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hTwoValNeZero2 (pow_ne_zero _ (mul_ne_zero hBaseSelect hSelectNe2)))
  have vanishing_of_bounds : size2 (primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i0, t0))) =
      size2 ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i0, t0)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (size2 (primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i0, t0))))
      (size2 ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i0, t0)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (lt_of_dim_lt2 hBaseSqNe l).le (packed_le_transfer sZ.symm hStages2.symm hBaseSqNe l).le) hNotIff
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (lt_of_dim_lt2 hBaseBoundNe l))
        (not_le.mpr (packed_le_transfer hStages2.symm sZ.symm hBaseBoundNe l))) hNotIff
  have hDimEq2 : size2 (primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a ζ (i0, s1))) =
      size2 ((S.w d 2 * (firstPairMaxRatio (S.w d) (selectedColumn a ζ (i0, s1)) * normalizedBracketSup D (S.w d) (selectedColumn a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [hDimEq3, vanishing_of_bounds, hStages2.2]
  have hFirstEq11 : size2 (max (selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ) (S.projectedUnitValuation 2 * X)) =
      size2 (max (normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a ζ (i0, t0)) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i0, t0))) (S.projectedUnitValuation 2 * X)) := by
    rw [e0, secondary_bound_eq_ite]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (c_var_order_eq_zero S _ hMatched vanishing_of_bounds)) hd
  have fd : size2 (max (selectedSecondaryBound D (S.w d) (S.δ d) a ζ) (S.projectedUnitValuation 2 * X)) =
      size2 (max (normalizedBracketPairMax D (S.w d) (selectedColumn a ζ (i0, s1)) * normalizedBracketSup D (S.w d) (selectedColumn a ζ (i0, s1))) (S.projectedUnitValuation 2 * X)) := by
    rw [hDirData, secondary_bound_eq_ite]
    split_ifs with hd
    · rfl
    · exact hSpecDimBound K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB hValNe32
        (c_var_order_eq_zero S _ hMatched vanishing_of_bounds) hs1 hd hDimEq2
  rw [fd, hFirstEq11]
  exact dim_max_eq_of_packed (c_var_swap_pairs S a ζ d i0 s1 t0)

namespace SpecializationScaleDimension

def specializationScale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![firstChartExpression D δ b, secondChartExpression D δ ![b 0, b 2, b 1, b 3], secondChartExpression D δ b]

def specializationThreshold {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  NondegenerateSolution D b ∧ (∀ i, w (b i) = maxCoordValuation w b) ∧ normalizedOcticDifference w b ≤ w 4 ∧ normalizedBracketPairMax D w b ≤ w 2 * normalizedBracketSup D w b ∧
    normalizedCubicMinorSup D w δ b ≤ w 2 * normalizedBracketSup D w b

theorem packed_dim_comparison {x y x' y' : Γ} (hx : SameZeroAndDim x x') (hy : SameZeroAndDim y y') (h0x : secondaryOrder x' = 0)
    (hyAux15 : secondaryOrder y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have hXNe : x' ≠ 0 := mt hx.1.mpr hx0
  have hYNe : y' ≠ 0 := mt hy.1.mpr hy0
  have l : size2 x' ≤ size2 y' := by rw [← hx.2, ← hy.2]; exact dim_le_of_le3 hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (lt_of_dim_lt2 hYNe l).le
  · exact (eq_of_dim_eq_of_valuation_order_eq3 hXNe hYNe l (h0x.trans hyAux15.symm)).le

theorem dim_pow4 {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := dim_mul22 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, dim_mul22 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem dim_div11 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x / y) = size2 x - size2 y := by
  rw [div_eq_mul_inv, dim_mul22 hx (inv_ne_zero hy), dim_inv hy]; ring

theorem specialization_scale_dim {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : NondegenerateSolution D b)
    (hDimEq24 : size2 (primaryBoundSquared D (S.w d) (S.δ d) b) =
      size2 ((S.w d 2 * (firstPairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) b) ^ 2) ^ 2)) :
    IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) ∧ SmallPrimaryBound D S.projectedUnitValuation (S.δ d) b := by
  have hw := S.real2
  have hPacked := packed_valuation_of_extension S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact packed_dim_comparison (hPacked _) ((hPacked _).mul ((hPacked g).max (hPacked h))) (hw _)
      (valuation_order_mul_eq_zero (hw _) (valuation_order_max_eq_zero (hw _) (hw _))) (ap.add g h)
  · exact packed_dim_comparison (hPacked _) ((hPacked _).mul ((hPacked g).mul (hPacked h))) (hw _)
      (valuation_order_mul_eq_zero (hw _) (valuation_order_mul_eq_zero (hw _) (hw _))) (ap.mul g h)
  · exact packed_dim_comparison (hPacked _) ((hPacked _).mul (hPacked _)) (hw _)
      (valuation_order_mul_eq_zero (hw _) (hw _)) ap.prime
  have hp : derivativeBracket D b 0 1 ≠ 0 := hs.bracket_ne_zero 0 1 (by decide)
  have he : firstPairMaxRatio S.projectedUnitValuation b ≠ 0 := selection_bound_swap_pairs _ b (hs.ne 0)
  have hpz : normalizedBracketSup D S.projectedUnitValuation b ≠ 0 := specialization_selection_swap_pairs D _ b (hs.ne 0) hp
  have hnA : maxCoordValuation S.projectedUnitValuation b ≠ 0 := selection_norm_swap_pairs _ b (hs.ne 0)
  have hn : normalizedOcticDifference S.projectedUnitValuation b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have hTwoValNe9 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hDimOne : size2 (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := dim_mul22 h1 h1
    rw [mul_one] at this; linarith
  have hOrderOne11 : secondaryOrder (1 : Γ) = 0 := by simpa using hw 1
  have log_mul_le : size2 (S.projectedUnitValuation 2) < 0 := hDimOne ▸ dim_lt_of_lt_of_valuation_order_zero hTwoValNe9 (hw _) hOrderOne11 h2
  have hValFourEqTwoMulTwo : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hBaseFour : S.projectedUnitValuation 4 ≠ 0 := hValFourEqTwoMulTwo ▸ mul_ne_zero hTwoValNe9 hTwoValNe9
  have hDimFour2 : size2 (S.projectedUnitValuation 4) = 2 * size2 (S.projectedUnitValuation 2) := by rw [hValFourEqTwoMulTwo, dim_mul22 hTwoValNe9 hTwoValNe9]; ring
  have hPowNe3 : firstPairMaxRatio S.projectedUnitValuation b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b ≠ 0 := mul_ne_zero he hpz
  have hStages2 : SameZeroAndDim ((S.w d 2 * (firstPairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) b) ^ 2) ^ 2)
      ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2) :=
    ((hPacked 2).mul (((packed_quadratic_norm hPacked b).mul (packed_derivative_norm D hPacked b)).pow 2)).pow 2
  have hStageNe : (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hTwoValNe9 (pow_ne_zero _ hep))
  have hNonzero : size2 (normalizedOcticDifference S.projectedUnitValuation b) ≠ size2 (firstPairMaxRatio S.projectedUnitValuation b ^ 8) := by
    intro e
    have hMaxNe : max (normalizedOcticDifference S.projectedUnitValuation b) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have hDimMax : size2 (max (normalizedOcticDifference S.projectedUnitValuation b) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 8)) = size2 (normalizedOcticDifference S.projectedUnitValuation b) := by
      rw [dim_max hn (mul_ne_zero hBaseFour hPowNe3), dim_mul22 hBaseFour hPowNe3, hDimFour2, ← e]
      exact max_eq_left (by linarith)
    have hQuotientNe2 : octicPairingBoundTerm D S.projectedUnitValuation b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) hMaxNe)
    have hDimP : size2 (octicPairingBoundTerm D S.projectedUnitValuation b) = 4 * size2 (firstPairMaxRatio S.projectedUnitValuation b) + 4 * size2 (normalizedBracketSup D S.projectedUnitValuation b) := by
      unfold octicPairingBoundTerm
      rw [dim_div11 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) hMaxNe),
        dim_mul22 (pow_ne_zero _ hpz) (pow_ne_zero _ hn), dim_mul22 (pow_ne_zero _ he) hMaxNe, hDimMax,
        dim_pow4 hpz, dim_pow4 hn, dim_pow4 he]
      rw [dim_pow4 he] at e
      push_cast at e ⊢; linarith
    have lR : size2 ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2) =
        2 * size2 (S.projectedUnitValuation 2) + 4 * size2 (firstPairMaxRatio S.projectedUnitValuation b) + 4 * size2 (normalizedBracketSup D S.projectedUnitValuation b) := by
      rw [dim_pow4 (mul_ne_zero hTwoValNe9 (pow_ne_zero _ hep)),
        dim_mul22 hTwoValNe9 (pow_ne_zero _ hep),
        dim_pow4 hep, dim_mul22 he hpz]
      push_cast; ring
    have hAux9 := packed_derivative_bound D hPacked b
    have hPDef22 : octicPairingBoundTerm D (S.w d) b ≤ primaryBoundSquared D (S.w d) (S.δ d) b := by
      unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)
    have l := dim_le_of_le3 (mt hAux9.1.mp hQuotientNe2) hPDef22
    rw [hAux9.2, hDimEq24, hStages2.2, hDimP, lR] at l
    linarith
  have hE : SameZeroAndDim (if normalizedOcticDifference (S.w d) b < firstPairMaxRatio (S.w d) b ^ 8 then S.w d (weightedSymbol D (S.δ d) b) ^ 2 else 0)
      (if normalizedOcticDifference S.projectedUnitValuation b < firstPairMaxRatio S.projectedUnitValuation b ^ 8 then S.projectedUnitValuation (weightedSymbol D (S.δ d) b) ^ 2 else 0) := by
    have hAux7 := packed_auxiliary_norm hPacked b
    have hPackedNorm := (packed_quadratic_norm hPacked b).pow 8
    rcases lt_or_gt_of_ne hNonzero with l | l
    · rw [if_pos (packed_le_transfer hAux7.symm hPackedNorm.symm hPowNe3 l), if_pos (lt_of_dim_lt2 hPowNe3 l)]
      exact (hPacked _).pow 2
    · rw [if_neg (not_lt.mpr (packed_le_transfer hPackedNorm.symm hAux7.symm hn l).le),
        if_neg (not_lt.mpr (lt_of_dim_lt2 hn l).le)]
      exact SameZeroAndDim.refl2 0
  have sZ : SameZeroAndDim (primaryBoundSquared D (S.w d) (S.δ d) b) (primaryBoundSquared D S.projectedUnitValuation (S.δ d) b) := by
    unfold primaryBoundSquared
    exact ((((packed_normalized_derivative D hPacked b).mul (packed_derivative_norm D hPacked b)).pow 2).max (packed_derivative_bound D hPacked b)).max hE
  have hA : secondaryOrder (maxCoordValuation S.projectedUnitValuation b) = 0 := valuation_order_sup_eq_zero _ fun i _ => hw _
  have hnn : secondaryOrder (normalizedBracketPairMax D S.projectedUnitValuation b) = 0 :=
    valuation_order_div_eq_zero (valuation_order_max_eq_zero (hw _) (hw _)) (valuation_order_pow_eq_zero hA 2)
  have hOrderZero : secondaryOrder (normalizedBracketSup D S.projectedUnitValuation b) = 0 :=
    valuation_order_div_eq_zero (valuation_order_sup_eq_zero _ fun i _ => hw _) (valuation_order_pow_eq_zero hA 2)
  have hem : secondaryOrder (firstPairMaxRatio S.projectedUnitValuation b) = 0 := valuation_order_div_eq_zero (valuation_order_max_eq_zero (hw _) (hw _)) hA
  have hnb : secondaryOrder (normalizedOcticDifference S.projectedUnitValuation b) = 0 := valuation_order_div_eq_zero (hw _) (valuation_order_pow_eq_zero hA 8)
  have hpos : secondaryOrder (octicPairingBoundTerm D S.projectedUnitValuation b) = 0 :=
    valuation_order_div_eq_zero (valuation_order_mul_eq_zero (valuation_order_pow_eq_zero hOrderZero 4) (valuation_order_pow_eq_zero hnb 2))
      (valuation_order_mul_eq_zero (valuation_order_pow_eq_zero hem 4)
        (valuation_order_max_eq_zero hnb (valuation_order_mul_eq_zero (hw _) (valuation_order_pow_eq_zero hem 8))))
  have hz : secondaryOrder (primaryBoundSquared D S.projectedUnitValuation (S.δ d) b) = 0 := by
    unfold primaryBoundSquared
    refine valuation_order_max_eq_zero (valuation_order_max_eq_zero (valuation_order_pow_eq_zero
      (valuation_order_mul_eq_zero hnn hOrderZero) 2) hpos) ?_
    split_ifs
    · exact valuation_order_pow_eq_zero (hw _) 2
    · simp [secondaryOrder]
  have hr : secondaryOrder ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) ^ 2) = 0 :=
    valuation_order_pow_eq_zero (valuation_order_mul_eq_zero (hw _) (valuation_order_pow_eq_zero
      (valuation_order_mul_eq_zero hem hOrderZero) 2)) 2
  have nz : primaryBoundSquared D S.projectedUnitValuation (S.δ d) b ≠ 0 := by
    have h1 : (normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (generator_order_eq_zero D _ b (hs.ne 0) hp) hpz)
    have h3 : (normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 ≤ primaryBoundSquared D S.projectedUnitValuation (S.δ d) b := by
      unfold primaryBoundSquared; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold SmallPrimaryBound
  exact le_of_eq (eq_of_dim_eq_of_valuation_order_eq3 nz hStageNe (by rw [← sZ.2, hDimEq24, hStages2.2]) (hz.trans hr.symm))

theorem specialization_threshold_dim {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : NondegenerateSolution D b)
    (hDimEq24 : size2 (primaryBoundSquared D (S.w d) (S.δ d) b) =
      size2 ((S.w d 2 * (firstPairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) b) ^ 2) ^ 2)) :
    IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) ∧ SmallPrimaryBound D S.projectedUnitValuation (S.δ d) b :=
  specialization_scale_dim S d b hs hDimEq24

theorem specialization_scale_order {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D (swapPairs3 b) (δ ∘ swapPairs3 b) k = deletedRowDerivativeMinor D b (δ ∘ b) (swapPairsPerm k) := by
  fin_cases k <;>
    simp [deletedRowDerivativeMinor, Matrix.det_fin_three, swapPairs3, swapPairsPerm, Fin.succAbove] <;> ring

theorem specialization_threshold_order {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    normalizedCubicMinorSup D w δ (swapPairs3 b) = normalizedCubicMinorSup D w δ b := by
  have h : normalizedCubicMinor D w δ (swapPairs3 b) = fun k => normalizedCubicMinor D w δ b (swapPairsPerm k) := by
    funext k
    unfold normalizedCubicMinor scaledDeletedRowMinor
    rw [valuation_sup_swap_pairs, specialization_scale_order]
  unfold normalizedCubicMinorSup
  rw [h]
  exact sup_comp_equiv swapPairsPerm (normalizedCubicMinor D w δ b)

theorem valuation_norm_order {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : normalizedOcticDifference w (swapPairs3 b) = normalizedOcticDifference w b := by
  have h : octicDifference (swapPairs3 b) = octicDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold normalizedOcticDifference
  rw [valuation_sup_swap_pairs, h]

theorem specialization_order_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    normalizedBracketPairMax D w (swapPairs3 b) = normalizedBracketPairMax D w b := by
  unfold normalizedBracketPairMax
  rw [valuation_sup_swap_pairs, max_comm]
  rfl

theorem le_of_dim_le_of_order_le {x y : Γ} (hy : y ≠ 0) (hOrderX4 : secondaryOrder x = 0) (hOrderY3 : secondaryOrder y = 0)
    (h : size2 x ≤ size2 y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (lt_of_dim_lt2 hy l).le
  · exact (eq_of_dim_eq_of_valuation_order_eq3 hx hy l (hOrderX4.trans hOrderY3.symm)).le

theorem specialization_bound_of_choice (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (h0 : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (q.1, t0)))
    (hd : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) = 1 ∧
             IsAdmissibleBlock D S.projectedUnitValuation (S.δ d) (selectedColumn a (algebraMap K F z) q)) ∨
      (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 ∧
        normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) <
          firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ∧
        normalizedCubicMinor D S.projectedUnitValuation (S.δ d) (selectedColumn a (algebraMap K F z) q) 2 ≤
          firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with hZetaDef2
  have hζ : ζ ^ 8 = -1 := by rw [hZetaDef2, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have hBaseChoice := hC K F D S.projectedUnitValuation S.δ0 a ζ S.small S.generatorPencil2 hζ hs
  have hMatched16 : NondegenerateSolution D (selectedColumn a ζ (i, t)) := (hBaseChoice (i, t)).1
  have hMatched3 : NondegenerateSolution D (selectedColumn a ζ (i, t0)) := (hBaseChoice (i, t0)).1
  have hOrderZero2 : secondaryOrder (maxCoordValuation S.projectedUnitValuation (selectedColumn a ζ (i, t))) = 0 := valuation_order_sup_eq_zero _ fun j _ => S.real2 _
  have hBaseSelect := selection_bound_swap_pairs S.projectedUnitValuation _ (hMatched16.ne 0)
  have hSelectNe2 := specialization_selection_swap_pairs D S.projectedUnitValuation _ (hMatched16.ne 0) (hMatched16.bracket_ne_zero 0 1 (by decide))
  have hBlockScale := selection_norm_swap_pairs S.projectedUnitValuation _ (hMatched16.ne 0)
  by_cases hl : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i, t)) < 1
  · right
    have hTNe14 : t = t0 := by
      by_contra hTNe14
      have fl : selectedColumn a ζ (i, t0) = swapPairs3 (selectedColumn a ζ (i, t)) := selection_swap_pairs_identity a ζ i t t0 hTNe14
      by_cases hRatioLt8 : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i, t0)) < 1
      · exact hTNe14 (congrArg Prod.snd (derivative_pair_bound S.projectedUnitValuation a ζ hζ hs (i, t) (i, t0) hl hRatioLt8))
      · have r := h0
        rw [IsAdmissibleBlock, if_neg hRatioLt8, fl, swap_pairs_involutive2] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst hTNe14
    have hBad2 := h0
    rw [IsAdmissibleBlock, if_pos hl] at hBad2
    have hGenBound7 := generator_coordinate_bound S d _ hl
    have hD2 := hd
    rw [IsAdmissibleBlock, if_pos hGenBound7] at hD2
    refine ⟨hl, hBad2.1, ?_⟩
    by_cases hm : normalizedCubicMinor D S.projectedUnitValuation (S.δ d) (selectedColumn a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have hAux12 := packed_combined_generator D (packed_valuation_of_extension S d) (S.δ d) (selectedColumn a ζ (i, t)) 2
    have hPackedNorm := (packed_quadratic_norm (packed_valuation_of_extension S d) (selectedColumn a ζ (i, t))).mul
      (packed_derivative_norm D (packed_valuation_of_extension S d) (selectedColumn a ζ (i, t)))
    have hNe : normalizedCubicMinor D (S.w d) (S.δ d) (selectedColumn a ζ (i, t)) 2 ≠ 0 := mt hAux12.1.mp hm
    have l := dim_le_of_le3 hNe hD2.2.le
    rw [hAux12.2, hPackedNorm.2] at l
    exact le_of_dim_le_of_order_le (mul_ne_zero hBaseSelect hSelectNe2)
      (valuation_order_div_eq_zero (S.real2 _) (valuation_order_pow_eq_zero hOrderZero2 3))
      (valuation_order_mul_eq_zero (valuation_order_div_eq_zero (valuation_order_max_eq_zero (S.real2 _) (S.real2 _)) hOrderZero2)
        (valuation_order_div_eq_zero (valuation_order_sup_eq_zero _ fun j _ => S.real2 _) (valuation_order_pow_eq_zero hOrderZero2 2)))
      l
  · left
    have he : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i, t)) = 1 := le_antisymm (valuation_selection_swap_pairs _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have hRatioLt8 : ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ (i, t0)) < 1 := by
      by_cases hTNe14 : t = t0
      · rw [← hTNe14]; exact hl
      intro hRatioLt8
      have fl : selectedColumn a ζ (i, t0) = swapPairs3 (selectedColumn a ζ (i, t)) := selection_swap_pairs_identity a ζ i t t0 hTNe14
      have hGenBound7 := generator_coordinate_bound S d _ hRatioLt8
      by_cases hl' : firstPairMaxRatio (S.w d) (selectedColumn a ζ (i, t)) < 1
      · exact hTNe14 (congrArg Prod.snd (derivative_pair_bound (S.w d) a ζ hζ hs (i, t) (i, t0) hl' hGenBound7))
      · have r := hd
        rw [IsAdmissibleBlock, if_neg hl', ← fl] at r
        rw [r.1] at hGenBound7
        exact lt_irrefl 1 hGenBound7
    have hBad2 := h0
    rw [IsAdmissibleBlock, if_neg hRatioLt8] at hBad2
    have P : firstPairMaxRatio S.projectedUnitValuation (swapPairs3 (selectedColumn a ζ (i, t))) = 1 ∧ normalizedOcticDifference S.projectedUnitValuation (selectedColumn a ζ (i, t)) < 1 ∧
        normalizedBracketPairMax D S.projectedUnitValuation (selectedColumn a ζ (i, t)) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i, t)) ∧
        normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i, t)) < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i, t)) := by
      by_cases hTNe14 : t = t0
      · rw [hTNe14]; exact hBad2
      have fl : selectedColumn a ζ (i, t) = swapPairs3 (selectedColumn a ζ (i, t0)) :=
        selection_swap_pairs_identity a ζ i t0 t (Ne.symm hTNe14)
      rw [fl, swap_pairs_involutive2, valuation_norm_order _ _ hMatched3.eq, specialization_order_comparison,
        derivative_bound_swap_pairs, specialization_threshold_order]
      exact ⟨le_antisymm (valuation_selection_swap_pairs _ _) (not_lt.mp hRatioLt8), hBad2.2.1, hBad2.2.2.1, hBad2.2.2.2⟩
    rw [IsAdmissibleBlock, if_neg hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have hMaxCubePos : 0 < maxCoordValuation S.projectedUnitValuation (selectedColumn a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 hBlockScale))
    have hN : 0 < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i, t)) * maxCoordValuation S.projectedUnitValuation (selectedColumn a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero hSelectNe2 (pow_ne_zero 3 hBlockScale)))
    have hMulLe33 : S.projectedUnitValuation 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold normalizedCubicMinorSup
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm hSelectNe2)))).mpr
      fun k _ => ?_
    have hSupEq15 : normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i, t)) k < normalizedBracketSup D S.projectedUnitValuation (selectedColumn a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold normalizedCubicMinor at hSupEq15 ⊢
    rw [div_lt_iff₀ hMaxCubePos] at hSupEq15 ⊢
    have hsplit : scaledDeletedRowMinor D (S.δ d) (selectedColumn a ζ (i, t)) k =
        (scaledDeletedRowMinor D (S.δ d) (selectedColumn a ζ (i, t)) k - scaledDeletedRowMinor D S.δ0 (selectedColumn a ζ (i, t)) k) +
          scaledDeletedRowMinor D S.δ0 (selectedColumn a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hSupEq15)
    exact lt_of_le_of_lt (specialization_generator_bound S d _ k) (mul_lt_of_lt_one_left hN hMulLe33)

theorem valuation_max_of_ne {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem max_coord_valuation_eq_max_max3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem specialization_max_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : NondegenerateSolution D b) (hAdmissible89 : SmallPrimaryBound D w δ b) :
    normalizedBracketPairMax D w b ≤ w 2 * firstPairMaxRatio w b ^ 2 * normalizedBracketSup D w b ∧ normalizedOcticDifference w b ≤ w 4 * firstPairMaxRatio w b ^ 8 ∧
      (firstPairMaxRatio w b < 1 → w (b 2) = maxCoordValuation w b ∧ w (b 3) = maxCoordValuation w b) ∧
      (firstPairMaxRatio w b = 1 → firstPairMaxRatio w (swapPairs3 b) = 1 → normalizedOcticDifference w b < 1 → ∀ i, w (b i) = maxCoordValuation w b) := by
  have hA : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hMaxPos3 : 0 < maxCoordValuation w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : firstPairMaxRatio w b ≠ 0 := selection_bound_swap_pairs w b (hs.ne 0)
  have hep : normalizedBracketSup D w b ≠ 0 := specialization_selection_swap_pairs D w b (hs.ne 0) (hs.bracket_ne_zero 0 1 (by decide))
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : normalizedOcticDifference w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := max_coord_valuation_eq_max_max3 w b
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hUnitBEq : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold octicDifference; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have hSqLe2 : (normalizedBracketPairMax D w b * normalizedBracketSup D w b) ^ 2 ≤ primaryBoundSquared D w δ b := by
    unfold primaryBoundSquared; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : octicPairingBoundTerm D w b ≤ primaryBoundSquared D w δ b := by
    unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold SmallPrimaryBound at hAdmissible89
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (normalizedBracketPairMax D w b * normalizedBracketSup D w b) ^ 2 ≤ (w 2 * firstPairMaxRatio w b ^ 2 * normalizedBracketSup D w b * normalizedBracketSup D w b) ^ 2 := by
      have e : (w 2 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) ^ 2 =
          (w 2 * firstPairMaxRatio w b ^ 2 * normalizedBracketSup D w b * normalizedBracketSup D w b) ^ 2 := by
        rw [mul_pow (firstPairMaxRatio w b), pow_two (normalizedBracketSup D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans hSqLe2 hAdmissible89
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * firstPairMaxRatio w b ^ 8 ≤ normalizedOcticDifference w b
    · have hp := le_trans hz2 hAdmissible89
      unfold octicPairingBoundTerm at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < firstPairMaxRatio w b ^ 4 * normalizedOcticDifference w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : normalizedOcticDifference w b * (normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b) = normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * firstPairMaxRatio w b ^ 8 * (normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b) =
          (w 2 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) ^ 2 * (firstPairMaxRatio w b ^ 4 * normalizedOcticDifference w b) := by
        have hPowEight6 : firstPairMaxRatio w b ^ 8 = firstPairMaxRatio w b ^ 4 * firstPairMaxRatio w b ^ 4 := by rw [← pow_add]
        rw [h4, hPowEight6]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold firstPairMaxRatio at h1
    rw [div_lt_one₀ hMaxPos3] at h1
    have hm : max (w (b 2)) (w (b 3)) = maxCoordValuation w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordValuation w b ^ 8 := by
      rw [← hUnitBEq]
      unfold octicDifference
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact valuation_max_of_ne w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold firstPairMaxRatio at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [valuation_sup_swap_pairs, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = maxCoordValuation w b at h2
    unfold normalizedOcticDifference at h3
    rw [div_lt_one₀ (pow_pos hMaxPos3 8)] at h3
    have p1 := valuation_max_of_ne w (hle 0) (hle 1) h1 h3
    rw [hUnitBEq] at h3
    have p2 := valuation_max_of_ne w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def realMagnitude : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (size2 x)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have : size2 (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, dim_coe5]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, dim_mul22 hx hy, Real.exp_add]

theorem real_magnitude_nonneg2 (x : Γ) : 0 ≤ realMagnitude x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (size2 x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem real_magnitude_pos {x : Γ} (hx : x ≠ 0) : 0 < realMagnitude x := by
  show 0 < (if x = 0 then 0 else Real.exp (size2 x))
  rw [if_neg hx]; exact Real.exp_pos _

theorem real_magnitude_mono {x y : Γ} (h : x ≤ y) : realMagnitude x ≤ realMagnitude y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact real_magnitude_nonneg2 y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (size2 x)) ≤ (if y = 0 then 0 else Real.exp (size2 y))
  rw [if_neg hx, if_neg hy]
  exact Real.exp_le_exp.mpr (dim_le_of_le3 hx h)

theorem real_magnitude_max2 (x y : Γ) :
    realMagnitude (max x y) = max (realMagnitude x) (realMagnitude y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (real_magnitude_mono h)]
  · rw [max_eq_left h, max_eq_left (real_magnitude_mono h)]

theorem le_of_real_magnitude_le_of_order_zero {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0)
    (h : realMagnitude x ≤ realMagnitude y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (real_magnitude_pos hx0))
  have h' : Real.exp (size2 x) ≤ Real.exp (size2 y) := by
    have e1 : realMagnitude x = Real.exp (size2 x) := if_neg hx0
    have e2 : realMagnitude y = Real.exp (size2 y) := if_neg hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (lt_of_dim_lt2 hy0 hl).le
  · exact (eq_of_dim_eq_of_valuation_order_eq3 hx0 hy0 hl (hx.trans hy.symm)).le

theorem real_magnitude_valuation_add_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realMagnitude (w (x + y)) ≤ max (realMagnitude (w x)) (realMagnitude (w y)) := by
  rw [← real_magnitude_max2]; exact real_magnitude_mono (Valuation.map_add _ _ _)

theorem real_magnitude_valuation_sub_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realMagnitude (w (x - y)) ≤ max (realMagnitude (w x)) (realMagnitude (w y)) := by
  rw [← real_magnitude_max2]; exact real_magnitude_mono (Valuation.map_sub _ _ _)

theorem real_magnitude_valuation_mul {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem real_magnitude_valuation_pow {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (real_magnitude_valuation_mul w δ hap (pow_ne_zero k hx) hx) ih

theorem real_magnitude_coordinate_norm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    scaledDeletedRowMinor D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (derivativeBracket D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor symbol lam derivativeBracket
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = dehomogenize11
  field_simp
  ring

theorem real_magnitude_derivative_norm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (hTwoNe2 : (2 : F) ≠ 0) (hUnitBNe : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    weightedSymbol D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
            (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero hUnitBNe (pow_ne_zero 8 h1)
  have hg : octicDifference b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold octicDifference; field_simp
  have hbe : octicDifference b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold weightedSymbol
  rw [hg, hbe]
  unfold symbol lam derivativeBracket
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = dehomogenize11
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem real_magnitude_specialization_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0) (hs : NondegenerateSolution D b) (hb2 : w (b 2) = maxCoordValuation w b) (hbThreeNe : w (b 3) = maxCoordValuation w b)
    (hnn : normalizedBracketPairMax D w b ≤ w 2 * firstPairMaxRatio w b ^ 2 * normalizedBracketSup D w b)
    (hm : realMagnitude (w (b 1)) = realMagnitude (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) = w (derivativeBracket D b 3 1) := by
  have hNonzero := hs.ne
  have hFirstNe5 := hNonzero 0
  have hb1 := hNonzero 1
  have hB3Ne := hNonzero 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ realMagnitude x := real_magnitude_nonneg2
  have hTwoLtOne8 : realMagnitude (w 2) < 1 := by
    by_contra hc
    have h := le_of_real_magnitude_le_of_order_zero (hOrderZero32 1) (hOrderZero32 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have hRealTwoNonneg : 0 ≤ realMagnitude (w 2) := hnon _
  have hn : 0 < realMagnitude (w (b 3)) := real_magnitude_pos (hw hB3Ne)
  have hm0 : 0 < realMagnitude (w (b 0)) := real_magnitude_pos (hw hFirstNe5)
  have hRealLe2 : realMagnitude (w (b 0)) ≤ realMagnitude (w (b 3)) := by
    rw [hbThreeNe]
    exact real_magnitude_mono (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, realMagnitude (w (derivativeBracket D b j i)) = realMagnitude (w (derivativeBracket D b i j)) := by
    intro i j
    rw [show derivativeBracket D b j i = -derivativeBracket D b i j by unfold derivativeBracket; ring, Valuation.map_neg]
  have hdiag : ∀ i, derivativeBracket D b i i = 0 := fun i => by unfold derivativeBracket; ring
  have hSupNe : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.bracket_ne_zero 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have hAux4 := real_magnitude_pos hSupNe
  have hComboMagnitude : max (realMagnitude (w (derivativeBracket D b 0 1))) (realMagnitude (w (derivativeBracket D b 2 3))) ≤
      realMagnitude (w 2) * (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) ^ 2 *
          realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) := by
    have h := real_magnitude_mono hnn
    unfold normalizedBracketPairMax firstPairMaxRatio normalizedBracketSup at h
    rw [← hbThreeNe] at h
    simp only [map_div₀, map_mul, map_pow, real_magnitude_max2, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hRatioLe2 : realMagnitude (w (b 0)) / realMagnitude (w (b 3)) ≤ 1 := div_le_one_of_le₀ hRealLe2
      hn.le
  have hmn0 : 0 < realMagnitude (w (b 0)) / realMagnitude (w (b 3)) := div_pos hm0 hn
  have hComboZeroOneLe : realMagnitude (w (derivativeBracket D b 0 1)) ≤ realMagnitude (w 2) * realMagnitude
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (hComboMagnitude.trans ?_)
    have : (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        hRatioLe2
    calc _ = realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (derivativeBracket D b q.1 q.2)) *
          (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hRealTwoNonneg hAux4.le) this
  have hComboLe7 : realMagnitude (w (derivativeBracket D b 2 3)) ≤ realMagnitude (w 2) * realMagnitude
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (hComboMagnitude.trans ?_)
    have : (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        hRatioLe2
    calc _ = realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (derivativeBracket D b q.1 q.2)) *
          (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hRealTwoNonneg hAux4.le) this
  have hScaledCombo : realMagnitude (w (b 3)) / realMagnitude (w (b 0)) * realMagnitude (w (derivativeBracket D
      b 0 1)) ≤
      realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans hComboMagnitude
    have e : realMagnitude (w (b 3)) / realMagnitude (w (b 0)) * (realMagnitude (w 2) *
        (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) ^ 2 * realMagnitude
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))) =
        realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D
            b q.1 q.2)) * (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) := by
      field_simp
    calc _ ≤ realMagnitude (w (b 3)) / realMagnitude (w (b 0)) * (realMagnitude (w 2) *
          (realMagnitude (w (b 0)) / realMagnitude (w (b 3))) ^ 2 * realMagnitude
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hRealTwoNonneg hAux4.le) hRatioLe2
  have hB2Eq : realMagnitude (w (b 2)) = realMagnitude (w (b 3)) := by rw [hb2, hbThreeNe]
  have hCombo12Le2 : realMagnitude (w (derivativeBracket D b 1 2)) ≤ max (realMagnitude (w (derivativeBracket D b 3 1)))
      (realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D
      b q.1 q.2))) := by
    have e : derivativeBracket D b 1 2 = b 1 / b 3 * derivativeBracket D b 3 2 + b 2 / b 3 * derivativeBracket D b 1 3 := by
      unfold derivativeBracket; field_simp; ring
    have u := real_magnitude_valuation_add_le w (b 1 / b 3 * derivativeBracket D b 3 2) (b 2 / b 3 * derivativeBracket D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, hB2Eq, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) hRatioLe2).trans hComboLe7)
  have hCombo03Le : realMagnitude (w (derivativeBracket D b 0 3)) ≤ max (realMagnitude (w (derivativeBracket D b 3 1)))
      (realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D
      b q.1 q.2))) := by
    have e : derivativeBracket D b 0 3 = b 0 / b 1 * derivativeBracket D b 1 3 + b 3 / b 1 * derivativeBracket D b 0 1 := by
      unfold derivativeBracket; field_simp; ring
    have u := real_magnitude_valuation_add_le w (b 0 / b 1 * derivativeBracket D b 1 3) (b 3 / b 1 * derivativeBracket D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right hScaledCombo))
  have hCombo02Le : realMagnitude (w (derivativeBracket D b 0 2)) ≤ max (realMagnitude (w (derivativeBracket D b 3 1)))
      (realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D
      b q.1 q.2))) := by
    have e : derivativeBracket D b 0 2 = b 0 / b 1 * derivativeBracket D b 1 2 + b 2 / b 1 * derivativeBracket D b 0 1 := by
      unfold derivativeBracket; field_simp; ring
    have u := real_magnitude_valuation_add_le w (b 0 / b 1 * derivativeBracket D b 1 2) (b 2 / b 1 * derivativeBracket D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, hB2Eq, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le hCombo12Le2 (le_max_of_le_right hScaledCombo))
  have hCombo01Le : realMagnitude (w (derivativeBracket D b 0 1)) ≤ max (realMagnitude (w (derivativeBracket D b 3 1)))
      (realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D
      b q.1 q.2))) :=
    le_max_of_le_right hComboZeroOneLe
  have hCombo23Le : realMagnitude (w (derivativeBracket D b 2 3)) ≤ max (realMagnitude (w (derivativeBracket D b 3 1)))
      (realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D
      b q.1 q.2))) :=
    le_max_of_le_right hComboLe7
  have hCombo31Le : realMagnitude (w (derivativeBracket D b 3 1)) ≤ max (realMagnitude (w (derivativeBracket D b 3 1)))
      (realMagnitude (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      realMagnitude (w (derivativeBracket D b i j)) ≤ max (realMagnitude (w (derivativeBracket D b 3 1))) (realMagnitude
          (w 2) * realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rw [hanti]; assumption)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
  have hSupLe : realMagnitude (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) ≤
      realMagnitude (w (derivativeBracket D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (derivativeBracket D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right hTwoLtOne8 hAux4]
  exact
    le_antisymm (Finset.sup_le fun q _ => le_of_real_magnitude_le_of_order_zero (hOrderZero32 _) (hOrderZero32 _)
      ((real_magnitude_mono (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ q))).trans hSupLe))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem real_bound_of_translation (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0) (A : F) (hMagnitudeRatioOne : realMagnitude (w A) = 1)
    (hEighthDiffBound : realMagnitude (w (A ^ 8 - 1)) ≤ realMagnitude (w 2) ^ 2) :
    realMagnitude (w (A ^ 4 - 1)) ≤ realMagnitude (w 2) ∧
      realMagnitude (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ realMagnitude
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ realMagnitude x := real_magnitude_nonneg2
  have hTwoLtOne8 : realMagnitude (w 2) < 1 := by
    by_contra hc
    have h := le_of_real_magnitude_le_of_order_zero (hOrderZero32 1) (hOrderZero32 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have hRealTwoNonneg : 0 ≤ realMagnitude (w 2) := hnon _
  have hRealFourSq : realMagnitude (w 4) = realMagnitude (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ realMagnitude (w (A - 1)) := by
      have h := real_magnitude_mono (not_lt.mp hc); rwa [map_one] at h
    have u1 := real_magnitude_valuation_sub_le w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ realMagnitude (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have hUnitVal11 := real_magnitude_valuation_sub_le w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, hMagnitudeRatioOne, mul_one] at hUnitVal11
    have p2 : 1 ≤ realMagnitude (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp hUnitVal11 with h | h <;> nlinarith
    have u4 := real_magnitude_valuation_sub_le w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, hMagnitudeRatioOne, one_pow, mul_one] at u4
    have hOneLe : 1 ≤ realMagnitude (w (A ^ 4 + 1)) := by
      have : 1 ≤ (realMagnitude (w (A - 1)) *
          realMagnitude (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have hPowEight6 : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [hPowEight6, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at hEighthDiffBound
    have hProdGe := one_le_mul_of_one_le_of_one_le ha p1
    have hProdGe2 := one_le_mul_of_one_le_of_one_le hProdGe p2
    have hThreeLtNorm := one_le_mul_of_one_le_of_one_le hProdGe2 hOneLe
    nlinarith
  have hSubLe : realMagnitude (w (A - 1)) ≤ 1 := by
    have h := real_magnitude_mono hA1.le; rwa [map_one] at h
  have hAddLe2 : realMagnitude (w (A + 1)) ≤ 1 := by
    have u := real_magnitude_valuation_add_le w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le hSubLe hTwoLtOne8.le)
  have hy : realMagnitude (w (A ^ 4 - 1)) ≤ realMagnitude (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := real_magnitude_valuation_sub_le w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at hEighthDiffBound
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have hErrBound18 : realMagnitude (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ realMagnitude (w 2) := by
    have h := real_magnitude_mono hE
    rw [real_magnitude_max2, real_magnitude_max2, hRealFourSq,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := mul_le_one₀ hSubLe (hnon _) hAddLe2
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, hErrBound18⟩

theorem valuation_normalized_product_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := real_magnitude_valuation_mul w δ hap (pow_ne_zero 8 hx) hy
  have v := real_magnitude_valuation_pow w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem combine_scaled_max_bounds {t m n p s maxBound5 r a firstCombo e2 hValFactor Q : ℝ} (hRealTwoNonneg : 0 < t) (hTwoLtOne8 : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : maxBound5 ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (hDataZ : (m / n) ^ 4 * (p / (m * n)) * s ≤ max maxBound5 ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (hComboZeroOneLe : firstCombo ≤ t * (m / n) ^ 2 * p) (ha : a = firstCombo / (m * m)) (hLogDerivLe2 : e2 ≤ t) (hDerivRatio5 : hValFactor ≤ t)
    (heLower : 0 ≤ e2) (hDigitNonneg3 : 0 ≤ hValFactor)
    (hQ : Q ≤ max s (t ^ 2 * max (a * hValFactor) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (hDataZ.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine hComboZeroOneLe.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have hNonneg2 : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * hValFactor ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' hDerivRatio5 hDigitNonneg3 hNonneg2).trans (mul_le_of_le_one_right hNonneg2 hTwoLtOne8.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left hLogDerivLe2 hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * hValFactor) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le heLower)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem translation_normalized_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0)
    (hs : NondegenerateSolution D b) (hb2 : w (b 2) = maxCoordValuation w b) (hbThreeNe : w (b 3) = maxCoordValuation w b) (hAdmissible89 : SmallPrimaryBound D w δ b) :
    normalizedCubicMinor D w δ b 2 ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b := by
  have hNonzero := hs.ne
  have hFirstNe5 := hNonzero 0
  have hb1 := hNonzero 1
  have hB2Ne := hNonzero 2
  have hB3Ne := hNonzero 3
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := specialization_max_comparison D w δ b hs hAdmissible89
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < realMagnitude (w x) :=
    fun hx => real_magnitude_pos (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ realMagnitude x := real_magnitude_nonneg2
  have hTwoLtOne8 : realMagnitude (w 2) < 1 := by
    by_contra hc
    have h := le_of_real_magnitude_le_of_order_zero (hOrderZero32 1) (hOrderZero32 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have hRealTwoNonneg : 0 < realMagnitude (w 2) := hpos hTwoNe2
  have hRealFourSq : realMagnitude (w 4) = realMagnitude (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < realMagnitude (w (b 3)) := hpos hB3Ne
  have hm0 : 0 < realMagnitude (w (b 0)) := hpos hFirstNe5
  have hm1 : 0 < realMagnitude (w (b 1)) := hpos hb1
  have hRealLe2 : realMagnitude (w (b 0)) ≤ realMagnitude (w (b 3)) := by
    rw [hbThreeNe]
    exact real_magnitude_mono (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have hENe : firstPairMaxRatio w b ≠ 0 := selection_bound_swap_pairs w b hFirstNe5
  have hProductBound32 : realMagnitude (w (octicDifference b)) ≤ realMagnitude (w 2) ^ 2 *
      max (realMagnitude (w (b 0))) (realMagnitude (w (b 1))) ^ 8 := by
    have h := real_magnitude_mono hnb
    unfold normalizedOcticDifference firstPairMaxRatio at h
    rw [← hbThreeNe] at h
    simp only [map_div₀, map_mul, map_pow, real_magnitude_max2, hRealFourSq] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : realMagnitude (w (b 1)) = realMagnitude (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - octicDifference b := by unfold octicDifference; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + octicDifference b := by unfold octicDifference; ring
    have u1 := real_magnitude_valuation_sub_le w (b 0 ^ 8) (octicDifference b)
    have u0 := real_magnitude_valuation_add_le w (b 1 ^ 8) (octicDifference b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (realMagnitude (w (b 0))) (realMagnitude (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at hProductBound32
      have : realMagnitude (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at hProductBound32
      have : realMagnitude (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at hProductBound32

  have hMagnitudeRatioOne : realMagnitude (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have hUnitBNe : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hRatioEq : (b 0 / b 1) ^ 8 - 1 = octicDifference b / b 1 ^ 8 := by unfold octicDifference; field_simp
  have hRatioNe22 : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [hRatioEq]; exact div_ne_zero hUnitBNe (pow_ne_zero 8 hb1)
  have hEighthDiffBound : realMagnitude (w ((b 0 / b 1) ^ 8 - 1)) ≤ realMagnitude (w 2) ^ 2 := by
    rw [hRatioEq, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact hProductBound32
  obtain ⟨hy, hErrBound18⟩ := real_bound_of_translation (K := K) hR w δ h2 hap hOrderZero32 (b 0 / b 1) hMagnitudeRatioOne hEighthDiffBound
  have hRatioNe : b 1 / b 3 ≠ 0 := div_ne_zero hb1 hB3Ne
  have he1 := valuation_normalized_product_bound w δ hap hRatioNe hRatioNe22
  have hLogDerivLe2 : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := real_magnitude_valuation_mul w δ hap (div_ne_zero hFirstNe5 hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have hDerivRatio5 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := real_magnitude_valuation_mul w δ hap hRatioNe hB3Ne
    rwa [div_mul_cancel₀ _ hB3Ne] at u

  have hsup := real_magnitude_specialization_bound D w b h2 hOrderZero32 hs hb2 hbThreeNe hnn hm
  have hPos31 : 0 < realMagnitude (w (derivativeBracket D b 3 1)) := hpos (hs.bracket_ne_zero 3 1 (by decide))
  have hlt : normalizedOcticDifference w b < firstPairMaxRatio w b ^ 8 := by
    by_contra hc
    have h := real_magnitude_mono ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, hRealFourSq] at h
    have hp := pow_pos (real_magnitude_pos hENe) 8
    have : realMagnitude (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold SmallPrimaryBound at hAdmissible89
  have hz : w (weightedSymbol D δ b) ^ 2 ≤ (w 2 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) ^ 2 :=
    le_trans (by unfold primaryBoundSquared; rw [if_pos hlt]; exact le_max_right _ _) hAdmissible89
  have hem : realMagnitude (firstPairMaxRatio w b) = realMagnitude (w (b 0)) / realMagnitude (w (b 3)) :=
      by
    unfold firstPairMaxRatio; rw [← hbThreeNe, map_div₀, real_magnitude_max2, hm, max_self]
  have hep : realMagnitude (normalizedBracketSup D w b) = realMagnitude (w (derivativeBracket D b 3 1)) / realMagnitude (w
      (b 3)) ^ 2 := by
    unfold normalizedBracketSup; rw [hsup, ← hbThreeNe, map_div₀, map_pow]
  have hDerivMagnitude : realMagnitude (w (weightedSymbol D δ b)) ≤ realMagnitude (w 2) * (realMagnitude (w (b
      0)) / realMagnitude (w (b 3)) *
      (realMagnitude (w (derivativeBracket D b 3 1)) / realMagnitude (w (b 3)) ^ 2)) ^ 2 := by
    have h := real_magnitude_mono hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg hRealTwoNonneg.le (sq_nonneg _)) two_ne_zero).mp h
  have hComboMagnitude : realMagnitude (w (derivativeBracket D b 0 1)) ≤ realMagnitude (w 2) * (realMagnitude (w (b
      0)) / realMagnitude (w (b 3))) ^ 2 *
      realMagnitude (w (derivativeBracket D b 3 1)) := by
    have h := real_magnitude_mono hnn
    unfold normalizedBracketPairMax firstPairMaxRatio normalizedBracketSup at h
    rw [hsup, ← hbThreeNe] at h
    simp only [map_div₀, map_mul, map_pow, real_magnitude_max2, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : realMagnitude (w (lam D b)) = realMagnitude (w (derivativeBracket D b 3 1)) / (realMagnitude
      (w (b 0)) * realMagnitude (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : realMagnitude (w (derivativeBracket D b 1 0 / (b 0 * b 1))) =
      realMagnitude (w (derivativeBracket D b 0 1)) / (realMagnitude (w (b 0)) * realMagnitude (w (b 0)))
          := by
    rw [show derivativeBracket D b 1 0 = -derivativeBracket D b 0 1 by unfold derivativeBracket; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have hMono := real_magnitude_mono he1
  have hMono2 := real_magnitude_mono hLogDerivLe2
  have hSmallEMagnitude := real_magnitude_mono hDerivRatio5
  have hI2 := real_magnitude_derivative_norm D δ b hb1 hB3Ne hTwoNe2 hUnitBNe
  have hI1 := real_magnitude_coordinate_norm D δ b hFirstNe5 hb1 hB3Ne
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = errTerm13 at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 hErrBound18
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 hMono
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 hMono2
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = hValFactor at hI1 hSmallEMagnitude
  have hDataZ : realMagnitude (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * errTerm13)) ≤
      max (realMagnitude (w (weightedSymbol D δ b))) (realMagnitude (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := real_magnitude_valuation_sub_le w (weightedSymbol D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : realMagnitude (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      realMagnitude (w 2) := by
    have u := real_magnitude_valuation_add_le w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := real_magnitude_valuation_add_le w ((b 0 / b 1) ^ 4 - 1) E
    have x : realMagnitude (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ realMagnitude (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ hRealTwoNonneg]
      have := mul_le_mul hEighthDiffBound hMono (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy hErrBound18)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at hDataZ

  have hM : realMagnitude (w (-errTerm13 + 4 * (derivativeBracket D b 1 0 / (b 0 * b 1) * hValFactor - lam D b * e2))) ≤
      max (realMagnitude (w errTerm13)) (realMagnitude (w 2) ^ 2 * max (realMagnitude (w (derivativeBracket D b
          1 0 / (b 0 * b 1))) *
        realMagnitude (w hValFactor)) (realMagnitude (w (lam D b)) * realMagnitude (w e2))) := by
    have u := real_magnitude_valuation_add_le w (-errTerm13) (4 * (derivativeBracket D b 1 0 / (b 0 * b 1) * hValFactor - lam D b * e2))
    have v := real_magnitude_valuation_sub_le w (derivativeBracket D b 1 0 / (b 0 * b 1) * hValFactor) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, hRealFourSq] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold normalizedCubicMinor firstPairMaxRatio normalizedBracketSup
  rw [hsup, ← hbThreeNe]
  refine le_of_real_magnitude_le_of_order_zero (valuation_order_div_eq_zero (hOrderZero32 _) (valuation_order_pow_eq_zero (hOrderZero32 _) 3))
    (valuation_order_mul_eq_zero (valuation_order_mul_eq_zero (hOrderZero32 2) (valuation_order_div_eq_zero
      (valuation_order_max_eq_zero (hOrderZero32 _) (hOrderZero32 _)) (hOrderZero32 _))) (valuation_order_div_eq_zero (hOrderZero32 _)
        (valuation_order_pow_eq_zero (hOrderZero32 _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, real_magnitude_max2, hm, max_self]
  exact combine_scaled_max_bounds hRealTwoNonneg hTwoLtOne8 hm0 hn hRealLe2 hPos31 hRb hDerivMagnitude hDataZ hComboMagnitude rfl hMono2 hSmallEMagnitude
    (hnon _) (hnon _) hM

theorem translation_specialization_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0) (hs : NondegenerateSolution D b)
    (hb2 : w (b 2) = maxCoordValuation w b) (hbThreeNe : w (b 3) = maxCoordValuation w b) (hAdmissible89 : SmallPrimaryBound D w δ b) :
    normalizedCubicMinor D w δ b 2 ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b := by
  exact translation_normalized_bound hR D w δ b h2 hap hOrderZero32 hs hb2 hbThreeNe hAdmissible89

theorem valuation_difference_of_small_term {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem derivative_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : NondegenerateSolution D b)
    (hu : ∀ i, w (b i) = maxCoordValuation w b) (h2 : w 2 < 1) (hnn : normalizedBracketPairMax D w b ≤ w 2 * normalizedBracketSup D w b) :
    w (derivativeBracket D b 3 1) = normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := by
  have hNormPos26 : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hn2 : maxCoordValuation w b ^ 2 ≠ 0 := pow_ne_zero 2 hNormPos26
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : normalizedBracketSup D w b * maxCoordValuation w b ^ 2 = M := by rw [normalizedBracketSup, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have hMNe13 : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (specialization_selection_swap_pairs D w b (hs.ne 0) (hs.bracket_ne_zero 0 1 (by decide))) hn2
  have hle : ∀ i j, w (derivativeBracket D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra hAuxBound15
  have hlt := not_le.mp hAuxBound15
  have hTwoLt13 : max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [normalizedBracketPairMax, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have hTwoMLt : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr hMNe13) h2
  have hPairLe7 : w (derivativeBracket D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) hTwoLt13) hTwoMLt
  have h23 : w (derivativeBracket D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) hTwoLt13) hTwoMLt
  have hPermEq4 : ∀ i j, w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := fun i j => by
    rw [show derivativeBracket D b j i = -derivativeBracket D b i j by unfold derivativeBracket; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hMulLe33
  have hc : ∀ i, w (b i ^ 7) = maxCoordValuation w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have hNegPow : ∀ i, w (-(b i ^ 7)) = maxCoordValuation w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have hPowNe : maxCoordValuation w b ^ 7 ≠ 0 := pow_ne_zero 7 hNormPos26
  have hCombo30Lt : w (derivativeBracket D b 3 0) < M := by
    have e : b 0 ^ 7 * derivativeBracket D b 3 0 = b 1 ^ 7 * derivativeBracket D b 3 1 + b 2 ^ 7 * derivativeBracket D b 3 2 := by
      unfold derivativeBracket; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (valuation_difference_of_small_term w hPowNe e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [hPermEq4]; exact h23
  have hComboLt5 : w (derivativeBracket D b 0 2) < M := by
    have e : b 2 ^ 7 * derivativeBracket D b 0 2 = b 3 ^ 7 * derivativeBracket D b 0 3 + -(b 1 ^ 7) * derivativeBracket D b 0 1 := by
      unfold derivativeBracket; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (valuation_difference_of_small_term w hPowNe e (hc 2) (hc 3) (hNegPow 1)) (max_lt ?_ hPairLe7)
    rw [hPermEq4]; exact hCombo30Lt
  have h12 : w (derivativeBracket D b 1 2) < M := by
    have e : b 2 ^ 7 * derivativeBracket D b 1 2 = b 3 ^ 7 * derivativeBracket D b 1 3 + b 0 ^ 7 * derivativeBracket D b 1 0 := by
      unfold derivativeBracket; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (valuation_difference_of_small_term w hPowNe e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [hPermEq4]; exact hlt
    · rw [hPermEq4]; exact hPairLe7
  have hdiag : ∀ i, w (derivativeBracket D b i i) < M := fun i => by
    rw [show derivativeBracket D b i i = 0 by unfold derivativeBracket; ring, w.map_zero]; exact zero_lt_iff.mpr hMNe13
  have hAllEq4 : ∀ i j, w (derivativeBracket D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact hPairLe7 | exact hComboLt5 | exact h12 | exact h23 | exact hCombo30Lt | exact hlt
      | (rw [hPermEq4]; exact hPairLe7) | (rw [hPermEq4]; exact hComboLt5) | (rw [hPermEq4]; exact h12)
      | (rw [hPermEq4]; exact h23) | (rw [hPermEq4]; exact hCombo30Lt) | (rw [hPermEq4]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
  have := hAllEq4 q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem translation_difference_estimate (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0) (hs : NondegenerateSolution D b)
    (hu : ∀ i, w (b i) = maxCoordValuation w b) (hAdmissible89 : SmallPrimaryBound D w δ b) :
    normalizedCubicMinor D w δ b 0 ≤ w 2 * normalizedBracketSup D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hSpecMax, hSpecLe, -, -⟩ := specialization_max_comparison D w δ b hs hAdmissible89
  have hNormPos26 : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hem : firstPairMaxRatio w b = 1 := by rw [firstPairMaxRatio, hu 0, hu 1, max_self, div_self hNormPos26]
  simp only [hem, one_pow, mul_one] at hSpecMax hSpecLe
  have hP := derivative_difference_estimate D w b hs hu h2 hSpecMax
  have hENe4 : normalizedBracketSup D w b ≠ 0 := specialization_selection_swap_pairs D w b (hs.ne 0) (hs.bracket_ne_zero 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, maxCoordValuation w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, normalizedBracketSup D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at hNormPos26
  rw [hE] at hENe4 hSpecMax hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hNormPos26
  have hTwoValNe10 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have hMulLe33 : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have hFourLt : w 4 < 1 := lt_of_le_of_lt h42 h2
  have hCombo32Bound : w (derivativeBracket D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := hSpecMax
    rw [normalizedBracketPairMax, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show derivativeBracket D b 3 2 = -derivativeBracket D b 2 3 by unfold derivativeBracket; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have hbThreeNe : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self hNormPos26]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self hNormPos26]
  have hDu : D u = derivativeBracket D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, derivativeBracket]
    field_simp
  have hDv : D v = derivativeBracket D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, derivativeBracket]
    field_simp
  have hDuEq : w (D u) = E := by
    rw [hDu, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have hDvBound : w (D v) ≤ w 2 * E := by
    rw [hDv, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact hCombo32Bound
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : octicDifference b = W * b 3 ^ 8 := by
    rw [octicDifference, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 hbThreeNe), one_mul]
    linear_combination hs.eq
  have hWNe : W ≠ 0 := by
    have h : octicDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have hWLe : w W ≤ w 4 := by
    have h := hSpecLe
    rw [normalizedOcticDifference, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 hNormPos26)] at h
    exact h
  have hWeightedSymbolBound : w (weightedSymbol D δ b) ≤ w 2 * E ^ 2 := by
    have hd := hAdmissible89
    unfold SmallPrimaryBound primaryBoundSquared at hd
    have hOLt2 : normalizedOcticDifference w b < firstPairMaxRatio w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt hSpecLe hFourLt
    rw [if_pos hOLt2, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have hB1Eq : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ hbThreeNe]
  have hWeightedSymbolEq : weightedSymbol D δ b = derivativeBracket D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : octicDifference b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 hbThreeNe)]
    rw [weightedSymbol, hg, ← hu', symbol, lam, hbe, hY', hB1Eq]
    field_simp
  have hYLe : w Y ≤ w 2 ^ 2 * E := by
    have h := hWeightedSymbolBound
    rw [hWeightedSymbolEq, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hTwoValNe10 hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero hENe4 hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have hPowLe82 : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, hPowLe82, one_mul, one_mul, one_mul]
    rw [h'] at hWLe
    exact absurd hWLe (not_le.mpr hFourLt)
  have hVLe : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd hWLe (not_le.mpr hlt)
  obtain ⟨-, hRSpec⟩ := hR K F w δ h2 hap
  have hr := hRSpec v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans hWLe h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le hVLe hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have hDeltaW : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have hDW : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have hEightIdent : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', hDeltaW, hDW]; ring
  have hXLe : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← hEightIdent, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, hMulLe33, w.map_mul, w.map_mul,
      hDuEq] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le hYLe ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hTwoValNe10))).mp h'
  obtain ⟨e1, he1_2⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have hE1Bound : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← hB1Eq, ← he1_2, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ hbThreeNe]
  have hE2Bound3 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← he2, hwv, hw 3, one_mul] at h
    exact h
  have hV0 : deletedRowDerivativeMinor D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', he1_2, he2, hDu, hDv]
    subst hu' hv'
    unfold deletedRowDerivativeMinor derivativeBracket
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have hDoubleEq2 : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have hCrossLe2 : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, hDuEq]; exact mul_le_mul' le_rfl hE2Bound3
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' hDvBound hE1Bound) hDoubleEq2
  rw [hE]
  unfold normalizedCubicMinor scaledDeletedRowMinor
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hNormPos26)), hV0, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl hXLe
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hCrossLe2)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem valuation_sum_of_small_term {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem derivative_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := by
  have e : derivativeBracket D b j i = -derivativeBracket D b i j := by simp only [derivativeBracket]; ring
  rw [e, Valuation.map_neg]

theorem generator_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    derivativeBracket D b 3 1 * deletedRowDerivativeMinor D b c 1 = derivativeBracket D b 3 0 * deletedRowDerivativeMinor D b c 0 + derivativeBracket D b 3 2 * deletedRowDerivativeMinor D b c 2 ∧
      derivativeBracket D b 1 3 * deletedRowDerivativeMinor D b c 3 = derivativeBracket D b 1 0 * deletedRowDerivativeMinor D b c 0 + derivativeBracket D b 1 2 * deletedRowDerivativeMinor D b c 2 := by
  simp only [derivativeBracket, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem normalized_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (deletedRowDerivativeMinor D b (δ ∘ b) k) ≤
      max (w (deletedRowDerivativeMinor D b (δ ∘ b) i)) (w (deletedRowDerivativeMinor D b (δ ∘ b) j))) :
    normalizedCubicMinor D w δ b k ≤ max (normalizedCubicMinor D w δ b i) (normalizedCubicMinor D w δ b j) := by
  have key : ∀ l, normalizedCubicMinor D w δ b l = w 4 * w (deletedRowDerivativeMinor D b (δ ∘ b) l) * (maxCoordValuation w b ^ 3)⁻¹ := fun l => by
    simp only [normalizedCubicMinor, scaledDeletedRowMinor, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem specialization_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : NondegenerateSolution D b)
    (hu : ∀ i, w (b i) = maxCoordValuation w b) (hnn : normalizedBracketPairMax D w b < normalizedBracketSup D w b) :
    normalizedCubicMinor D w δ b 1 ≤ max (normalizedCubicMinor D w δ b 0) (normalizedCubicMinor D w δ b 2) ∧
      normalizedCubicMinor D w δ b 3 ≤ max (normalizedCubicMinor D w δ b 0) (normalizedCubicMinor D w δ b 2) := by
  have hu0 : maxCoordValuation w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have hValNe : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have hSupBound8 := derivative_sum_estimate D w b
  set s := max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) with hsDef2
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) with hSDef
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : normalizedBracketSup D w b ≤ normalizedBracketPairMax D w b := by
      simp only [normalizedBracketSup, normalizedBracketPairMax, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have hComboLe6 : w (derivativeBracket D b 0 3) ≤ max (w (derivativeBracket D b 1 3)) s := by
    refine (valuation_sum_of_small_term w (hValNe 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := derivativeBracket D b 1 3) (Z := derivativeBracket D b 0 1) (by simp only [derivativeBracket]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (derivativeBracket D b 1 2) ≤ max (w (derivativeBracket D b 1 3)) s := by
    refine (valuation_sum_of_small_term w (hValNe 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := derivativeBracket D b 1 3) (Z := derivativeBracket D b 3 2) (by simp only [derivativeBracket]; ring)).trans ?_
    rw [hSupBound8 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have hComboLt5 : w (derivativeBracket D b 0 2) ≤ max (w (derivativeBracket D b 1 3)) s := by
    refine (valuation_sum_of_small_term w (hValNe 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := derivativeBracket D b 0 3) (Z := derivativeBracket D b 3 2) (by simp only [derivativeBracket]; ring)).trans ?_
    rw [hSupBound8 2 3]
    exact max_le hComboLe6 (le_max_of_le_right (le_max_right _ _))
  have hPairLe7 : w (derivativeBracket D b 0 1) ≤ max (w (derivativeBracket D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (derivativeBracket D b 2 3) ≤ max (w (derivativeBracket D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (derivativeBracket D b 1 3) ≤ max (w (derivativeBracket D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (derivativeBracket D b i i) = 0 := fun i => by simp [derivativeBracket]
  have hAllEq4 : ∀ i j, w (derivativeBracket D b i j) ≤ max (w (derivativeBracket D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact hPairLe7 | exact h23 | exact h13 | exact hComboLe6 | exact h12 | exact hComboLt5
      | (rw [hSupBound8]; first | exact hPairLe7 | exact h23 | exact h13 | exact hComboLe6 | exact h12 | exact hComboLt5)
      | (rw [hdiag]; exact zero_le)
  have hSLe : S ≤ max (w (derivativeBracket D b 1 3)) s := Finset.sup_le fun q _ => hAllEq4 q.1 q.2
  have hSLe13 : S ≤ w (derivativeBracket D b 1 3) := by
    rcases le_max_iff.mp hSLe with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (derivativeBracket D b i j) ≤ w (derivativeBracket D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans hSLe13
  have hP0 : w (derivativeBracket D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le hSLe13).ne'
  obtain ⟨e1, hValFactor⟩ := generator_difference_estimate D b (δ ∘ b)
  have m1 := valuation_sum_of_small_term w (by rw [hSupBound8]; exact hP0) (by rw [hSupBound8 1 3]; exact hle 3 0)
    (by rw [hSupBound8 1 3]; exact hle 3 2) e1
  have hAux11 := valuation_sum_of_small_term w hP0 (hle 1 0) (hle 1 2) hValFactor
  exact ⟨normalized_difference_estimate D w δ b 0 2 1 m1, normalized_difference_estimate D w δ b 0 2 3 hAux11⟩

theorem val_eq_of_le_of_val_mul_sub_mul_lt {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (hWitness : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra hNonzero
  have hlt : w x < P := lt_of_le_of_ne hx hNonzero
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, hWitness, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, hWitness, hy] at hz
  exact lt_irrefl _ hz

theorem valuation_max_eq_of_sub_le {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem specialization_max_eq_of_sub_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : NondegenerateSolution D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * derivativeBracket D b 2 3 - b 0 ^ 7 * b 3 * derivativeBracket D b 0 1 = octicDifference b * derivativeBracket D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have hMulLe33 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ hMulLe33 (by linear_combination hd)
  unfold derivativeBracket octicDifference
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem max_mul_distrib_right (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c

theorem generator_max_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : specializationThreshold D w δ b) :
    max (maxCoordValuation w b * w (firstChartExpression D δ b)) (w 4 * normalizedBracketSup D w b ^ 2) =
      max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * normalizedBracketSup D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hNormNe12 : 0 < maxCoordValuation w b := zero_lt_iff.mpr hN
  have hLeSup : ∀ i j,
      w (derivativeBracket D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := maxCoordValuation w b with hNSpec
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) with hPEq
  have hep : normalizedBracketSup D w b = P / N ^ 2 := rfl
  have hMaxComboMul : normalizedBracketSup D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hPos01 : 0 < w (derivativeBracket D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.bracket_ne_zero 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le hPos01 (hLeSup 0 1)
  have hM : max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold normalizedBracketPairMax at h
    rw [div_le_iff₀ (pow_pos hNormNe12 2), mul_assoc, hMaxComboMul] at h
    exact h
  have hTwoNe18 : (2 : F) ≠ 0 := by
    intro e
    have : w (derivativeBracket D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd hPos01 (not_lt.mpr this)
  have hTwoPLt : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have hPairLe7 : w (derivativeBracket D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt hTwoPLt
  have h23 : w (derivativeBracket D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt hTwoPLt
  have hsym : ∀ i j, w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := by
    intro i j
    rw [show derivativeBracket D b j i = -derivativeBracket D b i j by unfold derivativeBracket; ring, Valuation.map_neg]
  have hCycle : ∀ i j k, b i * derivativeBracket D b j k - b j * derivativeBracket D b i k = -(b k * derivativeBracket D b i j) := by
    intro i j k; unfold derivativeBracket; ring
  have hProdLt14 : ∀ i j k, w (derivativeBracket D b i j) < P → w (-(b k * derivativeBracket D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h hNormNe12
  have h13 : w (derivativeBracket D b 1 3) = P := by
    by_contra hNonzero
    have hLt13 : w (derivativeBracket D b 1 3) < P := lt_of_le_of_ne (hLeSup 1 3) hNonzero
    have hLt03_2 : w (derivativeBracket D b 0 3) < P := by
      refine lt_of_le_of_ne (hLeSup 0 3) fun e => hNonzero ?_
      refine val_eq_of_le_of_val_mul_sub_mul_lt w (hLeSup 1 3) e (hu 0) (hu 1) hN ?_
      rw [hCycle 0 1 3]; exact hProdLt14 0 1 3 hPairLe7
    have hLt02 : w (derivativeBracket D b 0 2) < P := by
      refine lt_of_le_of_ne (hLeSup 0 2) fun e => ?_
      have e' : w (derivativeBracket D b 2 0) = P := by rwa [hsym]
      have := val_eq_of_le_of_val_mul_sub_mul_lt w (hLeSup 3 0) e' (hu 2) (hu 3) hN
        (by rw [hCycle 2 3 0]; exact hProdLt14 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt hLt03_2)
    have hLt12 : w (derivativeBracket D b 1 2) < P := by
      refine lt_of_le_of_ne (hLeSup 1 2) fun e => ?_
      have e' : w (derivativeBracket D b 2 1) = P := by rwa [hsym]
      have := val_eq_of_le_of_val_mul_sub_mul_lt w (hLeSup 3 1) e' (hu 2) (hu 3) hN
        (by rw [hCycle 2 3 1]; exact hProdLt14 2 3 1 h23)
      rw [hsym] at this
      exact hNonzero this
    have hAllEq4 : ∀ q : Fin 4 × Fin 4, w (derivativeBracket D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [derivativeBracket, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => hAllEq4 q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (scaledDeletedRowMinor D δ b 0) ≤ w 2 * normalizedBracketSup D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := normalizedCubicMinor D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold normalizedCubicMinor at h
    rwa [div_le_iff₀ (pow_pos hNormNe12 3)] at h
  have hbe : w (octicDifference b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold normalizedOcticDifference at h
    rwa [div_le_iff₀ (pow_pos hNormNe12 8)] at h
  have hCompare15 : w (derivativeBracket D b 2 3) < w (derivativeBracket D b 0 1) → w (derivativeBracket D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * derivativeBracket D b 2 3) < N ^ 8 * w (derivativeBracket D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos hNormNe12 8)
    have g2 : w (octicDifference b * derivativeBracket D b 1 3) < N ^ 8 * w (derivativeBracket D b 0 1) := by
      rw [map_mul, h13]
      calc w (octicDifference b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (derivativeBracket D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos hNormNe12 8)
    have reduce_last_normalized_ratio_eq_one := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * derivativeBracket D b 2 3 - octicDifference b * derivativeBracket D b 1 3 = b 0 ^ 7 * b 3 * derivativeBracket D b 0 1 := by
      rw [← specialization_max_eq_of_sub_le D b hs hTwoNe18]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at reduce_last_normalized_ratio_eq_one
    exact lt_irrefl _ reduce_last_normalized_ratio_eq_one
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [max_mul_distrib_right, max_mul_distrib_right]
  have eA : N * w (firstChartExpression D δ b) * N ^ 6 =
      w (scaledDeletedRowMinor D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) := by
    unfold firstChartExpression
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have hFactor : w 4 * normalizedBracketSup D w b ^ 2 * N ^ 6 = (w 4 * normalizedBracketSup D w b * N ^ 2) * (normalizedBracketSup D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : normalizedBracketPairMax D w b * normalizedBracketSup D w b * N ^ 6 =
      max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) * (normalizedBracketSup D w b * N ^ 4) := by
    unfold normalizedBracketPairMax
    calc max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) / N ^ 2 * normalizedBracketSup D w b * N ^ 6
        = max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) / N ^ 2 * N ^ 2 * (normalizedBracketSup D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) * (normalizedBracketSup D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, hFactor, eB]
  have hz : w (scaledDeletedRowMinor D δ b 0 ^ 2) ≤ w 4 * normalizedBracketSup D w b * N ^ 2 * (normalizedBracketSup D w b * N ^ 4) := by
    rw [map_pow]
    calc w (scaledDeletedRowMinor D δ b 0) ^ 2 ≤ (w 2 * normalizedBracketSup D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * normalizedBracketSup D w b * N ^ 2 * (normalizedBracketSup D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [valuation_max_eq_of_sub_le w hz]
  have hY : w (b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) = w (derivativeBracket D b 2 3) * (normalizedBracketSup D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← hMaxComboMul]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (derivativeBracket D b 0 1) * (normalizedBracketSup D w b * N ^ 4) ≤
        w 4 * normalizedBracketSup D w b * N ^ 2 * (normalizedBracketSup D w b * N ^ 4) := by
      calc w (derivativeBracket D b 0 1) * (normalizedBracketSup D w b * N ^ 4) ≤ w 4 * P * (normalizedBracketSup D w b * N ^ 4) :=
            mul_le_mul_left (hCompare15 hlt) _
        _ = w 4 * normalizedBracketSup D w b * N ^ 2 * (normalizedBracketSup D w b * N ^ 4) := by
          rw [← hMaxComboMul]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem normalized_max_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hMulLe33 : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ hMulLe33
  linear_combination h

theorem specialization_max_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * derivativeBracket D b 0 1 + b 2 ^ 7 * derivativeBracket D b 1 2 - b 3 ^ 7 * derivativeBracket D b 1 3 = 0 ∧
      b 0 ^ 7 * derivativeBracket D b 0 2 - b 1 ^ 7 * derivativeBracket D b 1 2 - b 3 ^ 7 * derivativeBracket D b 2 3 = 0 ∧
      b 1 ^ 7 * derivativeBracket D b 0 1 + b 2 ^ 7 * derivativeBracket D b 0 2 - b 3 ^ 7 * derivativeBracket D b 0 3 = 0 ∧
      b 0 ^ 7 * derivativeBracket D b 0 3 - b 1 ^ 7 * derivativeBracket D b 1 3 - b 2 ^ 7 * derivativeBracket D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * derivativeBracket D b 2 3 - b 0 ^ 7 * b 3 * derivativeBracket D b 0 1 = octicDifference b * derivativeBracket D b 1 3 := by
  simp only [derivativeBracket, octicDifference]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem fin_four_pairwise_sup_bound (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (hPairLe7 : f 0 1 ≤ m) (hComboLt5 : f 0 2 ≤ m) (hComboLe6 : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem valuation_div_bound2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem div_le_div_right_of_ne_zero {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem normalized_max_eq_of_le_max {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (div_le_div_right_of_ne_zero (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem specialization_normalized_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : specializationThreshold D w δ b) :
    max (maxCoordValuation w b * w (secondChartExpression D δ b)) (w 4 * normalizedBracketSup D w b ^ 2) =
        max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * normalizedBracketSup D w b ^ 2) ∧
      max (maxCoordValuation w b * w (secondChartExpression D δ ![b 0, b 2, b 1, b 3])) (w 4 * normalizedBracketSup D w b ^ 2) =
        max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * normalizedBracketSup D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : maxCoordValuation w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have hMaxPos2 : 0 < maxCoordValuation w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have hBaseFour : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : normalizedBracketSup D w b = E / maxCoordValuation w b ^ 2 := by rw [hE]; rfl
  have hMinComboDef : normalizedBracketPairMax D w b = max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) / maxCoordValuation w b ^ 2 := rfl
  have hle : ∀ i j, w (derivativeBracket D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hENe4 : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.bracket_ne_zero 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr hENe4) h2
  have hTwoLt13 : max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [hMinComboDef, hep, div_le_iff₀ (pow_pos hMaxPos2 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have hPairLe7 : w (derivativeBracket D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans hTwoLt13
  have h23 : w (derivativeBracket D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans hTwoLt13
  have hUnitBNe : octicDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hUnitBVal : w (octicDifference b) / maxCoordValuation w b ^ 8 ≤ w 4 := hnb
  have hTwoNe18 : (2 : F) ≠ 0 := by
    intro h
    apply hUnitBNe
    rw [← Valuation.zero_iff w]
    have h' : w (octicDifference b) ≤ w 4 * maxCoordValuation w b ^ 8 := (div_le_iff₀ (pow_pos hMaxPos2 8)).mp hUnitBVal
    rw [hBaseFour, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have hMulLe33 : (8 : F) ≠ 0 := by
    have hEight : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [hEight]; exact mul_ne_zero (mul_ne_zero hTwoNe18 hTwoNe18) hTwoNe18
  obtain ⟨integralRingMap, stageGrowthFactor, complexRho, substitutionPower, hIdealMem⟩ :=
    specialization_max_mul_bound D b hs.eq (normalized_max_mul_bound D b hMulLe33 hs.eq)
  have hAddRule2 : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := by
    intro i j
    rw [show derivativeBracket D b j i = -derivativeBracket D b i j by simp only [derivativeBracket]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (derivativeBracket D b i i) = 0 := by
    intro i; rw [show derivativeBracket D b i i = 0 by simp only [derivativeBracket]; ring, map_zero]
  have hFirstEq12 := hb 0
  have hbOne2 := hb 1
  have hbTwo3 := hb 2
  have hbThree := hb 3
  have eA : derivativeBracket D b 1 3 = (b 0 / b 3) ^ 7 * derivativeBracket D b 0 1 + (b 2 / b 3) ^ 7 * derivativeBracket D b 1 2 := by
    field_simp
    linear_combination -integralRingMap
  have hCombo12 : derivativeBracket D b 1 2 = (b 3 / b 2) ^ 7 * derivativeBracket D b 1 3 + (b 0 / b 2) ^ 7 * -derivativeBracket D b 0 1 := by
    field_simp
    linear_combination integralRingMap
  have eB : derivativeBracket D b 0 2 = (b 1 / b 0) ^ 7 * derivativeBracket D b 1 2 + (b 3 / b 0) ^ 7 * derivativeBracket D b 2 3 := by
    field_simp
    linear_combination stageGrowthFactor
  have hCombo12_2 : derivativeBracket D b 1 2 = (b 0 / b 1) ^ 7 * derivativeBracket D b 0 2 + (b 3 / b 1) ^ 7 * -derivativeBracket D b 2 3 := by
    field_simp
    linear_combination -stageGrowthFactor
  have hCombo03 : derivativeBracket D b 0 3 = (b 1 / b 3) ^ 7 * derivativeBracket D b 0 1 + (b 2 / b 3) ^ 7 * derivativeBracket D b 0 2 := by
    field_simp
    linear_combination -complexRho
  have hComboIdentity2 : derivativeBracket D b 0 3 = (b 1 / b 0) ^ 7 * derivativeBracket D b 1 3 + (b 2 / b 0) ^ 7 * derivativeBracket D b 2 3 := by
    field_simp
    linear_combination substitutionPower
  have hLe13 : w (derivativeBracket D b 1 3) ≤ max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 1 2)) := eA ▸ hAddRule2 _ _ _ _ _ _
  have hLe12 : w (derivativeBracket D b 1 2) ≤ max (w (derivativeBracket D b 1 3)) (w (derivativeBracket D b 0 1)) := by
    have h := hAddRule2 3 2 0 2 (derivativeBracket D b 1 3) (-derivativeBracket D b 0 1)
    rwa [Valuation.map_neg, ← hCombo12] at h
  have pB : w (derivativeBracket D b 0 2) ≤ max (w (derivativeBracket D b 1 2)) (w (derivativeBracket D b 2 3)) := eB ▸ hAddRule2 _ _ _ _ _ _
  have hLe12_3 : w (derivativeBracket D b 1 2) ≤ max (w (derivativeBracket D b 0 2)) (w (derivativeBracket D b 2 3)) := by
    have h := hAddRule2 0 1 3 1 (derivativeBracket D b 0 2) (-derivativeBracket D b 2 3)
    rwa [Valuation.map_neg, ← hCombo12_2] at h
  have hLe03_2 : w (derivativeBracket D b 0 3) ≤ max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 0 2)) := hCombo03 ▸ hAddRule2 _ _ _ _ _ _
  have hLe03 : w (derivativeBracket D b 0 3) ≤ max (w (derivativeBracket D b 1 3)) (w (derivativeBracket D b 2 3)) := hComboIdentity2 ▸ hAddRule2 _ _ _ _ _ _
  have top : ∀ i j, w (derivativeBracket D b i j) ≤ max (w (derivativeBracket D b i j)) (w 2 * E) ∧ (w (derivativeBracket D b 0 1) ≤
      max (w (derivativeBracket D b i j)) (w 2 * E)) ∧ w (derivativeBracket D b 2 3) ≤ max (w (derivativeBracket D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, hPairLe7.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have hComboEq3 : w (derivativeBracket D b 1 3) = E := by
    obtain ⟨t1, hTopLeft3, hTopRight5⟩ := top 1 3
    have hMaxLe12 := hLe12.trans (max_le t1 hTopLeft3)
    have hAux5 := pB.trans (max_le hMaxLe12 hTopRight5)
    have hComboBound3 := hLe03.trans (max_le t1 hTopRight5)
    have hELe21 : E ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) ≤
          max (w (derivativeBracket D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        fin_four_pairwise_sup_bound (fun i j => w (derivativeBracket D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) hTopLeft3 hAux5 hComboBound3 hMaxLe12 t1 hTopRight5 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp hELe21 with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have hE02 : w (derivativeBracket D b 0 2) = E := by
    obtain ⟨t2, hTopLeft3, hTopRight5⟩ := top 0 2
    have hMaxLe12 := hLe12_3.trans (max_le t2 hTopRight5)
    have hAux3 := hLe13.trans (max_le hTopLeft3 hMaxLe12)
    have hComboBound3 := hLe03_2.trans (max_le hTopLeft3 t2)
    have hELe21 : E ≤ max (w (derivativeBracket D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) ≤
          max (w (derivativeBracket D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        fin_four_pairwise_sup_bound (fun i j => w (derivativeBracket D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) hTopLeft3 t2 hComboBound3 hMaxLe12 hAux3 hTopRight5 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp hELe21 with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have hRatioLe : w (octicDifference b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact hUnitBVal
  have hUnitB0Bound : w (octicDifference b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact hUnitBVal
  have hCombo23 : derivativeBracket D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * derivativeBracket D b 0 1 +
      octicDifference b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * derivativeBracket D b 1 3 := by
    field_simp
    linear_combination hIdealMem
  have hCombo01Expand : derivativeBracket D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * derivativeBracket D b 2 3 +
      -(octicDifference b / b 0 ^ 8 * (b 0 / b 3)) * derivativeBracket D b 1 3 := by
    field_simp
    linear_combination -hIdealMem
  have hCombo23LeMax : w (derivativeBracket D b 2 3) ≤ max (w (derivativeBracket D b 0 1)) (w 4 * E) := by
    rw [hCombo23]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, hComboEq3]
      exact mul_le_mul_left hRatioLe _
  have hCombo01LeMax : w (derivativeBracket D b 0 1) ≤ max (w (derivativeBracket D b 2 3)) (w 4 * E) := by
    rw [hCombo01Expand]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, hComboEq3]
      exact mul_le_mul_left hUnitB0Bound _
  have hq : ∀ i j, w (derivativeBracket D b i j / b 0 ^ 2) = w (derivativeBracket D b i j) / maxCoordValuation w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (scaledDeletedRowMinor D δ b k / b 0 ^ 3) ≤ w 2 * normalizedBracketSup D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := normalizedCubicMinor D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * normalizedBracketSup D w b → x ^ 2 ≤ w 4 * normalizedBracketSup D w b ^ 2 := by
    intro x hx
    rw [hBaseFour, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have hDivLe : w (derivativeBracket D b 2 3 / b 0 ^ 2) ≤ w 2 * normalizedBracketSup D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact div_le_div_right_of_ne_zero (pow_ne_zero 2 hN) h23
  have hRatioPow14 : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have hRatioOne2 : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have hChartExpand : b 0 * secondChartExpression D δ b = derivativeBracket D b 1 3 / b 0 ^ 2 * (derivativeBracket D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((scaledDeletedRowMinor D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (derivativeBracket D b 1 3 / b 0 ^ 2) ^ 2 * (octicDifference b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold secondChartExpression
      field_simp
      ring
    have hProdLt14 : w ((scaledDeletedRowMinor D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (derivativeBracket D b 1 3 / b 0 ^ 2) ^ 2 * (octicDifference b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * normalizedBracketSup D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, hRatioPow14, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, hRatioPow14, mul_one, map_mul, map_pow, hq, hComboEq3, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show maxCoordValuation w b * w (secondChartExpression D δ b) = w (b 0 * secondChartExpression D δ b) by rw [map_mul, hu], hChartExpand,
      valuation_div_bound2 w hProdLt14, map_mul, map_mul, hRatioOne2, mul_one, hq, hq, hComboEq3, hMinComboDef, hep]
    exact normalized_max_eq_of_le_max hN hCombo23LeMax
  · have hmi : scaledDeletedRowMinor D δ ![b 0, b 2, b 1, b 3] 2 = scaledDeletedRowMinor D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Function.comp_def, key]
    have hChartEq : secondChartExpression D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * scaledDeletedRowMinor D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        derivativeBracket D b 2 3 * (b 1 ^ 8 * b 3 * derivativeBracket D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * derivativeBracket D b 2 3)) /
        b 1 ^ 14 := rfl
    have hChartExpand : b 0 * secondChartExpression D δ ![b 0, b 2, b 1, b 3] = derivativeBracket D b 0 2 / b 0 ^ 2 *
        (derivativeBracket D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((scaledDeletedRowMinor D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (derivativeBracket D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [hChartEq, hmi]
      field_simp
      ring
    have hProdLt14 : w ((scaledDeletedRowMinor D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (derivativeBracket D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * normalizedBracketSup D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, hRatioPow14, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have hLeOne : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (hRatioPow14 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (derivativeBracket D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (derivativeBracket D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right hLeOne _
          _ ≤ w 4 * normalizedBracketSup D w b ^ 2 := by rw [mul_one]; exact hsq _ hDivLe
    rw [show maxCoordValuation w b * w (secondChartExpression D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * secondChartExpression D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], hChartExpand,
      valuation_div_bound2 w hProdLt14, map_mul, map_mul, hRatioOne2, mul_one, hq, hq, hE02, hMinComboDef, hep,
      max_comm (w (derivativeBracket D b 0 1))]
    exact normalized_max_eq_of_le_max hN hCombo01LeMax

def coordinateIndex (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem coordinate_index_involutive (k i : Fin 4) : coordinateIndex k (coordinateIndex k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def coordinatePerm (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨coordinateIndex k, coordinateIndex k, coordinate_index_involutive k, coordinate_index_involutive k⟩

theorem coordinate_action_eq_comp_perm {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    kleinFourPermute k b = fun i => b (coordinateIndex k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem fin_four_cases2 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem coordinate_norm_perm {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    maxCoordValuation w (kleinFourPermute k b) = maxCoordValuation w b := by
  rw [coordinate_action_eq_comp_perm]
  exact sup_comp_equiv (coordinatePerm k) (fun i => w (b i))

theorem derivative_norm_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : normalizedBracketSup D w (kleinFourPermute k b) = normalizedBracketSup D w b := by
  unfold normalizedBracketSup
  rw [coordinate_norm_perm, coordinate_action_eq_comp_perm]
  congr 1
  exact sup_comp_equiv (Equiv.prodCongr (coordinatePerm k) (coordinatePerm k))
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))

theorem generator_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (derivativeBracket D b i j) = w (derivativeBracket D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold derivativeBracket
  ring

theorem c_var_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : normalizedBracketPairMax D w (kleinFourPermute k b) = normalizedBracketPairMax D w b := by
  unfold normalizedBracketPairMax
  rw [coordinate_norm_perm]
  rcases fin_four_cases2 k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (derivativeBracket D b 1 0)) (w (derivativeBracket D b 3 2)) / maxCoordValuation w b ^ 2 = _
    rw [generator_perm D w b 1 0, generator_perm D w b 3 2]
  · show max (w (derivativeBracket D b 2 3)) (w (derivativeBracket D b 0 1)) / maxCoordValuation w b ^ 2 = _
    rw [max_comm]
  · show max (w (derivativeBracket D b 3 2)) (w (derivativeBracket D b 1 0)) / maxCoordValuation w b ^ 2 = _
    rw [generator_perm D w b 3 2, generator_perm D w b 1 0, max_comm]

theorem valuation_pair_perm {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (octicDifference (kleinFourPermute k b)) = w (octicDifference b) := by
  rcases fin_four_cases2 k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem valuation_quadruple_perm {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    normalizedOcticDifference w (kleinFourPermute k b) = normalizedOcticDifference w b := by
  unfold normalizedOcticDifference
  rw [valuation_pair_perm w b heq, coordinate_norm_perm]

def permutedSpecialization {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem permuted_specialization_apply {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedRowDerivativeMinor D a c 0 = permutedSpecialization D a c 1 2 3 := by
  rw [deletedRowDerivativeMinor, Matrix.det_fin_three]; rfl

theorem permuted_specialization_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedRowDerivativeMinor D a c 1 = permutedSpecialization D a c 0 2 3 := by
  rw [deletedRowDerivativeMinor, Matrix.det_fin_three]; rfl

theorem permuted_specialization_involutive {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedRowDerivativeMinor D a c 2 = permutedSpecialization D a c 0 1 3 := by
  rw [deletedRowDerivativeMinor, Matrix.det_fin_three]; rfl

theorem permuted_specialization_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedRowDerivativeMinor D a c 3 = permutedSpecialization D a c 0 1 2 := by
  rw [deletedRowDerivativeMinor, Matrix.det_fin_three]; rfl

theorem permuted_specialization_derivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (scaledDeletedRowMinor D δ (kleinFourPermute k b) j) = w (scaledDeletedRowMinor D δ b (coordinateIndex k j)) := by
  rcases fin_four_cases2 k with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases2 j with rfl | rfl | rfl | rfl <;>
  simp only [coordinateIndex, Matrix.cons_val] <;>
  simp only [scaledDeletedRowMinor, permuted_specialization_apply, permuted_specialization_identity, permuted_specialization_involutive, permuted_specialization_norm] <;>
  simp only [permutedSpecialization, kleinFourPermute, swapPairs3, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem permuted_specialization_generator {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    normalizedCubicMinorSup D w δ (kleinFourPermute k b) = normalizedCubicMinorSup D w δ b := by
  have e : normalizedCubicMinor D w δ (kleinFourPermute k b) = fun j => normalizedCubicMinor D w δ b (coordinateIndex k j) := by
    funext j
    unfold normalizedCubicMinor
    rw [permuted_specialization_derivative, coordinate_norm_perm]
  unfold normalizedCubicMinorSup
  rw [e]
  exact sup_comp_equiv (coordinatePerm k) (normalizedCubicMinor D w δ b)

theorem permuted_specialization_c_var {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : NondegenerateSolution D b) (k : Fin 4) : NondegenerateSolution D (kleinFourPermute k b) := by
  obtain ⟨heq, hNonzero, ⟨hOrderOne11, hNeSub, hNeqSum⟩, hOff⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases fin_four_cases2 k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [coordinate_action_eq_comp_perm]
    exact hNonzero _
  · rcases fin_four_cases2 k with rfl | rfl | rfl | rfl
    · exact ⟨hOrderOne11, hNeSub, hNeqSum⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm hOrderOne11, fun h => hNeSub (by linear_combination heq + h),
        fun h => hNeqSum (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => hOrderOne11 (by linear_combination heq + h), Ne.symm hNeSub,
        fun h => hNeqSum (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => hOrderOne11 (by linear_combination heq - h),
        fun h => hNeSub (by linear_combination heq - h), fun h => hNeqSum (by linear_combination h)⟩
  · rw [coordinate_action_eq_comp_perm]
    exact hOff _ _ fun h => hij ((coordinatePerm k).injective h)

theorem permuted_specialization_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : specializationThreshold D w δ b) (k : Fin 4) :
    specializationThreshold D w δ (kleinFourPermute k b) ∧ maxCoordValuation w (kleinFourPermute k b) = maxCoordValuation w b ∧
      normalizedBracketSup D w (kleinFourPermute k b) = normalizedBracketSup D w b ∧ normalizedBracketPairMax D w (kleinFourPermute k b) = normalizedBracketPairMax D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := coordinate_norm_perm w b k
  have hep := derivative_norm_perm D w b k
  have hN := c_var_perm D w b k
  refine ⟨⟨permuted_specialization_c_var D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, coordinate_action_eq_comp_perm]
    exact hu _
  · rw [valuation_quadruple_perm w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [permuted_specialization_generator, hep]
    exact hjm

theorem admissible_permuted_specialization {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * scaledDeletedRowMinor D δ b 0 = b 0 ^ 7 * scaledDeletedRowMinor D δ b 2 - 4 * E * derivativeBracket D b 1 3 ∧
      -((-b 2 ^ 7) * scaledDeletedRowMinor D δ b 1) = (-b 1 ^ 7) * scaledDeletedRowMinor D δ b 2 + 4 * E * derivativeBracket D b 0 3 ∧
      -((-b 2 ^ 7) * scaledDeletedRowMinor D δ b 3) = b 3 ^ 7 * scaledDeletedRowMinor D δ b 2 - 4 * E * derivativeBracket D b 0 1 := by
  subst hE
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem valuation_permuted_difference {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem permuted_derivative_difference {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : NondegenerateSolution D b) (hem : firstPairMaxRatio w b < 1) :
    w (b 2) = maxCoordValuation w b := by
  have hNormNe12 : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hPairLe7 : max (w (b 0)) (w (b 1)) < maxCoordValuation w b := by
    unfold firstPairMaxRatio at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr hNormNe12)] at hem
  by_contra h2
  have h2' : w (b 2) < maxCoordValuation w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : maxCoordValuation w b = w (b i) := hi
  have h3 : w (b 3) = maxCoordValuation w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : maxCoordValuation w b ≤ _) (not_le.mpr hPairLe7)
    · exact absurd (hi' ▸ le_max_right _ _ : maxCoordValuation w b ≤ _) (not_le.mpr hPairLe7)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < maxCoordValuation w b → w (b j ^ 8) < maxCoordValuation w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < maxCoordValuation w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) hPairLe7)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) hPairLe7)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem permuted_generator_difference {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : NondegenerateSolution D b) (hAdmissible89 : SmallPrimaryBound D w δ b) :
    w (octicDifference b) ≤ w 4 * maxCoordValuation w b ^ 8 := by
  have hp : derivativeBracket D b 0 1 ≠ 0 := hs.bracket_ne_zero 0 1 (by decide)
  have hNormNe12 : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hMNe13 : firstPairMaxRatio w b ≠ 0 := selection_bound_swap_pairs w b (hs.ne 0)
  have hSelectNe : normalizedBracketSup D w b ≠ 0 := specialization_selection_swap_pairs D w b (hs.ne 0) hp
  have hM1 : firstPairMaxRatio w b ≤ 1 := valuation_selection_swap_pairs w b
  have hpos : octicPairingBoundTerm D w b ≤ (w 2 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) hAdmissible89
  have hnb : normalizedOcticDifference w b ≤ w 4 * firstPairMaxRatio w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have hNormNe13 : normalizedOcticDifference w b ≠ 0 := ne_zero_of_lt hc
    unfold octicPairingBoundTerm at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < firstPairMaxRatio w b ^ 4 * normalizedOcticDifference w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hMNe13) hNormNe13)
    rw [div_le_iff₀ hd] at hpos
    have e1 : normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b ^ 2 = normalizedOcticDifference w b * (normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) ^ 2 * (firstPairMaxRatio w b ^ 4 * normalizedOcticDifference w b) =
        (w 4 * firstPairMaxRatio w b ^ 8) * (normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show firstPairMaxRatio w b ^ 8 = firstPairMaxRatio w b ^ 4 * firstPairMaxRatio w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hSelectNe) hNormNe13)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have hUnitRatioLe : normalizedOcticDifference w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold normalizedOcticDifference at hUnitRatioLe
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hNormNe12))] at hUnitRatioLe

theorem valuation_permuted_sum {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m crossTerm7 u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (hWitness : w v ≤ N ^ 7) (hMinorTwoLe : w crossTerm7 ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * crossTerm7)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w crossTerm7 ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' hWitness hMinorTwoLe
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem translation_permuted_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0) (hs : NondegenerateSolution D b)
    (hem : firstPairMaxRatio w b < 1) (hpn : normalizedFirstMinor D w b < firstPairMaxRatio w b * normalizedBracketSup D w b)
    (hmn : normalizedCubicMinor D w δ b 2 ≤ firstPairMaxRatio w b * normalizedBracketSup D w b) (hAdmissible89 : SmallPrimaryBound D w δ b) :
    normalizedCubicMinorSup D w δ b ≤ normalizedBracketSup D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hNormNe12 : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hPos : 0 < maxCoordValuation w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hNormNe12)
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = maxCoordValuation w b := permuted_derivative_difference w b hs hem
  have hbe := permuted_generator_difference w δ b hs hAdmissible89
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * maxCoordValuation w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have hMulLe33 : w 4 * (maxCoordValuation w b ^ 4) ^ 2 = w 4 * maxCoordValuation w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * maxCoordValuation w b ^ 4 :=
    valuation_permuted_difference w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [hMulLe33, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = octicDifference b by
        unfold octicDifference; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * maxCoordValuation w b ^ 4 :=
    valuation_permuted_difference w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [hMulLe33, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = octicDifference b by
        unfold octicDifference; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordValuation w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have hTwoValNe9 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hSquareHalfLe : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordValuation w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr hTwoValNe9)]
    calc _ ≤ (w 2 * maxCoordValuation w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * maxCoordValuation w b ^ 8 * w 2 := by
        rw [show maxCoordValuation w b ^ 8 = (maxCoordValuation w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have hRelBound8 := (hR K F w δ h2 hap).1 b hs.eq
  have hFourELt : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * maxCoordValuation w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le hRelBound8 hSquareHalfLe)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, hPermThree⟩ := admissible_permuted_specialization D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (derivativeBracket D b k l) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold normalizedBracketSup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNormNe12)]; exact this
  have hMinorTwoLe : w (scaledDeletedRowMinor D δ b 2) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (valuation_selection_swap_pairs w b))
    unfold normalizedCubicMinor at this; rwa [div_le_iff₀ hPos] at this
  have hu : w (-b 2 ^ 7) = maxCoordValuation w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have hWitness : ∀ i, w (b i ^ 7) ≤ maxCoordValuation w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have hFirstEq11 : w (scaledDeletedRowMinor D δ b 0) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 3 :=
    valuation_permuted_sum w _ _ _ _ _ _ _ _ hNormNe12 h2 hu (hWitness 0) hMinorTwoLe hFourELt (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (scaledDeletedRowMinor D δ b 1) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 3 :=
    valuation_permuted_sum w _ _ _ _ _ _ _ _ hNormNe12 h2 hu (by rw [Valuation.map_neg]; exact hWitness 1) hMinorTwoLe
      hFourELt (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaledDeletedRowMinor D δ b 1), c1]
                            exact Valuation.map_add w _ _)
  have hThirdEq5 : w (scaledDeletedRowMinor D δ b 3) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 3 :=
    valuation_permuted_sum w _ _ _ _ _ _ _ _ hNormNe12 h2 hu (hWitness 3) hMinorTwoLe hFourELt (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaledDeletedRowMinor D δ b 3), hPermThree]; exact Valuation.map_sub w _ _)
  have hLe : ∀ j, normalizedCubicMinor D w δ b j ≤ normalizedBracketSup D w b := by
    intro j
    have hj : w (scaledDeletedRowMinor D δ b j) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by
      fin_cases j
      · exact hFirstEq11
      · exact f1
      · exact hMinorTwoLe
      · exact hThirdEq5
    unfold normalizedCubicMinor; rw [div_le_iff₀ hPos]; exact hj
  exact Finset.sup_le fun j _ => hLe j

theorem valuation_permuted_product {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem max_mul_right (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem mul_lt_right_of_lt_one {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem le_of_mul_le_mul_left3 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem val_le_max_of_mul_eq_add {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine le_of_mul_le_mul_left3 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem derivative_eq_of_small_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := by
  have e : derivativeBracket D b j i = -derivativeBracket D b i j := by simp only [derivativeBracket]; ring
  rw [e, Valuation.map_neg]

theorem generator_eq_of_small_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (scaledDeletedRowMinor D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (octicDifference a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (derivativeBracket D a 1 3) = P * N ^ 2) :
    max (w (secondChartExpression D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (derivativeBracket D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (secondChartExpression D δ a) * N ^ 14 = w (a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2 +
      derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1 + octicDifference a * a 0 * derivativeBracket D a 1 3)) := by
    rw [secondChartExpression, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2 +
      derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1 + octicDifference a * a 0 * derivativeBracket D a 1 3) =
      derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1) +
        (a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2 + octicDifference a * a 0 * derivativeBracket D a 1 3 ^ 2) := by ring
  have hValEq : w (derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1)) =
      w (derivativeBracket D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have hEPowLe : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have hBound : w (a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (scaledDeletedRowMinor D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right hEPowLe _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have hBound2 : w (octicDifference a * a 0 * derivativeBracket D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (octicDifference a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right hEPowLe _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, valuation_permuted_product w _ _ ((w.map_add _ _).trans (max_le hBound hBound2)),
    hValEq]

theorem translation_small_difference_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0) (hs : NondegenerateSolution D b)
    (hem : firstPairMaxRatio w b < 1) (hpn : normalizedFirstMinor D w b < firstPairMaxRatio w b * normalizedBracketSup D w b)
    (hmn : normalizedCubicMinor D w δ b 2 ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b) (hjm : normalizedCubicMinorSup D w δ b ≤ normalizedBracketSup D w b)
    (hnn : normalizedBracketPairMax D w b ≤ w 2 * firstPairMaxRatio w b ^ 2 * normalizedBracketSup D w b) (hnb : normalizedOcticDifference w b ≤ w 4 * firstPairMaxRatio w b ^ 8)
    (hb2 : w (b 2) = maxCoordValuation w b) (hbThreeNe : w (b 3) = maxCoordValuation w b) (hAdmissible89 : SmallPrimaryBound D w δ b) :
    max (max (maxCoordValuation w b * w (secondChartExpression D δ b)) (maxCoordValuation w b * w (secondChartExpression D δ (kleinFourPermute 1 b))))
        (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) =
      max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hFirstNe5 : b 0 ≠ 0 := hs.ne 0
  have hN : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b hFirstNe5
  have hENe4 : firstPairMaxRatio w b ≠ 0 := selection_bound_swap_pairs w b hFirstNe5
  have hBaseFour : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = firstPairMaxRatio w b * maxCoordValuation w b := by
    rw [firstPairMaxRatio, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) =
      normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := by
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hMaxEq : max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) = normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2 := by
    rw [normalizedBracketPairMax, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hGenValEq : ∀ k, w (scaledDeletedRowMinor D δ b k) = normalizedCubicMinor D w δ b k * maxCoordValuation w b ^ 3 := fun k => by
    rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hUnitBVal : w (octicDifference b) = normalizedOcticDifference w b * maxCoordValuation w b ^ 8 := by
    rw [normalizedOcticDifference, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hGenLeMax : ∀ k, normalizedCubicMinor D w δ b k ≤ normalizedBracketSup D w b := fun k =>
    (Finset.le_sup (f := normalizedCubicMinor D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have hNormPowShift : ∀ x, maxCoordValuation w b * x * maxCoordValuation w b ^ 13 = x * maxCoordValuation w b ^ 14 := fun x => by
    rw [show maxCoordValuation w b ^ 14 = maxCoordValuation w b ^ 13 * maxCoordValuation w b from pow_succ _ _]; ac_rfl
  have hEq : w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2 * maxCoordValuation w b ^ 13 =
      w 2 * w 2 * firstPairMaxRatio w b ^ 2 * normalizedBracketSup D w b ^ 2 * maxCoordValuation w b ^ 13 := by
    rw [hBaseFour, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have weightedSymbol : normalizedBracketPairMax D w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 13 =
      max (w (derivativeBracket D b 0 1) * normalizedBracketSup D w b * maxCoordValuation w b ^ 11) (w (derivativeBracket D b 2 3) * normalizedBracketSup D w b * maxCoordValuation w b ^ 11) := by
    rw [show maxCoordValuation w b ^ 13 = maxCoordValuation w b ^ 2 * maxCoordValuation w b ^ 11 by rw [← pow_add],
      show normalizedBracketPairMax D w b * normalizedBracketSup D w b * (maxCoordValuation w b ^ 2 * maxCoordValuation w b ^ 11) =
        normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2 * normalizedBracketSup D w b * maxCoordValuation w b ^ 11 by ac_rfl,
      ← hMaxEq, max_mul_right, max_mul_right]
  rw [max_mul_right, max_mul_right, max_mul_right, hNormPowShift, hNormPowShift, hEq, weightedSymbol]
  clear hNormPowShift hEq weightedSymbol hAdmissible89 hpn
  generalize maxCoordValuation w b = N at *
  generalize firstPairMaxRatio w b = E at *
  generalize normalizedBracketSup D w b = P at *
  have hE : E ≤ 1 := hem.le
  have hENNe : E * N ≠ 0 := mul_ne_zero hENe4 hN
  have hSupBound8 := derivative_eq_of_small_difference D w b
  have hComboLe8 : ∀ i j, w (derivativeBracket D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have hM2Le : w (scaledDeletedRowMinor D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [hGenValEq]; exact mul_le_mul_left hmn _
  have hGenBound3 : ∀ k, w (scaledDeletedRowMinor D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [hGenValEq]; exact mul_le_mul_left (hGenLeMax k) _
  have hComboZeroOneLe : w (derivativeBracket D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (hMaxEq.le.trans (mul_le_mul_left hnn _))
  have hComboLe7 : w (derivativeBracket D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (hMaxEq.le.trans (mul_le_mul_left hnn _))
  have hbe : w (octicDifference b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [hUnitBVal, ← hBaseFour]; exact mul_le_mul_left hnb _
  have hlt : w (octicDifference b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact mul_lt_right_of_lt_one (mul_lt_one' h2 h2) (pow_ne_zero 8 hENNe)
  have hValEqual : w (b 0) = w (b 1) := by
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with l | l
    · have e : w (octicDifference b) = w (b 1) ^ 8 := by
        rw [octicDifference, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (octicDifference b) = w (b 0) ^ 8 := by
        rw [octicDifference, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have hB0Eq : w (b 0) = E * N := by rw [← hm, ← hValEqual, max_self]
  have hB1Val : w (b 1) = E * N := by rw [← hValEqual, hB0Eq]
  have hSelectNe : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.bracket_ne_zero 0 1 (by decide)))
      (le_antisymm ((hComboLe8 0 1).trans h0.le) zero_le)
  have hLt2 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := mul_lt_right_of_lt_one (mul_lt_one_of_lt_of_le h2 hE) hSelectNe
    simpa only [mul_assoc] using this
  have hDoubleEq2 : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have hLe7 : N * w (derivativeBracket D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right hComboZeroOneLe N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have hLe6 : E * N * w (derivativeBracket D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (derivativeBracket D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (hComboLe7.trans hDoubleEq2) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have hB2Ne : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have hB3Ne : w (b 3) ≠ 0 := by rw [hbThreeNe]; exact hN
  have hB1Ne : w (b 1) ≠ 0 := by rw [hB1Val]; exact hENNe
  have hB0Ne : w (b 0) ≠ 0 := by rw [hB0Eq]; exact hENNe
  have h12 : w (derivativeBracket D b 1 2) ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) :=
    val_le_max_of_mul_eq_add w hB3Ne (q := b 2) (r := b 1) (Y := derivativeBracket D b 1 3) (Z := derivativeBracket D b 3 2)
      (by simp only [derivativeBracket]; ring) (by rw [hb2, hbThreeNe]) (by rw [hB1Val, hbThreeNe, hSupBound8]; exact hLe6)
  have hComboLt5 : w (derivativeBracket D b 0 2) ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (val_le_max_of_mul_eq_add w hB1Ne (q := b 2) (r := b 0) (Y := derivativeBracket D b 0 1)
      (Z := derivativeBracket D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [derivativeBracket]; ring)
      (by rw [hb2, hB1Val]; exact hLe7)
      (by rw [hB0Eq, hB1Val]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have hComboLe6 : w (derivativeBracket D b 0 3) ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (val_le_max_of_mul_eq_add w hB1Ne (q := b 3) (r := b 0) (Y := derivativeBracket D b 0 1)
      (Z := derivativeBracket D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (derivativeBracket D b 1 3))
      (by simp only [derivativeBracket]; ring) (by rw [hbThreeNe, hB1Val]; exact hLe7)
      (by rw [hB0Eq, hB1Val])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have hPairLe7 : w (derivativeBracket D b 0 1) ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (hComboZeroOneLe.trans hDoubleEq2)
  have h23 : w (derivativeBracket D b 2 3) ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (hComboLe7.trans hDoubleEq2)
  have h13 : w (derivativeBracket D b 1 3) ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (derivativeBracket D b i i) = 0 := fun i => by simp [derivativeBracket]
  have hAllEq4 : ∀ i j, w (derivativeBracket D b i j) ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact hPairLe7 | exact h23 | exact h13 | exact hComboLe6 | exact h12 | exact hComboLt5
      | (rw [hSupBound8]; first | exact hPairLe7 | exact h23 | exact h13 | exact hComboLe6 | exact h12 | exact hComboLt5)
      | (rw [hdiag]; exact zero_le)
  have hLe5 : P * N ^ 2 ≤ max (w (derivativeBracket D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => hAllEq4 q.1 q.2
  have hCombo13Val : w (derivativeBracket D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (hComboLe8 1 3) ?_
    rcases le_max_iff.mp hLe5 with h | h
    · exact h
    · exact absurd (hLt2.trans_le h) (lt_irrefl _)
  have hLe12_2 : w (derivativeBracket D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (derivativeBracket D b 0 2)) :=
    val_le_max_of_mul_eq_add w hB0Ne (q := b 2) (r := b 1) (Y := derivativeBracket D b 1 0) (Z := derivativeBracket D b 0 2)
      (by simp only [derivativeBracket]; ring) (by rw [hb2, hB0Eq, hSupBound8]; exact hLe7) (by rw [hB1Val, hB0Eq])
  have hLe13_2 : w (derivativeBracket D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (derivativeBracket D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    val_le_max_of_mul_eq_add w hB2Ne (q := b 3) (r := b 1) (Y := derivativeBracket D b 1 2) (Z := derivativeBracket D b 2 3)
      (by simp only [derivativeBracket]; ring) (by rw [hbThreeNe, hb2]; exact mul_le_mul_right hLe12_2 _)
      (by rw [hB1Val, hb2]; exact hLe6)
  have hCombo02Val : w (derivativeBracket D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (hComboLe8 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (derivativeBracket D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← hCombo13Val]
      exact hLe13_2.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (hLt2.trans_le h) (lt_irrefl _)
  have hmid : derivativeBracket D b 1 3 * scaledDeletedRowMinor D δ b 3 = derivativeBracket D b 1 0 * scaledDeletedRowMinor D δ b 0 + derivativeBracket D b 1 2 * scaledDeletedRowMinor D δ b 2 := by
    simp only [derivativeBracket, scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have hM3Le : w (scaledDeletedRowMinor D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (derivativeBracket D b 1 0) * w (scaledDeletedRowMinor D δ b 0) ≤ w (derivativeBracket D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [hSupBound8, hCombo13Val]
      calc w (derivativeBracket D b 0 1) * w (scaledDeletedRowMinor D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' hComboZeroOneLe (hGenBound3 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (derivativeBracket D b 1 2) * w (scaledDeletedRowMinor D δ b 2) ≤ w (derivativeBracket D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [hCombo13Val]; exact mul_le_mul' (hComboLe8 1 2) hM2Le
    have := val_le_max_of_mul_eq_add w (by rw [hCombo13Val]; exact hSelectNe) hmid hq hr
    rwa [max_self] at this
  have hkmi : scaledDeletedRowMinor D δ (kleinFourPermute 1 b) 2 = -scaledDeletedRowMinor D δ b 3 := by
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have hUnitBPermute : octicDifference (kleinFourPermute 1 b) = -octicDifference b := by
    simp only [octicDifference]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have hPermCombo13 : derivativeBracket D (kleinFourPermute 1 b) 1 3 = derivativeBracket D b 0 2 := by simp only [derivativeBracket]; rfl
  have hPermCombo01 : derivativeBracket D (kleinFourPermute 1 b) 0 1 = derivativeBracket D b 1 0 := by simp only [derivativeBracket]; rfl
  have hA := generator_eq_of_small_difference D w δ b hN hE hb2 hbThreeNe hB0Eq.le hM2Le hbe hCombo13Val
  have hB := generator_eq_of_small_difference D w δ (kleinFourPermute 1 b) hN hE (hbThreeNe : w (kleinFourPermute 1 b 2) = N)
    (hb2 : w (kleinFourPermute 1 b 3) = N) (hB1Val.le : w (kleinFourPermute 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact hM3Le) (by rw [hUnitBPermute, Valuation.map_neg]; exact hbe)
    (by rw [hPermCombo13]; exact hCombo02Val)
  rw [hPermCombo01, hSupBound8] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hMulLe33 := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at hMulLe33
    have hEightNeZero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hEightNeZero
    linear_combination hMulLe33
  have hEightIdent : b 2 ^ 8 * b 0 * b 1 * derivativeBracket D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * b 2 * derivativeBracket D b 1 3 := by
    simp only [octicDifference, derivativeBracket]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (derivativeBracket D b 2 3) ≤ max (w (derivativeBracket D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, hB0Eq, hB1Val]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) hENNe) hENNe
    refine val_le_max_of_mul_eq_add w hpz hEightIdent ?_ ?_
    · simp only [map_mul, map_pow]
      rw [hB0Eq, hB1Val, hb2, hbThreeNe]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [hB0Eq, hb2, hB1Val, hCombo13Val]
      calc w (octicDifference b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have hDataZ : w (derivativeBracket D b 2 3) * P * N ^ 11 ≤
      max (w (derivativeBracket D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [max_mul_right, max_mul_right]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) hDataZ) (le_max_right _ _)

theorem valuation_lt_of_scaled_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem valuation_le_of_scaled_le {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have hTwoMulLt2 : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w hTwoMulLt2
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem power_bound_of_scaled_le {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem cancel_left_of_mul_le {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem valuation_power_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hFirstNe5 : b 0 ≠ 0) (h : firstPairMaxRatio w b < 1) : w (b 0) < maxCoordValuation w b ∧ w (b 1) < maxCoordValuation w b := by
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b hFirstNe5
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : firstPairMaxRatio w b = 1 := by
      unfold firstPairMaxRatio; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : firstPairMaxRatio w b = 1 := by
      unfold firstPairMaxRatio; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem translation_power_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D b)
    (hpn : normalizedFirstMinor D w b < firstPairMaxRatio w b * normalizedBracketSup D w b) (hmn : normalizedCubicMinor D w δ b 2 ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b)
    (hnb : normalizedOcticDifference w b ≤ w 4 * firstPairMaxRatio w b ^ 8) (hb2 : w (b 2) = maxCoordValuation w b) (hbThreeNe : w (b 3) = maxCoordValuation w b) :
    w (scaledDeletedRowMinor D δ b 3) ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < maxCoordValuation w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hRatioEq22 := valuation_selection_swap_pairs w b
  have hTwoValNe10 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (octicDifference b) ≤ w 4 * maxCoordValuation w b ^ 8 := by
    have h := hnb
    unfold normalizedOcticDifference at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' hRatioEq22 8)
  have hComboLe8 : w (derivativeBracket D b 0 1) ≤ firstPairMaxRatio w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := by
    have h := hpn.le
    unfold normalizedFirstMinor at h
    exact (div_le_iff₀ (hp 2)).mp h
  have hMinorTwoLe : w (scaledDeletedRowMinor D δ b 2) ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by
    have h := hmn
    unfold normalizedCubicMinor at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have hEightIdent : b 2 ^ 7 * scaledDeletedRowMinor D δ b 3 = b 3 ^ 7 * scaledDeletedRowMinor D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        derivativeBracket D b 0 1 := by
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ maxCoordValuation w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hPowEq2 : w 4 * maxCoordValuation w b ^ 8 = w 4 * (maxCoordValuation w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * maxCoordValuation w b ^ 4 := by
    refine valuation_le_of_scaled_le w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = octicDifference b := by
      unfold octicDifference; ring
    rw [e, ← hPowEq2]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordValuation w b ^ 4 := by
    refine valuation_le_of_scaled_le w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -octicDifference b := by
      unfold octicDifference; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← hPowEq2]; exact hbe
  have hSumLe2 : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordValuation w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact valuation_lt_of_scaled_lt w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordValuation w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr hTwoValNe10)]
    calc _ ≤ (w 2 * maxCoordValuation w b ^ 4) ^ 2 := pow_le_pow_left' hSumLe2 2
      _ = w 2 * maxCoordValuation w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hRhoLe : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * maxCoordValuation w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have hB2PowVal : w (b 2 ^ 7) = maxCoordValuation w b ^ 7 := by rw [map_pow, hb2]
  apply cancel_left_of_mul_le (pow_ne_zero 7 hA)
  rw [← hB2PowVal, ← map_mul, hEightIdent]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hbThreeNe, hB2PowVal]
    exact mul_le_mul' le_rfl hMinorTwoLe
  · rw [map_mul, hB2PowVal]
    calc _ ≤ w 2 * maxCoordValuation w b ^ 8 * (firstPairMaxRatio w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 2) := mul_le_mul' hRhoLe hComboLe8
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem translation_permutation_comparison (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hOrderZero32 : ∀ g, secondaryOrder (w g) = 0) (hs : NondegenerateSolution D b)
    (hem : firstPairMaxRatio w b < 1) (hpn : normalizedFirstMinor D w b < firstPairMaxRatio w b * normalizedBracketSup D w b)
    (hmn : normalizedCubicMinor D w δ b 2 ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b) (hjm : normalizedCubicMinorSup D w δ b ≤ normalizedBracketSup D w b)
    (hnn : normalizedBracketPairMax D w b ≤ w 2 * firstPairMaxRatio w b ^ 2 * normalizedBracketSup D w b) (hnb : normalizedOcticDifference w b ≤ w 4 * firstPairMaxRatio w b ^ 8)
    (hb2 : w (b 2) = maxCoordValuation w b) (hbThreeNe : w (b 3) = maxCoordValuation w b) (hAdmissible89 : SmallPrimaryBound D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (kleinFourPermute k b (Fin.castSucc c)) = maxCoordValuation w b) :
    maxCoordValuation w b * w (specializationScale D δ (kleinFourPermute k b) c) ≤
      max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) := by
  have hA : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < maxCoordValuation w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hAux2 := translation_power_bound hR D w δ b h2 hap hs hpn hmn hnb hb2 hbThreeNe
  have hMinorTwoLe : w (scaledDeletedRowMinor D δ b 2) ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 3 := by
    have h := hmn
    unfold normalizedCubicMinor at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (derivativeBracket D b i j) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold normalizedBracketSup
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have hLe01 : w (derivativeBracket D b 0 1) ≤ normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2 := by
    unfold normalizedBracketPairMax
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have hCombo10Bound : w (derivativeBracket D b 1 0) ≤ normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2 := by
    have e : derivativeBracket D b 1 0 = -derivativeBracket D b 0 1 := by unfold derivativeBracket; ring
    rw [e, Valuation.map_neg]; exact hLe01
  have hSmall : ∀ x : F, w x ≤ w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 3 →
      w (x ^ 2) ≤ max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) * maxCoordValuation w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * firstPairMaxRatio w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2 * maxCoordValuation w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have hCrossLe2 : ∀ u v p q : F, w u ≤ maxCoordValuation w b → w v ≤ maxCoordValuation w b → w p ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 2 →
      w q ≤ normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2 → w (u * v * p * q) ≤
        max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) * maxCoordValuation w b ^ 6 := by
    intro u v p q hu hWitness hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ maxCoordValuation w b * maxCoordValuation w b * (normalizedBracketSup D w b * maxCoordValuation w b ^ 2) * (normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu hWitness) hp') hq
      _ = normalizedBracketPairMax D w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hBound6 : ∀ s u p : F, w s ≤ maxCoordValuation w b ^ 8 → w u ≤ maxCoordValuation w b → w p ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 2 →
      w (s * u * p) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ maxCoordValuation w b ^ 8 * maxCoordValuation w b * (normalizedBracketSup D w b * maxCoordValuation w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hPow8Le : ∀ i, w (b i ^ 8) ≤ maxCoordValuation w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have hDiffLe : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ maxCoordValuation w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (hPow8Le i) (hPow8Le j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = maxCoordValuation w b → w (x ^ 2) ≤
      max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) * maxCoordValuation w b ^ 6 →
      w q ≤ normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2 → w t ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) * maxCoordValuation w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine valuation_lt_of_scaled_lt w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ maxCoordValuation w b ^ 7 * (max (normalizedBracketPairMax D w b * normalizedBracketSup D w b) (w 4 * (firstPairMaxRatio w b * normalizedBracketSup D w b) ^ 2) *
            maxCoordValuation w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ normalizedBracketPairMax D w b * maxCoordValuation w b ^ 2 * (normalizedBracketSup D w b * maxCoordValuation w b ^ 11) := mul_le_mul' hq ht
        _ = normalizedBracketPairMax D w b * normalizedBracketSup D w b * maxCoordValuation w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨hZeroLt, l1⟩ := valuation_power_bound w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : specializationScale D δ (kleinFourPermute 2 b) 0 =
        (scaledDeletedRowMinor D δ b 2 ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) / b 2 ^ 7 := by
      simp only [specializationScale, kleinFourPermute, swapPairs3, firstChartExpression, scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact power_bound_of_scaled_le 6 hA (valuation_lt_of_scaled_lt w (hSmall _ hMinorTwoLe)
      (hCrossLe2 _ _ _ _ (hle 3) (hle 0) (hpe 3 1) hLe01))
  · have e : specializationScale D δ (kleinFourPermute 2 b) 1 =
        (b 2 ^ 7 * scaledDeletedRowMinor D δ b 3 ^ 2 + derivativeBracket D b 0 1 * (b 3 ^ 8 * b 1 * derivativeBracket D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * derivativeBracket D b 0 1)) / b 3 ^ 14 := by
      simp only [specializationScale, kleinFourPermute, swapPairs3, secondChartExpression, octicDifference, scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hbThreeNe]
    exact power_bound_of_scaled_le 13 hA (hB _ _ _ 2 hb2 (hSmall _ hAux2) hLe01
      (valuation_lt_of_scaled_lt w (hBound6 _ _ _ (hPow8Le 3) (hle 1) (hpe 2 0))
        (hBound6 _ _ _ (hDiffLe 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [kleinFourPermute, swapPairs3] at h
    exact absurd h (ne_of_lt hZeroLt)
  · have e : specializationScale D δ (kleinFourPermute 3 b) 0 =
        (scaledDeletedRowMinor D δ b 3 ^ 2 + b 2 * b 1 * derivativeBracket D b 2 0 * derivativeBracket D b 1 0) / b 3 ^ 7 := by
      simp only [specializationScale, kleinFourPermute, firstChartExpression, scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hbThreeNe]
    exact power_bound_of_scaled_le 6 hA (valuation_lt_of_scaled_lt w (hSmall _ hAux2)
      (hCrossLe2 _ _ _ _ (hle 2) (hle 1) (hpe 2 0) hCombo10Bound))
  · have e : specializationScale D δ (kleinFourPermute 3 b) 1 =
        (b 3 ^ 7 * scaledDeletedRowMinor D δ b 2 ^ 2 + derivativeBracket D b 1 0 * (b 2 ^ 8 * b 0 * derivativeBracket D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * derivativeBracket D b 1 0)) / b 2 ^ 14 := by
      simp only [specializationScale, kleinFourPermute, secondChartExpression, octicDifference, scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact power_bound_of_scaled_le 13 hA (hB _ _ _ 3 hbThreeNe (hSmall _ hMinorTwoLe) hCombo10Bound
      (valuation_lt_of_scaled_lt w (hBound6 _ _ _ (hPow8Le 2) (hle 0) (hpe 3 1))
        (hBound6 _ _ _ (hDiffLe 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [kleinFourPermute] at h
    exact absurd h (ne_of_lt l1)

def swapAdjacentPairsPerm : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def reverseFourPerm : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem valuation_norm_reverse_four {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : maxCoordValuation w (kleinFourPermute k b) = maxCoordValuation w b := by
  fin_cases k
  · rfl
  · show maxCoordValuation w (kleinFourPermute 1 b) = maxCoordValuation w b
    have e : kleinFourPermute 1 b = fun i => b (swapAdjacentPairsPerm i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact sup_comp_equiv swapAdjacentPairsPerm (fun i => w (b i))
  · show maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b
    exact valuation_sup_swap_pairs w b
  · show maxCoordValuation w (kleinFourPermute 3 b) = maxCoordValuation w b
    have e : kleinFourPermute 3 b = fun i => b (reverseFourPerm i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact sup_comp_equiv reverseFourPerm (fun i => w (b i))

theorem specialization_swap_adjacent_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : specializationScale D δ b 0 = firstChartExpression D δ b :=
  rfl

theorem specialization_reverse_four {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    specializationScale D δ b 1 = secondChartExpression D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem specialization_pair_permutations {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : specializationScale D δ b 2 = secondChartExpression D δ b :=
  rfl

theorem fin_three_cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem pow_eight_lt_pow_eight {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem specialization_eighth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = maxCoordValuation w b ∧
      chartBound5 D w δ b = maxCoordValuation w b * w (specializationScale D δ b c) := by
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = maxCoordValuation w b
  · exact ⟨0, h0, by rw [chartBound5, if_pos h0]; rfl⟩
  by_cases h2 : w (b 2) = maxCoordValuation w b
  · exact ⟨2, h2, by rw [chartBound5, if_neg h0, if_pos h2]; rfl⟩
  refine ⟨1, ?_, by rw [chartBound5, if_neg h0, if_neg h2]; rfl⟩
  show w (b 1) = maxCoordValuation w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have hZeroLt := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have hDimLe19 := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = maxCoordValuation w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < maxCoordValuation w b → w (b j ^ 8) < maxCoordValuation w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_eight_lt_pow_eight hj
  have : w (b 3 ^ 8) < maxCoordValuation w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 hDimLe19))) (hlt 0 hZeroLt))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem specialization_perm_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = maxCoordValuation (S.w d) b) : S.projectedUnitValuation (b i) = maxCoordValuation S.projectedUnitValuation b := by
  have hA : secondaryOrder (maxCoordValuation S.projectedUnitValuation b) = 0 := valuation_order_sup_eq_zero _ fun j _ => S.real2 _
  have n1 : S.projectedUnitValuation (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have hNormNe11 : maxCoordValuation S.projectedUnitValuation b ≠ 0 := selection_norm_swap_pairs S.projectedUnitValuation b (hb 0)
  refine eq_of_dim_eq_of_valuation_order_eq3 n1 hNormNe11 ?_ (by rw [S.real2, hA])
  rw [← S.size d, h]; exact (packed_coordinate_norm (packed_valuation_of_extension S d) b).2

theorem valuation_eighth_power_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hFirstNe5 : b 0 ≠ 0) (h : firstPairMaxRatio w b < 1) : w (b 0) < maxCoordValuation w b ∧ w (b 1) < maxCoordValuation w b := by
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : maxCoordValuation w b ≠ 0 := selection_norm_swap_pairs w b hFirstNe5
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : firstPairMaxRatio w b = 1 := by
      unfold firstPairMaxRatio; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : firstPairMaxRatio w b = 1 := by
      unfold firstPairMaxRatio; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem dim_comparison_of_order_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : secondaryOrder x = 0) (hyAux15 : secondaryOrder y = 0)
    (h : size2 x ≤ size2 y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (lt_of_dim_lt2 hy h).le
  · exact (eq_of_dim_eq_of_valuation_order_eq3 hx hy h (h0x.trans hyAux15.symm)).le

theorem max_eq_of_max_eq_of_le {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem sup_max_eq_of_pointwise_max_eq (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem fin_four_max_eq_of_nested_max_eq (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem translation_sup_comparison (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (hMatched16 : NondegenerateSolution D b) (hX : secondaryOrder X = 0) (hRatioNe22 : X ≠ 0)
    (hPrimaryLe2 : primaryBoundSquared D (S.w d) (S.δ d) b ≤ X ^ 2) (hZetaNe4 : primaryBoundSquared D (S.w d) (S.δ d) b ≠ 0)
    (hDimEq24 : size2 (primaryBoundSquared D (S.w d) (S.δ d) b) =
      size2 ((S.w d 2 * (firstPairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) b) ^ 2) ^ 2))
    (hCases : (firstPairMaxRatio S.projectedUnitValuation b = 1 ∧ IsAdmissibleBlock D S.projectedUnitValuation (S.δ d) b) ∨
      (firstPairMaxRatio S.projectedUnitValuation b < 1 ∧ normalizedFirstMinor D S.projectedUnitValuation b < firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b ∧
        normalizedCubicMinor D S.projectedUnitValuation (S.δ d) b 2 ≤ firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b)) :
    size2 (max (chartBoundSup D (S.w d) (S.δ d) b) (S.projectedUnitValuation 2 * X)) =
      size2 (max (normalizedBracketPairMax D (S.w d) b * normalizedBracketSup D (S.w d) b) (S.projectedUnitValuation 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hFirst2, hSecond⟩ := specialization_threshold_dim S d b hMatched16 hDimEq24
  have hFermat : ∀ k : Fin 4,
      kleinFourPermute k b 0 ^ 8 + kleinFourPermute k b 3 ^ 8 = kleinFourPermute k b 1 ^ 8 + kleinFourPermute k b 2 ^ 8 := by
    intro k; have e := hMatched16.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have hNe2 : ∀ k j, kleinFourPermute k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact hMatched16.ne 0 | exact hMatched16.ne 1 | exact hMatched16.ne 2 | exact hMatched16.ne 3
  choose c hcSpec hcf using fun k => specialization_eighth_power_bound D (S.w d) (S.δ d) (kleinFourPermute k b) (hFermat k)
  have hMaxAttained : ∀ k, S.projectedUnitValuation (kleinFourPermute k b (Fin.castSucc (c k))) = maxCoordValuation S.projectedUnitValuation (kleinFourPermute k b) := fun k =>
    specialization_perm_comparison S d (kleinFourPermute k b) _ (hNe2 k) (hcSpec k)
  have sV : SameZeroAndDim (chartBoundSup D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      maxCoordValuation S.projectedUnitValuation (kleinFourPermute k b) * S.projectedUnitValuation (specializationScale D (S.δ d) (kleinFourPermute k b) (c k))) := by
    unfold chartBoundSup
    refine SameZeroAndDim.finset_sup4 _ fun k _ => ?_
    rw [hcf k]
    exact (packed_coordinate_norm (packed_valuation_of_extension S d) _).mul (packed_valuation_of_extension S d _)
  have hp : derivativeBracket D b 0 1 ≠ 0 := hMatched16.bracket_ne_zero 0 1 (by decide)
  have hTwoValNeZero : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hBaseSelect := selection_bound_swap_pairs S.projectedUnitValuation b (hMatched16.ne 0)
  have hSelectNe2 := specialization_selection_swap_pairs D S.projectedUnitValuation b (hMatched16.ne 0) hp
  obtain ⟨stageValue, hLinearRelation4⟩ : ∃ stageValue, stageValue = S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 := ⟨_, rfl⟩
  have hRNe3 : stageValue ≠ 0 := hLinearRelation4 ▸ mul_ne_zero hTwoValNeZero (pow_ne_zero _ (mul_ne_zero hBaseSelect hSelectNe2))
  have hA : secondaryOrder (maxCoordValuation S.projectedUnitValuation b) = 0 := valuation_order_sup_eq_zero _ fun i _ => S.real2 _
  have hMaxOrderZero : secondaryOrder (normalizedBracketSup D S.projectedUnitValuation b) = 0 :=
    valuation_order_div_eq_zero (valuation_order_sup_eq_zero _ fun i _ => S.real2 _) (valuation_order_pow_eq_zero hA 2)
  have hOrderZero3 : secondaryOrder (firstPairMaxRatio S.projectedUnitValuation b) = 0 := valuation_order_div_eq_zero (valuation_order_max_eq_zero (S.real2 _) (S.real2 _)) hA
  have hROrderZero : secondaryOrder stageValue = 0 := hLinearRelation4 ▸ valuation_order_mul_eq_zero (S.real2 _)
    (valuation_order_pow_eq_zero (valuation_order_mul_eq_zero hOrderZero3 hMaxOrderZero) 2)
  have hStages2 : SameZeroAndDim (S.w d 2 * (firstPairMaxRatio (S.w d) b * normalizedBracketSup D (S.w d) b) ^ 2) stageValue := by
    rw [hLinearRelation4, valuation_dim_eq_of_specialization S d]
    exact (SameZeroAndDim.refl2 _).mul (((packed_quadratic_norm (packed_valuation_of_extension S d) b).mul (packed_derivative_norm D (packed_valuation_of_extension S d) b)).pow 2)
  have l1 : size2 (stageValue ^ 2) ≤ size2 (X ^ 2) := by
    rw [← (hStages2.pow 2).2, ← hDimEq24]; exact dim_le_of_le3 hZetaNe4 hPrimaryLe2
  have hDimLe19 : size2 stageValue ≤ size2 X := by
    rw [sq, sq, dim_mul22 hRNe3 hRNe3, dim_mul22 hRatioNe22 hRatioNe22] at l1; linarith
  have hLe4 : stageValue ≤ X := dim_comparison_of_order_zero hRNe3 hRatioNe22 hROrderZero hX hDimLe19
  have hBound4 : S.projectedUnitValuation 4 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 ≤ S.projectedUnitValuation 2 * X := by
    have hFourMul3 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
    rw [hFourMul3, mul_assoc, ← hLinearRelation4]
    exact mul_le_mul' le_rfl hLe4
  have hV : max (Finset.univ.sup fun k =>
      maxCoordValuation S.projectedUnitValuation (kleinFourPermute k b) * S.projectedUnitValuation (specializationScale D (S.δ d) (kleinFourPermute k b) (c k)))
        (S.projectedUnitValuation 4 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) =
      max (normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) (S.projectedUnitValuation 4 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) := by
    rcases hCases with ⟨hRatioEq22, hCase⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := hCase
      rw [IsAdmissibleBlock, if_neg (by rw [hRatioEq22]; exact lt_irrefl 1)] at hr
      obtain ⟨hEm2, hnb, hnn, -⟩ := hr
      obtain ⟨hSpecMax, hSpecLe, -, hunit⟩ := specialization_max_comparison D S.projectedUnitValuation (S.δ d) b hMatched16 hSecond
      have hu := hunit hRatioEq22 hEm2 hnb
      rw [hRatioEq22, one_pow, mul_one] at hSpecMax hSpecLe
      have hD := translation_specialization_bound hR D S.projectedUnitValuation (S.δ d) b S.small hFirst2 S.real2 hMatched16 (hu 2) (hu 3) hSecond
      rw [hRatioEq22, mul_one] at hD
      have hE := translation_difference_estimate hR D S.projectedUnitValuation (S.δ d) b S.small hFirst2 S.real2 hMatched16 hu hSecond
      have hF := specialization_difference_estimate D S.projectedUnitValuation (S.δ d) b hMatched16 hu hnn
      have hm : max (normalizedCubicMinor D S.projectedUnitValuation (S.δ d) b 0) (normalizedCubicMinor D S.projectedUnitValuation (S.δ d) b 2) ≤
          S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation b := max_le hE hD
      have hjm : normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) b ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation b := by
        unfold normalizedCubicMinorSup
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : specializationThreshold D S.projectedUnitValuation (S.δ d) b := ⟨hMatched16, hu, hSpecLe, hSpecMax, hjm⟩
      rw [hRatioEq22, one_mul]
      refine sup_max_eq_of_pointwise_max_eq _ fun k => ?_
      obtain ⟨hg', -, hNb, hnn'⟩ := permuted_specialization_bound D S.projectedUnitValuation (S.δ d) b hg k
      have hG := generator_max_mul_bound D S.projectedUnitValuation (S.δ d) (kleinFourPermute k b) S.small hg'
      have hH := specialization_normalized_max_bound D S.projectedUnitValuation (S.δ d) (kleinFourPermute k b) S.small hg'
      rw [hNb, hnn'] at hG hH
      rcases fin_three_cases (c k) with h | h | h <;> rw [h]
      · rw [specialization_swap_adjacent_pairs]; exact hG
      · rw [specialization_reverse_four]; exact hH.2
      · rw [specialization_pair_permutations]; exact hH.1
    ·
      obtain ⟨hSpecMax, hSpecLe, h23, -⟩ := specialization_max_comparison D S.projectedUnitValuation (S.δ d) b hMatched16 hSecond
      obtain ⟨hb2, hbThreeNe⟩ := h23 hem
      have hBaseIndicatorRes := translation_specialization_bound hR D S.projectedUnitValuation (S.δ d) b S.small hFirst2 S.real2 hMatched16 hb2 hbThreeNe hSecond
      have hjm := translation_permuted_bound hR D S.projectedUnitValuation (S.δ d) b S.small hFirst2 S.real2 hMatched16 hem hpn hmn hSecond
      have hK := translation_small_difference_bound hR D S.projectedUnitValuation (S.δ d) b S.small hFirst2 S.real2 hMatched16 hem hpn hBaseIndicatorRes hjm
        hSpecMax hSpecLe hb2 hbThreeNe hSecond
      obtain ⟨hZeroLt, l1⟩ := valuation_eighth_power_bound S.projectedUnitValuation b (hMatched16.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := hMaxAttained 0
        rcases fin_three_cases (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt hZeroLt)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := hMaxAttained 1
        rw [valuation_norm_reverse_four] at v
        rcases fin_three_cases (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt hZeroLt)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          maxCoordValuation S.projectedUnitValuation (kleinFourPermute k b) * S.projectedUnitValuation (specializationScale D (S.δ d) (kleinFourPermute k b) (c k)) ≤
            max (normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) (S.projectedUnitValuation 4 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2) := by
        intro k hk
        have v := hMaxAttained k
        rw [valuation_norm_reverse_four] at v ⊢
        exact translation_permutation_comparison hR D S.projectedUnitValuation (S.δ d) b S.small hFirst2 S.real2 hMatched16 hem hpn hBaseIndicatorRes hjm hSpecMax
          hSpecLe hb2 hbThreeNe hSecond k hk (c k) v
      refine fin_four_max_eq_of_nested_max_eq _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (maxCoordValuation S.projectedUnitValuation (kleinFourPermute 0 b) * S.projectedUnitValuation (specializationScale D (S.δ d) (kleinFourPermute 0 b) (c 0)))
        (maxCoordValuation S.projectedUnitValuation (kleinFourPermute 1 b) * S.projectedUnitValuation (specializationScale D (S.δ d) (kleinFourPermute 1 b) (c 1)))) _ = _
      rw [hc0, hc1, specialization_pair_permutations, specialization_pair_permutations, valuation_norm_reverse_four,
        valuation_norm_reverse_four]
      exact hK
  rw [dim_max_eq_of_packed sV,
    dim_max_eq_of_packed ((packed_normalized_derivative D (packed_valuation_of_extension S d) b).mul (packed_derivative_norm D (packed_valuation_of_extension S d) b)),
    max_eq_of_max_eq_of_le hV hBound4]

theorem specialization_dimension_bound : SpecializationDimensionBound := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ hDimEq24
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDirTwoLt : S.w d 2 < 1 := by rw [valuation_dim_eq_of_specialization S d]; exact S.small
  have hDirChoice2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hDirTwoLt (S.ap d) hζ hs
  have hSelectNe := hT K F D S a z X hz hs
  have hx := ((hDirChoice2 q).2 hd).1
  refine translation_sup_comparison hR S d _ X (hDirChoice2 q).1 hB.2.1 hB.1 ?_ ?_ hDimEq24
    (specialization_bound_of_choice hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (hSelectNe.2 d).1

end SpecializationScaleDimension


theorem frame_reduction_from_specialization (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hNotIff : ¬ ((∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ∧
        SmallPrimaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) ↔
      (∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ∧
        SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)))) :
    size2 (max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) := by
  exact frame_reduction_of_dimension_bound SpecializationScaleDimension.specialization_dimension_bound hR hC hT S a z X hz hs hB d h0 hNotIff

def selectionIndex3 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def selectionFactor {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem selection_eq_factor_mul_coordinate {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : selectedColumn a ζ q j = selectionFactor ζ q j * a (selectionIndex3 q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [selectedColumn, swapPairsIf, reorderCoordinates, swapPairs3, selectionFactor, selectionIndex3]

theorem selection_index_surjective : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, selectionIndex3 q j = i := by
  decide

theorem valuation_selection_factor {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem valuation_selection_coordinate2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (selectedColumn a ζ q j) = w (a (selectionIndex3 q j)) := by
  have hc : w (selectionFactor ζ q j) = 1 := by
    unfold selectionFactor; split_ifs
    · exact valuation_selection_factor w hζ
    · exact w.map_one
  rw [selection_eq_factor_mul_coordinate, w.map_mul, hc, one_mul]

theorem valuation_selection_norm {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : maxCoordValuation w (selectedColumn a ζ q) = maxCoordValuation w a := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [valuation_selection_coordinate2 w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := selection_index_surjective q i
    rw [← valuation_selection_coordinate2 w a hζ]
    exact Finset.le_sup (f := fun j => w (selectedColumn a ζ q j)) (Finset.mem_univ j)

theorem selection_derivative_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    derivativeBracket D (selectedColumn a ζ q) i j =
      selectionFactor ζ q i * selectionFactor ζ q j * derivativeBracket D a (selectionIndex3 q i) (selectionIndex3 q j) := by
  have hc : ∀ k, D (selectionFactor ζ q k) = 0 := by
    intro k; unfold selectionFactor; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [derivativeBracket, selection_eq_factor_mul_coordinate, D.leibniz, hc, smul_eq_mul]
  ring

theorem selection_generator_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a ζ q) = normalizedBracketSup D w a := by
  have h1 : ∀ k, w (selectionFactor ζ q k) = 1 := by
    intro k; unfold selectionFactor; split_ifs
    · exact valuation_selection_factor w hζ
    · exact w.map_one
  have hWitness : ∀ i j, w (derivativeBracket D (selectedColumn a ζ q) i j) =
      w (derivativeBracket D a (selectionIndex3 q i) (selectionIndex3 q j)) := by
    intro i j
    rw [selection_derivative_norm D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold normalizedBracketSup
  rw [valuation_selection_norm w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [hWitness]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (derivativeBracket D a p.1 p.2))
      (Finset.mem_univ (selectionIndex3 q p.1, selectionIndex3 q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := selection_index_surjective q p.1
    obtain ⟨j, hj⟩ := selection_index_surjective q p.2
    have : w (derivativeBracket D a p.1 p.2) = w (derivativeBracket D (selectedColumn a ζ q) i j) := by rw [hWitness, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (derivativeBracket D (selectedColumn a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem selection_coordinate_identity_of_ne {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : selectedColumn a ζ q j ≠ 0 := by
  rw [selection_eq_factor_mul_coordinate]
  refine mul_ne_zero ?_ (ha _)
  unfold selectionFactor; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem valuation_selection_difference {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < maxCoordValuation w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem valuation_selection_sum {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : firstPairMaxRatio w b ≤ 1 := by
  unfold firstPairMaxRatio
  rw [div_le_one₀ (valuation_selection_difference w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem valuation_selection_product {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : firstPairMaxRatio w b ≠ 0 := by
  unfold firstPairMaxRatio
  refine div_ne_zero ?_ (valuation_selection_difference w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem selection_specialization_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : NondegenerateSolution D a) : normalizedBracketSup D w a ≠ 0 := by
  unfold normalizedBracketSup
  refine div_ne_zero ?_ (pow_ne_zero 2 (valuation_selection_difference w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.bracket_ne_zero 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem valuation_opposite_selection {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = maxCoordValuation w b)
    (hl : w (b 0) < maxCoordValuation w b ∨ w (b 1) < maxCoordValuation w b) : normalizedOcticDifference w b = 1 := by
  have hn := (valuation_selection_difference w b hb).ne'
  unfold normalizedOcticDifference octicDifference
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = maxCoordValuation w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = maxCoordValuation w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem opposite_selection_identity {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : swapPairs3 (selectedColumn a ζ (i, !s)) = selectedColumn a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [selectedColumn, swapPairsIf, swapPairs3]

theorem distinct_nonopposite_selection_cases : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      selectionIndex3 q j = selectionIndex3 c j' := by
  decide

theorem dim_one8 : size2 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, dim_coe5]; rfl

theorem selection_dimension_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : NondegenerateSolution D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ c) < 1)
    (hq : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q)) : q = c := by
  have hcd : firstPairMaxRatio (S.w d) (selectedColumn a ζ c) < 1 := generator_coordinate_bound S d _ hc
  by_cases h : firstPairMaxRatio (S.w d) (selectedColumn a ζ q) < 1
  · exact derivative_pair_bound (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold IsAdmissibleBlock at hq
  rw [if_neg h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, opposite_selection_identity] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := distinct_nonopposite_selection_cases q c e' e
  have hFirstNe5 : selectedColumn a ζ q 0 ≠ 0 := selection_coordinate_identity_of_ne a hζ hs.ne q 0
  have hc0 : selectedColumn a ζ c 0 ≠ 0 := selection_coordinate_identity_of_ne a hζ hs.ne c 0
  have hRatioEq22 : firstPairMaxRatio (S.w d) (selectedColumn a ζ q) = 1 :=
    le_antisymm (valuation_selection_sum _ _ hFirstNe5) (not_lt.mp h)
  have hnd := (valuation_selection_difference (S.w d) _ hFirstNe5).ne'
  have hm : max (S.w d (selectedColumn a ζ q 0)) (S.w d (selectedColumn a ζ q 1)) = maxCoordValuation (S.w d) (selectedColumn a ζ q) :=
    (div_eq_one_iff_eq hnd).mp hRatioEq22
  have hProdLt14 : S.projectedUnitValuation (selectedColumn a ζ c j') < maxCoordValuation S.projectedUnitValuation (selectedColumn a ζ c) := by
    have hcc := hc
    unfold firstPairMaxRatio at hcc
    rw [div_lt_one₀ (valuation_selection_difference _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (a i))
  have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
  rw [valuation_selection_norm S.projectedUnitValuation a hζ, hk'] at hProdLt14
  have e1 : size2 (maxCoordValuation (S.w d) a) = size2 (maxCoordValuation S.projectedUnitValuation a) := (packed_coordinate_norm (fun g => packed_valuation_of_extension S d g) a).2
  have hlt : size2 (S.w d (selectedColumn a ζ q j)) < size2 (maxCoordValuation (S.w d) (selectedColumn a ζ q)) := by
    rw [S.size d, valuation_selection_coordinate2 S.projectedUnitValuation a hζ q j, hj, ← valuation_selection_coordinate2 S.projectedUnitValuation a hζ c j',
      valuation_selection_norm (S.w d) a hζ q, e1, hk']
    exact dim_lt_of_lt_of_valuation_order_zero ((S.projectedUnitValuation.ne_zero_iff).mpr (selection_coordinate_identity_of_ne a hζ hs.ne c j')) (S.real2 _)
      (S.real2 _) hProdLt14
  have hlt' : S.w d (selectedColumn a ζ q j) < maxCoordValuation (S.w d) (selectedColumn a ζ q) := lt_of_dim_lt2 hnd hlt
  have h1 := valuation_opposite_selection (S.w d) _ hFirstNe5 hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem selection_nonzero_and_dim_eq (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hPowFourLe4 : (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4 ≤
      selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) :
    ¬ SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  intro hAdmissible89
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hDirTwoLt : S.w d 2 < 1 := by rw [valuation_dim_eq_of_specialization S d]; exact S.small
  have hDirChoice2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hDirTwoLt (S.ap d) hζ hs
  have hDirFirst := ((hDirChoice2 q).2 hq).1
  obtain ⟨-, hTermData⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := hTermData d
  have hw : ∀ g, SameZeroAndDim (S.w d g) (S.projectedUnitValuation g) := fun g => packed_valuation_of_extension S d g
  have hFirstNe5 := selection_coordinate_identity_of_ne a hζ hs.ne q 0
  have hR := ((hw 2).mul (((packed_quadratic_norm hw (selectedColumn a (algebraMap K F z) q)).mul
    (packed_derivative_norm D hw (selectedColumn a (algebraMap K F z) q))).pow 2)).pow 2
  rw [selection_generator_bound D S.projectedUnitValuation a hζ hD q] at hR
  have h2 : S.projectedUnitValuation 2 ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr two_ne_zero
  have hL : (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (valuation_selection_product S.projectedUnitValuation _ hFirstNe5) (selection_specialization_bound S.projectedUnitValuation a hs))
  have hSquareEq : (S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation a) ^ 2) ^ 2 =
      (S.projectedUnitValuation 2 * S.projectedUnitValuation 2) * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : size2 (selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) ≤
      size2 ((S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D S.projectedUnitValuation a) ^ 2) ^ 2) := by
    rw [← hlg, hDirFirst, ← hR.2]
    exact dim_le_of_le3 (by rw [← hDirFirst]; exact hxd) hAdmissible89
  have hDimLe19 := dim_le_of_le3 hL hPowFourLe4
  rw [hSquareEq, dim_mul22 (mul_ne_zero h2 h2) hL, dim_mul22 h2 h2] at l1
  have hDimNeg2 : size2 (S.projectedUnitValuation 2) < 0 := by
    have := dim_lt_of_lt_of_valuation_order_zero h2 (S.real2 2) (S.real2 1) (by rw [S.projectedUnitValuation.map_one]; exact S.small)
    rwa [S.projectedUnitValuation.map_one, dim_one8] at this
  linarith

theorem selected_specialization_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : firstChartExpression D δ ![c 0, c 2, c 1, c 3] = firstChartExpression D δ c := by
  simp [firstChartExpression, scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket, Fin.succAbove]
  ring

theorem selected_four_variable_identity {F : Type} [Field F] (x0 x1 xTwo4 xThree m1 crossTerm7 H firstCombo comboZeroTwo hComboEq2 thirdCombo comboTwoThree : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : xTwo4 ≠ 0) (h3 : xThree ≠ 0)
    (hLinearRelation4 : x0 ^ 7 * hComboEq2 = x1 ^ 7 * thirdCombo + xTwo4 ^ 7 * comboTwoThree)
    (hWeightedIdentity : x0 ^ 7 * xThree * firstCombo = x1 * xTwo4 ^ 7 * comboTwoThree - (x0 ^ 8 - x1 ^ 8) * thirdCombo)
    (hSquareHalfLe : x0 ^ 7 * xThree * comboZeroTwo = xTwo4 * x1 ^ 7 * thirdCombo - (x0 ^ 8 - xTwo4 ^ 8) * comboTwoThree)
    (hM : x1 ^ 7 * crossTerm7 + xTwo4 ^ 7 * m1 = H * hComboEq2) :
    (x0 ^ 7 * crossTerm7 ^ 2 + thirdCombo * (xTwo4 ^ 8 * xThree * firstCombo + (x0 ^ 8 - x1 ^ 8) * x0 * thirdCombo)) / xTwo4 ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + comboTwoThree * (x1 ^ 8 * xThree * comboZeroTwo + (x0 ^ 8 - xTwo4 ^ 8) * x0 * comboTwoThree)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - xTwo4 ^ 8)) * hComboEq2 * (xTwo4 ^ 7 * comboTwoThree - x1 ^ 7 * thirdCombo) +
        2 * H * (crossTerm7 * thirdCombo * x1 ^ 14 - m1 * comboTwoThree * xTwo4 ^ 14)) / (x1 ^ 14 * xTwo4 ^ 14) := by
  have e1 : m1 = (H * hComboEq2 - x1 ^ 7 * crossTerm7) / xTwo4 ^ 7 := by
    field_simp
    linear_combination hM
  have hCrossEq2 : hComboEq2 = (x1 ^ 7 * thirdCombo + xTwo4 ^ 7 * comboTwoThree) / x0 ^ 7 := by
    field_simp
    linear_combination hLinearRelation4
  have hSuccZeroOne : firstCombo = (x1 * xTwo4 ^ 7 * comboTwoThree - (x0 ^ 8 - x1 ^ 8) * thirdCombo) / (x0 ^ 7 * xThree) := by
    field_simp
    linear_combination hWeightedIdentity
  have hSolveEq : comboZeroTwo = (xTwo4 * x1 ^ 7 * thirdCombo - (x0 ^ 8 - xTwo4 ^ 8) * comboTwoThree) / (x0 ^ 7 * xThree) := by
    field_simp
    linear_combination hSquareHalfLe
  subst e1
  subst hCrossEq2
  subst hSuccZeroOne
  subst hSolveEq
  field_simp
  ring

theorem valuation_selected_sum_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem valuation_selected_sub_bound {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem translation_selected_pair_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNonzero : ∀ j, c j ≠ 0) (h0 : w (c 0) < maxCoordValuation w c) (h1 : w (c 1) = maxCoordValuation w c)
    (h2' : w (c 2) = maxCoordValuation w c) :
    maxCoordValuation w c * w (secondChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : maxCoordValuation w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (hNonzero 1)
  have hTwoLe2 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hPowLe82 : ∀ i, w (c i ^ 4) ≤ maxCoordValuation w c ^ 4 := fun i => valuation_selected_sub_bound w (hci i) 4
  have hComboLe8 : ∀ i j, w (derivativeBracket D c i j) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : normalizedBracketSup D w c * maxCoordValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) := by
      simp only [normalizedBracketSup]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (scaledDeletedRowMinor D δ c k) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3 := by
    intro k
    have h : normalizedCubicMinor D w δ c k ≤ normalizedCubicMinorSup D w δ c := Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ k)
    have e : normalizedCubicMinor D w δ c k * maxCoordValuation w c ^ 3 = w (scaledDeletedRowMinor D δ c k) := by
      simp only [normalizedCubicMinor]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have hSeventhPower2 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    norm_num at h
    linear_combination h
  have hLinearRelation4 : c 0 ^ 7 * derivativeBracket D c 0 3 = c 1 ^ 7 * derivativeBracket D c 1 3 + c 2 ^ 7 * derivativeBracket D c 2 3 := by
    simp only [derivativeBracket]
    linear_combination D (c 3) * heq - c 3 * hSeventhPower2
  have hWeightedIdentity : c 0 ^ 7 * c 3 * derivativeBracket D c 0 1 =
      c 1 * c 2 ^ 7 * derivativeBracket D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * derivativeBracket D c 1 3 := by
    simp only [derivativeBracket]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * hSeventhPower2
  have hSquareHalfLe : c 0 ^ 7 * c 3 * derivativeBracket D c 0 2 =
      c 2 * c 1 ^ 7 * derivativeBracket D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * derivativeBracket D c 2 3 := by
    simp only [derivativeBracket]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * hSeventhPower2
  have hM : c 1 ^ 7 * scaledDeletedRowMinor D δ c 2 + c 2 ^ 7 * scaledDeletedRowMinor D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        derivativeBracket D c 0 3 := by
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * hSeventhPower2
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have hRelBound8 := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at hRelBound8
  have key : secondChartExpression D δ c - secondChartExpression D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * derivativeBracket D c 0 3 *
          (c 2 ^ 7 * derivativeBracket D c 2 3 - c 1 ^ 7 * derivativeBracket D c 1 3) +
        2 * H * (scaledDeletedRowMinor D δ c 2 * derivativeBracket D c 1 3 * c 1 ^ 14 - scaledDeletedRowMinor D δ c 1 * derivativeBracket D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : secondChartExpression D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDeletedRowMinor D δ c 1 ^ 2 + derivativeBracket D c 2 3 *
        (c 1 ^ 8 * c 3 * derivativeBracket D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * derivativeBracket D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : secondChartExpression D δ c = (c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 ^ 2 + derivativeBracket D c 1 3 *
        (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * derivativeBracket D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact selected_four_variable_identity (c 0) (c 1) (c 2) (c 3) (scaledDeletedRowMinor D δ c 1) (scaledDeletedRowMinor D δ c 2) H (derivativeBracket D c 0 1)
      (derivativeBracket D c 0 2) (derivativeBracket D c 0 3) (derivativeBracket D c 1 3) (derivativeBracket D c 2 3) (hNonzero 0) (hNonzero 1) (hNonzero 2) (hNonzero 3)
      hLinearRelation4 hWeightedIdentity hSquareHalfLe hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at hRelBound8
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize hNormDef3 : maxCoordValuation w c = N at *
  generalize hTermData : max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) = T at *
  generalize hPDef22 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize hQDef4 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize hGDef11 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := hPDef22 ▸ w.map_sub_le (hPowLe82 0) (hPowLe82 1)
  have hQ : w Q ≤ N ^ 4 := hQDef4 ▸ w.map_sub_le (hPowLe82 0) (hPowLe82 2)
  have hG : w G ≤ N ^ 4 :=
    hGDef11 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (hPowLe82 0) (hPowLe82 3)) (hPowLe82 1)) (hPowLe82 2)
  have hSumLe64 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((valuation_selected_sum_bound w hP hQ).trans_eq (by rw [← pow_add]))
      ((valuation_selected_sum_bound w hG (hPowLe82 3)).trans_eq (by rw [← pow_add]))
  generalize hYDef11 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := hRelBound8
  have hHLe18 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' hTwoLe2)) hSumLe64
  have hDataZ : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (valuation_selected_sum_bound w (valuation_selected_sum_bound w (valuation_selected_sum_bound w hP hQ) hG) (hPowLe82 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (valuation_selected_sum_bound w hSumLe64 (valuation_selected_sub_bound w (hPowLe82 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (valuation_selected_sum_bound w (valuation_selected_sum_bound w hP hQ)
        (w.map_add_le (valuation_selected_sum_bound w (hPowLe82 1) hQ) (valuation_selected_sum_bound w (hPowLe82 2) hP))).trans_eq
        (by simp only [← pow_add])
    have hMulLeftLe : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (valuation_selected_sum_bound w (valuation_selected_sum_bound w (valuation_selected_sum_bound w
        (valuation_selected_sum_bound w hTwoLe2 hP) hQ) (hPowLe82 1)) (hPowLe82 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) hMulLeftLe
  have hDiscriminantBound : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := valuation_selected_sub_bound w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hTwoLe2)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            valuation_selected_sum_bound w (valuation_selected_sum_bound w le_rfl hr) hSumLe64
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hTwoLe2)
    · exact valuation_selected_sum_bound w le_rfl hDataZ
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * derivativeBracket D c 0 3 *
          (c 2 ^ 7 * derivativeBracket D c 2 3 - c 1 ^ 7 * derivativeBracket D c 1 3) +
        2 * H * (scaledDeletedRowMinor D δ c 2 * derivativeBracket D c 1 3 * c 1 ^ 14 - scaledDeletedRowMinor D δ c 1 * derivativeBracket D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (valuation_selected_sum_bound w (valuation_selected_sum_bound w hDiscriminantBound (hComboLe8 0 3))
        (w.map_sub_le (valuation_selected_sum_bound w (valuation_selected_sub_bound w (hci 2) 7) (hComboLe8 2 3))
          (valuation_selected_sum_bound w (valuation_selected_sub_bound w (hci 1) 7) (hComboLe8 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (valuation_selected_sum_bound w (valuation_selected_sum_bound w le_rfl hHLe18)
        (w.map_sub_le
          (valuation_selected_sum_bound w (valuation_selected_sum_bound w (hmi 2) (hComboLe8 1 3))
            (valuation_selected_sub_bound w (hci 1) 14))
          (valuation_selected_sum_bound w (valuation_selected_sum_bound w (hmi 1) (hComboLe8 2 3))
            (valuation_selected_sub_bound w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * derivativeBracket D c 0 3 *
          (c 2 ^ 7 * derivativeBracket D c 2 3 - c 1 ^ 7 * derivativeBracket D c 1 3) +
        2 * H * (scaledDeletedRowMinor D δ c 2 * derivativeBracket D c 1 3 * c 1 ^ 14 - scaledDeletedRowMinor D δ c 1 * derivativeBracket D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem valuation_selected_pair_product {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ maxCoordValuation w c)
    (h1 : w (c 1) ≠ maxCoordValuation w c) : w (c 2) = maxCoordValuation w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ maxCoordValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : maxCoordValuation w c = w (c i) := hi
  have h3 : w (c 3) = maxCoordValuation w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ maxCoordValuation w c → w (c j) ^ 8 < maxCoordValuation w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = maxCoordValuation w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < maxCoordValuation w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem selected_pair_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    scaledDeletedRowMinor D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem valuation_selected_pair_sum {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem valuation_selected_pair_difference {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := valuation_selection_factor w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have hTwoZetaLt : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have hMulLeftLe : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact hTwoZetaLt 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt hMulLeftLe (hTwoZetaLt 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (hTwoZetaLt 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact hTwoZetaLt 0)

theorem translation_selected_sum_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := valuation_selection_factor w hζ
  have hTwoNe18 : (2 : F) ≠ 0 := two_ne_zero
  have hTwoValNe9 : w 2 ≠ 0 := (w.ne_zero_iff).mpr hTwoNe18
  have hTwoLe2 : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := valuation_selected_pair_sum w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (valuation_selected_pair_difference w h2 hζ)
  have hPowEight6 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [hPowEight6] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hTwoLe2
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have hHalfShiftLe : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr hTwoValNe9)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self hTwoNe18]
      ring
    rw [e]
    exact w.map_sub_le hHalfShiftLe hA
  have hZetaExpand : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← hZetaExpand, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem valuation_selected_square_bound {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 thirdCombo comboTwoThree pairFactor2 e1Coeff e1 hValFactor : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (hTwoCond : w c2 ≤ N) (h13 : w thirdCombo ≤ Q * N ^ 2) (h23 : w comboTwoThree ≤ Q * N ^ 2)
    (h21 : w pairFactor2 ≤ Q * N ^ 2) (h32 : w e1Coeff ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (hDerivRatio5 : w hValFactor ≤ w 2 * N) :
    w ((4 * z * (hValFactor * pairFactor2 + e1 * e1Coeff)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * thirdCombo)) + 4 * z * (hValFactor * pairFactor2 + e1 * e1Coeff)) +
      2 * z ^ 2 * t * M * (c2 * thirdCombo) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * thirdCombo) ^ 2 -
      2 * z ^ 4 * c1 * c2 * thirdCombo * comboTwoThree) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have hTwoLe2 : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' hTwoLe2 hTwoLe2
  have hZSixthVal : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have hTLeOne : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans hTwoLe2) hZSixthVal.le
  have hDoubleEq2 : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans hTwoLe2) (by rw [w.map_mul, hZSixthVal, mul_one]; exact hTwoLe2)
  have hP : w (c2 * thirdCombo) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w thirdCombo ≤ N * (Q * N ^ 2) := mul_le_mul' hTwoCond h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (hValFactor * pairFactor2 + e1 * e1Coeff)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (hValFactor * pairFactor2 + e1 * e1Coeff) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w hValFactor * w pairFactor2 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' hDerivRatio5 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w e1Coeff ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (hValFactor * pairFactor2 + e1 * e1Coeff) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * thirdCombo)) + 4 * z * (hValFactor * pairFactor2 + e1 * e1Coeff)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have hDiffBound : w (-(z ^ 2 * M) - t * (c2 * thirdCombo)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * thirdCombo) ≤ 1 * (Q * N ^ 3) := mul_le_mul' hTLeOne hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * thirdCombo)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' hTwoLe2 hDiffBound
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (hValFactor * pairFactor2 + e1 * e1Coeff)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' hTwoLe2 le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (hValFactor * pairFactor2 + e1 * e1Coeff)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * thirdCombo)) + 4 * z * (hValFactor * pairFactor2 + e1 * e1Coeff))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * thirdCombo)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * thirdCombo)) = w 2 * w t * w M * w (c2 * thirdCombo) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hTLeOne) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have hSqLe30 : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * thirdCombo) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht hDoubleEq2) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hProdBound2 : w (2 * z ^ 4 * c1 * c2 * thirdCombo * comboTwoThree) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * thirdCombo * comboTwoThree) = w 2 * w c1 * w c2 * w thirdCombo * w comboTwoThree := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) hTwoCond) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) hSqLe30) hProdBound2

theorem translation_selected_square_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNonzero : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = maxCoordValuation w c) :
    ∃ u : F, w u = 1 ∧ maxCoordValuation w c * w (firstChartExpression D δ (reorderCoordinates (algebraMap K F y) 2 c) - u * firstChartExpression D δ c) ≤
      w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hDZeta : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := translation_selected_sum_bound (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ hDZeta ht ⊢
  have hw := valuation_selection_factor w hζ
  have hDMulZeta : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, hDZeta, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := hNonzero 0
  have hNormNe12 : maxCoordValuation w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hComboLe8 : ∀ i j, w (derivativeBracket D c i j) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2 := by
    intro i j
    have h1 : w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      unfold normalizedBracketSup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNormNe12)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaledDeletedRowMinor D δ c 0) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3 := by
    have h1 : normalizedCubicMinor D w δ c 0 ≤ normalizedCubicMinorSup D w δ c := Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ 0)
    have h3 : w (scaledDeletedRowMinor D δ c 0) = normalizedCubicMinor D w δ c 0 * maxCoordValuation w c ^ 3 := by
      unfold normalizedCubicMinor
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hNormNe12)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [selected_pair_derivative_bound] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * maxCoordValuation w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have hFirstEq11 : reorderCoordinates ζ 2 c 0 = c 0 := rfl
  have f1 : reorderCoordinates ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : reorderCoordinates ζ 2 c 2 = c 2 := rfl
  have hThirdEq5 : reorderCoordinates ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have hEightIdent : firstChartExpression D δ (reorderCoordinates ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (firstChartExpression D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [firstChartExpression, selected_pair_derivative_bound, hFirstEq11, f1, f2, hThirdEq5, derivativeBracket, hDMulZeta]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := valuation_selected_square_bound w (maxCoordValuation w c) (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (hComboLe8 1 3) (hComboLe8 2 3) (hComboLe8 2 1) (hComboLe8 3 2) hmi (he 1) (he 3)
  rw [← hEightIdent] at hT
  have e : firstChartExpression D δ (reorderCoordinates ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (firstChartExpression D δ c * c 0 ^ 7) =
      (firstChartExpression D δ (reorderCoordinates ζ 2 c) - ζ ^ 4 * firstChartExpression D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have hNormSixthPos : (0 : Γ) < maxCoordValuation w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 hNormNe12)
  have e2 : maxCoordValuation w c * w (firstChartExpression D δ (reorderCoordinates ζ 2 c) - ζ ^ 4 * firstChartExpression D δ c) =
      w (firstChartExpression D δ (reorderCoordinates ζ 2 c) - ζ ^ 4 * firstChartExpression D δ c) * maxCoordValuation w c ^ 7 / maxCoordValuation w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 hNormNe12)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ hNormSixthPos]
  calc _ ≤ w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * maxCoordValuation w c ^ 6) := hT
    _ = w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 * maxCoordValuation w c ^ 6 := (mul_assoc _ _ _).symm

theorem valuation_selected_mixed_product {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hTwoValNe10 : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := valuation_selection_factor w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have hTwoValNe9 : w 2 ≠ 0 := (w.ne_zero_iff).mpr hTwoValNe10
  have hTwoLeOne3 : w 2 ≤ 1 := h2.le
  have hAddRule2 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hAddRule2 hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have hDeltaNegLe : w (δ (-1)) ≤ w 2 := by
    have := hAddRule2 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have hDeltaZetaFourLe : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le hDeltaNegLe this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hTwoValNe9)).mp (by rwa [mul_one])
  have hWitness : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have hMulOnePlusZeta := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, hWitness, w.map_mul, hwi, mul_one] at hMulOnePlusZeta
  have hMaxOneZeta := hAddRule2 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at hMaxOneZeta
  have hMulTwoZeta := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at hMulTwoZeta
  have hFourMul3 : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have hbTwo3 : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [hFourMul3]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le hMulOnePlusZeta (hbTwo3 _ hMaxOneZeta))
      (hbTwo3 _ (d1.trans (le_of_eq rfl)))) hMulTwoZeta) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hTwoValNe9)).mp h4
  have hMulZeta := hmul ζ ζ
  rw [hz, mul_one, mul_one] at hMulZeta
  have hMulZetaSq := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at hMulZetaSq
  have hZetaFour : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [hZetaFour] at hMulZetaSq
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le hMulZetaSq ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem selected_mixed_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    deletedRowDerivativeMinor D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [deletedRowDerivativeMinor, Matrix.det_fin_three]
  rfl

theorem translation_selected_product_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNonzero : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < maxCoordValuation w c)
    (h2' : w (c 2) = maxCoordValuation w c) :
    ∃ u : F, w u = 1 ∧ maxCoordValuation w c * w (secondChartExpression D δ (reorderCoordinates (algebraMap K F y) 2 c) - u * secondChartExpression D δ c) ≤
      w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoValNe10 : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hDZeta : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ hDZeta ⊢
  have hZetaAux := valuation_selection_factor w hζ
  have hDMulZeta : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, hDZeta, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hZetaAux, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have hNormNe12 : maxCoordValuation w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (hNonzero 2)
  have hc : ∀ i, w (c i) ≤ maxCoordValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (derivativeBracket D c i j) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2 := by
    intro i j
    have h1 : w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      unfold normalizedBracketSup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNormNe12)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hMinorTwoLe : w (scaledDeletedRowMinor D δ c 2) ≤ max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3 := by
    have h1 : normalizedCubicMinor D w δ c 2 ≤ normalizedCubicMinorSup D w δ c :=
      Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ 2)
    have h3 : w (scaledDeletedRowMinor D δ c 2) = normalizedCubicMinor D w δ c 2 * maxCoordValuation w c ^ 3 := by
      unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hNormNe12)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * maxCoordValuation w c := by
    intro i
    have := hmul ζ (c i)
    rw [hZetaAux, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := valuation_selected_mixed_product w δ hap h2 hTwoValNe10 hζ
  have hTwoLeOne3 : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have hTwoCond := hc 2
  have hc3 := hc 3
  have hComboEq3 := hP 1 3
  have hP03 := hP 0 3
  have hPZeroOne := hP 0 1
  have he1 := he 1
  have hDerivRatio5 := he 3
  have hColBlocks : reorderCoordinates ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [hColBlocks]
  have hFirstEq12 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have hbOne2 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have hbTwo3 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have hbThree : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have hComboOneThree : derivativeBracket D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * derivativeBracket D c 1 3) := by
    simp only [derivativeBracket, hbOne2, hbThree, hDMulZeta]; ring
  have hComboZeroOne : derivativeBracket D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * derivativeBracket D c 0 3 := by
    simp only [derivativeBracket, hFirstEq12, hbOne2, hDMulZeta]; ring
  have hbe : octicDifference ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [octicDifference, hFirstEq12, hbOne2]; linear_combination heq - c 3 ^ 8 * hζ
  have hComboRelation : c 3 * derivativeBracket D c 0 1 = c 1 * derivativeBracket D c 0 3 - c 0 * derivativeBracket D c 1 3 := by
    simp only [derivativeBracket]; ring
  have hTermTwo : scaledDeletedRowMinor D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(scaledDeletedRowMinor D δ c 2) + ζ ^ 4 * c 0 * derivativeBracket D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * derivativeBracket D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * derivativeBracket D c 0 1) +
        ζ ^ 2 * c 0 * derivativeBracket D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [scaledDeletedRowMinor, selected_mixed_derivative_bound, Function.comp_apply, derivativeBracket, hFirstEq12, hbOne2, hbThree, hDMulZeta]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : secondChartExpression D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * scaledDeletedRowMinor D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        derivativeBracket D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          derivativeBracket D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + octicDifference ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            derivativeBracket D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : secondChartExpression D δ c = (c 0 ^ 7 * scaledDeletedRowMinor D δ c 2 ^ 2 + derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * derivativeBracket D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, hComboOneThree, hComboZeroOne, hbe, hTermTwo]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * derivativeBracket D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * derivativeBracket D c 0 1) +
        ζ ^ 2 * c 0 * derivativeBracket D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, hZetaAux, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * derivativeBracket D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * derivativeBracket D c 0 1)
          ≤ 1 * (w 2 * maxCoordValuation w c * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, hZetaAux, one_pow, one_mul]
      calc w (c 0) * w (derivativeBracket D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ maxCoordValuation w c * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(scaledDeletedRowMinor D δ c 2) + ζ ^ 4 * c 0 * derivativeBracket D c 1 3) ≤
      max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact hMinorTwoLe) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, hZetaAux, one_pow, one_mul]
    calc w (c 0) * w (derivativeBracket D c 1 3) ≤ maxCoordValuation w c * (max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 2) := by
          gcongr
      _ = max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) * maxCoordValuation w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * derivativeBracket D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * derivativeBracket D c 0 1) +
        ζ ^ 2 * c 0 * derivativeBracket D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize derivativeBracket D c 1 3 = derivFactor at hComboEq3 hComboRelation hA ⊢
  generalize derivativeBracket D c 0 3 = crossTerm2 at hP03 hComboRelation ⊢
  generalize derivativeBracket D c 0 1 = pairValue at hPZeroOne hComboRelation ⊢
  generalize scaledDeletedRowMinor D δ c 2 = crossTerm7 at hMinorTwoLe hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * derivFactor * crossTerm7 +
      2 * ζ ^ 2 * (-crossTerm7 + ζ ^ 4 * c 0 * derivFactor) * E + E ^ 2) -
      2 * ζ ^ 4 * derivFactor * (c 2 ^ 8 * c 1 * crossTerm2 - c 3 ^ 8 * c 0 * derivFactor) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * derivFactor * crossTerm7 +
      2 * ζ ^ 2 * (-crossTerm7 + ζ ^ 4 * c 0 * derivFactor) * E + E ^ 2) -
      2 * ζ ^ 4 * derivFactor * (c 2 ^ 8 * c 1 * crossTerm2 - c 3 ^ 8 * c 0 * derivFactor)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr hNormNe12) 14)]
    generalize max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) = M at hComboEq3 hP03 hPZeroOne hMinorTwoLe hA hE ⊢
    generalize maxCoordValuation w c = N at hc0 hc1 hTwoCond hc3 hComboEq3 hP03 hPZeroOne hMinorTwoLe hA hE ⊢
    generalize -crossTerm7 + ζ ^ 4 * c 0 * derivFactor = A at hA ⊢
    have hValBound : w (c 0 ^ 7 * (2 * c 0 * derivFactor * crossTerm7 + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * derivFactor * (c 2 ^ 8 * c 1 * crossTerm2 - c 3 ^ 8 * c 0 * derivFactor)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * derivFactor * crossTerm7) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w derivFactor * w crossTerm7 ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hZetaAux, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have hSqLe30 : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * derivFactor * crossTerm7 + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) hSqLe30
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * crossTerm2) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have hUnitVal11 : w (c 3 ^ 8 * c 0 * derivFactor) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hZetaAux, one_pow, mul_one]
        calc w 2 * w derivFactor * w (c 2 ^ 8 * c 1 * crossTerm2 - c 3 ^ 8 * c 0 * derivFactor)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 hUnitVal11
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * derivFactor * crossTerm7 + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * derivFactor * (c 2 ^ 8 * c 1 * crossTerm2 - c 3 ^ 8 * c 0 * derivFactor))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl hValBound
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * derivFactor * crossTerm7 + ζ ^ 4 * c 0 ^ 9 * derivFactor ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * derivFactor ^ 2) * heq + (-ζ ^ 4 * derivFactor * c 2 ^ 8) * hComboRelation

theorem fin_three_product_sum_identity {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem derivative_triple_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D a b k = b (k.succAbove 0) * derivativeBracket D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * derivativeBracket D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * derivativeBracket D a (k.succAbove 0) (k.succAbove 1) := by
  have h := fin_three_product_sum_identity (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold deletedRowDerivativeMinor
  rw [h]
  simp only [derivativeBracket]

theorem selected_triple_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (derivativeBracket D c i j) ≤ P) (k : Fin 4) :
    w (scaledDeletedRowMinor D δ (η • c) k - η ^ 3 * scaledDeletedRowMinor D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : scaledDeletedRowMinor D δ (η • c) k - η ^ 3 * scaledDeletedRowMinor D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * derivativeBracket D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * derivativeBracket D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * derivativeBracket D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [scaledDeletedRowMinor, derivative_triple_product_bound, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, derivativeBracket,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * derivativeBracket D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * derivativeBracket D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * derivativeBracket D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valuation_triple_product_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem cancel_power_of_succ_exponent {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem normalized_triple_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    derivativeBracket D (η • c) i j = η ^ 2 * derivativeBracket D c i j := by
  simp only [derivativeBracket, Pi.smul_apply, smul_eq_mul, D.leibniz, hD, smul_zero, add_zero]
  ring

theorem selected_power_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : IsApproximateDerivation2 2 w δ)
    (η : F) (hη : w η = 1) (hEtaNe13 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (hNormNe12 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (derivativeBracket D c i j) ≤ P * N ^ 2) (hIndexJ : w (scaledDeletedRowMinor D δ c 0) ≤ J * N ^ 3) :
    N * w (firstChartExpression D δ (η • c) - η⁻¹ * firstChartExpression D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := selected_triple_product_bound D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, hScaledBound20⟩ : ∃ e, e = scaledDeletedRowMinor D δ (η • c) 0 - η ^ 3 * scaledDeletedRowMinor D δ c 0 := ⟨_, rfl⟩
  rw [← hScaledBound20] at he
  have hm : scaledDeletedRowMinor D δ (η • c) 0 = η ^ 3 * scaledDeletedRowMinor D δ c 0 + e := by rw [hScaledBound20]; ring
  have hEightIdent : (firstChartExpression D δ (η • c) - η⁻¹ * firstChartExpression D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * scaledDeletedRowMinor D δ c 0 * e + e ^ 2 := by
    unfold firstChartExpression
    rw [hm]
    simp only [normalized_triple_product_bound D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hWitness := congrArg w hEightIdent
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at hWitness
  have hb := valuation_triple_product_bound w h2 η (scaledDeletedRowMinor D δ c 0) e hη N P J hIndexJ he
  rw [← hWitness] at hb
  exact cancel_power_of_succ_exponent 7 6 rfl hNormNe12 hb

theorem selected_normalization_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : IsApproximateDerivation2 2 w δ)
    (η : F) (hη : w η = 1) (hEtaNe13 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (hNormNe12 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (hTwoCond : c 2 ≠ 0)
    (hP : ∀ i j, w (derivativeBracket D c i j) ≤ P * N ^ 2) (hIndexJ : w (scaledDeletedRowMinor D δ c 2) ≤ J * N ^ 3) :
    N * w (secondChartExpression D δ (η • c) - η⁻¹ * secondChartExpression D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := selected_triple_product_bound D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, hScaledBound20⟩ : ∃ e, e = scaledDeletedRowMinor D δ (η • c) 2 - η ^ 3 * scaledDeletedRowMinor D δ c 2 := ⟨_, rfl⟩
  rw [← hScaledBound20] at he
  have hm : scaledDeletedRowMinor D δ (η • c) 2 = η ^ 3 * scaledDeletedRowMinor D δ c 2 + e := by rw [hScaledBound20]; ring
  have hEightIdent : (secondChartExpression D δ (η • c) - η⁻¹ * secondChartExpression D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * scaledDeletedRowMinor D δ c 2 * e + e ^ 2) := by
    unfold secondChartExpression octicDifference
    rw [hm]
    simp only [normalized_triple_product_bound D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hWitness := congrArg w hEightIdent
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at hWitness
  have hb := valuation_triple_product_bound w h2 η (scaledDeletedRowMinor D δ c 2) e hη N P J hIndexJ he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * scaledDeletedRowMinor D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← hWitness] at hb'
  exact cancel_power_of_succ_exponent 14 13 rfl hNormNe12 hb'

theorem valuation_triple_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem derivative_triple_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F)
    (hNonzero : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ maxCoordValuation w b → w (b 2) ≠ maxCoordValuation w b → w (b 1) = maxCoordValuation w b) :
    max (chartBound5 D w δ (algebraMap K F y • b)) (w 2 * max (normalizedBracketSup D w b) (normalizedCubicMinorSup D w δ b) ^ 2) =
      max (chartBound5 D w δ b) (w 2 * max (normalizedBracketSup D w b) (normalizedCubicMinorSup D w δ b) ^ 2) := by
  have hYEighth2 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := valuation_selection_factor w hYEighth2
  have hEtaNe13 : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : maxCoordValuation w (algebraMap K F y • b) = maxCoordValuation w b := by simp only [maxCoordValuation, hw]
  have hNormNe12 : maxCoordValuation w b ≠ 0 := (valuation_selection_difference w b (hNonzero 0)).ne'
  have hN : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (derivativeBracket D b i j) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := by
    intro i j
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hNormNe12)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have hIndexJ : ∀ k, w (scaledDeletedRowMinor D δ b k) ≤ normalizedCubicMinorSup D w δ b * maxCoordValuation w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := normalizedCubicMinor D w δ b) (Finset.mem_univ k)
    have e : w (scaledDeletedRowMinor D δ b k) = normalizedCubicMinor D w δ b k * maxCoordValuation w b ^ 3 := by
      rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hNormNe12)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold chartBound5
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = maxCoordValuation w b
  · rw [if_pos h0, if_pos h0]
    exact valuation_triple_sum_bound w _ _ _ _ _ hu
      (selected_power_comparison D w δ h2' hap _ hη hEtaNe13 hD b _ _ _ hNormNe12 hN h0 (hNonzero 0) hP (hIndexJ 0))
  · rw [if_neg h0, if_neg h0]
    by_cases hTwoCond : w (b 2) = maxCoordValuation w b
    · rw [if_pos hTwoCond, if_pos hTwoCond]
      exact valuation_triple_sum_bound w _ _ _ _ _ hu
        (selected_normalization_bound D w δ h2' hap _ hη hEtaNe13 hD b _ _ _ hNormNe12 hN hTwoCond (hNonzero 2) hP (hIndexJ 2))
    · rw [if_neg hTwoCond, if_neg hTwoCond]
      have hb1 := h1 h0 hTwoCond
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ maxCoordValuation w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (derivativeBracket D ![b 0, b 2, b 1, b 3] i j) ≤ normalizedBracketSup D w b * maxCoordValuation w b ^ 2 := by
        intro i j
        simp only [derivativeBracket, hs']
        exact hP _ _
      have hTwoLt13 : scaledDeletedRowMinor D δ ![b 0, b 2, b 1, b 3] 2 = scaledDeletedRowMinor D δ b 1 := by
        simp only [scaledDeletedRowMinor, derivative_triple_product_bound]
        rfl
      exact valuation_triple_sum_bound w _ _ _ _ _ hu
        (selected_normalization_bound D w δ h2' hap _ hη hEtaNe13 hD _ _ _ _ hNormNe12 hsN hb1 (hNonzero 1) hsP
          (hTwoLt13 ▸ hIndexJ 1))

theorem selected_triple_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F)
    (hNonzero : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (chartBound5 D w δ (algebraMap K F y • b)) (w 2 * max (normalizedBracketSup D w b) (normalizedCubicMinorSup D w δ b) ^ 2) =
      max (chartBound5 D w δ b) (w 2 * max (normalizedBracketSup D w b) (normalizedCubicMinorSup D w δ b) ^ 2) := by
  refine derivative_triple_sum_bound D w δ h2 hap b hNonzero y hy fun h0 hTwoCond => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : maxCoordValuation w ![b 0, b 2, b 1, b 3] = maxCoordValuation w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := valuation_selected_pair_product w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact hTwoCond)
  rw [hsA] at hc
  exact hc

theorem selected_sup_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F)
    (hNonzero : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (chartBound5 D w δ (algebraMap K F y • b)) (w 2 * max (normalizedBracketSup D w b) (normalizedCubicMinorSup D w δ b) ^ 2) =
      max (chartBound5 D w δ b) (w 2 * max (normalizedBracketSup D w b) (normalizedCubicMinorSup D w δ b) ^ 2) :=
  selected_triple_sum_bound D w δ h2 hap b hNonzero y hy heq

theorem sup_product_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem selection_sup_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (scaledDeletedRowMinor D δ c' k) = w (scaledDeletedRowMinor D δ c (p k))) :
    maxCoordValuation w c' = maxCoordValuation w c ∧ normalizedBracketSup D w c' = normalizedBracketSup D w c ∧ normalizedCubicMinorSup D w δ c' = normalizedCubicMinorSup D w δ c := by
  have hN : maxCoordValuation w c' = maxCoordValuation w c := by
    unfold maxCoordValuation
    exact sup_product_reindex _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold normalizedBracketSup
    rw [hN]
    congr 1
    exact sup_product_reindex _ _ (fun q => ⟨(p q.1, p q.2), by simp only [derivativeBracket, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [derivativeBracket, hc, hi, hj]⟩)
  · unfold normalizedCubicMinorSup
    exact sup_product_reindex _ _ (fun k => ⟨p k, by simp only [normalizedCubicMinor, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [normalizedCubicMinor, hm, hN]⟩)

theorem selection_sup_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordValuation w (kleinFourPermute k c) = maxCoordValuation w c ∧ normalizedBracketSup D w (kleinFourPermute k c) = normalizedBracketSup D w c ∧
      normalizedCubicMinorSup D w δ (kleinFourPermute k c) = normalizedCubicMinorSup D w δ c) ∧
    (maxCoordValuation w ![c 0, c 2, c 1, c 3] = maxCoordValuation w c ∧ normalizedBracketSup D w ![c 0, c 2, c 1, c 3] = normalizedBracketSup D w c ∧
      normalizedCubicMinorSup D w δ ![c 0, c 2, c 1, c 3] = normalizedCubicMinorSup D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine selection_sup_reindex D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor]; congr 1
           simp [deletedRowDerivativeMinor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor, ← mul_neg]; congr 1
           simp [deletedRowDerivativeMinor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine selection_sup_reindex D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor]; congr 1
           simp [deletedRowDerivativeMinor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor, ← mul_neg]; congr 1
           simp [minor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine selection_sup_reindex D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor]; congr 1
           simp [deletedRowDerivativeMinor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor, ← mul_neg]; congr 1
           simp [deletedRowDerivativeMinor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · refine selection_sup_reindex D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k <;> first
      | (congr 1; done)
      | (congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor]; congr 1
         simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)
      | (rw [← Valuation.map_neg]; congr 1; rw [scaledDeletedRowMinor, scaledDeletedRowMinor, ← mul_neg]; congr 1
         simp [deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)

theorem valuation_selected_term_le {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem valuation_selected_sup_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := valuation_selection_factor w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have hMulLeftLe : w (ζ ^ 4 + 1) < 1 := valuation_selected_term_le w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := valuation_selected_term_le w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt hMulLeftLe (e2 2))
  exact valuation_selected_term_le w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem valuation_selection_max_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have hTwoSqLe2 : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have hMulLeftLe := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 hMulLeftLe
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans hTwoSqLe2)
    (hMulLeftLe.trans hTwoSqLe2)) le_rfl) a2) a1

theorem translation_selection_sup_bound (hR : DyadicOcticApproximationBounds) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := valuation_selection_factor w hζ
  have hTwoValNe9 : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have hRAtMinusTwo := (hR K F w δ h2 hap).2 ζ (valuation_selected_sup_bound w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at hRAtMinusTwo
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr hTwoValNe9)]; exact valuation_selection_max_bound w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have hTwoZetaSqSub : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have hFourLeOne : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have hNegTwoLeOne : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := hRAtMinusTwo.trans (max_le hTwoZetaSqSub (max_le hFourLeOne hNegTwoLeOne))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem valuation_selected_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_selection_factor w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have hBaseFour : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' hBaseFour hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem val_unit_mul_add_add_le_max {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem selected_derivative_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hNonzero : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 c) k) ≤
      max (w (scaledDeletedRowMinor D δ c k')) (maxCoordValuation w c * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2)) := by
  have h1 := valuation_selection_factor w hζ
  have hComboLe8 : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    intro i j
    have hN2 : maxCoordValuation w c ^ 2 ≠ 0 := pow_ne_zero 2 (valuation_selection_difference w c hNonzero).ne'
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact hComboLe8 i j
  have hNegZetaComboBound : ∀ i j, w (-(ζ * derivativeBracket D c i j)) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hComboLe8 i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ maxCoordValuation w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ maxCoordValuation w c := by rw [w.map_zero]; exact zero_le
  have hZeroBound : w (0 : F) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 c) 0 = (-ζ ^ 2) * scaledDeletedRowMinor D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * derivativeBracket D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * derivativeBracket D c 3 2) := by
      simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, derivativeBracket, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_unit_mul_add_add_le_max w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 c) 1 = (-ζ) * scaledDeletedRowMinor D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * derivativeBracket D c 0 2 + 0 * 0 := by
      simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, derivativeBracket, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_unit_mul_add_add_le_max w hu1 (hG 1) (hComboLe8 0 2) h0 hZeroBound)
  · refine ⟨2, ?_⟩
    have e : scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 c) 2 = (-ζ ^ 2) * scaledDeletedRowMinor D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * derivativeBracket D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * derivativeBracket D c 0 3) := by
      simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, derivativeBracket, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_unit_mul_add_add_le_max w hu2 (hG 3) (hNegZetaComboBound 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 c) 3 = (-ζ) * scaledDeletedRowMinor D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-derivativeBracket D c 0 2) + 0 * 0 := by
      simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, reorderCoordinates, derivativeBracket, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_unit_mul_add_add_le_max w hu1 (hG 3) (hn 0 2) h0 hZeroBound)

theorem translation_selection_max_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hNonzero : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    maxCoordValuation w (reorderCoordinates (algebraMap K F y) 2 c) = maxCoordValuation w c ∧
      max (normalizedBracketSup D w (reorderCoordinates (algebraMap K F y) 2 c)) (normalizedCubicMinorSup D w δ (reorderCoordinates (algebraMap K F y) 2 c)) ≤
        max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : reorderCoordinates (algebraMap K F y) 2 c = selectedColumn c (algebraMap K F y) (2, false) := by
    simp [selectedColumn, swapPairsIf]
  have hN : maxCoordValuation w (reorderCoordinates (algebraMap K F y) 2 c) = maxCoordValuation w c := by
    rw [hch]; exact valuation_selection_norm w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, selection_generator_bound D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := translation_selection_sup_bound hR K w δ h2 hap hζ
  have hpos := valuation_selection_difference w c (hNonzero 0)
  have hp3 : 0 < maxCoordValuation w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    selected_derivative_comparison D w δ c (hNonzero 0) hζ hD (valuation_selected_difference_bound w δ h2 hap hζ h4) k
  unfold normalizedCubicMinor
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : normalizedCubicMinor D w δ c k' ≤ normalizedCubicMinorSup D w δ c := Finset.le_sup (f := normalizedCubicMinor D w δ c) (Finset.mem_univ k')
    unfold normalizedCubicMinor at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have hValFactor : maxCoordValuation w c * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) = normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [hValFactor]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem valuation_opposite_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro hAssumption
    by_contra hClosed3
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, hAssumption]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy hClosed3) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, hAssumption] at h
    exact lt_irrefl _ h
  · intro hClosed3
    by_contra hAssumption
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, hClosed3]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx hAssumption) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, hClosed3] at h
    exact lt_irrefl _ h

theorem valuation_nonopposite_pair_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (selectionIndex3 q 0)) < maxCoordValuation w a) (h1 : w (a (selectionIndex3 q 1)) < maxCoordValuation w a) :
    firstPairMaxRatio w (selectedColumn a ζ q) < 1 := by
  unfold firstPairMaxRatio
  rw [div_lt_one₀ (valuation_selection_difference w _ (selection_coordinate_identity_of_ne a hζ ha q 0)), max_lt_iff,
    valuation_selection_coordinate2 w a hζ, valuation_selection_coordinate2 w a hζ, valuation_selection_norm w a hζ]
  exact ⟨h0, h1⟩

theorem opposite_pair_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : NondegenerateSolution D a) (s : Bool) :
    octicDifference (selectedColumn a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [selectedColumn, swapPairsIf, reorderCoordinates, octicDifference]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [selectedColumn, swapPairsIf, reorderCoordinates, swapPairs3, octicDifference]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem nonopposite_pair_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : NondegenerateSolution D a)
    (s : Bool) (hq : IsAdmissibleBlock D w δ (selectedColumn a ζ (2, s))) (k : Fin 4) :
    ¬ (w (kleinFourPermute k a 0) ≠ maxCoordValuation w a ∧ w (kleinFourPermute k a 2) ≠ maxCoordValuation w a) := by
  have hle : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨hPermZero2, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : maxCoordValuation w a = w (a hPermZero2) := hk
  have key : ¬ (w (a 0) ≠ maxCoordValuation w a ∧ w (a 2) ≠ maxCoordValuation w a) ∧
      ¬ (w (a 1) ≠ maxCoordValuation w a ∧ w (a 3) ≠ maxCoordValuation w a) := by
    unfold IsAdmissibleBlock at hq
    split_ifs at hq with hem
    · have hNonzero : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ firstPairMaxRatio w (selectedColumn a ζ c) < 1 :=
        fun c hc h => hc (derivative_pair_bound w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact hNonzero (1, false) (by cases s <;> decide)
          (valuation_nonopposite_pair_bound w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact hNonzero (1, true) (by cases s <;> decide)
          (valuation_nonopposite_pair_bound w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := valuation_selection_difference w _ (selection_coordinate_identity_of_ne a hζ hs.ne (2, s) 0)
      unfold normalizedOcticDifference at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), opposite_pair_derivative_bound a hζ hs s,
        valuation_selection_norm w a hζ] at hnb
      have hUnitRatioLe : w (a 1 ^ 8 + a 2 ^ 8) < maxCoordValuation w a ^ 8 := by rw [← hs.eq]; exact hnb
      have hCrossEq2 := valuation_opposite_pair_bound w _ _ _ (hle 0) (hle 3) hnb
      have hSuccOneTwo := valuation_opposite_pair_bound w _ _ _ (hle 1) (hle 2) hUnitRatioLe
      have hAllEq4 : ¬ (w (a 0) ≠ maxCoordValuation w a ∧ w (a 1) ≠ maxCoordValuation w a ∧ w (a 2) ≠ maxCoordValuation w a ∧
          w (a 3) ≠ maxCoordValuation w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases hPermZero2
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact hAllEq4 ⟨h0, fun h => h2 (hSuccOneTwo.mp h), h2, fun h => h0 (hCrossEq2.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact hAllEq4 ⟨fun h => h3 (hCrossEq2.mp h), h1, fun h => h1 (hSuccOneTwo.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [kleinFourPermute] using hA, by simpa [kleinFourPermute] using hB⟩
  · exact key.2 ⟨by simpa [kleinFourPermute] using hA, by simpa [kleinFourPermute] using hB⟩
  · exact key.1 ⟨by simpa [kleinFourPermute, swapPairs3] using hB, by simpa [kleinFourPermute, swapPairs3] using hA⟩
  · exact key.2 ⟨by simpa [kleinFourPermute] using hB, by simpa [kleinFourPermute] using hA⟩

theorem valuation_pair_max_comparison {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem max_eq_of_threshold_le2 {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem sup_eq_of_permuted_max_eq (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem scaled_max_eq_of_max_eq {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : size2 E ≤ size2 c) :
    size2 (max x c) = size2 (max y c) := by
  have key : ∀ t : Γ, t ≤ E → size2 (max t c) = size2 c := fun t ht => by
    by_cases hRealTwoNonneg : t = 0
    · rw [hRealTwoNonneg, max_eq_right zero_le]
    · rw [dim_max hRealTwoNonneg hc]
      exact max_eq_right (le_trans (dim_le_of_le3 hRealTwoNonneg ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem four_coordinate_eq_of_relations {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    kleinFourPermute k a 0 ^ 8 + kleinFourPermute k a 3 ^ 8 = kleinFourPermute k a 1 ^ 8 + kleinFourPermute k a 2 ^ 8 := by
  fin_cases k <;> simp [kleinFourPermute, swapPairs3] <;>
    first | linear_combination heq | linear_combination -heq

theorem four_coordinate_pair_identity {F : Type} [Field F] (a : Fin 4 → F) (hNonzero : ∀ j, a j ≠ 0)
    (k j : Fin 4) : kleinFourPermute k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [kleinFourPermute, swapPairs3, hNonzero]

theorem selection_factor_coordinate_identity {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    reorderCoordinates ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [reorderCoordinates]

theorem selection_coordinate_reconstruction {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    kleinFourPermute k (reorderCoordinates ζ 1 a) = reorderCoordinates ζ 1 (kleinFourPermute (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [kleinFourPermute, reorderCoordinates, swapPairs3]

theorem selection_factor_cancel_of_ne_zero {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    kleinFourPermute 0 (reorderCoordinates ζ 2 a) = reorderCoordinates ζ 2 (kleinFourPermute 0 a) ∧
    kleinFourPermute 1 (reorderCoordinates ζ 2 a) = ζ • reorderCoordinates ζ⁻¹ 2 (kleinFourPermute 3 a) ∧
    kleinFourPermute 2 (reorderCoordinates ζ 2 a) = reorderCoordinates ζ 2 (kleinFourPermute 2 a) ∧
    kleinFourPermute 3 (reorderCoordinates ζ 2 a) = ζ • reorderCoordinates ζ⁻¹ 2 (kleinFourPermute 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [kleinFourPermute, reorderCoordinates, swapPairs3, hζ]

theorem fin_four_eta {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem translation_coordinate_reconstruction (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNonzero : ∀ j, c j ≠ 0) :
    max (chartBound5 D w δ (reorderCoordinates ζ 1 c)) (w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2) =
      max (chartBound5 D w δ c) (w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2) := by
  rw [selection_factor_coordinate_identity]
  have hnA := (selection_sup_bound D w δ c).2.1
  unfold chartBound5
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, fin_four_eta]
  by_cases h0 : w (c 0) = maxCoordValuation w c
  · rw [if_pos h0, if_pos h0, selected_specialization_comparison]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w (c 1) = maxCoordValuation w c
    · rw [if_pos h1]
      by_cases hTwoMulLt2 : w (c 2) = maxCoordValuation w c
      · rw [if_pos hTwoMulLt2]
        have hb := translation_selected_pair_bound hR D w δ h2 hap c heq hNonzero
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 hTwoMulLt2
        refine valuation_pair_max_comparison w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [if_neg hTwoMulLt2]
    · rw [if_neg h1, if_pos (valuation_selected_pair_product w c heq h0 h1)]

theorem translation_opposite_pair_comparison (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNonzero : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ maxCoordValuation w c ∧ w (c 2) ≠ maxCoordValuation w c)) :
    max (chartBound5 D w δ (reorderCoordinates (algebraMap K F y) 2 c)) (w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2) =
      max (chartBound5 D w δ c) (w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := translation_selection_max_bound hR D w δ h2 hap c hNonzero y hy
  have hFirstNe5 : reorderCoordinates (algebraMap K F y) 2 c 0 = c 0 := by simp [reorderCoordinates]
  have hb2 : reorderCoordinates (algebraMap K F y) 2 c 2 = c 2 := by simp [reorderCoordinates]
  unfold chartBound5
  rw [hnA, hFirstNe5, hb2]
  by_cases h0 : w (c 0) = maxCoordValuation w c
  · rw [if_pos h0, if_pos h0]
    obtain ⟨u, hu, hb⟩ := translation_selected_square_bound hR D w δ h2 hap c heq hNonzero y hy h0
    exact valuation_pair_max_comparison w _ _ _ _ u hu hb
  · have hTwoMulLt2 : w (c 2) = maxCoordValuation w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [if_neg h0, if_neg h0, if_pos hTwoMulLt2, if_pos hTwoMulLt2]
    obtain ⟨u, hu, hb⟩ := translation_selected_product_bound hR D w δ h2 hap c heq hNonzero y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) hTwoMulLt2
    exact valuation_pair_max_comparison w _ _ _ _ u hu hb

theorem translation_selected_max_comparison (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNonzero : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ maxCoordValuation w c ∧ w (c 2) ≠ maxCoordValuation w c)) :
    max (chartBound5 D w δ (algebraMap K F y' • reorderCoordinates (algebraMap K F y) 2 c))
        (w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2) =
      max (chartBound5 D w δ c) (w 2 * max (normalizedBracketSup D w c) (normalizedCubicMinorSup D w δ c) ^ 2) := by
  have hColNonzero : ∀ j, reorderCoordinates (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [reorderCoordinates, hNonzero, hy0]
  have hDiffSquare : reorderCoordinates (algebraMap K F y) 2 c 0 ^ 8 + reorderCoordinates (algebraMap K F y) 2 c 3 ^ 8 =
      reorderCoordinates (algebraMap K F y) 2 c 1 ^ 8 + reorderCoordinates (algebraMap K F y) 2 c 2 ^ 8 := by
    have hYEighth : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : reorderCoordinates (algebraMap K F y) 2 c 0 = c 0 := by simp [reorderCoordinates]
    have e1 : reorderCoordinates (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [reorderCoordinates]
    have e2 : reorderCoordinates (algebraMap K F y) 2 c 2 = c 2 := by simp [reorderCoordinates]
    have hValFactor : reorderCoordinates (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [reorderCoordinates]
    rw [e0, e1, e2, hValFactor]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * hYEighth
  have hF := selected_sup_comparison D w δ h2 hap _ hColNonzero y' hy' hDiffSquare
  have hle := (translation_selection_max_bound hR D w δ h2 hap c hNonzero y hy).2
  have hF' := max_eq_of_threshold_le2 hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact translation_opposite_pair_comparison hR D w δ h2 hap c heq hNonzero y hy hx

theorem selected_generator_max_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D a e k = e (k.succAbove 0) * derivativeBracket D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * derivativeBracket D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * derivativeBracket D a (k.succAbove 0) (k.succAbove 1) := by
  unfold deletedRowDerivativeMinor derivativeBracket
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem selected_c_var_max_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedRowDerivativeMinor D a b k - deletedRowDerivativeMinor D a b' k = deletedRowDerivativeMinor D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [selected_generator_max_eq, selected_generator_max_eq, selected_generator_max_eq]
  unfold derivativeBracket
  ring

theorem selected_specialization_max_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (deletedRowDerivativeMinor D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
  rw [selected_generator_max_eq]
  have hp : ∀ i j, w (derivativeBracket D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * derivativeBracket D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem valuation_selected_norm_comparison {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem max_div_right (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]

theorem normalized_selection_max_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : maxCoordValuation w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (normalizedCubicMinor D w δ' a k) (normalizedBracketSup D w a) = max (normalizedCubicMinor D w δ a k) (normalizedBracketSup D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ maxCoordValuation w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * maxCoordValuation w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = maxCoordValuation w a := one_mul _
  have hb : w (scaledDeletedRowMinor D δ' a k - scaledDeletedRowMinor D δ a k) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
    have e1 : scaledDeletedRowMinor D δ' a k - scaledDeletedRowMinor D δ a k =
        4 * deletedRowDerivativeMinor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold scaledDeletedRowMinor
      rw [← selected_c_var_max_eq D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : normalizedBracketSup D w a * maxCoordValuation w a ^ 3 =
        maxCoordValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
      unfold normalizedBracketSup
      rw [show maxCoordValuation w a ^ 3 = maxCoordValuation w a ^ 2 * maxCoordValuation w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (deletedRowDerivativeMinor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (maxCoordValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) :=
        mul_le_mul' h4 (selected_specialization_max_eq D w a _ _ he k)
      _ = _ := one_mul _
  have hc := valuation_selected_norm_comparison w _ _ _ hb
  have hN : maxCoordValuation w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold normalizedCubicMinor
  calc max (w (scaledDeletedRowMinor D δ' a k) / maxCoordValuation w a ^ 3) (normalizedBracketSup D w a) =
        max (w (scaledDeletedRowMinor D δ' a k) / maxCoordValuation w a ^ 3) (normalizedBracketSup D w a * maxCoordValuation w a ^ 3 / maxCoordValuation w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (scaledDeletedRowMinor D δ' a k)) (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) / maxCoordValuation w a ^ 3 :=
        (max_div_right _ _ _).symm
    _ = max (w (scaledDeletedRowMinor D δ a k)) (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) / maxCoordValuation w a ^ 3 := by rw [hc]
    _ = max (w (scaledDeletedRowMinor D δ a k) / maxCoordValuation w a ^ 3) (normalizedBracketSup D w a * maxCoordValuation w a ^ 3 / maxCoordValuation w a ^ 3) :=
        max_div_right _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem specialization_selection_sup_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a) (d : S.Dir) :
    size2 (max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a)) =
      size2 (max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a)) := by
  have hw : ∀ g, SameZeroAndDim (S.w d g) (S.projectedUnitValuation g) := fun g => packed_valuation_of_extension S d g
  have s1 := (packed_derivative_norm D hw a).max (packed_c_var D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.projectedUnitValuation 2 < 1 := S.small
  have h4 : S.projectedUnitValuation 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.projectedUnitValuation.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro h
    have h0 : S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a :=
      Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (normalizedCubicMinor D S.projectedUnitValuation (S.δ d) a k) (normalizedBracketSup D S.projectedUnitValuation a) =
      max (normalizedCubicMinor D S.projectedUnitValuation S.δ0 a k) (normalizedBracketSup D S.projectedUnitValuation a) := fun k =>
    normalized_selection_max_eq D S.projectedUnitValuation S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold normalizedCubicMinorSup
  rw [max_comm, max_comm (normalizedBracketSup D S.projectedUnitValuation a)]
  exact sup_eq_of_permuted_max_eq _ _ id Function.bijective_id _ key

theorem selection_dimension_transfer (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s)))
    (nd : ¬ SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s))) :
    size2 (max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, false))) (S.projectedUnitValuation 2 * X)) =
      size2 (max (chartBoundSup D (S.w d) (S.δ d) a) (S.projectedUnitValuation 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hDirTwoLt : S.w d 2 < 1 := by rw [valuation_dim_eq_of_specialization S d]; exact S.small
  have hAp := S.ap d
  have heq := hs.eq
  have hNonzero := hs.ne
  have hZetaNe4 : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (normalizedBracketSup D (S.w d) (kleinFourPermute k a)) (normalizedCubicMinorSup D (S.w d) (S.δ d) (kleinFourPermute k a)) ^ 2
      = S.w d 2 * max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (selection_sup_bound D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : selectedColumn a (algebraMap K F z) (i, false) = reorderCoordinates (algebraMap K F z) i a := by
    simp [selectedColumn, swapPairsIf]
  have key : max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a) ^ 2) =
      max (chartBoundSup D (S.w d) (S.δ d) a)
      (S.w d 2 * max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a) ^ 2) := by
    unfold chartBoundSup
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine sup_eq_of_permuted_max_eq _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k (reorderCoordinates (algebraMap K F z) 1 a))) _ =
        max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute (![0, 2, 1, 3] k) a)) _
      rw [selection_coordinate_reconstruction, ← hG (![0, 2, 1, 3] k)]
      exact translation_coordinate_reconstruction hR D _ _ hDirTwoLt hAp _ _ (four_coordinate_eq_of_relations a heq _)
        (four_coordinate_pair_identity a hNonzero _)
    · have hx : ∀ k, ¬ (S.w d (kleinFourPermute k a 0) ≠ maxCoordValuation (S.w d) (kleinFourPermute k a) ∧
          S.w d (kleinFourPermute k a 2) ≠ maxCoordValuation (S.w d) (kleinFourPermute k a)) := fun k => by
        rw [((selection_sup_bound D (S.w d) (S.δ d) a).1 k).1]
        exact nonopposite_pair_derivative_bound (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨hPermZero2, hbOneEq, hbTwoEq, hbThreeEq⟩ := selection_factor_cancel_of_ne_zero _ hZetaNe4 a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have hZInvPow8 : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have hCoordFacts := fun k => four_coordinate_eq_of_relations a heq k
      have hAnalyticRing := fun k => four_coordinate_pair_identity a hNonzero k
      refine sup_eq_of_permuted_max_eq _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 0 (reorderCoordinates (algebraMap K F z) 2 a))) _ =
          max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 0 a)) _
        rw [hPermZero2, ← hG 0]
        exact translation_opposite_pair_comparison hR D _ _ hDirTwoLt hAp _ (hCoordFacts 0) (hAnalyticRing 0) z hz (hx 0)
      · show max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 1 (reorderCoordinates (algebraMap K F z) 2 a))) _ =
          max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 3 a)) _
        rw [hbOneEq, hzi, ← hG 3]
        exact translation_selected_max_comparison hR D _ _ hDirTwoLt hAp _ (hCoordFacts 3) (hAnalyticRing 3) z⁻¹ z hZInvPow8 hz (hx 3)
      · show max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 2 (reorderCoordinates (algebraMap K F z) 2 a))) _ =
          max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 2 a)) _
        rw [hbTwoEq, ← hG 2]
        exact translation_opposite_pair_comparison hR D _ _ hDirTwoLt hAp _ (hCoordFacts 2) (hAnalyticRing 2) z hz (hx 2)
      · show max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 3 (reorderCoordinates (algebraMap K F z) 2 a))) _ =
          max (chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 1 a)) _
        rw [hbThreeEq, hzi, ← hG 1]
        exact translation_selected_max_comparison hR D _ _ hDirTwoLt hAp _ (hCoordFacts 1) (hAnalyticRing 1) z⁻¹ z hZInvPow8 hz (hx 1)
  have hTwoValNe10 : S.projectedUnitValuation 2 ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr two_ne_zero
  have hc : S.projectedUnitValuation 2 * X ≠ 0 := mul_ne_zero hTwoValNe10 hB.1
  refine scaled_max_eq_of_max_eq key hc ?_
  have hMNe13 : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (selection_specialization_bound S.projectedUnitValuation a hs)) (le_max_left _ _))
  have hMaxNeZero : max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (selection_specialization_bound (S.w d) a hs)) (le_max_left _ _))
  have x0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared
    rw [dif_neg h0, dif_neg (fun h => m0 h.choose h.choose_spec)]
  have hMaxSqLe : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have hDimSq : ∀ t : Γ, t ≠ 0 → size2 (t ^ 2) = 2 * size2 t := fun t ht => by
    rw [pow_two, dim_mul22 ht ht]; ring
  rw [valuation_dim_eq_of_specialization S d, dim_mul22 hTwoValNe10 (pow_ne_zero 2 hMaxNeZero), dim_mul22 hTwoValNe10 hB.1, hDimSq _ hMaxNeZero,
    specialization_selection_sup_eq S a hs d, ← hDimSq _ hMNe13]
  linarith [dim_le_of_le3 (pow_ne_zero 2 hMNe13) hMaxSqLe]

theorem selected_frame_dimension_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hd : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    size2 (max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hDirTwoLt : S.w d 2 < 1 := by rw [valuation_dim_eq_of_specialization S d]; exact S.small
  have hDirChoice2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hDirTwoLt (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have hComboIdentity2 := ((hDirChoice2 (i, s)).2 hq).2.1
  have hFirstNe5 := selection_coordinate_identity_of_ne a hζ hs.ne (i, s) 0
  have hem := valuation_selection_sum S.projectedUnitValuation _ hFirstNe5
  by_cases M0 : ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
  · have hChoiceEq : (i, s) = M0.choose := selection_dimension_comparison S a hζ hs d _ _ M0.choose_spec hq
    have hc : firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) < 1 := hChoiceEq ▸ M0.choose_spec
    have x0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
        max (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a)
          (normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold selectedPrimaryBoundSquared; rw [dif_neg h0, dif_pos M0, ← hChoiceEq]
    have nR : ¬ IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold IsAdmissibleBlock at nR
    rw [if_pos hc, selection_generator_bound D S.projectedUnitValuation a hζ hD] at nR
    have hPowFourLe4 : (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4 ≤
        selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) <
          firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4
            = ((firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (normalizedCubicMinor D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4
            = firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) ^ 2 *
              (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (normalizedFirstMinor D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := selection_nonzero_and_dim_eq hC hT S a z X hz hs d (i, s) hq hPowFourLe4
    have e0 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
        chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i, s)) := by
      unfold selectedSecondaryBound; rw [dif_neg h0, dif_pos M0, ← hChoiceEq]
    rw [hComboIdentity2, secondary_bound_eq_ite, if_neg nd, e0]
    exact admissible_specialization_of_selection hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
        max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
      unfold selectedPrimaryBoundSquared; rw [dif_neg h0, dif_neg M0]
    have hPowFourLe4 : (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4 ≤
        selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (i, s)) * normalizedBracketSup D S.projectedUnitValuation a) ^ 4 ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := selection_nonzero_and_dim_eq hC hT S a z X hz hs d (i, s) hq hPowFourLe4
    have e0 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
      unfold selectedSecondaryBound; rw [dif_neg h0, dif_neg M0]
    have B := admissible_specialization_of_selection hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [selection_coordinate_identity] at B
    rw [hComboIdentity2, secondary_bound_eq_ite, if_neg nd, e0, derivative_permuted_coordinate D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [selection_coordinate_identity]
    · exact selection_dimension_transfer hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem fin_four_sup_eq_max (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem valuation_coordinate_max_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w ![c 0, c 2, c 1, c 3] = maxCoordValuation w c := by
  simp only [maxCoordValuation, fin_four_sup_eq_max]
  simp
  rw [max_left_comm (w (c 2))]

theorem valuation_coordinate_sup_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordValuation w (kleinFourPermute k c) = maxCoordValuation w c := by
  fin_cases k <;> simp [kleinFourPermute, swapPairs3, maxCoordValuation, fin_four_sup_eq_max] <;> ac_rfl

theorem derivative_coordinate_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : firstChartExpression D δ ![c 0, c 2, c 1, c 3] = firstChartExpression D δ c := by
  simp only [firstChartExpression, scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem generator_coordinate_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = maxCoordValuation w c ↔ w (c 2) ≠ maxCoordValuation w c) :
    chartBound5 D w δ ![c 0, c 2, c 1, c 3] = chartBound5 D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold chartBound5
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have xTwo4 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, valuation_coordinate_max_bound, derivative_coordinate_max_bound, x0, xTwo4]
  by_cases h0 : w (c 0) = maxCoordValuation w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = maxCoordValuation w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = maxCoordValuation w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem specialization_coordinate_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = maxCoordValuation w a ↔ w (a 2) ≠ maxCoordValuation w a)
    (hComboLe6 : w (a 0) = maxCoordValuation w a ↔ w (a 3) ≠ maxCoordValuation w a) :
    chartBoundSup D w δ ![a 0, a 2, a 1, a 3] = chartBoundSup D w δ a := by
  have hSupBound8 : ∀ k k' : Fin 4, kleinFourPermute k ![a 0, a 2, a 1, a 3] = kleinFourPermute k' a →
      chartBound5 D w δ (kleinFourPermute k ![a 0, a 2, a 1, a 3]) = chartBound5 D w δ (kleinFourPermute k' a) := by
    intro k k' e; rw [e]
  have e0 : kleinFourPermute 0 ![a 0, a 2, a 1, a 3] = ![(kleinFourPermute 0 a) 0, (kleinFourPermute 0 a) 2, (kleinFourPermute 0 a) 1,
      (kleinFourPermute 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : kleinFourPermute 1 ![a 0, a 2, a 1, a 3] = ![(kleinFourPermute 2 a) 0, (kleinFourPermute 2 a) 2, (kleinFourPermute 2 a) 1,
      (kleinFourPermute 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : kleinFourPermute 2 ![a 0, a 2, a 1, a 3] = ![(kleinFourPermute 1 a) 0, (kleinFourPermute 1 a) 2, (kleinFourPermute 1 a) 1,
      (kleinFourPermute 1 a) 3] := by funext i; fin_cases i <;> rfl
  have hValFactor : kleinFourPermute 3 ![a 0, a 2, a 1, a 3] = ![(kleinFourPermute 3 a) 0, (kleinFourPermute 3 a) 2, (kleinFourPermute 3 a) 1,
      (kleinFourPermute 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (kleinFourPermute k a 1) = maxCoordValuation w (kleinFourPermute k a) ↔ w (kleinFourPermute k a 2) ≠ maxCoordValuation w (kleinFourPermute k a)) := by
    intro k
    rw [valuation_coordinate_sup_bound]
    fin_cases k <;> simp only [kleinFourPermute, swapPairs3] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact hComboLe6
    · constructor
      · intro e e'; exact (hComboLe6.mp e') e
      · intro e; by_contra e'; exact e (hComboLe6.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold chartBoundSup
  rw [fin_four_sup_eq_max, fin_four_sup_eq_max, e0, e1, e2, hValFactor, generator_coordinate_max_bound D w δ _ (g 0),
    generator_coordinate_max_bound D w δ _ (g 2), generator_coordinate_max_bound D w δ _ (g 1),
    generator_coordinate_max_bound D w δ _ (g 3)]
  rw [max_left_comm (chartBound5 D w δ (kleinFourPermute 2 a))]

theorem valuation_pair_max_bound3 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = maxCoordValuation w a) :
    ∃ j, j ≠ k ∧ w (a j) = maxCoordValuation w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < maxCoordValuation w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = maxCoordValuation w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < maxCoordValuation w a ^ 8 → w y < maxCoordValuation w a ^ 8 → w t < maxCoordValuation w a ^ 8 →
      w (x + y - t) < maxCoordValuation w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hkCases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem valuation_pair_sup_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (hKNeL2 : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < maxCoordValuation w a) :
    w (a k) = maxCoordValuation w a ∧ w (a l) = maxCoordValuation w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = maxCoordValuation w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := valuation_pair_max_bound3 w a heq t ht'
  have mem : ∀ m, w (a m) = maxCoordValuation w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem valuation_scaled_coordinate_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : firstPairMaxRatio w b < 1) : w (b 0) < maxCoordValuation w b ∧ w (b 1) < maxCoordValuation w b := by
  have h0 : 0 < maxCoordValuation w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [firstPairMaxRatio, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem specialization_scaled_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : NondegenerateSolution D a) (s : Bool)
    (hq : firstPairMaxRatio w (selectedColumn a ζ (1, s)) < 1) :
    chartBoundSup D w δ (selectedColumn a ζ (1, false)) = chartBoundSup D w δ a := by
  have hc : selectedColumn a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := valuation_scaled_coordinate_bound w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [valuation_coordinate_max_bound] at p0 p2
    have hZeroLt2 : w (a 0) < maxCoordValuation w a := p0
    have p2' : w (a 2) < maxCoordValuation w a := p2
    obtain ⟨hbOne2, hbThree⟩ := valuation_pair_sup_bound w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact hZeroLt2
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact specialization_coordinate_max_bound D w δ a ⟨fun _ => p2'.ne, fun _ => hbOne2⟩
      ⟨fun e => absurd e hZeroLt2.ne, fun e => absurd hbThree e⟩
  · have hc' : selectedColumn a ζ (1, true) = swapPairs3 ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : maxCoordValuation w (swapPairs3 ![a 0, a 2, a 1, a 3]) = maxCoordValuation w a := by
      rw [show swapPairs3 ![a 0, a 2, a 1, a 3] = kleinFourPermute 2 ![a 0, a 2, a 1, a 3] from rfl,
        valuation_coordinate_sup_bound, valuation_coordinate_max_bound]
    obtain ⟨p1, hP1Spec⟩ := valuation_scaled_coordinate_bound w (swapPairs3 ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 hP1Spec
    have p1' : w (a 1) < maxCoordValuation w a := p1
    have hA3LtN : w (a 3) < maxCoordValuation w a := hP1Spec
    obtain ⟨hFirstEq12, hbTwo3⟩ := valuation_pair_sup_bound w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact hA3LtN)
    exact specialization_coordinate_max_bound D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd hbTwo3 e⟩
      ⟨fun _ => hA3LtN.ne, fun _ => hFirstEq12⟩

theorem fin_four_sup_scale_comparison (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, size2 (max (u k) c) = size2 (max (v k) c)) :
    size2 (max (Finset.univ.sup u) c) = size2 (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (max_eq_zero_iff.mp e).2
  have f : ∀ x y : Γ, size2 (max (max x y) c) = max (size2 (max x c)) (size2 (max y c)) := fun x y => by
    rw [← dim_max (ne x) (ne y), max_max_max_comm, max_self]
  rw [fin_four_sup_eq_max, fin_four_sup_eq_max, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem valuation_scaled_sup_comparison {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem val_nat_mul_pow_le_one {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact valuation_scaled_sup_comparison w c

theorem val_eq_one_of_pow_eight_eq_neg_one4 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem valuation_scaled_max_comparison {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := val_eq_one_of_pow_eight_eq_neg_one4 w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := val_nat_mul_pow_le_one w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have hMulLe33 : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp hMulLe33

theorem translation_scaled_max_comparison (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := val_eq_one_of_pow_eight_eq_neg_one4 w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (valuation_scaled_max_comparison w h2 hζ)
  have hMulLe33 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [hMulLe33] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have hFourLeTwo : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le hFourLeTwo ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have hAddRule2 := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp hAddRule2
  rw [add_neg_cancel, h0, w.map_neg, max_self] at hAddRule2
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact hAddRule2) hp
  have hTwoNe18 : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hLogDerivLe2 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self hTwoNe18, mul_one]
  have hTwoNe2 : (2 : F) ≠ 0 := fun e => hTwoNe18 (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ hTwoNe2
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE hLogDerivLe2

theorem dim_nat_pow2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, dim_coe5]
    simp
  | succ n ih =>
    rw [pow_succ, dim_mul22 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem specialization_dimension_transfer {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) :
    max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * size2 (max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a)) ≤ size2 X := by
  have hw : ∀ g, SameZeroAndDim (S.w d g) (S.projectedUnitValuation g) := packed_valuation_of_extension S d
  have hnA : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
    have h' : S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    unfold normalizedBracketSup
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.bracket_ne_zero 0 1 (by decide)) (le_antisymm h zero_le)
  have hMulLe33 : S.projectedUnitValuation 8 ≤ 1 := by
    have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, normalizedCubicMinor D S.projectedUnitValuation (S.δ d) a k ≤ max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) := by
    intro k
    have hH := specialization_generator_bound S d a k
    have h1 : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) a k) ≤
        max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
      have e : scaledDeletedRowMinor D (S.δ d) a k = (scaledDeletedRowMinor D (S.δ d) a k - scaledDeletedRowMinor D S.δ0 a k) + scaledDeletedRowMinor D S.δ0 a k := by ring
      rw [e]
      refine (S.projectedUnitValuation.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.projectedUnitValuation 8 * normalizedBracketSup D S.projectedUnitValuation a ≤ 1 * normalizedBracketSup D S.projectedUnitValuation a := mul_le_mul_left hMulLe33 _
          _ = normalizedBracketSup D S.projectedUnitValuation a := one_mul _
          _ ≤ max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) := le_max_left _ _
      · have h3 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) = normalizedCubicMinor D S.projectedUnitValuation S.δ0 a k * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
          rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [normalizedCubicMinor, div_eq_mul_inv]
    calc S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) a k) * (maxCoordValuation S.projectedUnitValuation a ^ 3)⁻¹ ≤
        max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) * maxCoordValuation S.projectedUnitValuation a ^ 3 * (maxCoordValuation S.projectedUnitValuation a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) a ≤ max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have hMaxProperty : SameZeroAndDim (max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a))
      (max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) a)) :=
    (packed_derivative_norm D hw a).max (packed_c_var D hw (S.δ d) a)
  have hM' : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) a) ≠ 0 := fun e => hep (max_eq_zero_iff.mp e).1
  have hle : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation (S.δ d) a) ≤ max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt hMaxProperty.1.mp hM', ?_⟩
  rw [hMaxProperty.2]
  have l1 := dim_le_of_le3 hM' hle
  have hMNe13 : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ≠ 0 := fun e => hep (max_eq_zero_iff.mp e).1
  have hx : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    rw [selectedPrimaryBoundSquared, dif_neg h0, dif_neg (fun ⟨q, hq⟩ => m0 q hq)]
  have hDimLe19 := dim_le_of_le3 (pow_ne_zero 4 hMNe13) (hx ▸ hB.2.2.1)
  rw [dim_nat_pow2 hMNe13, dim_nat_pow2 hB.1] at hDimLe19
  push_cast at hDimLe19
  linarith

theorem sup_reindex_equiv {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem swap_pairs_eq_comp2 {F : Type} (c : Fin 4 → F) : swapPairs3 c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem specialization_swap_pairs_sup {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : scaledDeletedRowMinor D δ (swapPairs3 c) k = scaledDeletedRowMinor D δ c (k + 2) := by
  unfold scaledDeletedRowMinor
  congr 1
  fin_cases k <;> simp only [deletedRowDerivativeMinor, Matrix.det_fin_three] <;>
    simp [swapPairs3, Fin.succAbove] <;> ring

theorem swap_pairs_coordinate {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    kleinFourPermute k (swapPairs3 c) = kleinFourPermute (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem derivative_swap_pairs_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    normalizedBracketSup D w (swapPairs3 c) = normalizedBracketSup D w c ∧ normalizedCubicMinorSup D w δ (swapPairs3 c) = normalizedCubicMinorSup D w δ c ∧
      chartBoundSup D w δ (swapPairs3 c) = chartBoundSup D w δ c := by
  have hA : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := valuation_coordinate_sup_bound w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold normalizedBracketSup
    rw [hA, swap_pairs_eq_comp2]
    exact congrArg (· / maxCoordValuation w c ^ 2) (sup_reindex_equiv
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)))
  · have hm : normalizedCubicMinor D w δ (swapPairs3 c) = fun k => normalizedCubicMinor D w δ c (k + 2) := by
      funext k; simp only [normalizedCubicMinor, hA, specialization_swap_pairs_sup]
    unfold normalizedCubicMinorSup
    rw [hm]
    exact sup_reindex_equiv (Equiv.addRight (2 : Fin 4)) (normalizedCubicMinor D w δ c)
  · unfold chartBoundSup
    simp only [swap_pairs_coordinate]
    exact sup_reindex_equiv (Equiv.addRight (2 : Fin 4)) (fun k => chartBound5 D w δ (kleinFourPermute k c))

theorem generator_swap_pairs_coordinate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (hDZeta : D ζ = 0) (a : Fin 4 → F) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 0 + ζ ^ 2 * (scaledDeletedRowMinor D δ a 0 + ζ ^ 4 * (a 3 * derivativeBracket D a 1 2 + a 1 * derivativeBracket D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * derivativeBracket D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * derivativeBracket D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * derivativeBracket D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * derivativeBracket D a 2 3 ∧
      scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 1 + ζ * (scaledDeletedRowMinor D δ a 3 - ζ ^ 4 * (a 1 * derivativeBracket D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * derivativeBracket D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * derivativeBracket D a 0 2 ∧
      scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 + ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 * (a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * derivativeBracket D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * derivativeBracket D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * derivativeBracket D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * derivativeBracket D a 0 1 ∧
      scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * derivativeBracket D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * derivativeBracket D a 0 2 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, reorderCoordinates]
  simp [Fin.succAbove, hDZeta]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem specialization_swap_pairs_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hDZeta : D ζ = 0) (hRootAux10 : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (hNonzero : ∀ i, a i ≠ 0) :
    w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 0 + ζ ^ 2 * (scaledDeletedRowMinor D δ a 0 + ζ ^ 4 * (a 3 * derivativeBracket D a 1 2 + a 1 * derivativeBracket D a 2 3)))
        ≤ w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) ∧
      w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 1 + ζ * (scaledDeletedRowMinor D δ a 3 - ζ ^ 4 * (a 1 * derivativeBracket D a 0 2)))
        ≤ w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) ∧
      w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 + ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 * (a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1)))
        ≤ w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) ∧
      w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2)))
        ≤ w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) := by
  have hnA : maxCoordValuation w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hComboLe8 : ∀ i j, w (derivativeBracket D a i j) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := fun i j => by
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd hMulLe33 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd hMulLe33 (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * maxCoordValuation w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * maxCoordValuation w a := fun i => by
    rw [map_mul]; exact mul_le_mul' hRootAux10 (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * maxCoordValuation w a →
      w (c * x * derivativeBracket D a i j) ≤ w 2 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (hComboLe8 i j)).trans (le_of_eq ?_)
    rw [one_mul, show maxCoordValuation w a ^ 3 = maxCoordValuation w a ^ 2 * maxCoordValuation w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have hNegZetaLe : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have hOneLeOne : w (1 : F) ≤ 1 := by rw [map_one]
  have hNegOneLe2 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, hValFactor⟩ := generator_swap_pairs_coordinate D δ ζ hDZeta a
  rw [e0, e1, e2, hValFactor]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ hNegZetaLe (hη 3))
      (term _ _ _ _ hNegZetaLe (hη 1))) (term _ _ _ _ hNegZetaLe (hE 3))) (term _ _ _ _ hNegZetaLe (hE 1))
  · exact w.map_add_le (term _ _ _ _ hOneLeOne (hη 1)) (term _ _ _ _ hOneLeOne (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ hNegZetaLe (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ hNegZetaLe (hE 3))
  · exact w.map_add_le (term _ _ _ _ hNegOneLe2 (hη 3)) (term _ _ _ _ hNegOneLe2 (hE 3))

theorem valuation_swap_pairs_coordinate {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem valuation_swap_pairs_max2 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem derivative_swap_pairs_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    scaledDeletedRowMinor D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, reorderCoordinates]
  ring

theorem generator_swap_pairs_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaledDeletedRowMinor D δ ![a 2, a 3, a 0, a 1] 0 = scaledDeletedRowMinor D δ a 2 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem specialization_swap_pairs_max {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hDZeta : D ζ = 0) (hRootAux10 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : NondegenerateSolution D a) (hq : firstPairMaxRatio w (reorderCoordinates ζ 2 a) < 1) :
    size2 (max (chartBound5 D w δ (kleinFourPermute 2 (reorderCoordinates ζ 2 a))) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) =
      size2 (max (chartBound5 D w δ (kleinFourPermute 2 a)) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) := by
  have hz := valuation_swap_pairs_coordinate w ζ hζ
  have hZetaFour : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : reorderCoordinates ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : maxCoordValuation w (reorderCoordinates ζ 2 a) = maxCoordValuation w a := by
    rw [hb]; simp only [maxCoordValuation, fin_four_sup_eq_max]; simp [hz]; ac_rfl
  obtain ⟨hZeroLt, hDimNeg2⟩ := valuation_scaled_coordinate_bound w (reorderCoordinates ζ 2 a) (hs.ne 0) hq
  rw [hnb] at hZeroLt hDimNeg2
  have hAZeroLt2 : w (a 0) < maxCoordValuation w a := hZeroLt
  have hAThreeLt : w (a 3) < maxCoordValuation w a := by
    have e : w ((reorderCoordinates ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at hDimNeg2
  obtain ⟨e1, e2⟩ := valuation_pair_sup_bound w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact hAZeroLt2
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hAThreeLt)
  have hNormNe12 : maxCoordValuation w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : kleinFourPermute 2 (reorderCoordinates ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : kleinFourPermute 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : maxCoordValuation w (kleinFourPermute 2 (reorderCoordinates ζ 2 a)) = maxCoordValuation w a := by rw [valuation_coordinate_sup_bound, hnb]
  have hNormPermute : maxCoordValuation w (kleinFourPermute 2 a) = maxCoordValuation w a := valuation_coordinate_sup_bound w a 2
  have hu1 : chartBound5 D w δ (kleinFourPermute 2 (reorderCoordinates ζ 2 a)) = maxCoordValuation w a * w (firstChartExpression D δ (kleinFourPermute 2 (reorderCoordinates ζ 2 a))) := by
    unfold chartBound5; rw [hnc, if_pos]; rw [hc]; exact e2
  have hValPermuteTwo : chartBound5 D w δ (kleinFourPermute 2 a) = maxCoordValuation w a * w (firstChartExpression D δ (kleinFourPermute 2 a)) := by
    unfold chartBound5; rw [hNormPermute, if_pos]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have hComboLe8 : ∀ i j, w (derivativeBracket D a i j) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := fun i j => by
    unfold normalizedBracketSup; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNormNe12)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (scaledDeletedRowMinor D δ a k) ≤ normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3 := fun k => by
    have h1 : normalizedCubicMinor D w δ a k ≤ normalizedCubicMinorSup D w δ a := Finset.le_sup (f := normalizedCubicMinor D w δ a) (Finset.mem_univ k)
    calc w (scaledDeletedRowMinor D δ a k) = normalizedCubicMinor D w δ a k * maxCoordValuation w a ^ 3 := by
          rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hNormNe12)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * maxCoordValuation w a ^ 3 := ⟨_, rfl⟩
  have hTermTwoBound : w (scaledDeletedRowMinor D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have hProdComboBound : ∀ i j l, w (a i * derivativeBracket D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (derivativeBracket D a j l) ≤ maxCoordValuation w a * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) := mul_le_mul' (ha i) (hComboLe8 j l)
      _ = normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
          rw [show maxCoordValuation w a ^ 3 = maxCoordValuation w a * maxCoordValuation w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, hDZetaMul, -⟩ := specialization_swap_pairs_coordinate D w δ h2 hA ζ hζ hDZeta hRootAux10 a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = scaledDeletedRowMinor D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at hDZetaMul
  rw [← hm] at hTermTwoBound
  have hEBoundTwo : w e ≤ w 2 * G := hDZetaMul.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have hEBound4 : w e ≤ G := hEBoundTwo.trans (mul_le_of_le_one_left' h2.le)
  have hValLe45 : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (hProdComboBound 1 0 3) (hProdComboBound 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w hTermTwoBound (by rw [map_mul, hZetaFour, one_mul]; exact hValLe45)
  have hComboIdentity3 : a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1 = a 0 * derivativeBracket D a 1 3 := by simp only [derivativeBracket]; ring
  have hp1 : derivativeBracket D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * derivativeBracket D a 1 3 := by
    simp [derivativeBracket, hDZeta]; ring
  have hp2 : derivativeBracket D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * derivativeBracket D a 0 3 := by
    simp [derivativeBracket, hDZeta]; ring
  have hp3 : derivativeBracket D ![a 2, a 3, a 0, a 1] 1 3 = -derivativeBracket D a 1 3 := by simp [derivativeBracket]
  have hComboSwap : derivativeBracket D ![a 2, a 3, a 0, a 1] 2 3 = derivativeBracket D a 0 1 := by simp [derivativeBracket]
  have hb2 : scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : firstChartExpression D δ (kleinFourPermute 2 (reorderCoordinates ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * derivativeBracket D a 1 3) * (ζ * derivativeBracket D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold firstChartExpression; rw [derivative_swap_pairs_max, hb2, hp1, hp2]; rfl
  have hA2 : firstChartExpression D δ (kleinFourPermute 2 a) =
      (m ^ 2 + a 3 * a 0 * (-derivativeBracket D a 1 3) * derivativeBracket D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold firstChartExpression; rw [generator_swap_pairs_max, ← hm, hp3, hComboSwap]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * derivativeBracket D a 1 3) +
      ζ ^ 4 * ((a 0 * derivativeBracket D a 1 3) * (a 3 * derivativeBracket D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (firstChartExpression D δ (kleinFourPermute 2 (reorderCoordinates ζ 2 a)) - ζ ^ 4 * firstChartExpression D δ (kleinFourPermute 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1) +
      ζ ^ 4 * (a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1)) * hComboIdentity3
  have hTBound : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' hTermTwoBound (hProdComboBound 0 1 3)
      · rw [map_mul, hZetaFour, one_mul, map_mul]; exact mul_le_mul' (hProdComboBound 0 1 3) (hProdComboBound 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX hEBound4
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' hEBoundTwo hEBound4
  have hCompare15 : maxCoordValuation w a * w (firstChartExpression D δ (kleinFourPermute 2 (reorderCoordinates ζ 2 a)) - ζ ^ 4 * firstChartExpression D δ (kleinFourPermute 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < maxCoordValuation w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 hNormNe12)
    rw [← mul_le_mul_iff_left₀ pos]
    calc maxCoordValuation w a * w (firstChartExpression D δ (kleinFourPermute 2 (reorderCoordinates ζ 2 a)) - ζ ^ 4 * firstChartExpression D δ (kleinFourPermute 2 a)) * maxCoordValuation w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show maxCoordValuation w a ^ 7 = maxCoordValuation w a ^ 6 * maxCoordValuation w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := hTBound
      _ = w 2 * M ^ 2 * maxCoordValuation w a ^ 6 := by
          rw [hG, pow_two, show maxCoordValuation w a ^ 6 = maxCoordValuation w a ^ 3 * maxCoordValuation w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, hValPermuteTwo, ← hM, valuation_swap_pairs_max2 w _ _ _ _ _ hZetaFour hCompare15]

theorem valuation_pair_cross_term {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem valuation_pair_square_term {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem derivative_pair_cross_term {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    scaledDeletedRowMinor D δ (kleinFourPermute 3 b) 0 = -scaledDeletedRowMinor D δ b 3 ∧ scaledDeletedRowMinor D δ (kleinFourPermute 1 b) 0 = -scaledDeletedRowMinor D δ b 1 := by
  constructor <;> simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, Fin.succAbove] <;> ring

theorem derivative_pair_square_term {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hDZeta : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (firstChartExpression D δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a)) - ζ ^ 3 * firstChartExpression D δ (kleinFourPermute 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))) ^ 2 -
        2 * (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))) *
          (ζ * scaledDeletedRowMinor D δ a 1 + ζ ^ 5 * (a 3 * derivativeBracket D a 0 2)) +
        2 * ζ ^ 2 * scaledDeletedRowMinor D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaledDeletedRowMinor D δ a 1 * (a 3 * derivativeBracket D a 0 2) := by
  obtain ⟨h3, -⟩ := derivative_pair_cross_term D δ (reorderCoordinates ζ 2 a)
  obtain ⟨-, h1⟩ := derivative_pair_cross_term D δ a
  have e1 : firstChartExpression D δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * derivativeBracket D a 0 2 * derivativeBracket D a 0 3) := by
    rw [firstChartExpression, h3]
    have c0 : kleinFourPermute 3 (reorderCoordinates ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : kleinFourPermute 3 (reorderCoordinates ζ 2 a) 1 = a 2 := rfl
    have c2 : kleinFourPermute 3 (reorderCoordinates ζ 2 a) 2 = ζ * a 3 := rfl
    have hPermThree : kleinFourPermute 3 (reorderCoordinates ζ 2 a) 3 = a 0 := rfl
    simp only [derivativeBracket, c0, c1, c2, hPermThree, Derivation.leibniz, hDZeta, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : firstChartExpression D δ (kleinFourPermute 1 a) * a 1 ^ 7 =
      scaledDeletedRowMinor D δ a 1 ^ 2 - a 0 * a 3 * derivativeBracket D a 0 2 * derivativeBracket D a 2 3 := by
    rw [firstChartExpression, h1]
    have c0 : kleinFourPermute 1 a 0 = a 1 := rfl
    have c1 : kleinFourPermute 1 a 1 = a 0 := rfl
    have c2 : kleinFourPermute 1 a 2 = a 3 := rfl
    have hPermThree : kleinFourPermute 1 a 3 = a 2 := rfl
    simp only [derivativeBracket, c0, c1, c2, hPermThree]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [derivativeBracket] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - scaledDeletedRowMinor D δ a 1 ^ 2)) * hζ

theorem specialization_pair_term_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hDZeta : D ζ = 0) (hRootAux10 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : NondegenerateSolution D a) (hq : firstPairMaxRatio w (reorderCoordinates ζ 2 a) < 1) :
    size2 (max (chartBound5 D w δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a))) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) =
      size2 (max (chartBound5 D w δ (kleinFourPermute 1 a)) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) := by
  have hNonzero := hs.ne
  have valuation_eighth_root_neg_one2 := valuation_pair_cross_term w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at valuation_eighth_root_neg_one2; exact zero_ne_one valuation_eighth_root_neg_one2
  have hpos : 0 < maxCoordValuation w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : maxCoordValuation w a ≠ 0 := hpos.ne'
  have hBlockNorm : maxCoordValuation w (reorderCoordinates ζ 2 a) = maxCoordValuation w a := by
    simp only [maxCoordValuation, fin_four_sup_eq_max]
    simp [reorderCoordinates, valuation_eighth_root_neg_one2]
    ac_rfl
  obtain ⟨p0, p1⟩ := valuation_scaled_coordinate_bound w (reorderCoordinates ζ 2 a) (hNonzero 0) hq
  rw [hBlockNorm] at p0 p1
  have hZeroLt2 : w (a 0) < maxCoordValuation w a := p0
  have hA3LtN : w (a 3) < maxCoordValuation w a := by
    have e : reorderCoordinates ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, valuation_eighth_root_neg_one2, one_mul] at p1
  obtain ⟨hbOne2, -⟩ := valuation_pair_sup_bound w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact hZeroLt2
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hA3LtN)
  have c0 : w (kleinFourPermute 3 (reorderCoordinates ζ 2 a) 0) = maxCoordValuation w a := by
    show w (ζ * a 1) = maxCoordValuation w a
    rw [map_mul, valuation_eighth_root_neg_one2, one_mul, hbOne2]
  have n1 : chartBound5 D w δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a)) = maxCoordValuation w a * w (firstChartExpression D δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a))) := by
    rw [chartBound5, valuation_coordinate_sup_bound, hBlockNorm, if_pos c0]
  have hNormNe11 : chartBound5 D w δ (kleinFourPermute 1 a) = maxCoordValuation w a * w (firstChartExpression D δ (kleinFourPermute 1 a)) := by
    rw [chartBound5, valuation_coordinate_sup_bound, if_pos (show w (kleinFourPermute 1 a 0) = maxCoordValuation w a from hbOne2)]
  rw [n1, hNormNe11]
  congr 1
  set M := max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) with hM
  have hm : w (scaledDeletedRowMinor D δ a 1) ≤ M * maxCoordValuation w a ^ 3 := by
    calc w (scaledDeletedRowMinor D δ a 1) = normalizedCubicMinor D w δ a 1 * maxCoordValuation w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * maxCoordValuation w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := normalizedCubicMinor D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * derivativeBracket D a 0 2) ≤ M * maxCoordValuation w a ^ 3 := by
    have hComboLe8 : w (derivativeBracket D a 0 2) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
      rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * derivativeBracket D a 0 2) = w (a 3) * w (derivativeBracket D a 0 2) := map_mul _ _ _
      _ ≤ maxCoordValuation w a * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) hComboLe8
      _ = normalizedBracketSup D w a * maxCoordValuation w a ^ 3 := by
          rw [show maxCoordValuation w a ^ 3 = maxCoordValuation w a ^ 2 * maxCoordValuation w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * maxCoordValuation w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * maxCoordValuation w a ^ 3 with hQ
  have hE : w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))) ≤
      w 2 * Q :=
    (specialization_swap_pairs_coordinate D w δ h2 hA ζ hζ hDZeta hRootAux10 a hNonzero).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hDiffLe10 : w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * scaledDeletedRowMinor D δ a 1 + ζ ^ 5 * (a 3 * derivativeBracket D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, valuation_eighth_root_neg_one2, one_mul]; exact hm)
      (by rw [map_mul, map_pow, valuation_eighth_root_neg_one2, one_pow, one_mul]; exact hp)
  have hR : w ((scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))) ^ 2 -
        2 * (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))) *
          (ζ * scaledDeletedRowMinor D δ a 1 + ζ ^ 5 * (a 3 * derivativeBracket D a 0 2)) +
        2 * ζ ^ 2 * scaledDeletedRowMinor D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaledDeletedRowMinor D δ a 1 * (a 3 * derivativeBracket D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE hDiffLe10
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hDiffLe10) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, valuation_eighth_root_neg_one2, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, valuation_eighth_root_neg_one2, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (firstChartExpression D δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a)) - ζ ^ 3 * firstChartExpression D δ (kleinFourPermute 1 a)) * maxCoordValuation w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (derivative_pair_square_term D δ ζ hζ hDZeta a (hNonzero 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, valuation_eighth_root_neg_one2, one_pow, one_mul, hbOne2] at e
    rw [e]
    exact hR
  have key : maxCoordValuation w a * w (firstChartExpression D δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a)) - ζ ^ 3 * firstChartExpression D δ (kleinFourPermute 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := maxCoordValuation w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (firstChartExpression D δ (kleinFourPermute 3 (reorderCoordinates ζ 2 a)) - ζ ^ 3 * firstChartExpression D δ (kleinFourPermute 1 a)) * maxCoordValuation w a ^ 7 := by
          rw [show maxCoordValuation w a ^ 7 = maxCoordValuation w a * maxCoordValuation w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * maxCoordValuation w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [valuation_pair_square_term w _ _ _ _ key, map_mul, map_pow, valuation_eighth_root_neg_one2, one_pow, one_mul]

theorem four_coordinate_cross_term_identity {F : Type} [Field F] (x0 x1 xTwo4 xThree z derivFactor crossTerm2 pairValue m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + xThree ^ 8 = x1 ^ 8 + xTwo4 ^ 8)
    (hp : x0 * derivFactor - x1 * crossTerm2 + xThree * pairValue = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * crossTerm2 - xThree * pairValue))) ^ 2 +
        -(z ^ 2 * derivFactor) * (xTwo4 ^ 8 * (z * x1) * (z * crossTerm2) +
          (x0 ^ 8 - (z * xThree) ^ 8) * x0 * -(z ^ 2 * derivFactor)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + derivFactor * (xTwo4 ^ 8 * xThree * pairValue + (x0 ^ 8 - x1 ^ 8) * x0 * derivFactor)) =
    2 * (x0 ^ 8 * m * derivFactor - z ^ 4 * x1 * xTwo4 ^ 8 * derivFactor * crossTerm2 + z ^ 4 * x0 * xThree ^ 8 * derivFactor ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * derivFactor)) := by
  linear_combination
    (x0 * (pairValue ^ 2 * x0 ^ 6 * xThree ^ 2 * z ^ 4 - 2 * pairValue * crossTerm2 * x0 ^ 6 * x1 * xThree * z ^ 4 +
      2 * pairValue * m * x0 ^ 6 * xThree + crossTerm2 ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * crossTerm2 * m * x0 ^ 6 * x1 -
      derivFactor ^ 2 * xThree ^ 8 * z ^ 4)) * hz +
    (-(derivFactor ^ 2 * x0 * z ^ 4)) * heq +
    (-(pairValue * x0 ^ 7 * xThree * z ^ 4) + crossTerm2 * x0 ^ 7 * x1 * z ^ 4 + derivFactor * x0 ^ 8 * z ^ 4 -
      derivFactor * xTwo4 ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem valuation_cross_term_bound {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem valuation_cross_term_max_bound {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem specialization_cross_term_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hDZeta : D ζ = 0) (hRootAux10 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : NondegenerateSolution D a) (hq : firstPairMaxRatio w (reorderCoordinates ζ 2 a) < 1) :
    size2 (max (chartBound5 D w δ (kleinFourPermute 0 (reorderCoordinates ζ 2 a))) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) =
      size2 (max (chartBound5 D w δ (kleinFourPermute 0 a)) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) := by
  have hwz := valuation_cross_term_max_bound w ζ hζ
  have heq := hs.eq
  set N := maxCoordValuation w a with hNSpec
  set M := max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) with hMDef
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hNormNe12 : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have hComboLe8 : ∀ i j, w (derivativeBracket D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : normalizedBracketSup D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
      rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hNormNe12)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (scaledDeletedRowMinor D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := normalizedCubicMinor D w δ a) (Finset.mem_univ k)
    have e : normalizedCubicMinor D w δ a k * N ^ 3 = w (scaledDeletedRowMinor D δ a k) := by
      rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hNormNe12)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have hTwoValNe9 : w 2 ≤ 1 := h2.le
  have hnb : maxCoordValuation w (reorderCoordinates ζ 2 a) = N := by
    simp only [hNSpec, maxCoordValuation, fin_four_sup_eq_max]
    simp [reorderCoordinates, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := valuation_scaled_coordinate_bound w (reorderCoordinates ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have hZeroLt2 : w (a 0) < N := p0
  have hA3LtN : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, hbTwo3⟩ := valuation_pair_sup_bound w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact hZeroLt2
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hA3LtN)
  have hValPermuteZero : chartBound5 D w δ (kleinFourPermute 0 a) = N * w (secondChartExpression D δ a) := by
    rw [show kleinFourPermute 0 a = a from rfl]
    unfold chartBound5
    rw [if_neg hZeroLt2.ne, if_pos hbTwo3]
  have hValPermuteScaled : chartBound5 D w δ (kleinFourPermute 0 (reorderCoordinates ζ 2 a)) = N * w (secondChartExpression D δ (reorderCoordinates ζ 2 a)) := by
    rw [show kleinFourPermute 0 (reorderCoordinates ζ 2 a) = reorderCoordinates ζ 2 a from rfl]
    unfold chartBound5
    rw [hnb, show (reorderCoordinates ζ 2 a) 0 = a 0 from rfl, show (reorderCoordinates ζ 2 a) 2 = a 2 from rfl,
      if_neg hZeroLt2.ne, if_pos hbTwo3]
  have thirdCombo : derivativeBracket D (reorderCoordinates ζ 2 a) 1 3 = -(ζ ^ 2 * derivativeBracket D a 1 3) := by
    simp [derivativeBracket, reorderCoordinates, Derivation.leibniz, hDZeta]
    ring
  have firstCombo : derivativeBracket D (reorderCoordinates ζ 2 a) 0 1 = ζ * derivativeBracket D a 0 3 := by
    simp [derivativeBracket, reorderCoordinates, Derivation.leibniz, hDZeta]
    ring
  have hp : a 0 * derivativeBracket D a 1 3 - a 1 * derivativeBracket D a 0 3 + a 3 * derivativeBracket D a 0 1 = 0 := by
    simp only [derivativeBracket]
    ring
  obtain ⟨-, -, hE, -⟩ := specialization_swap_pairs_coordinate D w δ h2 hA ζ hζ hDZeta hRootAux10 a hs.ne
  set e := scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 + ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 *
    (a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1)) with he
  have hmb : scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 = e - ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 *
      (a 1 * derivativeBracket D a 0 3 - a 3 * derivativeBracket D a 0 1)) := by
    rw [he]
    ring
  have hdiff : secondChartExpression D δ (reorderCoordinates ζ 2 a) - ζ ^ 4 * secondChartExpression D δ a =
      (2 * (a 0 ^ 8 * scaledDeletedRowMinor D δ a 2 * derivativeBracket D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * derivativeBracket D a 1 3 * derivativeBracket D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * derivativeBracket D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 * a 0 * derivativeBracket D a 1 3))) / a 2 ^ 14 := by
    rw [← four_coordinate_cross_term_identity (a 0) (a 1) (a 2) (a 3) ζ (derivativeBracket D a 1 3) (derivativeBracket D a 0 3) (derivativeBracket D a 0 1)
      (scaledDeletedRowMinor D δ a 2) e hζ heq hp]
    unfold secondChartExpression octicDifference
    rw [thirdCombo, firstCombo, hmb]
    simp only [reorderCoordinates, Matrix.cons_val]
    ring
  have hPowRearrange : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 * a 0 * derivativeBracket D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← hPowRearrange]
    exact mul_le_mul' (hai 0) (hComboLe8 1 3)
  have hEBoundTwoMN : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have hEBoundMN : w e ≤ M * N ^ 3 := hEBoundTwoMN.trans (mul_le_of_le_one_left' hTwoValNe9)
  have hDataZ : w (e - 2 * ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 * a 0 * derivativeBracket D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ hEBoundMN ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' hTwoValNe9).trans hY
  have hS : w (a 0 ^ 8 * scaledDeletedRowMinor D δ a 2 * derivativeBracket D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * derivativeBracket D a 1 3 * derivativeBracket D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * derivativeBracket D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (scaledDeletedRowMinor D δ a 2) * w (derivativeBracket D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (hComboLe8 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (derivativeBracket D a 1 3) * w (derivativeBracket D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (hComboLe8 1 3)) (hComboLe8 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (derivativeBracket D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (hComboLe8 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * scaledDeletedRowMinor D δ a 2 * derivativeBracket D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * derivativeBracket D a 1 3 * derivativeBracket D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * derivativeBracket D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 * a 0 * derivativeBracket D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (scaledDeletedRowMinor D δ a 2 - ζ ^ 4 * a 0 * derivativeBracket D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) hEBoundTwoMN) hDataZ
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (secondChartExpression D δ (reorderCoordinates ζ 2 a) - ζ ^ 4 * secondChartExpression D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, hbTwo3, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ hNormNe12,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr hNormNe12) 13)]
    exact hR
  rw [hValPermuteZero, hValPermuteScaled, valuation_cross_term_bound w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem valuation_cross_term_of_dominance {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem derivative_cross_term_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDeletedRowMinor D δ (kleinFourPermute 1 c) 2 = -scaledDeletedRowMinor D δ c 3 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [kleinFourPermute, Fin.succAbove]
  ring

theorem generator_cross_term_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDeletedRowMinor D δ (kleinFourPermute 3 c) 2 = -scaledDeletedRowMinor D δ c 1 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [kleinFourPermute, Fin.succAbove]
  ring

theorem scaled_coordinate_difference_identity {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem valuation_coordinate_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have hTwoZXBound : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have hYSubBound : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY hTwoZXBound
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY hYSubBound)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have hNoDense : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have hIotaTwo2 : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have hAZeroAOneBound : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le hNoDense hIotaTwo2) hAZeroAOneBound)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem valuation_scaled_difference_bound3 {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := valuation_cross_term_of_dominance w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, scaled_coordinate_difference_identity z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact valuation_coordinate_difference_bound w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem valuation_difference_max_bound {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem specialization_difference_max_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hDZeta : D ζ = 0) (hRootAux10 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : NondegenerateSolution D a) (hq : firstPairMaxRatio w (reorderCoordinates ζ 2 a) < 1) :
    size2 (max (chartBound5 D w δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a))) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) =
      size2 (max (chartBound5 D w δ (kleinFourPermute 3 a)) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) := by
  have wz := valuation_cross_term_of_dominance w hζ
  have hZetaNe4 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : maxCoordValuation w (reorderCoordinates ζ 2 a) = maxCoordValuation w a := by
    simp only [maxCoordValuation, fin_four_sup_eq_max]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := valuation_scaled_coordinate_bound w (reorderCoordinates ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have hThreeLtNorm : w (a 3) < maxCoordValuation w a := by
    have e : w (reorderCoordinates ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have hAZeroLt : w (a 0) < maxCoordValuation w a := q0
  obtain ⟨t1, -⟩ := valuation_pair_sup_bound w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact hAZeroLt
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hThreeLtNorm)
  have n1 : chartBound5 D w δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a)) = maxCoordValuation w a * w (secondChartExpression D δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a))) := by
    have c0 : w (kleinFourPermute 1 (reorderCoordinates ζ 2 a) 0) ≠ maxCoordValuation w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact hThreeLtNorm.ne
    have c2 : w (kleinFourPermute 1 (reorderCoordinates ζ 2 a) 2) = maxCoordValuation w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold chartBound5
    rw [valuation_coordinate_sup_bound, hb, if_neg c0, if_pos c2]
  have hValPermuteThree : chartBound5 D w δ (kleinFourPermute 3 a) = maxCoordValuation w a * w (secondChartExpression D δ (kleinFourPermute 3 a)) := by
    unfold chartBound5
    rw [valuation_coordinate_sup_bound, if_neg (show w (kleinFourPermute 3 a 0) ≠ maxCoordValuation w a from hThreeLtNorm.ne),
      if_pos (show w (kleinFourPermute 3 a 2) = maxCoordValuation w a from t1)]
  have hN : maxCoordValuation w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hComboLe8 : ∀ i j, w (derivativeBracket D a i j) ≤ max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) * maxCoordValuation w a ^ 2 := by
    intro i j
    have e : w (derivativeBracket D a i j) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
      unfold normalizedBracketSup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaledDeletedRowMinor D δ a 1) ≤ max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) * maxCoordValuation w a ^ 3 := by
    have e1 : normalizedCubicMinor D w δ a 1 ≤ normalizedCubicMinorSup D w δ a := Finset.le_sup (f := normalizedCubicMinor D w δ a) (Finset.mem_univ 1)
    have e2 : w (scaledDeletedRowMinor D δ a 1) = normalizedCubicMinor D w δ a 1 * maxCoordValuation w a ^ 3 := by
      unfold normalizedCubicMinor
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (specialization_swap_pairs_coordinate D w δ h2 hA ζ hζ hDZeta hRootAux10 a hs.ne).2.2.2
  have hY' : w (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 + ζ * (scaledDeletedRowMinor D δ a 1 + ζ ^ 4 * (a 3 * derivativeBracket D a 0 2))) ≤
      w 2 * (max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) * maxCoordValuation w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hDZetaMul : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, hDZeta, smul_zero, add_zero, smul_eq_mul]
  have e1 : secondChartExpression D δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a)) = ((ζ * a 3) ^ 7 * (-scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold secondChartExpression octicDifference derivativeBracket
    rw [derivative_cross_term_comparison]
    rfl
  have hValFactor : secondChartExpression D δ (kleinFourPermute 3 a) = (a 3 ^ 7 * (-scaledDeletedRowMinor D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold secondChartExpression octicDifference derivativeBracket
    rw [generator_cross_term_comparison]
    rfl
  have hCoordNe := hs.ne 1
  have hB := valuation_scaled_difference_bound3 w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3) (scaledDeletedRowMinor D δ a 1)
    ((secondChartExpression D δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a)) + ζ ^ 3 * secondChartExpression D δ (kleinFourPermute 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a)) (maxCoordValuation w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (hComboLe8 0 2) (hComboLe8 2 3) hmi hY' (by
      rw [e1, hValFactor, hDZetaMul]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : maxCoordValuation w a * w (secondChartExpression D δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a)) + ζ ^ 3 * secondChartExpression D δ (kleinFourPermute 3 a)) ≤
      w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2 := by
    have hpos : 0 < maxCoordValuation w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc maxCoordValuation w a * w (secondChartExpression D δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a)) + ζ ^ 3 * secondChartExpression D δ (kleinFourPermute 3 a)) * maxCoordValuation w a ^ 13
        = w (secondChartExpression D δ (kleinFourPermute 1 (reorderCoordinates ζ 2 a)) + ζ ^ 3 * secondChartExpression D δ (kleinFourPermute 3 a)) * maxCoordValuation w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2 * maxCoordValuation w a ^ 13) := hB
      _ = w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2 * maxCoordValuation w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, hValPermuteThree, valuation_difference_max_bound w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem compare_scaled_values_of_ne_zero {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : size2 c ≤ size2 c')
    (h : size2 (max u c) = size2 (max v c)) : size2 (max u c') = size2 (max v c') := by
  have key : ∀ x : Γ, size2 (max x c') = max (size2 (max x c)) (size2 c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [dim_max hx hc', dim_max hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem four_coordinate_max_comparison {x0 x1 xTwo4 xThree hFirstMax6 secondMax y2 yThree c : Γ} (hc : c ≠ 0)
    (h0 : size2 (max x0 c) = size2 (max hFirstMax6 c)) (h1 : size2 (max x1 c) = size2 (max secondMax c))
    (h2 : size2 (max xTwo4 c) = size2 (max y2 c)) (h3 : size2 (max xThree c) = size2 (max yThree c)) :
    size2 (max (max x0 (max x1 (max xTwo4 xThree))) c) = size2 (max (max hFirstMax6 (max secondMax (max y2 yThree))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (max_eq_zero_iff.mp e).2
  have f : ∀ x y : Γ, size2 (max (max x y) c) = max (size2 (max x c)) (size2 (max y c)) := fun x y => by
    rw [← dim_max (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem specialization_four_max_comparison {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hDZeta : D ζ = 0) (hRootAux10 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : NondegenerateSolution D a) (hq : firstPairMaxRatio w (reorderCoordinates ζ 2 a) < 1)
    (hE : w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2 ≠ 0) :
    size2 (max (chartBoundSup D w δ (reorderCoordinates ζ 2 a)) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) =
      size2 (max (chartBoundSup D w δ a) (w 2 * max (normalizedBracketSup D w a) (normalizedCubicMinorSup D w δ a) ^ 2)) := by
  have e0 := specialization_cross_term_bound D w δ h2 hA ζ hζ hDZeta hRootAux10 a hs hq
  have e1 := specialization_difference_max_bound D w δ h2 hA ζ hζ hDZeta hRootAux10 a hs hq
  have e2 := specialization_swap_pairs_max D w δ h2 hA ζ hζ hDZeta hRootAux10 a hs hq
  have hValFactor := specialization_pair_term_bound D w δ h2 hA ζ hζ hDZeta hRootAux10 a hs hq
  unfold chartBoundSup
  rw [fin_four_sup_eq_max, fin_four_sup_eq_max]
  have r : max (chartBound5 D w δ (kleinFourPermute 0 a)) (max (chartBound5 D w δ (kleinFourPermute 1 a))
      (max (chartBound5 D w δ (kleinFourPermute 2 a)) (chartBound5 D w δ (kleinFourPermute 3 a)))) =
      max (chartBound5 D w δ (kleinFourPermute 0 a)) (max (chartBound5 D w δ (kleinFourPermute 3 a))
      (max (chartBound5 D w δ (kleinFourPermute 2 a)) (chartBound5 D w δ (kleinFourPermute 1 a)))) := by ac_rfl
  rw [r]
  exact four_coordinate_max_comparison hE e0 e1 e2 hValFactor

theorem uniform_dimension_of_selection_bounds (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hd : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1) :
    size2 (max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, false))) (S.projectedUnitValuation 2 * X)) =
      size2 (max (chartBoundSup D (S.w d) (S.δ d) a) (S.projectedUnitValuation 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDZeta : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [valuation_dim_eq_of_specialization S d]; exact S.small
  have hA := S.ap d
  have hRootAux10 := translation_scaled_max_comparison hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨hENe4, hfl⟩ := specialization_dimension_transfer S a z X hz hs hB d h0 m0
  have hRatioNe22 : X ≠ 0 := hB.1
  have hTwoValNe9 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [valuation_dim_eq_of_specialization S d]; exact mul_ne_zero hTwoValNe9 (pow_ne_zero 2 hENe4)
  have hc' : S.projectedUnitValuation 2 * X ≠ 0 := mul_ne_zero hTwoValNe9 hRatioNe22
  have hl : size2 (S.w d 2 * max (normalizedBracketSup D (S.w d) a) (normalizedCubicMinorSup D (S.w d) (S.δ d) a) ^ 2) ≤
      size2 (S.projectedUnitValuation 2 * X) := by
    rw [valuation_dim_eq_of_specialization S d, dim_mul22 hTwoValNe9 (pow_ne_zero 2 hENe4), dim_mul22 hTwoValNe9 hRatioNe22, pow_two, dim_mul22 hENe4 hENe4]
    linarith
  have hch : selectedColumn a (algebraMap K F z) (2, false) = reorderCoordinates (algebraMap K F z) 2 a := by
    simp [selectedColumn, swapPairsIf]
  rw [hch]
  cases s
  · have hq' : firstPairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact compare_scaled_values_of_ne_zero hc hc' hl
      (specialization_four_max_comparison D (S.w d) (S.δ d) h2 hA _ hζ hDZeta hRootAux10 a hs           hq' hc)
  · have hsa : NondegenerateSolution D (swapPairs3 a) := by
      have e : selectedColumn a (algebraMap K F z) (0, true) = swapPairs3 a := by simp [selectedColumn, swapPairsIf, reorderCoordinates]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : reorderCoordinates (algebraMap K F z) 2 (swapPairs3 a) = swapPairs3 (reorderCoordinates (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : selectedColumn a (algebraMap K F z) (2, true) = swapPairs3 (reorderCoordinates (algebraMap K F z) 2 a) := by
      simp [selectedColumn, swapPairsIf]
    have hq' : firstPairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) 2 (swapPairs3 a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, hDeltaSpec⟩ := derivative_swap_pairs_coordinate D (S.w d) (S.δ d) a
    have hTwoCond : S.w d 2 * max (normalizedBracketSup D (S.w d) (swapPairs3 a)) (normalizedCubicMinorSup D (S.w d) (S.δ d) (swapPairs3 a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := specialization_four_max_comparison D (S.w d) (S.δ d) h2 hA _ hζ hDZeta hRootAux10 (swapPairs3 a) hsa hq' hTwoCond
    rw [hf, (derivative_swap_pairs_coordinate D (S.w d) (S.δ d) (reorderCoordinates (algebraMap K F z) 2 a)).2.2, hep, hjm, hDeltaSpec] at key
    exact compare_scaled_values_of_ne_zero hc hc' hl key

theorem uniform_top_dimension_of_frame_data (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hd : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hExistsSmall3 : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    size2 (max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) =
      size2 (max (selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) := by
  have e0 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold selectedSecondaryBound
    rw [dif_neg h0, dif_neg (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have hDirData : selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) =
      chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) hExistsSmall3.choose) := by
    unfold selectedSecondaryBound
    rw [dif_neg hd, dif_pos hExistsSmall3]
  have hB0 := admissible_specialization_of_selection hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [selection_coordinate_identity] at hB0
  rw [e0, hDirData, ← hB0]
  have hq := hExistsSmall3.choose_spec
  generalize hExistsSmall3.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [derivative_permuted_coordinate D (S.w d) (S.δ d) a _ i s]
  have hiCases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hiCases with rfl | rfl | rfl
  · rw [selection_coordinate_identity]
  · rw [specialization_scaled_coordinate_bound D (S.w d) (S.δ d) a _ hs s hq]
  · exact uniform_dimension_of_selection_bounds hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end frame_reduction_uniform_top_dimension

theorem frame_reduction_uniform_top_dimension : Hypotheses2 UniformTopDimension := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hDirTwoLt : S.w d 2 < 1 := by rw [frame_reduction_uniform_top_dimension.valuation_dim_eq_of_specialization S d]; exact S.small
  have hBaseChoice := hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) S.small S.generatorPencil2 hζ hs
  have hDirChoice2 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hDirTwoLt (S.ap d) hζ hs
  have hTermData := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases stageValue : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, hValNe32⟩ := stageValue
    obtain ⟨s1, hs1⟩ := hTermData i0 ⟨t0, hValNe32⟩
    have e0 := ((hBaseChoice (i0, t0)).2 hValNe32).2.1
    have hDirData := ((hDirChoice2 (i0, s1)).2 hs1).2.1
    by_cases hNoWitness4 : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ∧
        frame_reduction_uniform_top_dimension.SmallPrimaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)
    · by_cases hExistsBad2 : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ∧
          frame_reduction_uniform_top_dimension.SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
      · obtain ⟨⟨hNoDense, t1⟩, r1, d1⟩ := hNoWitness4
        obtain ⟨⟨hIotaTwo2, t2⟩, r2, d2⟩ := hExistsBad2
        have f1 : hNoDense = i0 := ((hBaseChoice (i0, t0)).2 hValNe32).2.2 (hNoDense, t1) r1
        have f2 : hIotaTwo2 = i0 := ((hDirChoice2 (i0, s1)).2 hs1).2.2 (hIotaTwo2, t2) r2
        rw [((hBaseChoice (hNoDense, t1)).2 r1).2.1, ((hDirChoice2 (hIotaTwo2, t2)).2 r2).2.1, frame_reduction_uniform_top_dimension.secondary_bound_eq_ite,
          frame_reduction_uniform_top_dimension.secondary_bound_eq_ite, if_pos d1, if_pos d2, f1, f2]
        exact frame_reduction_uniform_top_dimension.dim_max_eq_of_packed (frame_reduction_uniform_top_dimension.c_var_swap_pairs S a _ d i0 t2 t1)
      · exact frame_reduction_uniform_top_dimension.frame_reduction_from_specialization hR hC hT S a z X hz hs hB d ⟨(i0, t0), hValNe32⟩
          (fun h => hExistsBad2 (h.mp hNoWitness4))
    · by_cases hExistsBad2 : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ∧
          frame_reduction_uniform_top_dimension.SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
      · exact frame_reduction_uniform_top_dimension.frame_reduction_from_specialization hR hC hT S a z X hz hs hB d ⟨(i0, t0), hValNe32⟩
          (fun h => hNoWitness4 (h.mpr hExistsBad2))
      · have n0 : ¬ frame_reduction_uniform_top_dimension.SmallPrimaryBound D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (i0, t0)) :=
          fun h => hNoWitness4 ⟨_, hValNe32, h⟩
        have nd : ¬ frame_reduction_uniform_top_dimension.SmallPrimaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i0, s1)) :=
          fun h => hExistsBad2 ⟨_, hs1, h⟩
        rw [e0, hDirData, frame_reduction_uniform_top_dimension.secondary_bound_eq_ite, frame_reduction_uniform_top_dimension.secondary_bound_eq_ite, if_neg n0, if_neg nd,
          frame_reduction_uniform_top_dimension.derivative_permuted_coordinate D (S.w d) (S.δ d) a _ i0 s1,
          frame_reduction_uniform_top_dimension.derivative_permuted_coordinate D S.projectedUnitValuation S.δ0 a _ i0 t0]
        exact frame_reduction_uniform_top_dimension.admissible_specialization_of_selection hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, hValNe32⟩) (fun q r h => hNoWitness4 ⟨q, r, h⟩)
  · by_cases hExistsDirBad : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
    · exact frame_reduction_uniform_top_dimension.selected_frame_dimension_bound hR hC hT S a z X hz hs hB d stageValue hExistsDirBad
    · have e0 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
          if h : ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 then
            chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) h.choose) else chartBoundSup D S.projectedUnitValuation S.δ0 a := by
        unfold selectedSecondaryBound; rw [dif_neg stageValue]
      have hDirData : selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 then
            chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) h.choose) else chartBoundSup D (S.w d) (S.δ d) a := by
        unfold selectedSecondaryBound; rw [dif_neg hExistsDirBad]
      by_cases M0 : ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
      · have hExistsQ : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, frame_reduction_uniform_top_dimension.generator_coordinate_bound S d _ M0.choose_spec⟩
        have hChoiceEq : hExistsQ.choose = M0.choose :=
          frame_reduction_uniform_top_dimension.derivative_pair_bound (S.w d) a _ hζ hs _ _ hExistsQ.choose_spec
            (frame_reduction_uniform_top_dimension.generator_coordinate_bound S d _ M0.choose_spec)
        rw [e0, hDirData, dif_pos M0, dif_pos hExistsQ, hChoiceEq]
        exact frame_reduction_uniform_top_dimension.admissible_specialization_of_selection hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨stageValue, Or.inl M0.choose_spec⟩) (fun q r _ => stageValue ⟨q, r⟩)
      · by_cases hExistsQ : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1
        · exact frame_reduction_uniform_top_dimension.uniform_top_dimension_of_frame_data hR hC hT S a z X hz hs hB d stageValue hExistsDirBad
            (fun q h => M0 ⟨q, h⟩) hExistsQ
        · rw [e0, hDirData, dif_neg M0, dif_neg hExistsQ]
          have := frame_reduction_uniform_top_dimension.admissible_specialization_of_selection hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨stageValue, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => stageValue ⟨q, r⟩)
          rwa [frame_reduction_uniform_top_dimension.selection_coordinate_identity] at this

end ArithmeticCore.OcticBounds
