/- Reading edition
Uses directional valuation estimates to propagate maxima to Gauss vertices and rule out
positive maxima for two families satisfying a cancellation bound.
-/

import P.Arithmetic.L.LexicographicValuationMaximumPrinciple

noncomputable section
namespace ArithmeticCore.GaussNorm.EdgeMaximumPrinciple
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.CoverLemmas ArithmeticCore.GaussNorm.ComplexDegreeBound

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem dim_le_of_le18 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  rcases (le_iff_dim_lt_or_eq_and_order_ge2 ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem lt_of_zero_or_dim_lt {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ size2 b < size2 a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((le_iff_dim_lt_or_eq_and_order_ge2 hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem valuations_add_eq_of_dim_lt (S : DirectionalValuationSystem 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.projectedUnitValuation h = 0 ∨ size2 (S.projectedUnitValuation h) < size2 (S.projectedUnitValuation g)) :
    S.projectedUnitValuation (g + h) = S.projectedUnitValuation g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := lt_of_zero_or_dim_lt ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.projectedUnitValuation.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (dir_lt_of_base_lt2 (S := S) d l)⟩

variable {base : Set F} {pairing_radical_bound : (F → F) → Set F}

theorem edge_interp_of_dim_eq_zero (C : Complex 2 K F D base pairing_radical_bound) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (htNeZero22 : t ≠ 0)
    (hT : g ∈ pairing_radical_bound ((C.S z).δ d) ∧ t ∈ pairing_radical_bound ((C.S z).δ d)) (h0 : size2 ((C.S z).projectedUnitValuation t) = 0) :
    ∃ len : ℝ, 0 < len ∧ adjustedDim (C.S z') g t k =
      adjustedDim (C.S z) g t k - len * (secondaryOrder ((C.S z).w d g) - k * min 0 (secondaryOrder ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have hlBound7 := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg hlBound7
  refine ⟨len, hlen, ?_⟩
  unfold adjustedDim
  rw [eg, hlBound7, h0, max_self]
  rcases le_total 0 (secondaryOrder ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ secondaryOrder ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (secondaryOrder ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem movement_nonneg_of_edge_max (C : Complex 2 K F D base pairing_radical_bound) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (htNeZero22 : t ≠ 0) (htBase : t ∈ base) (hT : g ∈ pairing_radical_bound ((C.S z).δ d) ∧ t ∈ pairing_radical_bound ((C.S z).δ d) ∧ t⁻¹ ∈ pairing_radical_bound ((C.S z).δ d))
    (hOrderVanish2 : size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → adjustedDim (C.S z') g t k ≤ adjustedDim (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, IsGeometricValuation K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ adjustedOrder (C.S z) g t k d := by
  have hDirTNe : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 htNeZero22
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := edge_interp_eq_sub_movement C he k hg0 htNeZero22 hT hOrderVanish2
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ adjustedOrder (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have hOrderNonneg15 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have hOrderNonneg14 := (hR' t (hR t htBase).1).2.2
    have hInvBound := (hR' t⁻¹ (hR t htBase).2).2.2
    rw [map_inv₀, valuation_order_inv2 (hDirTNe d)] at hInvBound
    have : secondaryOrder ((C.S z).w d t) = 0 := by omega
    unfold adjustedOrder; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact hOrderNonneg15
  · have hP : IsGeometricValuation K u := ⟨hu1, hu2⟩
    have hUnif3 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨hlBound7, hUSecond⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold adjustedOrder; rw [eg]
    rcases lt_trichotomy (size2 ((C.S z).projectedUnitValuation t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := hUSecond (lt_one_of_dim_neg9 (hDirTNe d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at hUnif3
      simpa using order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hUnif3
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := hUSecond (le_one_of_dim_nonpos_of_order_nonneg (hDirTNe d) (by rw [(C.S z).size, h]) (by rw [hOrderVanish2 h d]))
      rw [max_eq_left this, one_pow] at hUnif3
      simpa using order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hUnif3
    · rw [if_pos h, hlBound7]
      have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (one_lt_of_dim_pos (hDirTNe d) (by rw [(C.S z).size]; exact h))).le
      have := order_nonneg_of_dim_zero_le_one (un _ (inv_ne_zero htNeZero22)) (hu1 _) (hi1 h1)
      rw [map_inv₀, valuation_order_inv2 (un t htNeZero22)] at this
      have hOneLeU : 1 ≤ u t := one_le_of_dim_zero_order_nonpos (un t htNeZero22) (hu1 t) (by omega)
      rw [max_eq_right hOneLeU] at hUnif3
      rcases (le_iff_dim_lt_or_eq_and_order_ge2 (un g hg0) (pow_ne_zero _ (un t htNeZero22))).1 hUnif3 with h' | ⟨-, h'⟩
      · rw [hu1, dim_pow (un t htNeZero22), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [valuation_order_pow14 (un t htNeZero22)] at h'; omega

theorem order_lower_bound_of_edge_max (C : Complex 2 K F D base pairing_radical_bound) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (htNeZero22 : t ≠ 0) (htBase : t ∈ base) (hT : g ∈ pairing_radical_bound ((C.S z).δ d) ∧ t ∈ pairing_radical_bound ((C.S z).δ d))
    (h0 : size2 ((C.S z).projectedUnitValuation t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → adjustedDim (C.S z') g t k ≤ adjustedDim (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, IsGeometricValuation K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (secondaryOrder ((C.S z).w d t)) ≤ secondaryOrder ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := edge_interp_of_dim_eq_zero C he k hg0 htNeZero22 hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((secondaryOrder ((C.S z).w d g) - k * min 0 (secondaryOrder ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ secondaryOrder ((C.S z).w d g) - k * min 0 (secondaryOrder ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have hOrderNonneg15 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have hOrderNonneg14 := (hR' t (hR t htBase).1).2.2
    have : min 0 (secondaryOrder ((C.S z).w d t)) = 0 := min_eq_left hOrderNonneg14
    rw [this, mul_zero]; exact hOrderNonneg15
  · have hP : IsGeometricValuation K u := ⟨hu1, hu2⟩
    have hUnif3 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨hlBound7, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, hlBound7]
    rcases le_total 0 (secondaryOrder (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (le_one_of_dim_nonpos_of_order_nonneg (un t htNeZero22) (by rw [hu1]) h), one_pow] at hUnif3
      exact order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hUnif3
    · rw [min_eq_right h]
      rw [max_eq_right (one_le_of_dim_zero_order_nonpos (un t htNeZero22) (hu1 t) h)] at hUnif3
      rcases (le_iff_dim_lt_or_eq_and_order_ge2 (un g hg0) (pow_ne_zero _ (un t htNeZero22))).1 hUnif3 with h' | ⟨-, h'⟩
      · rw [hu1, dim_pow (un t htNeZero22), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [valuation_order_pow14 (un t htNeZero22)] at h'; exact h'

theorem movement_zero_of_nonneg (S : DirectionalValuationSystem 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ adjustedOrder S g t k d) : ∀ d, adjustedOrder S g t k d = 0 := by
  have fg := S.fin g
  have hFinite67 := S.fin t
  have fin : (Function.support fun d => adjustedOrder S g t k d).Finite := by
    refine (fg.union hFinite67).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [adjustedOrder, h.1, h.2])
  have sum : ∑ᶠ d, adjustedOrder S g t k d = 0 := by
    unfold adjustedOrder
    by_cases h : 0 < size2 (S.projectedUnitValuation t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (hFinite67.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => secondaryOrder (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section reorderCoordinates
variable (C : Complex 2 K F D base pairing_radical_bound) (shiftMap4 : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def vertexScore (z : C.V) : ℝ := if shiftMap4 (C.S z).δ0 = 0 then θ else adjustedDim (C.S z) (shiftMap4 (C.S z).δ0) t k

structure StructuralData : Prop where
  tm : ∀ δ, shiftMap4 δ ∈ pairing_radical_bound δ ∧ t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ
  indicator_mem_subalgebra : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → shiftMap4 δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), IsGeometricValuation K u → (∀ x, u (δ x) ≤ u x) → u (shiftMap4 δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).projectedUnitValuation (shiftMap4 ((C.S z).δ d) - shiftMap4 (C.S z).δ0) = 0 ∨
    size2 ((C.S z).projectedUnitValuation (shiftMap4 ((C.S z).δ d) - shiftMap4 (C.S z).δ0)) ≤ θ + k * max 0 (size2 ((C.S z).projectedUnitValuation t))
end reorderCoordinates

variable {C : Complex 2 K F D base pairing_radical_bound} {shiftMap4 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem valuations_eq_above_threshold (hF : StructuralData C shiftMap4 t k θ) {z : C.V} (h0 : shiftMap4 (C.S z).δ0 ≠ 0)
    (hM : θ < adjustedDim (C.S z) (shiftMap4 (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).projectedUnitValuation (shiftMap4 ((C.S z).δ d)) = (C.S z).projectedUnitValuation (shiftMap4 (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (shiftMap4 ((C.S z).δ d)) = (C.S z).w d' (shiftMap4 (C.S z).δ0) := by
  have := valuations_add_eq_of_dim_lt (C.S z) h0 (h := shiftMap4 ((C.S z).δ d) - shiftMap4 (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold adjustedDim at hM; linarith)
  rwa [add_sub_cancel] at this

theorem direction_interp_le_max_score (hF : StructuralData C shiftMap4 t k θ) (z : C.V) (d : (C.S z).Dir) (hd : shiftMap4 ((C.S z).δ d) ≠ 0) :
    adjustedDim (C.S z) (shiftMap4 ((C.S z).δ d)) t k ≤ max (vertexScore C shiftMap4 t k θ z) θ := by
  have e : shiftMap4 ((C.S z).δ d) = shiftMap4 (C.S z).δ0 + (shiftMap4 ((C.S z).δ d) - shiftMap4 (C.S z).δ0) := by ring
  have nd : (C.S z).projectedUnitValuation (shiftMap4 ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have hMapAdd := (C.S z).projectedUnitValuation.map_add (shiftMap4 (C.S z).δ0) (shiftMap4 ((C.S z).δ d) - shiftMap4 (C.S z).δ0)
  rw [← e] at hMapAdd
  unfold vertexScore adjustedDim
  rcases max_cases ((C.S z).projectedUnitValuation (shiftMap4 (C.S z).δ0)) ((C.S z).projectedUnitValuation (shiftMap4 ((C.S z).δ d) - shiftMap4 (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at hMapAdd
    by_cases h0 : shiftMap4 (C.S z).δ0 = 0
    · rw [h0, map_zero] at hMapAdd; exact absurd (le_antisymm hMapAdd zero_le') nd
    · rw [if_neg h0]
      have := dim_le_of_le18 nd ((Valuation.ne_zero_iff _).2 h0) hMapAdd
      exact le_max_of_le_left (by linarith)
  · rw [hm] at hMapAdd
    have hDiffNe : (C.S z).projectedUnitValuation (shiftMap4 ((C.S z).δ d) - shiftMap4 (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at hMapAdd; exact nd (le_antisymm hMapAdd zero_le')
    have l1 := dim_le_of_le18 nd hDiffNe hMapAdd
    rcases hF.cl z d with h | h
    · exact absurd h hDiffNe
    · exact le_max_of_le_right (by linarith)

theorem movement_zero_and_score_eq_at_max (hF : StructuralData C shiftMap4 t k θ) {z : C.V} (htNeZero22 : t ≠ 0) (htBase : t ∈ base)
    (hOrderVanish2 : size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0)
    (hM : θ < vertexScore C shiftMap4 t k θ z) (hmax : ∀ z', vertexScore C shiftMap4 t k θ z' ≤ vertexScore C shiftMap4 t k θ z) :
    (∀ d, adjustedOrder (C.S z) (shiftMap4 (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → vertexScore C shiftMap4 t k θ z' = vertexScore C shiftMap4 t k θ z := by
  have h0 : shiftMap4 (C.S z).δ0 ≠ 0 := fun h => by unfold vertexScore at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have hScoreEq : vertexScore C shiftMap4 t k θ z = adjustedDim (C.S z) (shiftMap4 (C.S z).δ0) t k := by unfold vertexScore; rw [if_neg h0]
  rw [hScoreEq] at hM hmax
  have cd := valuations_eq_above_threshold hF h0 hM
  have nd : ∀ d, shiftMap4 ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, adjustedDim (C.S z) (shiftMap4 ((C.S z).δ d)) t k = adjustedDim (C.S z) (shiftMap4 (C.S z).δ0) t k := fun d => by
    unfold adjustedDim; rw [(cd d).1]
  have hEdgeMax : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → adjustedDim (C.S z') (shiftMap4 ((C.S z).δ d)) t k ≤ adjustedDim (C.S z) (shiftMap4 ((C.S z).δ d)) t k := by
    intro d z' d' he
    have hDeltaEq : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, hDeltaEq]
    refine (direction_interp_le_max_score hF z' d' (hDeltaEq ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ adjustedOrder (C.S z) (shiftMap4 (C.S z).δ0) t k d := fun d => by
    have := movement_nonneg_of_edge_max C d k (nd d) htNeZero22 htBase (hF.tm _) hOrderVanish2 (hEdgeMax d)
      (fun R hR hR' => hF.indicator_mem_subalgebra R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold adjustedOrder at this ⊢; rwa [(cd d).2 d] at this
  have zero := movement_zero_of_nonneg (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (hScoreEq ▸ hmax z') ?_⟩
  have hDeltaEq : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := edge_interp_eq_sub_movement C he k (nd d) htNeZero22 (hF.tm _) hOrderVanish2
  have hZero : adjustedOrder (C.S z) (shiftMap4 ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold adjustedOrder at this ⊢; rwa [(cd d).2 d]
  rw [hZero, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := direction_interp_le_max_score hF z' d' (hDeltaEq ▸ nd d)
  rw [← hDeltaEq, e] at this
  rw [hScoreEq]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem exists_gauss_vertex_at_max (hF : StructuralData C shiftMap4 t k θ) (htNeZero22 : t ≠ 0) (htBase : t ∈ base)
    (hOrderVanish2 : ∀ z : C.V, ¬ isGaussVertex C t z → size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < vertexScore C shiftMap4 t k θ z) (hmax : ∀ z', vertexScore C shiftMap4 t k θ z' ≤ vertexScore C shiftMap4 t k θ z) {x0 : C.V} (hx0 : isGaussVertex C t x0) :
    ∃ x, isGaussVertex C t x ∧ vertexScore C shiftMap4 t k θ x = vertexScore C shiftMap4 t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, isGaussVertex C t x ∧ vertexScore C shiftMap4 t k θ x = vertexScore C shiftMap4 t k θ z) ∨ vertexScore C shiftMap4 t k θ y = vertexScore C shiftMap4 t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ hYY ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hWitness : isGaussVertex C t y
        · exact Or.inl ⟨y, hWitness, h⟩
        · obtain ⟨d, d', he⟩ := hYY
          right
          have := (movement_zero_and_score_eq_at_max hF htNeZero22 htBase (hOrderVanish2 y hWitness) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (vertex_path_connected C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem one_le_gauss_sub_const {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : DirectionalValuationSystem 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (hDimA : size2 (S.projectedUnitValuation A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ size2 (S.projectedUnitValuation B) ≤ M) (hs : S.projectedUnitValuation (A + B) ≤ 1) : B ≠ 0 ∧ size2 (S.projectedUnitValuation B) = M := by
  have hValANeZero : S.projectedUnitValuation A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.projectedUnitValuation B = 0 ∨ size2 (S.projectedUnitValuation B) < size2 (S.projectedUnitValuation A) := by
    by_cases hAltValNe : B = 0
    · exact Or.inl (by rw [hAltValNe, map_zero])
    · right; rcases hB with h | h
      · exact absurd h hAltValNe
      · rw [hDimA]; exact lt_of_le_of_ne h fun e => hc ⟨hAltValNe, e⟩
  have := (valuations_add_eq_of_dim_lt S hA lt).1
  rw [this] at hs
  have := dim_nonpos_of_le_one hValANeZero hs
  linarith

theorem false_of_max_attained_and_sum_small {altIndicator : (F → F) → F} (hF : StructuralData C shiftMap4 t 3 θ) (hF' : StructuralData C altIndicator t 3 θ) (hθ : θ < 0) (htNeZero22 : t ≠ 0)
    (htBase : t ∈ base) {x : C.V} (hx : isGaussVertex C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, vertexScore C shiftMap4 t 3 θ z ≤ M) (hY' : ∀ z, vertexScore C altIndicator t 3 θ z ≤ M)
    (hat : vertexScore C shiftMap4 t 3 θ x = M ∨ vertexScore C altIndicator t 3 θ x = M)
    (hs : (C.S x).projectedUnitValuation (t ^ 7 * shiftMap4 (C.S x).δ0 + altIndicator (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.projectedUnitValuation t = 1 := gauss_value_parameter hx
  have hDimT : size2 (S.projectedUnitValuation t) = 0 := by rw [t1, dim_one15]
  have hDirTNe : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 htNeZero22
  have hSquareInterp : ∀ g : F, adjustedDim S g t 3 = size2 (S.projectedUnitValuation g) := fun g => by unfold adjustedDim; rw [hDimT, max_self, mul_zero, sub_zero]
  have hScoreDim : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → vertexScore C G t 3 θ x = size2 (S.projectedUnitValuation (G S.δ0)) := fun G h => by
    unfold vertexScore; rw [if_neg h, hSquareInterp]
  have hScoreDichotomy : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ size2 (S.projectedUnitValuation (G S.δ0)) ≤ vertexScore C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (hScoreDim G h).ge
  have hTSeventhMul : ∀ g : F, S.projectedUnitValuation (t ^ 7 * g) = S.projectedUnitValuation g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨hEqHalvesNe, hDimEqM, hAltNe, hAltDim⟩ : shiftMap4 S.δ0 ≠ 0 ∧ size2 (S.projectedUnitValuation (shiftMap4 S.δ0)) = M ∧ altIndicator S.δ0 ≠ 0 ∧ size2 (S.projectedUnitValuation (altIndicator S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : shiftMap4 S.δ0 ≠ 0 := fun e => by unfold vertexScore at h; rw [if_pos e] at h; linarith
      have hm : size2 (S.projectedUnitValuation (shiftMap4 S.δ0)) = M := by rw [← hScoreDim _ h0]; exact h
      have := both S (A := t ^ 7 * shiftMap4 S.δ0) (B := altIndicator S.δ0) (mul_ne_zero (pow_ne_zero _ htNeZero22) h0) (by rw [hTSeventhMul, hm]) hM
        (by rcases hScoreDichotomy altIndicator with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : altIndicator S.δ0 ≠ 0 := fun e => by unfold vertexScore at h; rw [if_pos e] at h; linarith
      have hm : size2 (S.projectedUnitValuation (altIndicator S.δ0)) = M := by rw [← hScoreDim _ h0]; exact h
      have := both S (A := altIndicator S.δ0) (B := t ^ 7 * shiftMap4 S.δ0) h0 hm hM
        (by rcases hScoreDichotomy shiftMap4 with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [hTSeventhMul]; exact e.trans (hY x))) (by rwa [add_comm])
      have hEqHalvesNe : shiftMap4 S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨hEqHalvesNe, by rw [← hTSeventhMul]; exact this.2, h0, hm⟩
  have placeOrders : ∀ (G : (F → F) → F), StructuralData C G t 3 θ → G S.δ0 ≠ 0 → size2 (S.projectedUnitValuation (G S.δ0)) = M →
      (∀ z, vertexScore C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (secondaryOrder (S.w d t)) ≤ secondaryOrder (S.w d (G S.δ0)) := by
    intro G hG hNeZero97 hGDim hGAux d
    have hM' : θ < adjustedDim S (G S.δ0) t 3 := by rw [hSquareInterp, hGDim]; linarith
    have cd := valuations_eq_above_threshold hG hNeZero97 hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact hNeZero97 ((Valuation.zero_iff _).1 this.symm)
    have := order_lower_bound_of_edge_max C d 3 nd htNeZero22 htBase ⟨(hG.tm _).1, (hG.tm _).2.1⟩ hDimT (fun z' d' he => by
        have hDeltaEq : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [hDeltaEq]
        refine (direction_interp_le_max_score hG z' d' (hDeltaEq ▸ nd)).trans (max_le (hGAux z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← hDeltaEq, hSquareInterp, (cd d).1, hGDim])
      (fun R hR hR' => hG.indicator_mem_subalgebra R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have hBaseResult := placeOrders shiftMap4 hF hEqHalvesNe hDimEqM hY
  have hAltResult := placeOrders altIndicator hF' hAltNe hAltDim hY'
  have hAltOrder : ∀ d, secondaryOrder (S.w d (altIndicator S.δ0)) = 7 * secondaryOrder (S.w d t) + secondaryOrder (S.w d (shiftMap4 S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * shiftMap4 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ htNeZero22) hEqHalvesNe)
    have hAltValNe : S.w d (altIndicator S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 hAltNe
    have hProdOrder : secondaryOrder (S.w d (t ^ 7 * shiftMap4 S.δ0)) = 7 * secondaryOrder (S.w d t) + secondaryOrder (S.w d (shiftMap4 S.δ0)) := by
      rw [map_mul, map_pow, valuation_order_mul24 (pow_ne_zero _ (hDirTNe d)) ((Valuation.ne_zero_iff _).2 hEqHalvesNe), valuation_order_pow14 (hDirTNe d)]; push_cast; ring
    rw [← hProdOrder]
    by_contra hNonzero
    have la : size2 (S.w d (t ^ 7 * shiftMap4 S.δ0)) = M := by rw [S.size, hTSeventhMul, hDimEqM]
    have lb : size2 (S.w d (altIndicator S.δ0)) = M := by rw [S.size, hAltDim]
    have hSumDimLe : size2 (S.w d (t ^ 7 * shiftMap4 S.δ0 + altIndicator S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * shiftMap4 S.δ0 + altIndicator S.δ0 = 0
      · rw [z0, map_zero]; simp [size2]
      · exact dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * shiftMap4 S.δ0) ≠ S.w d (altIndicator S.δ0) from fun e => hNonzero (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at hSumDimLe; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at hSumDimLe; linarith
  have some : ∃ d, secondaryOrder (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => le_one_of_dim_nonpos_of_order_nonneg (hDirTNe d) (by rw [S.size, hDimT]) (by rw [h d])
    exact not_lt.2 (one_le_gauss_sub_const hx c) hc
  have nonneg : ∀ d, 0 ≤ secondaryOrder (S.w d (altIndicator S.δ0)) - 5 * secondaryOrder (S.w d t) := fun d => by
    have := hBaseResult d; have := hAltResult d; have := hAltOrder d
    rcases le_total 0 (secondaryOrder (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have hAltFin := S.fin (altIndicator S.δ0)
  have hFinite67 := S.fin t
  have fin : (Function.support fun d => secondaryOrder (S.w d (altIndicator S.δ0)) - 5 * secondaryOrder (S.w d t)).Finite := by
    refine (hAltFin.union hFinite67).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (secondaryOrder (S.w d (altIndicator S.δ0)) - 5 * secondaryOrder (S.w d t)) = 0 := by
    rw [finsum_sub_distrib hAltFin (hFinite67.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => secondaryOrder (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := hBaseResult d; have := hAltResult d; have := hAltOrder d
  rcases le_total 0 (secondaryOrder (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem paired_scores_nonpos {altIndicator : (F → F) → F} (hF : StructuralData C shiftMap4 t 3 θ) (hF' : StructuralData C altIndicator t 3 θ) (hθ : θ < 0) (htNeZero22 : t ≠ 0)
    (htBase : t ∈ base) (hOrderVanish2 : ∀ z : C.V, ¬ isGaussVertex C t z → size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : isGaussVertex C t x0)
    (hs : ∀ x, isGaussVertex C t x → (C.S x).projectedUnitValuation (t ^ 7 * shiftMap4 (C.S x).δ0 + altIndicator (C.S x).δ0) ≤ 1) :
    ∀ z, vertexScore C shiftMap4 t 3 θ z ≤ 0 ∧ vertexScore C altIndicator t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (vertexScore C shiftMap4 t 3 θ z) (vertexScore C altIndicator t 3 θ z)
  have hY : ∀ z', vertexScore C shiftMap4 t 3 θ z' ≤ max (vertexScore C shiftMap4 t 3 θ z) (vertexScore C altIndicator t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', vertexScore C altIndicator t 3 θ z' ≤ max (vertexScore C shiftMap4 t 3 θ z) (vertexScore C altIndicator t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (vertexScore C shiftMap4 t 3 θ z) (vertexScore C altIndicator t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (vertexScore C shiftMap4 t 3 θ z) (vertexScore C altIndicator t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := exists_gauss_vertex_at_max hF htNeZero22 htBase hOrderVanish2 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact false_of_max_attained_and_sum_small hF hF' hθ htNeZero22 htBase hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := exists_gauss_vertex_at_max hF' htNeZero22 htBase hOrderVanish2 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact false_of_max_attained_and_sum_small hF hF' hθ htNeZero22 htBase hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (hOrderG : size2 (w g) = 0) (hOrderT4 : size2 (w t) = 0)
    (ho : k * min 0 (secondaryOrder (w t)) ≤ secondaryOrder (w g)) : w g ≤ max 1 (w t) ^ k := by
  have hGNe : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hDirTNe : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (secondaryOrder (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (le_one_of_dim_nonpos_of_order_nonneg hDirTNe hOrderT4.le h), one_pow]
    exact le_one_of_dim_nonpos_of_order_nonneg hGNe hOrderG.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (one_le_of_dim_zero_order_nonpos hDirTNe hOrderT4 h)]
    refine (le_iff_dim_lt_or_eq_and_order_ge2 hGNe (pow_ne_zero _ hDirTNe)).2 (Or.inr ⟨by rw [dim_pow hDirTNe, hOrderT4, hOrderG, mul_zero], ?_⟩)
    rw [valuation_order_pow14 hDirTNe]; exact ho

theorem direction_bound_of_score_nonpos (hF : StructuralData C shiftMap4 t k θ) (hθ : θ < 0) (htNeZero22 : t ≠ 0) (htBase : t ∈ base) (hb : ∀ z, vertexScore C shiftMap4 t k θ z ≤ 0)
    {x : C.V} (hx : isGaussVertex C t x) (d : (C.S x).Dir) :
    (C.S x).w d (shiftMap4 (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).projectedUnitValuation t = 1 := gauss_value_parameter hx
  have hDimT : size2 ((C.S x).projectedUnitValuation t) = 0 := by rw [t1, dim_one15]
  have hSquareInterp : ∀ g : F, adjustedDim (C.S x) g t k = size2 ((C.S x).projectedUnitValuation g) := fun g => by unfold adjustedDim; rw [hDimT, max_self, mul_zero, sub_zero]
  by_cases hNeZero97 : shiftMap4 (C.S x).δ0 = 0
  · rw [hNeZero97, map_zero]; exact zero_le'
  have hl : size2 ((C.S x).projectedUnitValuation (shiftMap4 (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold vertexScore at this; rw [if_neg hNeZero97, hSquareInterp] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (dir_lt_one_of_base_lt_one (S := C.S x) d (lt_one_of_dim_neg9 ((Valuation.ne_zero_iff _).2 hNeZero97) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < adjustedDim (C.S x) (shiftMap4 (C.S x).δ0) t k := by rw [hSquareInterp, h]; exact hθ
    have cd := valuations_eq_above_threshold hF hNeZero97 hM'
    have nd : shiftMap4 ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact hNeZero97    ((Valuation.zero_iff _).1 this.symm)
    have := order_lower_bound_of_edge_max C d k nd htNeZero22 htBase ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ hDimT (fun z' d' he => by
        have hDeltaEq : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [hDeltaEq]
        refine (direction_interp_le_max_score hF z' d' (hDeltaEq ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← hDeltaEq, hSquareInterp, (cd d).1, h])
      (fun R hR hR' => hF.indicator_mem_subalgebra R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv hNeZero97 htNeZero22 (by rw [(C.S x).size, h]) (by rw [(C.S x).size, hDimT]) this

end ArithmeticCore.GaussNorm.EdgeMaximumPrinciple
