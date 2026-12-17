/- Reading edition
Bounds directional valuations by powers of max 1 and v(t), computes orders of g/mᵏ, and
shows residues propagate along transitive forward steps to yield admissible scales.
-/

import P.Arithmetic.L.LexicographicValuationMaximumPrinciple

noncomputable section
namespace ArithmeticCore.GaussNorm.DirectionalValuationTransport
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm ArithmeticCore.GaussNorm.CoverLemmas ArithmeticCore.GaussNorm.ComplexDegreeBound

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem direction_const_le_one_of_norm_le_one (S : DirectionalValuationSystem 2 K F D) (hN : isNormCompatible K S.projectedUnitValuation) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d (ι c) ≤ 1 := by
  have : S.projectedUnitValuation (ι c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact direction_le_one_of_order_zero d this (S.const d c)

theorem direction_const_lt_one_of_lt_one (S : DirectionalValuationSystem 2 K F D) {c : K} {d : S.Dir} (h : S.w d (ι c) < 1) (d' : S.Dir) :
    S.w d' (ι c) < 1 := by
  by_cases c0 : ι c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d (ι c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : size2 (S.w d (ι c)) < 0 := by
    rcases (dim_nonpos_of_le_one (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (eq_of_dim_and_order_eq (n d) one_ne_zero (by rw [h', dim_one15]) (by rw [S.const, valuation_order_one5])) h.ne
  rw [S.size] at l
  exact lt_one_of_dim_neg9 (n d') (by rw [S.size]; exact l)

theorem norm_le_one_of_dir_val_le_one (S : DirectionalValuationSystem 2 K F D) (hN : isNormCompatible K S.projectedUnitValuation) {c : K} {d : S.Dir} (h : S.w d (ι c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : ι c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.projectedUnitValuation).2 c0
  have l := dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.projectedUnitValuation (ι c) ≤ 1 := le_one_of_dim_nonpos_of_order_nonneg n l (by rw [S.real2])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {pairing_radical_bound : (F → F) → Set F} (C : Complex 2 K F D base pairing_radical_bound)

theorem dir_val_le_max_pow {t g : F} (k : ℕ) (htNeZero22 : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ pairing_radical_bound δ ∧ t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ) (hgl : g ∈ degreeBounded K t k)
    (hmax : ∀ z, adjustedDim (C.S z) g t k ≤ 0) {x : C.V} (hx : isGaussVertex C t x) (hle : (C.S x).projectedUnitValuation g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have hGNe : ∀ (S : DirectionalValuationSystem 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have hTNe : ∀ (S : DirectionalValuationSystem 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 htNeZero22
  have hDimT : size2 ((C.S x).w d t) = 0 := by rw [(C.S x).size, gauss_value_parameter hx, dim_one15]
  have hDimGLe : size2 ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases hDimGLe.lt_or_eq with hl | hl
  · exact (lt_one_of_dim_neg9 (hGNe _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ secondaryOrder ((C.S x).w d t) → 0 ≤ secondaryOrder ((C.S x).w d g)) ∧
      (secondaryOrder ((C.S x).w d t) < 0 → k * secondaryOrder ((C.S x).w d t) ≤ secondaryOrder ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have hlBound7 := (hl' t (hT _).2.1).2.1
      simp only [] at eg hlBound7
      rw [(C.S z').size] at eg hlBound7
      have hm := hmax z'
      unfold adjustedDim at hm
      rw [eg, hlBound7, hl, hDimT] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (secondaryOrder ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ secondaryOrder ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ secondaryOrder ((C.S x).w d g) := by by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (secondaryOrder ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (secondaryOrder ((C.S x).w d t) : ℝ)) = 0 - len * secondaryOrder ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * secondaryOrder ((C.S x).w d t) ≤ secondaryOrder ((C.S x).w d g) := by
          by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
    · have hgSpec := (hR' g (hR g hb.1).1).2.2
      have htSpec := (hR' t (hR t hb.2).1).2.2
      have hInvBound := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, valuation_order_inv2 (hTNe _ d)] at hInvBound
      exact ⟨fun _ => hgSpec, fun h => by omega⟩
    · have hP : IsGeometricValuation K u := ⟨hu1, hu2⟩
      have hGlU := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨hlBound7, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, hlBound7]
      constructor
      · intro h
        have : u t ≤ 1 := le_one_of_dim_nonpos_of_order_nonneg (un t htNeZero22) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at hGlU
        exact order_nonneg_of_dim_zero_le_one (un g hg0) (hu1 g) hGlU
      · intro h
        have hOneLe35 : 1 ≤ u t := one_le_of_dim_zero_order_nonpos (un t htNeZero22) (hu1 t) h.le
        rw [max_eq_right hOneLe35] at hGlU
        rcases (le_iff_dim_lt_or_eq_and_order_ge2 (un g hg0) (pow_ne_zero _ (un t htNeZero22))).1 hGlU with h' | ⟨-, h'⟩
        · rw [hu1, dim_pow (un t htNeZero22), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [valuation_order_pow14 (un t htNeZero22)] at h'
  rcases le_or_gt 0 (secondaryOrder ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := le_one_of_dim_nonpos_of_order_nonneg (hTNe _ d) hDimT.le h
    rw [max_eq_left this, one_pow]
    exact le_one_of_dim_nonpos_of_order_nonneg (hGNe _ d) hl.le (Q.1 h)
  · have hOneLe35 : 1 ≤ (C.S x).w d t := one_le_of_dim_zero_order_nonpos (hTNe _ d) hDimT h.le
    rw [max_eq_right hOneLe35]
    refine (le_iff_dim_lt_or_eq_and_order_ge2 (hGNe _ d) (pow_ne_zero _ (hTNe _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [dim_pow (hTNe _ d), hDimT, hl, mul_zero]
    · rw [valuation_order_pow14 (hTNe _ d)]; exact Q.2 h
end

theorem transGen_preserves {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {pairing_radical_bound : (F → F) → Set F} (C : Complex 2 K F D base pairing_radical_bound)

theorem one_le_val_of_inv_le_one {v : Valuation F Γ} {t : F} (htNeZero22 : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ htNeZero22, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (htNeZero22 : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ htNeZero22, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem maxIndicator_propagates (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) {t m : F} (htNeZero22 : t ≠ 0) (hUnitMem11 : ∀ δ, t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : DirectionStep C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (hUnitMem11 _).1).2.2
    have c2 := (hl t⁻¹ (hUnitMem11 _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (one_le_val_of_inv_le_one htNeZero22 (c2.1 (inv_le_one' htNeZero22 this)))).symm
  | permutePairing d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).projectedUnitValuation t = 1 ∧ ∀ c : K, ¬ (C.S z).projectedUnitValuation (t - ι c) < 1) := fun ⟨a, b⟩ =>
      hz (mem_centered_of_sub_not_lt_one2 _ (hN z) a b)
    rcases directions_le_one_or_gt_one (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have hDimMZero : size2 ((C.S z).projectedUnitValuation m) = 0 := by rw [← (C.S z).size d, h, dim_one15]
        exact flat (C.S z) htNeZero22 hns hDimMZero d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem dim_div_pow {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    size2 (v (g / m ^ k)) = size2 (v g) - k * size2 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, dim_mul20 hg (inv_ne_zero (pow_ne_zero _ hm)),
    dim_inv (pow_ne_zero _ hm), dim_pow hm]; ring

theorem order_div_pow {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    secondaryOrder (v (g / m ^ k)) = secondaryOrder (v g) - k * secondaryOrder (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, valuation_order_mul24 hg (inv_ne_zero (pow_ne_zero _ hm)),
    valuation_order_inv2 (pow_ne_zero _ hm), valuation_order_pow14 hm]; ring

theorem dim_and_order_div_pow_eq (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) {t g m : F} (k : ℕ) (htNeZero22 : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ isGaussVertex C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    size2 ((C.S z).projectedUnitValuation (g / m ^ k)) = adjustedDim (C.S z) g t k ∧ ∀ d'', secondaryOrder ((C.S z).w d'' (g / m ^ k)) = adjustedOrder (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).projectedUnitValuation t = 1 ∧ ∀ c : K, ¬ (C.S z).projectedUnitValuation (t - ι c) < 1) := fun ⟨a, b⟩ =>
    hz (mem_centered_of_sub_not_lt_one2 _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, htNeZero22]
  have hValNe33 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold adjustedDim adjustedOrder
  rcases lt_trichotomy (size2 ((C.S z).projectedUnitValuation t)) 0 with hl | hl | hl
  ·
    have hTLtOne : (C.S z).w d t < 1 := lt_one_of_dim_neg9 (hValNe33 _ htNeZero22) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left hTLtOne.le] at h; exact absurd h hTLtOne.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, if_neg (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) htNeZero22 hns hl
    have hTValOne : (C.S z).projectedUnitValuation t = 1 := eq_of_dim_and_order_eq (hValNe33 _ htNeZero22) one_ne_zero (by rw [hl, dim_one15]) (by rw [(C.S z).real2, valuation_order_one5])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [dim_div_pow k (hValNe33 _ hg0) (hValNe33 _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, dim_one15, mul_zero, sub_zero]
      · rw [hTValOne, dim_one15, mul_zero, sub_zero]
    · rw [order_div_pow k (hValNe33 _ hg0) (hValNe33 _ m0), if_neg (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, valuation_order_one5, mul_zero, sub_zero]
      · rw [fl d'', valuation_order_one5, mul_zero, sub_zero]
  ·
    have gauss_parameter_eq_one : 1 < (C.S z).w d t := one_lt_of_dim_pos (hValNe33 _ htNeZero22) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right gauss_parameter_eq_one.le] at h; exact absurd h.symm gauss_parameter_eq_one.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [dim_div_pow k (hValNe33 _ hg0) (hValNe33 _ htNeZero22), max_eq_right hl.le]
    · rw [order_div_pow k (hValNe33 _ hg0) (hValNe33 _ htNeZero22), if_pos hl]

theorem residue_propagates_forward (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) {t g m : F} (k : ℕ) (htNeZero22 : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ pairing_radical_bound δ ∧ t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ)
    (hRadicalMem : ∀ δ, g / m ^ k ∈ pairing_radical_bound δ) (hgl : g ∈ degreeBounded K t k) (hmax : ∀ z, adjustedDim (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ pairing_radical_bound ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : DirectionStep C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (hWitness : (C.S e1.1).w e1.2 (g / m ^ k - ι c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (hRadicalMem _) c ?_ hWitness
    rw [show g / m ^ k = (g / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hWitness.le (direction_const_le_one_of_norm_le_one _ (hN _) hc _))
  | permutePairing d d' hz =>
    dsimp only at hI hWitness ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, htNeZero22]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have hValNe33 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, hValSpec⟩ := dim_and_order_div_pow_eq C hN k htNeZero22 hg0 hm hz hI
    have hOrderZero : ∀ z : C.V, ¬ isGaussVertex C t z → size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) htNeZero22 (fun ⟨a, b⟩ => hz (mem_centered_of_sub_not_lt_one2 _ (hN z) a b)) h0 d, valuation_order_one5]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        lt_one_of_dim_neg9 (hValNe33 _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d (ι c) < 1 := by
        rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) hWitness)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (direction_const_lt_one_of_lt_one _ cl d'))
    · have hScoreMax : ∀ z', adjustedDim (C.S z') g t k ≤ adjustedDim (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have hAux36 := movement_zero_at_non_gauss_max C k hg0 htNeZero22 hScoreMax hOrderZero hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        le_one_of_dim_nonpos_of_order_nonneg (hValNe33 _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [hValSpec, hAux36])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - ι c') < 1 := fun d'' => dir_lt_one_of_base_lt_one (S := C.S z) d'' hc'
      have cd : (C.S z).w d (ι (c' - c)) < 1 := by
        rw [map_sub, show ι c' - ι c = (g / m ^ k - ι c) - (g / m ^ k - ι c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt hWitness (l' d))
      have hWSub := direction_const_lt_one_of_lt_one _ cd d'
      rw [map_sub] at hWSub
      rw [show g / m ^ k - ι c = (g / m ^ k - ι c') + (ι c' - ι c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') hWSub)
end steps

section SubalgebraBase
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {pairing_radical_bound : (F → F) → Set F}
  {C : Complex 2 K F D base pairing_radical_bound}

theorem admissible_scale_of_edge_compatibility (core : Core C) (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) (hc : ∀ x, DiophantineExamples.HasAdaptedDerivativeParameter (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ gaussValuations K t, ∃ x, (C.S x).projectedUnitValuation.IsEquiv w) (x0 : {x // isGaussVertex C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (htBase : t ∈ base) (hGenBase : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ ∧ ∀ s ∈ G, s.2 ∈ pairing_radical_bound δ ∧ s.2 / t ^ s.1 ∈ pairing_radical_bound δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ pairing_radical_bound ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (gaussFrame hc hcov x0).IsAdapted3 G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have htNeZero22 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have hUnitMem11 : ∀ δ, t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have hTransGen : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (DirectionStep C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact transGen_preserves (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => maxIndicator_propagates C hN htNeZero22 hUnitMem11 hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le', fun e e' he m hm h => ⟨hTransGen (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have hRadicalMem2 : ∀ δ, g ∈ pairing_radical_bound δ ∧ t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨hGenBase _ hs, htBase⟩
  have hGLeOne : ∀ x, isGaussVertex C t x → (C.S x).projectedUnitValuation g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, isGaussVertex C t x → size2 ((C.S x).projectedUnitValuation g) ≤ 0 := fun x hx =>
    dim_nonpos_of_le_one ((Valuation.ne_zero_iff _).2 hg0) (hGLeOne x hx)
  have hmax := adjusted_dim_nonpos C core hN k hg0 hD h1 hb hRadicalMem2 hgl hlg
  have g1 : ∀ (x : {x // isGaussVertex C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    dir_val_le_max_pow C k htNeZero22 hg0 hb hRadicalMem2 hgl hmax x.2 (hGLeOne _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - ι c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - ι c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, htNeZero22]
  have hRadicalMem : ∀ δ, g / m ^ k ∈ pairing_radical_bound δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, hCSpec⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine norm_le_one_of_dir_val_le_one (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st hCSpec.le)
  have res := transGen_preserves (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - ι c) < 1)
    (fun _ _ s ⟨hI, hWitness⟩ => ⟨maxIndicator_propagates C hN htNeZero22 hUnitMem11 hm' s hI,
      residue_propagates_forward C hN k htNeZero22 hg0 hb hRadicalMem2 hRadicalMem hgl hmax hlast hm' hc s hI hWitness⟩) he ⟨h, hCSpec⟩
  exact ⟨res.1, c, hCSpec, res.2⟩
end SubalgebraBase

end ArithmeticCore.GaussNorm.DirectionalValuationTransport
