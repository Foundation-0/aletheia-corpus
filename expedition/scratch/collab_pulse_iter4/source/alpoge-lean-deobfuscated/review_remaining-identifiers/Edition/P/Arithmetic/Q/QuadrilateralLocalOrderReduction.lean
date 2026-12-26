/- Reading edition
Combines lexicographic valuation arithmetic, local differential estimates and pairwise
sorting to establish order constraints for both arrangements of a quadrilateral.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace quadrilateral_local_order_reduction

structure Loc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (t : F) : Prop where
  t0 : t ≠ 0
  lt : v t < 1
  D1 : ∀ g, v (D g) ≤ v g * (v t)⁻¹
  derivBounded2 : ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle : ∀ g, v (δ g) ≤ v g
  constants5 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1

end quadrilateral_local_order_reduction

namespace quadrilateral_local_order_reduction

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def mk (p : ℝ × ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem dim_mk (p : ℝ × ℤ) : size2 (mk p) = p.1 := by
  simp [size2, mk]

theorem valuation_order_mk (p : ℝ × ℤ) : secondaryOrder (mk p) = -p.2 := by
  simp [secondaryOrder, mk]

theorem mk_ne_zero3 (p : ℝ × ℤ) : mk p ≠ 0 := WithZero.coe_ne_zero

theorem mk_mul_mk2 (p q : ℝ × ℤ) : mk p * mk q = mk (p + q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem mk_inv4 (p : ℝ × ℤ) : (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem mk_zero2 : mk 0 = 1 := by
  unfold mk; rfl

theorem eq_mk_dim_neg_order5 {a : Γ} (ha : a ≠ 0) : a = mk (size2 a, -secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, size2, secondaryOrder]

theorem mk_lt_mk_iff (p q : ℝ × ℤ) : mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

theorem valuation_order_zero3 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]

theorem dim_zero : size2 (0 : Γ) = 0 := by simp [size2]

theorem valuation_order_mul22 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  rw [eq_mk_dim_neg_order5 ha, eq_mk_dim_neg_order5 hb, mk_mul_mk2]
  simp only [valuation_order_mk, Prod.snd_add]; ring

theorem dim_mul17 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  rw [eq_mk_dim_neg_order5 ha, eq_mk_dim_neg_order5 hb, mk_mul_mk2]
  simp only [dim_mk, Prod.fst_add]

theorem valuation_order_inv2 (a : Γ) : secondaryOrder a⁻¹ = -secondaryOrder a := by
  by_cases ha : a = 0
  · simp [ha, valuation_order_zero3]
  · rw [eq_mk_dim_neg_order5 ha, mk_inv4]
    simp only [valuation_order_mk, Prod.snd_neg]

theorem dim_inv (a : Γ) : size2 a⁻¹ = -size2 a := by
  by_cases ha : a = 0
  · simp [ha, dim_zero]
  · rw [eq_mk_dim_neg_order5 ha, mk_inv4]
    simp only [dim_mk, Prod.fst_neg]

theorem valuation_order_one5 : secondaryOrder (1 : Γ) = 0 := by
  rw [← mk_zero2, valuation_order_mk]; simp

theorem dim_one11 : size2 (1 : Γ) = 0 := by
  rw [← mk_zero2, dim_mk]; simp

theorem valuation_order_pow13 (a : Γ) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [valuation_order_one5]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, valuation_order_zero3]
    · rw [pow_succ, valuation_order_mul22 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem dim_pow (a : Γ) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one11]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, dim_zero]
    · rw [pow_succ, dim_mul17 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_order_zpow2 (a : Γ) (n : ℤ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, valuation_order_pow13]
  | negSucc k => rw [zpow_negSucc, valuation_order_inv2, valuation_order_pow13, Int.negSucc_eq]; push_cast; ring

theorem dim_zpow (a : Γ) (n : ℤ) : size2 (a ^ n) = n * size2 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, dim_pow]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, dim_inv, dim_pow, Int.negSucc_eq]; push_cast; ring

theorem valuation_order_div3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a / b) = secondaryOrder a - secondaryOrder b := by
  rw [div_eq_mul_inv, valuation_order_mul22 ha (inv_ne_zero hb), valuation_order_inv2]; ring

theorem eq_of_dim_and_order_eq2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b) (ho : secondaryOrder a = secondaryOrder b) :
    a = b := by
  rw [eq_mk_dim_neg_order5 ha, eq_mk_dim_neg_order5 hb, hl, ho]

theorem lt_one_iff_dim_neg_or_order_pos {a : Γ} (ha : a ≠ 0) : a < 1 ↔ size2 a < 0 ∨ (size2 a = 0 ∧ 0 < secondaryOrder a) := by
  conv_lhs => rw [eq_mk_dim_neg_order5 ha, ← mk_zero2, mk_lt_mk_iff, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem lt_one_of_dim_neg {a : Γ} (ha : a ≠ 0) (h : size2 a < 0) : a < 1 :=
  (lt_one_iff_dim_neg_or_order_pos ha).mpr (Or.inl h)

theorem dim_neg_of_lt_one_order_zero {a : Γ} (ha : a ≠ 0) (h1 : a < 1) (h0 : secondaryOrder a = 0) : size2 a < 0 := by
  rcases (lt_one_iff_dim_neg_or_order_pos ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega

theorem ne_zero_and_lt_one_of_order_one {v : Valuation F Γ} (hP : ∀ g, size2 (v g) = 0) {t : F} (ht : secondaryOrder (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0 : t ≠ 0 := by
    rintro rfl; rw [map_zero, valuation_order_zero3] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (lt_one_iff_dim_neg_or_order_pos ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩

theorem valuation_eq_uniformizer_zpow_order {v : Valuation F Γ} (hP : ∀ g, size2 (v g) = 0) {t : F} (ht : secondaryOrder (v t) = 1)
    {g : F} (hg : g ≠ 0) : v g = v t ^ secondaryOrder (v g) := by
  have t0 := (ne_zero_and_lt_one_of_order_one hP ht).1
  refine eq_of_dim_and_order_eq2 ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [dim_zpow, hP, hP]; ring
  · rw [valuation_order_zpow2, ht]; ring

theorem valuation_le_zpow_iff_le_order {v : Valuation F Γ} (hP : ∀ g, size2 (v g) = 0) {t : F} (ht : secondaryOrder (v t) = 1)
    {g : F} (hg : g ≠ 0) (n : ℤ) : v g ≤ v t ^ n ↔ n ≤ secondaryOrder (v g) := by
  obtain ⟨t0, hOrderEq32⟩ := ne_zero_and_lt_one_of_order_one hP ht
  have hVtPos : 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [valuation_eq_uniformizer_zpow_order hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ hVtPos hOrderEq32

theorem loc_of_derivation_order_bounds {D : Derivation K F F} {v : Valuation F Γ} {δ : F → F} {t : F}
    (hP : IsGeometricValuation K v) (ht : secondaryOrder (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧
      -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) : Loc D v δ t := by
  obtain ⟨t0, hOrderEq32⟩ := ne_zero_and_lt_one_of_order_one hP.1 ht
  have hVtNe : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, hOrderEq32, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases hDNe12 : D g = 0
    · rw [hDNe12, map_zero]; exact zero_le'
    have hg : g ≠ 0 := by rintro rfl; exact hDNe12 (map_zero D)
    have h1 := (hD g hDNe12).2
    have e : v g * (v t)⁻¹ = v t ^ (secondaryOrder (v g) - 1) := by
      conv_lhs => rw [valuation_eq_uniformizer_zpow_order hP.1 ht hg]
      rw [zpow_sub₀ hVtNe, zpow_one, div_eq_mul_inv]
    rw [e, valuation_le_zpow_iff_le_order hP.1 ht hDNe12]; omega
  · by_cases hDNe12 : D g = 0
    · rw [hDNe12, map_zero]; exact zero_le'
    have hg0 : g ≠ 0 := by rintro rfl; exact hDNe12 (map_zero D)
    have h0 : 0 ≤ secondaryOrder (v g) := by
      rw [← valuation_le_zpow_iff_le_order hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g hDNe12).1 h0
    rw [← zpow_zero (v t), valuation_le_zpow_iff_le_order hP.1 ht hDNe12]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [valuation_eq_uniformizer_zpow_order hP.1 ht hc', hP.2 c, zpow_zero]

def SameValuationOrder (w v : Valuation F Γ) (g : F) : Prop := secondaryOrder (w g) = secondaryOrder (v g)

theorem SameValuationOrder.mul {w v : Valuation F Γ} {g h : F} (h1 : SameValuationOrder w v g) (h2 : SameValuationOrder w v h) :
    SameValuationOrder w v (g * h) := by
  unfold SameValuationOrder at *
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [map_mul, map_mul, valuation_order_mul22 ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    valuation_order_mul22 ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]

theorem SameValuationOrder.inv2 {w v : Valuation F Γ} {g : F} (h1 : SameValuationOrder w v g) : SameValuationOrder w v g⁻¹ := by
  unfold SameValuationOrder at *
  rw [map_inv₀, map_inv₀, valuation_order_inv2, valuation_order_inv2, h1]

theorem SameValuationOrder.div6 {w v : Valuation F Γ} {g h : F} (h1 : SameValuationOrder w v g) (h2 : SameValuationOrder w v h) :
    SameValuationOrder w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.inv2

theorem SameValuationOrder.pow {w v : Valuation F Γ} {g : F} (h1 : SameValuationOrder w v g) (n : ℕ) : SameValuationOrder w v (g ^ n) := by
  unfold SameValuationOrder at *
  rw [map_pow, map_pow, valuation_order_pow13, valuation_order_pow13, h1]

theorem SameValuationOrder.neg2 {w v : Valuation F Γ} {g : F} (h1 : SameValuationOrder w v g) : SameValuationOrder w v (-g) := by
  unfold SameValuationOrder at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1

theorem SameValuationOrder.one2 {w v : Valuation F Γ} : SameValuationOrder w v (1 : F) := by
  unfold SameValuationOrder; rw [map_one, map_one]

theorem SameValuationOrder.constants5 {w v : Valuation F Γ} (hw : ∀ c : K, secondaryOrder (w (algebraMap K F c)) = 0)
    (hWitness : ∀ c : K, secondaryOrder (v (algebraMap K F c)) = 0) (c : K) : SameValuationOrder w v (algebraMap K F c) := by
  unfold SameValuationOrder; rw [hw c, hWitness c]

theorem SameValuationOrder.nat_cast2 {w v : Valuation F Γ} (hw : ∀ c : K, secondaryOrder (w (algebraMap K F c)) = 0)
    (hWitness : ∀ c : K, secondaryOrder (v (algebraMap K F c)) = 0) (n : ℕ) : SameValuationOrder w v (n : F) := by
  rw [← map_natCast (algebraMap K F) n]; exact SameValuationOrder.constants5 hw hWitness _

theorem SameValuationOrder.of_nat3 {w v : Valuation F Γ} (hw : ∀ c : K, secondaryOrder (w (algebraMap K F c)) = 0)
    (hWitness : ∀ c : K, secondaryOrder (v (algebraMap K F c)) = 0) (n : ℕ) [n.AtLeastTwo] :
    SameValuationOrder w v (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact SameValuationOrder.constants5 hw hWitness _

theorem mem_bounded_products_of_mem {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (hN : 1 ≤ N) :
    x ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem div_mem_bounded_products {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) : x / y ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]

def permutedTestList (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) : List F :=
  DiophantineExamples.comparisonList D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    normalizedHalfSymbol D δ (u ∘ σ) :: scaledPairSumHalfSymbol D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [quadraticCorrection2 D (u ∘ σ) c, mixedQuadraticCorrection D δ (u ∘ σ) c]

theorem test_set_eq_bounded_products (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) :
    fourthPowerComparisonSet D δ u = boundedLaurentProducts 100 (permutedTestList D δ u) := rfl

variable {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F}

theorem mem_test_set_of_mem_generators {g : F} (hg : g ∈ permutedTestList D δ u) : g ∈ fourthPowerComparisonSet D δ u := by
  rw [test_set_eq_bounded_products]; exact mem_bounded_products_of_mem hg (by norm_num)

theorem div_mem_test_set_of_mem_generators {x y : F} (hx : x ∈ permutedTestList D δ u) (hy : y ∈ permutedTestList D δ u) (hy0 : y ≠ 0) :
    x / y ∈ fourthPowerComparisonSet D δ u := by
  rw [test_set_eq_bounded_products]; exact div_mem_bounded_products hx hy hy0 (by norm_num)

theorem coordinate_mem_generators (i : Fin 4) : u i ∈ permutedTestList D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

theorem coordinate_sum_mem_generators (i j : Fin 4) : u i + u j ∈ permutedTestList D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem log_deriv_ratio_mem_generators (i j : Fin 4) : logDeriv2 D (u i / u j) ∈ permutedTestList D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem mem_generators_of_mem_permuted_list (σ : Perm (Fin 4)) {g : F}
    (hg : g ∈ normalizedHalfSymbol D δ (u ∘ σ) :: scaledPairSumHalfSymbol D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8] : List F).flatMap
      fun c => [quadraticCorrection2 D (u ∘ σ) c, mixedQuadraticCorrection D δ (u ∘ σ) c]) : g ∈ permutedTestList D δ u := by
  unfold permutedTestList
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp

theorem normalized_symbol_mem_generators (σ : Perm (Fin 4)) : normalizedHalfSymbol D δ (u ∘ σ) ∈ permutedTestList D δ u := mem_generators_of_mem_permuted_list σ (by simp)

theorem pair_sum_symbol_mem_generators (σ : Perm (Fin 4)) : scaledPairSumHalfSymbol D δ (u ∘ σ) ∈ permutedTestList D δ u := mem_generators_of_mem_permuted_list σ (by simp)

theorem point_x_mem_generators (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    quadraticCorrection2 D (u ∘ σ) c ∈ permutedTestList D δ u :=
  mem_generators_of_mem_permuted_list σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

theorem point_y_mem_generators (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    mixedQuadraticCorrection D δ (u ∘ σ) c ∈ permutedTestList D δ u :=
  mem_generators_of_mem_permuted_list σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

end

end quadrilateral_local_order_reduction


namespace quadrilateral_local_order_reduction

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ : F → F} {t : F}

theorem uniformizer_pos_and_one_le_inv (H : Loc D v δ t) : 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp : 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩

theorem valuation_mul_le_mul {x y : F} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) : v (x * y) ≤ a * b := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_div_of_unit {x y : F} (hy : v y = 1) : v (x / y) = v x := by
  rw [map_div₀, hy, div_one]

theorem valuation_div_t_le_inv {x : F} (hx : v x ≤ 1) : v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx

theorem valuation_nat_cast_eq_one3 (H : Loc D v δ t) {n : ℕ} (hn : (n : F) ≠ 0) : v (n : F) = 1 := by
  have e : (n : F) = algebraMap K F (n : K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.constants5 _ (fun h => hn (by rw [e, h, map_zero]))

theorem valuation_two_eq_one [CharZero F] (H : Loc D v δ t) : v (2 : F) = 1 := by
  have h := valuation_nat_cast_eq_one3 H (n := 2) (by norm_num)
  simpa using h

theorem log_deriv_le_inv_uniformizer (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (logDeriv2 D g) ≤ (v t)⁻¹ := by
  have hWitness : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold logDeriv2
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g) * (v g)⁻¹ ≤ v g * (v t)⁻¹ * (v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ hWitness, one_mul]

theorem log_deriv_le_one_of_unit (H : Loc D v δ t) {g : F} (hg : v g = 1) : v (logDeriv2 D g) ≤ 1 := by
  unfold logDeriv2; rw [map_div₀, hg, div_one]; exact H.derivBounded2 g hg.le

theorem delta_div_self_le_one (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (δ g / g) ≤ 1 := by
  have hWitness : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g) * (v g)⁻¹ ≤ v g * (v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ hWitness

theorem symbol_eq_log_deriv_det {g G : F} (hg : g ≠ 0) (hG : G ≠ 0) :
    symbol D δ g G = δ g / g * logDeriv2 D G - δ G / G * logDeriv2 D g := by
  unfold symbol logDeriv2; field_simp

theorem normalized_symbol_le_of_log_deriv_le [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (hB : 1 ≤ B) (hom : v (logDeriv2 D (b 0 / b 1)) ≤ B) :
    v (normalizedHalfSymbol D δ b) ≤ B := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold normalizedHalfSymbol halfSymbol
  rw [valuation_div_of_unit hl, valuation_div_of_unit (valuation_two_eq_one H), symbol_eq_log_deriv_det hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1 * 1 := valuation_mul_le_mul (delta_div_self_le_one H hg) (show v (logDeriv2 D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1 * B := valuation_mul_le_mul (delta_div_self_le_one H hG) hom
      _ = B := one_mul B

theorem point_x_le_inv_mul_inv (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (normalizedLogDerivRatio D b) ≤ (v t)⁻¹) (c : F) (hc : v c ≤ 1) :
    v (quadraticCorrection2 D b c) ≤ (v t)⁻¹ * (v t)⁻¹ := by
  have hP := (uniformizer_pos_and_one_le_inv H).2
  unfold quadraticCorrection2
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (normalizedLogDerivRatio D b) ≤ (v t)⁻¹ * 1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [valuation_div_of_unit hl]
    calc v (D (normalizedLogDerivRatio D b)) ≤ v (normalizedLogDerivRatio D b) * (v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1 * ((v t)⁻¹ * (v t)⁻¹) :=
        valuation_mul_le_mul hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _

theorem point_x_le_one (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (normalizedLogDerivRatio D b) ≤ 1) (c : F) (hc : v c ≤ 1) : v (quadraticCorrection2 D b c) ≤ 1 := by
  unfold quadraticCorrection2
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [valuation_div_of_unit hl]; exact H.derivBounded2 _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)

theorem point_y_eq_delta_expression [CharZero F] (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (c : F) :
    mixedQuadraticCorrection D δ b c = δ (normalizedLogDerivRatio D b) - δ (b 1 / b 3) / (b 1 / b 3) * (quadraticCorrection2 D b c - normalizedLogDerivRatio D b) +
      c * normalizedLogDerivRatio D b * (δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hb0 := hb 0
  have hb1 := hb 1
  have hb3 := hb 3
  have e1 : logDeriv2 D (b 1 / b 3) = lam D b := rfl
  have e2 : logDeriv2 D (b 0 / b 1) = normalizedLogDerivRatio D b * lam D b := by
    show logDeriv2 D (b 0 / b 1) = logDeriv2 D (b 0 / b 1) / lam D b * lam D b
    field_simp
  unfold mixedQuadraticCorrection quadraticCorrection2 normalizedHalfSymbol halfSymbol
  rw [symbol_eq_log_deriv_det hg hG, e1, e2]
  generalize δ (normalizedLogDerivRatio D b) = boundConstant
  generalize D (normalizedLogDerivRatio D b) = hTwoLeX2
  generalize normalizedLogDerivRatio D b = T
  field_simp
  ring

theorem point_y_le_max [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (_hB : 1 ≤ B) (htA : v (normalizedLogDerivRatio D b) ≤ B) (c : F)
    (hc : v c ≤ 1) : v (mixedQuadraticCorrection D δ b c) ≤ max (v (quadraticCorrection2 D b c)) B := by
  have hLamNe18 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [point_y_eq_delta_expression b hb hLamNe18 c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1 * max (v (quadraticCorrection2 D b c)) B :=
        valuation_mul_le_mul (delta_div_self_le_one H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1 * B * 1 := valuation_mul_le_mul (valuation_mul_le_mul hc htA) (delta_div_self_le_one H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _

theorem point_x_inv_order_le_inv_uniformizer [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm0 : 0 < m) (hm : v (b 0 / b 1) = v t ^ m) (hl : v (lam D b) = 1) :
    v (quadraticCorrection2 D b ((m : F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := uniformizer_pos_and_one_le_inv H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hTermNe := H.t0
  have hMCastNe : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hLamNe18 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t ^ m := ⟨_, rfl⟩
  have hValOne46 : v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0 : h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hValOne46]; exact one_ne_zero)
  have hRatioEq14 : b 0 / b 1 = t ^ m * h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO : logDeriv2 D (b 0 / b 1) = m * D t / t + β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold logDeriv2
    rw [hRatioEq14, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hDBlock : D (logDeriv2 D (b 0 / b 1)) = m * D (D t) / t - m * D t ^ 2 / t ^ 2 + D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have hBlockInv : quadraticCorrection2 D b ((m : F)⁻¹) = (m * D t / t + β) / lam D b -
      (m * D t / t + β) * D (lam D b) / lam D b ^ 3 +
      (m * D (D t) / t + 2 * D t * β / t + D β + β ^ 2 / m) / lam D b ^ 2 := by
    have htA : normalizedLogDerivRatio D b = logDeriv2 D (b 0 / b 1) / lam D b := rfl
    unfold quadraticCorrection2
    rw [htA, Derivation.leibniz_div, hDBlock, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hBlockInv]
  have hVDtLe : v (D t) ≤ 1 := H.derivBounded2 t H.lt.le
  have hSecondDerivLe : v (D (D t)) ≤ 1 := H.derivBounded2 _ hVDtLe
  have hVBetaLe : v β ≤ 1 := by rw [hβ, map_div₀, hValOne46, div_one]; exact H.derivBounded2 h hValOne46.le
  have hVDBetaLe : v (D β) ≤ 1 := H.derivBounded2 _ hVBetaLe
  have hvm : v (m : F) = 1 := valuation_nat_cast_eq_one3 H hMCastNe
  have hValueLe : v (m * D t / t + β) ≤ (v t)⁻¹ := by rw [← hO]; exact log_deriv_le_inv_uniformizer H hg
  have hValDeltaLamLe : v (D (lam D b)) ≤ 1 := H.derivBounded2 _ hl.le
  have hValLamCubeEqOne : v (lam D b ^ 3) = 1 := by rw [map_pow, hl, one_pow]
  have hValLamSqEqOne : v (lam D b ^ 2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [valuation_div_of_unit hl]; exact hValueLe
  · rw [valuation_div_of_unit hValLamCubeEqOne]
    calc _ ≤ (v t)⁻¹ * 1 := valuation_mul_le_mul hValueLe hValDeltaLamLe
      _ = _ := mul_one _
  · rw [valuation_div_of_unit hValLamSqEqOne]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply valuation_div_t_le_inv
      calc _ ≤ 1 * 1 := valuation_mul_le_mul hvm.le hSecondDerivLe
        _ = 1 := one_mul 1
    · apply valuation_div_t_le_inv
      calc _ ≤ 1 * 1 * 1 := valuation_mul_le_mul (valuation_mul_le_mul (valuation_two_eq_one H).le hVDtLe) hVBetaLe
        _ = 1 := by rw [one_mul, one_mul]
    · exact hVDBetaLe.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' hVBetaLe 2).trans hP

theorem local_differential_bounds [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm : v (b 0 / b 1) = v t ^ m) (hRatioOne5 : v (b 1 / b 3) = 1) (hl : v (lam D b) = 1) :
    v (normalizedLogDerivRatio D b) ≤ (v t)⁻¹ ∧ v (normalizedHalfSymbol D δ b) ≤ (v t)⁻¹ ∧
    (∀ c : F, v c ≤ 1 → v (quadraticCorrection2 D b c) ≤ (v t ^ 2)⁻¹) ∧
    (∀ c : F, v c ≤ 1 → v (mixedQuadraticCorrection D δ b c) ≤ max (v (quadraticCorrection2 D b c)) (v t)⁻¹) ∧
    (m = 0 → v (normalizedLogDerivRatio D b) ≤ 1 ∧ v (normalizedHalfSymbol D δ b) ≤ 1 ∧
      ∀ c : F, v c ≤ 1 → v (quadraticCorrection2 D b c) ≤ 1 ∧ v (mixedQuadraticCorrection D δ b c) ≤ 1) ∧
    (0 < m → v (quadraticCorrection2 D b ((m : F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := uniformizer_pos_and_one_le_inv H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA : v (normalizedLogDerivRatio D b) ≤ (v t)⁻¹ := by
    show v (logDeriv2 D (b 0 / b 1) / lam D b) ≤ _
    rw [valuation_div_of_unit hl]; exact log_deriv_le_inv_uniformizer H hg
  refine ⟨htA, normalized_symbol_le_of_log_deriv_le H b hb hl _ hP (log_deriv_le_inv_uniformizer H hg), fun c hc => ?_,
    fun c hc => point_y_le_max H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => point_x_inv_order_le_inv_uniformizer H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact point_x_le_inv_mul_inv H b hl htA c hc
  · have hm1 : v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom : v (logDeriv2 D (b 0 / b 1)) ≤ 1 := log_deriv_le_one_of_unit H hm1
    have hValTermLeOne : v (normalizedLogDerivRatio D b) ≤ 1 := by
      show v (logDeriv2 D (b 0 / b 1) / lam D b) ≤ _
      rw [valuation_div_of_unit hl]; exact hom
    refine ⟨hValTermLeOne, normalized_symbol_le_of_log_deriv_le H b hb hl 1 le_rfl hom, fun c hc => ⟨point_x_le_one H b hl hValTermLeOne c hc, ?_⟩⟩
    exact (point_y_le_max H b hb hl 1 le_rfl hValTermLeOne c hc).trans (max_le (point_x_le_one H b hl hValTermLeOne c hc) le_rfl)

end

end quadrilateral_local_order_reduction

namespace quadrilateral_local_order_reduction

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem pos_of_ne_zero2 {a : Γ} (h : a ≠ 0) : 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)

theorem valuation_order_map_mul6 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    secondaryOrder (v (x * y)) = secondaryOrder (v x) + secondaryOrder (v y) := by
  rw [map_mul]; exact valuation_order_mul22 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem norm_order_div (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    secondaryOrder (v (x / y)) = secondaryOrder (v x) - secondaryOrder (v y) := by
  rw [map_div₀]; exact valuation_order_div3 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem valuation_order_map_pow (v : Valuation F Γ) (x : F) (n : ℕ) : secondaryOrder (v (x ^ n)) = n * secondaryOrder (v x) := by
  rw [map_pow]; exact valuation_order_pow13 _ n


def swapPairs2 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem swap_pairs_eq_comp_perm (f : Fin 4 → F) : swapPairs3 f = f ∘ swapPairs2 := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_involutive (f : Fin 4 → F) : swapPairs3 (swapPairs3 f) = f := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_comp_perm (u : Fin 4 → F) (τ : Perm (Fin 4)) : swapPairs3 (u ∘ τ) = u ∘ ⇑(τ * swapPairs2) := by
  rw [swap_pairs_eq_comp_perm, Perm.coe_mul]; rfl

theorem valuation_coord_le_sup (w : Valuation F Γ) (f : Fin 4 → F) (i : Fin 4) : w (f i) ≤ maxCoordValuation w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)

theorem exists_coordinate_eq_sup (w : Valuation F Γ) (f : Fin 4 → F) : ∃ i, maxCoordValuation w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩

theorem coordinate_sup_comp_perm (w : Valuation F Γ) (f : Fin 4 → F) (τ : Perm (Fin 4)) :
    maxCoordValuation w (f ∘ τ) = maxCoordValuation w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => valuation_coord_le_sup w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := valuation_coord_le_sup w (f ∘ τ) (τ.symm i)
    simpa using this

theorem coordinate_sup_eq_second_or_fourth {w : Valuation F Γ} {b : Fin 4 → F} (hFirstLe12 : w (b 0) ≤ w (b 1))
    (h23 : w (b 2) ≤ w (b 3)) : maxCoordValuation w b = w (b 1) ∨ maxCoordValuation w b = w (b 3) := by
  obtain ⟨i, hi⟩ := exists_coordinate_eq_sup w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le hFirstLe12) (valuation_coord_le_sup w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (valuation_coord_le_sup w b 3))
  | 3, hi => exact Or.inr hi

theorem log_deriv_inv3 {g : F} (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  simp only [logDeriv2, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

structure LocalValuationTransfer (D : Derivation K F F) (w v : Valuation F Γ) (δ : F → F) (t : F)
    (u : Fin 4 → F) : Prop where
  loc : Loc D v δ t
  hDimZero5 : ∀ g, size2 (v g) = 0
  tOrder : secondaryOrder (v t) = 1
  tr : ∀ g ∈ fourthPowerComparisonSet D δ u, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  constOrder : ∀ c : K, secondaryOrder (w (algebraMap K F c)) = 0
  hConstOrder : ∀ c : K, secondaryOrder (v (algebraMap K F c)) = 0
  hSevenOne : w 7 = 1
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  assign : ∀ i, secondaryOrder (v (u i)) - secondaryOrder (maxCoordValuation v u) = 0 ∨ 7 ≤ secondaryOrder (v (u i)) - secondaryOrder (maxCoordValuation v u)

section
variable [CharZero F] {w v : Valuation F Γ} {δ : F → F} {t : F} {u : Fin 4 → F}

theorem LocalValuationTransfer.same_order_of_mem_generators (E : LocalValuationTransfer D w v δ t u) {g : F} (hg : g ∈ permutedTestList D δ u) : SameValuationOrder w v g :=
  (E.tr g (mem_test_set_of_mem_generators hg)).1

theorem LocalValuationTransfer.same_valuation_order_nat_cast (E : LocalValuationTransfer D w v δ t u) (n : ℕ) : SameValuationOrder w v (n : F) := by
  have := SameValuationOrder.constants5 E.constOrder E.hConstOrder (n : K); simpa using this

theorem LocalValuationTransfer.valuation_le_zpow_iff_order_ge (E : LocalValuationTransfer D w v δ t u) {x : F} (n : ℤ) :
    v x ≤ v t ^ n ↔ (x ≠ 0 → n ≤ secondaryOrder (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [valuation_le_zpow_iff_le_order E.hDimZero5 E.tOrder hx]; exact ⟨fun h _ => h, fun h => h hx⟩

theorem LocalValuationTransfer.order_nonneg_of_le_one (E : LocalValuationTransfer D w v δ t u) {x : F} (h : v x ≤ 1) (hx : x ≠ 0) : 0 ≤ secondaryOrder (v x) :=
  (E.valuation_le_zpow_iff_order_ge 0).1 (by rwa [zpow_zero]) hx

theorem LocalValuationTransfer.neg_one_le_order_of_le_inv (E : LocalValuationTransfer D w v δ t u) {x : F} (h : v x ≤ (v t)⁻¹) (hx : x ≠ 0) :
    -1 ≤ secondaryOrder (v x) :=
  (E.valuation_le_zpow_iff_order_ge (-1)).1 (by rwa [zpow_neg_one]) hx

theorem LocalValuationTransfer.neg_two_le_order_of_le_inv_sq (E : LocalValuationTransfer D w v δ t u) {x : F} (h : v x ≤ (v t ^ 2)⁻¹) (hx : x ≠ 0) :
    -2 ≤ secondaryOrder (v x) :=
  (E.valuation_le_zpow_iff_order_ge (-2)).1 (by simpa [zpow_neg] using h) hx

theorem LocalValuationTransfer.valuation_nat_cast_eq_one4 (E : LocalValuationTransfer D w v δ t u) {n : ℕ} (hn : n ≠ 0) : v (n : F) = 1 := by
  have ho : secondaryOrder (v (n : F)) = 0 := by have := E.hConstOrder (n : K); simpa using this
  rw [valuation_eq_uniformizer_zpow_order E.hDimZero5 E.tOrder (Nat.cast_ne_zero.2 hn), ho, zpow_zero]

theorem LocalValuationTransfer.valuation_lt_of_order_gt (E : LocalValuationTransfer D w v δ t u) {x y : F} (hx : x ∈ permutedTestList D δ u) (hy : y ∈ permutedTestList D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : secondaryOrder (v y) < secondaryOrder (v x)) : w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (pos_of_ne_zero2 ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (div_mem_test_set_of_mem_generators hy hx hx0)).2 h1
  have h3 := E.order_nonneg_of_le_one h2 (div_ne_zero hy0 hx0)
  rw [norm_order_div v hy0 hx0] at h3
  omega

theorem LocalValuationTransfer.order_ge_of_valuation_le2 (E : LocalValuationTransfer D w v δ t u) {x y : F} (hx : x ∈ permutedTestList D δ u) (hy : y ∈ permutedTestList D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w x ≤ w y) : secondaryOrder (v y) ≤ secondaryOrder (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.valuation_lt_of_order_gt hy hx hy0 hx0 hc))

theorem LocalValuationTransfer.transfer_nonneg_order (E : LocalValuationTransfer D w v δ t u) {x : F} (hx : SameValuationOrder w v x)
    (h : x ≠ 0 → 0 ≤ secondaryOrder (v x)) : 0 ≤ secondaryOrder (w x) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, valuation_order_zero3]
  · rw [show secondaryOrder (w x) = secondaryOrder (v x) from hx]; exact h h0

theorem LocalValuationTransfer.valuation_add_eq_right_of_lt2 (E : LocalValuationTransfer D w v δ t u) {a c : F} (ha : SameValuationOrder w v a) (hc : SameValuationOrder w v c)
    (hac : SameValuationOrder w v (a + c)) (hlt : v a < v c) : w (a + c) = w c := by
  have ha' : secondaryOrder (w a) = secondaryOrder (v a) := ha
  have hc' : secondaryOrder (w c) = secondaryOrder (v c) := hc
  have hOrderAddEq : secondaryOrder (w (a + c)) = secondaryOrder (v (a + c)) := hac
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have hValAddEqRight : v (a + c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have hOrderNeAC : secondaryOrder (v a) ≠ secondaryOrder (v c) := by
    intro h
    exact hlt.ne (eq_of_dim_and_order_eq2 ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.hDimZero5, E.hDimZero5]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) hOrderNeAC
  · exfalso
    have h1 : w (a + c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply hOrderNeAC
    rw [← ha', ← h1, hOrderAddEq, hValAddEqRight]

theorem LocalValuationTransfer.order_sup_le_order_coord (E : LocalValuationTransfer D w v δ t u) (i : Fin 4) : secondaryOrder (maxCoordValuation v u) ≤ secondaryOrder (v (u i)) := by
  rcases E.assign i with h | h <;> omega

theorem LocalValuationTransfer.exists_coordinate_order_eq_sup_order (E : LocalValuationTransfer D w v δ t u) : ∃ j, secondaryOrder (maxCoordValuation v u) = secondaryOrder (v (u j)) := by
  obtain ⟨j, hj⟩ := exists_coordinate_eq_sup v u; exact ⟨j, by rw [hj]⟩

theorem permuted_coordinate_mem_generators {δ : F → F} {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ) (i : Fin 4) :
    b i ∈ permutedTestList D δ u := by
  rw [hb]; exact coordinate_mem_generators (τ i)

theorem LocalValuationTransfer.permuted_coord_order_bounds (E : LocalValuationTransfer D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    (i : Fin 4) : b i ≠ 0 ∧ secondaryOrder (maxCoordValuation v u) ≤ secondaryOrder (v (b i)) ∧
      (secondaryOrder (v (b i)) - secondaryOrder (maxCoordValuation v u) = 0 ∨ 7 ≤ secondaryOrder (v (b i)) - secondaryOrder (maxCoordValuation v u)) := by
  subst hb; exact ⟨E.ne _, E.order_sup_le_order_coord (τ i), E.assign (τ i)⟩

theorem LocalValuationTransfer.order_eq_sup_order_of_maximal (E : LocalValuationTransfer D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    {j : Fin 4} (hj : ∀ i, w (b i) ≤ w (b j)) : secondaryOrder (v (b j)) = secondaryOrder (maxCoordValuation v u) := by
  obtain ⟨k, hk⟩ := E.exists_coordinate_order_eq_sup_order
  have h1 : secondaryOrder (v (b j)) ≤ secondaryOrder (v (b (τ.symm k))) :=
    E.order_ge_of_valuation_le2 (permuted_coordinate_mem_generators hb _) (permuted_coordinate_mem_generators hb _) (E.permuted_coord_order_bounds hb _).1 (E.permuted_coord_order_bounds hb _).1 (hj _)
  have h2 : b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.permuted_coord_order_bounds hb j).2.1
  omega

theorem hDegreeLe5 {v : Valuation F Γ} {δ : F → F} {t : F} (H : Loc D v δ t) (h2 : v (2 : F) = 1)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v (halfSymbol D δ g h) ≤ (v t)⁻¹ := by
  have hValGNeZero := (Valuation.ne_zero_iff v).2 hg
  have hValOne46 := (Valuation.ne_zero_iff v).2 hh
  have hnum : v (δ g * D h - δ h * D g) ≤ v g * v h * (v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g) * v (D h) ≤ v g * (v h * (v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g * v h * (v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h) * v (D g) ≤ v h * (v g * (v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g * v h * (v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh : v g * v h ≠ 0 := mul_ne_zero hValGNeZero hValOne46
  simp only [halfSymbol, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g * D h - δ h * D g) / (v g * v h) ≤ v g * v h * (v t)⁻¹ / (v g * v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g * v h), mul_div_assoc, div_self hgh, mul_one]

theorem LocalValuationTransfer.second_fourth_order_eq_of_maximal (E : LocalValuationTransfer D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (hFirstLe12 : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = maxCoordValuation w b) (hH : LocalRadiusBounds D w δ b Θ)
    (hΘ : Θ ≠ 0) (hThetaOrder2 : secondaryOrder Θ = 0) (hL : w (lam D b) = L) (hLOrder2 : secondaryOrder L = 0) (hLNe9 : L ≠ 0) :
    secondaryOrder (v (b 1)) = secondaryOrder (v (b 3)) := by
  have hMem222 : ∀ i, b i ∈ permutedTestList D δ u := permuted_coordinate_mem_generators hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.permuted_coord_order_bounds hb i).1
  have hShiftInv7 : ∀ i, SameValuationOrder w v (b i) := fun i => E.same_order_of_mem_generators (hMem222 i)
  have hThirdOrder : secondaryOrder (v (b 3)) = secondaryOrder (maxCoordValuation v u) := E.order_eq_sup_order_of_maximal hb (j := 3) (fun i => h3 ▸ valuation_coord_le_sup w b i)
  have h13 : secondaryOrder (v (b 3)) ≤ secondaryOrder (v (b 1)) :=
    E.order_ge_of_valuation_le2 (hMem222 1) (hMem222 3) (bne 1) (bne 3) (h3 ▸ valuation_coord_le_sup w b 1)
  have hValEq61 : secondaryOrder (v (b 1)) ≤ secondaryOrder (v (b 0)) := E.order_ge_of_valuation_le2 (hMem222 0) (hMem222 1) (bne 0) (bne 1) hFirstLe12
  have hk := (E.permuted_coord_order_bounds hb 1).2.2
  have hOrderRatioEq : secondaryOrder (w (b 1 / b 3)) = secondaryOrder (v (b 1 / b 3)) := (hShiftInv7 1).div6 (hShiftInv7 3)
  have hOrderEq32 : secondaryOrder (w (lam D b)) = secondaryOrder (v (lam D b)) := by
    have : SameValuationOrder w v (lam D b) := by rw [hb]; exact E.same_order_of_mem_generators (log_deriv_ratio_mem_generators (τ 1) (τ 3))
    exact this
  have hLamNe18 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact hLNe9 hL.symm
  have hlo : secondaryOrder (v (lam D b)) = 0 := by rw [← hOrderEq32, hL, hLOrder2]
  have hWRatioNeZero : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have hScaledNeZero : b 1 * scaledPairSumHalfSymbol D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ hWRatioNeZero hlast.symm
    have tX : secondaryOrder (w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b)) = secondaryOrder (v (b 1 * scaledPairSumHalfSymbol D δ b / lam D b)) := by
      have : SameValuationOrder w v (scaledPairSumHalfSymbol D δ b) := by rw [hb]; exact E.same_order_of_mem_generators (pair_sum_symbol_mem_generators τ)
      have : SameValuationOrder w v (lam D b) := hOrderEq32
      exact ((hShiftInv7 1).mul ‹SameValuationOrder w v (scaledPairSumHalfSymbol D δ b)›).div6 this
    have he := congrArg secondaryOrder hlast
    rw [valuation_order_pow13, valuation_order_mul22 hΘ hWRatioNeZero, hThetaOrder2, hOrderRatioEq, tX, norm_order_div v (bne 1) (bne 3)] at he
    have hs0 : b 0 + b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have hRatioNeZero : b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have hSumRatioNeZero : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe : b 1 * scaledPairSumHalfSymbol D δ b / lam D b =
        (b 0 + b 1) * halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3) / (b 3 * lam D b) := by
      have := bne 1; have := bne 3
      simp only [scaledPairSumHalfSymbol]; field_simp
    have hj0 : halfSymbol D δ (b 1 / b 3) ((b 0 + b 1) / b 3) ≠ 0 := by
      intro h0; apply hScaledNeZero; rw [hXe, h0]; ring
    have hLocalEstimate := E.neg_one_le_order_of_le_inv (hDegreeLe5 E.loc (by simpa using E.valuation_nat_cast_eq_one4 (n := 2) (by norm_num)) hRatioNeZero hSumRatioNeZero) hj0
    have hOrderLeSum : secondaryOrder (v (b 1)) ≤ secondaryOrder (v (b 0 + b 1)) := by
      refine (E.valuation_le_zpow_iff_order_ge _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.valuation_le_zpow_iff_order_ge _).2 (fun _ => hValEq61)
      · exact (E.valuation_le_zpow_iff_order_ge _).2 (fun _ => le_refl _)
    rw [hXe, norm_order_div v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) hLamNe18), valuation_order_map_mul6 v hs0 hj0,
      valuation_order_map_mul6 v (bne 3) hLamNe18, hlo] at he
    omega
  · have he := congrArg secondaryOrder hlast
    rw [hOrderRatioEq, hThetaOrder2, norm_order_div v (bne 1) (bne 3)] at he
    omega

theorem LocalValuationTransfer.order_bounds_of_paired_cancellation (E : LocalValuationTransfer D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (hFirstLe12 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (hS : w (b 0 + b 1) < maxCoordValuation w b) (hsum : w (b 2 + b 3) = w (b 0 + b 1))
    (hH : LocalRadiusBounds D w δ b Θ) (hFiltrationShift : LocalRadiusBounds D w δ (swapPairs3 b) Θ) (hΘ : Θ ≠ 0) (hThetaOrder2 : secondaryOrder Θ = 0)
    (hL : w (lam D b) = L) (hL' : w (lam D (swapPairs3 b)) = L) (hLNe9 : L ≠ 0) (hLOrder2 : secondaryOrder L = 0) :
    secondaryOrder (w (b 1 / b 3)) = 0 ∧ 0 ≤ secondaryOrder (hTripleLeQuadruple D w δ b) ∧
    (8 ∣ secondaryOrder (w (b 0 / b 1)) → 0 ≤ secondaryOrder (w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 8)) ∧
      0 ≤ secondaryOrder (w (b 0 / b 1 * normalizedHalfSymbol D δ b ^ 8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ secondaryOrder (derivativeFourthPowerValue D w b)) ∧
    (secondaryOrder (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (hTripleLeQuadruple D w δ b ≠ 0 → secondaryOrder (hTripleLeQuadruple D w δ b) = 0 → secondaryOrder (w (b 0 / b 1)) = 8 ∧
        hTripleLeQuadruple D w δ b = w (b 0 * b 1 * (normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        derivativeFourthPowerValue D w b = w (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (derivativeFourthPowerValue D w b ≠ 0 → secondaryOrder (derivativeFourthPowerValue D w b) = 0 → secondaryOrder (w (b 0 / b 1)) = 8 ∧
        derivativeFourthPowerValue D w b = w (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2))) := by
  have hMem222 : ∀ i, b i ∈ permutedTestList D δ u := permuted_coordinate_mem_generators hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.permuted_coord_order_bounds hb i).1
  have hShiftInv7 : ∀ i, SameValuationOrder w v (b i) := fun i => E.same_order_of_mem_generators (hMem222 i)
  have hA : secondaryOrder (v (b 1)) = secondaryOrder (v (b 3)) := by
    rcases coordinate_sup_eq_second_or_fourth hFirstLe12 h23 with h | h
    · have hb' : swapPairs3 b = u ∘ ⇑(τ * swapPairs2) := by rw [hb, swap_pairs_comp_perm]
      have hn : maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by rw [swap_pairs_eq_comp_perm, coordinate_sup_comp_perm]
      have h' := E.second_fourth_order_eq_of_maximal (τ * swapPairs2) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) hFiltrationShift hΘ
        hThetaOrder2 hL' hLOrder2 hLNe9
      exact h'.symm
    · exact E.second_fourth_order_eq_of_maximal τ hb hFirstLe12 h.symm hH hΘ hThetaOrder2 hL hLOrder2 hLNe9
  have hOrderEqUnit : secondaryOrder (v (b 1)) = secondaryOrder (maxCoordValuation v u) := by
    rcases coordinate_sup_eq_second_or_fourth hFirstLe12 h23 with h | h
    · exact E.order_eq_sup_order_of_maximal hb (j := 1) (fun i => h ▸ valuation_coord_le_sup w b i)
    · rw [hA]; exact E.order_eq_sup_order_of_maximal hb (j := 3) (fun i => h ▸ valuation_coord_le_sup w b i)
  have hThirdOrder : secondaryOrder (v (b 3)) = secondaryOrder (maxCoordValuation v u) := by rw [← hA]; exact hOrderEqUnit
  have hValEq61 : secondaryOrder (v (b 1)) ≤ secondaryOrder (v (b 0)) := E.order_ge_of_valuation_le2 (hMem222 0) (hMem222 1) (bne 0) (bne 1) hFirstLe12
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = secondaryOrder (v (b 0)) - secondaryOrder (maxCoordValuation v u) :=
    ⟨(secondaryOrder (v (b 0)) - secondaryOrder (maxCoordValuation v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hZeroOrSevenLe : m = 0 ∨ 7 ≤ m := by have := (E.permuted_coord_order_bounds hb 0).2.2; omega
  have hom : secondaryOrder (v (b 0 / b 1)) = m := by rw [norm_order_div v (bne 0) (bne 1), hOrderEqUnit, hm]
  have hOrderRatioEqM : secondaryOrder (w (b 0 / b 1)) = m := by
    have : secondaryOrder (w (b 0 / b 1)) = secondaryOrder (v (b 0 / b 1)) := (hShiftInv7 0).div6 (hShiftInv7 1)
    rw [this, hom]
  have hvm : v (b 0 / b 1) = v t ^ m := by
    rw [valuation_eq_uniformizer_zpow_order E.hDimZero5 E.tOrder (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have hValRatioEqOne : v (b 1 / b 3) = 1 := by
    rw [valuation_eq_uniformizer_zpow_order E.hDimZero5 E.tOrder (div_ne_zero (bne 1) (bne 3)), norm_order_div v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have hLamCompatible : SameValuationOrder w v (lam D b) := by rw [hb]; exact E.same_order_of_mem_generators (log_deriv_ratio_mem_generators (τ 1) (τ 3))
  have hLamNe18 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact hLNe9 hL.symm
  have hValLamEqOne : v (lam D b) = 1 := by
    rw [valuation_eq_uniformizer_zpow_order E.hDimZero5 E.tOrder hLamNe18, ← show secondaryOrder (w (lam D b)) = secondaryOrder (v (lam D b)) from hLamCompatible, hL, hLOrder2,
      zpow_zero]
  obtain ⟨hLogDerivBound, hDerivRatioBound, hXBound14, hYLocalBound, hTermBound, hFinalBound⟩ := local_differential_bounds E.loc b bne m hvm hValRatioEqOne hValLamEqOne
  have hRatioSameOrder : SameValuationOrder w v (normalizedLogDerivRatio D b) := by
    rw [hb]; exact (E.same_order_of_mem_generators (log_deriv_ratio_mem_generators (τ 0) (τ 1))).div6 (E.same_order_of_mem_generators (log_deriv_ratio_mem_generators (τ 1) (τ 3)))
  have hAuxSameOrder : SameValuationOrder w v (normalizedHalfSymbol D δ b) := by rw [hb]; exact E.same_order_of_mem_generators (normalized_symbol_mem_generators τ)
  have hXSameOrder : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → SameValuationOrder w v (quadraticCorrection2 D b c) := by
    intro c hc; rw [hb]; exact E.same_order_of_mem_generators (point_x_mem_generators τ hc)
  have hYSameOrder : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → SameValuationOrder w v (mixedQuadraticCorrection D δ b c) := by
    intro c hc; rw [hb]; exact E.same_order_of_mem_generators (point_y_mem_generators τ hc)
  have hValSeventhEqOne : v (1 / 7 : F) = 1 := by
    rw [map_div₀, map_one, show (7 : F) = ((7 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one4 (by norm_num), div_one]
  have hv1 : v (1 : F) ≤ 1 := le_of_eq (map_one v)
  have hValZeroLeOne : v (0 : F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt : 0 < m → w (b 0) < w (b 1) := fun h =>
    E.valuation_lt_of_order_gt (hMem222 0) (hMem222 1) (bne 0) (bne 1) (by omega)
  have hXSevenLeInv : m = 7 → v (quadraticCorrection2 D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := hFinalBound (by omega); subst h7; simpa [one_div] using this
  have hXEightLeInv : m = 8 → v (quadraticCorrection2 D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro hMulLe33; have := hFinalBound (by omega); subst hMulLe33; simpa [one_div] using this
  have hValTNeZero : v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ : (v t)⁻¹ ≤ (v t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (pos_of_ne_zero2 hValTNeZero) (pos_of_ne_zero2 (pow_ne_zero 2 hValTNeZero))]
    calc v t ^ 2 = v t * v t := sq _
      _ ≤ v t * 1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have hPowNegOneLt : v t ^ (-1 : ℤ) < v t ^ (-2 : ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (pos_of_ne_zero2 hValTNeZero) E.loc.lt (by norm_num)
  have hValEighthEqOne : v (1 / 8 : F) = 1 := by
    rw [map_div₀, map_one, show (8 : F) = ((8 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one4 (by norm_num), div_one]
  have hWCoordNeZero : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have hSameOrder56 : SameValuationOrder w v (56 : F) := by simpa using E.same_valuation_order_nat_cast 56
  have hSameOrder28 : SameValuationOrder w v (28 : F) := by simpa using E.same_valuation_order_nat_cast 28
  have hOrder56Zero : secondaryOrder (v (56 : F)) = 0 := by
    rw [show (56 : F) = ((56 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one4 (by norm_num), valuation_order_one5]
  have hOrder28EqZero : secondaryOrder (v (28 : F)) = 0 := by
    rw [show (28 : F) = ((28 : ℕ) : F) by norm_num, E.valuation_nat_cast_eq_one4 (by norm_num), valuation_order_one5]
  have Ha : secondaryOrder (w (b 1 / b 3)) = 0 := by
    rw [show secondaryOrder (w (b 1 / b 3)) = secondaryOrder (v (b 1 / b 3)) from (hShiftInv7 1).div6 (hShiftInv7 3),
      norm_order_div v (bne 1) (bne 3), hA, sub_self]
  have hMaxOfFirstLt : w (b 0) < w (b 1) → maxCoordValuation w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1 : w (b 0 + b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn : maxCoordValuation w b = w (b 3) := by
      rcases coordinate_sup_eq_second_or_fourth hFirstLe12 h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra hNonzero
    have h2 : w (b 2) < w (b 3) := lt_of_le_of_ne h23 hNonzero
    have e2 : w (b 2 + b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have hOrderNonneg7 : 0 ≤ secondaryOrder (hTripleLeQuadruple D w δ b) := by
    obtain ⟨j, hj, hOrderBound21⟩ : ∃ j, maxCoordValuation w b = w (b j) ∧ secondaryOrder (v (b j)) = secondaryOrder (maxCoordValuation v u) := by
      rcases coordinate_sup_eq_second_or_fourth hFirstLe12 h23 with h | h
      · exact ⟨1, h, hOrderEqUnit⟩
      · exact ⟨3, h, hThirdOrder⟩
    have key : ∀ c : F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ secondaryOrder (w (b 0 * b 1 * mixedQuadraticCorrection D δ b c ^ 4) / maxCoordValuation w b ^ 2) := by
      intro c hc hIndexEq24
      rw [hj, ← map_pow, ← map_div₀]
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hValZeroLeOne; exact hValSeventhEqOne.le
      have hShift36 : SameValuationOrder w v (mixedQuadraticCorrection D δ b c) := hYSameOrder c (by rcases hc with rfl | rfl <;> simp)
      apply E.transfer_nonneg_order ((((hShiftInv7 0).mul (hShiftInv7 1)).mul (hShift36.pow 4)).div6 ((hShiftInv7 j).pow 2))
      intro hx
      have hy0 : mixedQuadraticCorrection D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [norm_order_div v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), valuation_order_map_mul6 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        valuation_order_map_mul6 v (bne 0) (bne 1), valuation_order_map_pow, valuation_order_map_pow, hOrderBound21, hOrderEqUnit]
      rcases hZeroOrSevenLe with h0 | h7
      · have := E.order_nonneg_of_le_one ((hTermBound h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases hNegPowInv : m = 7
        · have hSeventhBound := hIndexEq24 (by omega); subst hSeventhBound
          have h2 : v (mixedQuadraticCorrection D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (hYLocalBound (1 / 7) hValSeventhEqOne.le).trans (max_le (hXSevenLeInv hNegPowInv) le_rfl)
          have := E.neg_one_le_order_of_le_inv h2 hy0
          push_cast; omega
        · have h2 : v (mixedQuadraticCorrection D δ b c) ≤ (v t ^ 2)⁻¹ := (hYLocalBound c hvc).trans (max_le (hXBound14 c hvc) hπ)
          have := E.neg_two_le_order_of_le_inv_sq h2 hy0
          push_cast; omega
    unfold hTripleLeQuadruple
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc : 8 ∣ secondaryOrder (w (b 0 / b 1)) → 0 ≤ secondaryOrder (w (b 0 / b 1 * normalizedLogDerivRatio D b ^ 8)) ∧
      0 ≤ secondaryOrder (w (b 0 / b 1 * normalizedHalfSymbol D δ b ^ 8)) := by
    intro hMulLe33
    rw [hOrderRatioEqM] at hMulLe33
    have hSpecial2 : m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.transfer_nonneg_order (((hShiftInv7 0).div6 (hShiftInv7 1)).mul (hRatioSameOrder.pow 8))
      intro hx
      have h0 : normalizedLogDerivRatio D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [valuation_order_map_mul6 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), valuation_order_map_pow, hom]
      rcases hSpecial2 with h | h
      · have := E.order_nonneg_of_le_one (hTermBound h).1 h0; push_cast; omega
      · have := E.neg_one_le_order_of_le_inv hLogDerivBound h0; push_cast; omega
    · apply E.transfer_nonneg_order (((hShiftInv7 0).div6 (hShiftInv7 1)).mul (hAuxSameOrder.pow 8))
      intro hx
      have h0 : normalizedHalfSymbol D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [valuation_order_map_mul6 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), valuation_order_map_pow, hom]
      rcases hSpecial2 with h | h
      · have := E.order_nonneg_of_le_one (hTermBound h).2.1 h0; push_cast; omega
      · have := E.neg_one_le_order_of_le_inv hDerivRatioBound h0; push_cast; omega
  have hNonnegOfEqual : w (b 2) = w (b 3) → 0 ≤ secondaryOrder (derivativeFourthPowerValue D w b) := by
    intro hPairSum2
    have h2n : secondaryOrder (v (b 2)) = secondaryOrder (maxCoordValuation v u) := by
      have := congrArg secondaryOrder hPairSum2
      rw [show secondaryOrder (w (b 2)) = secondaryOrder (v (b 2)) from hShiftInv7 2,
        show secondaryOrder (w (b 3)) = secondaryOrder (v (b 3)) from hShiftInv7 3] at this
      omega
    have key : ∀ c : F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ secondaryOrder (w (b 0 * b 1 * b 3 * quadraticCorrection2 D b c ^ 4 / b 2 ^ 3)) := by
      intro c hc hIndexEq24
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact hValSeventhEqOne.le
      have hShift36 : SameValuationOrder w v (quadraticCorrection2 D b c) := hXSameOrder c (by rcases hc with rfl | rfl <;> simp)
      apply E.transfer_nonneg_order (((((hShiftInv7 0).mul (hShiftInv7 1)).mul (hShiftInv7 3)).mul (hShift36.pow 4)).div6 ((hShiftInv7 2).pow 3))
      intro hx
      have hActionNe : quadraticCorrection2 D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have hProdNe22 := mul_ne_zero (bne 0) (bne 1)
      have hMulNeZero2 := mul_ne_zero hProdNe22 (bne 3)
      rw [norm_order_div v (mul_ne_zero hMulNeZero2 (pow_ne_zero _ hActionNe)) (pow_ne_zero _ (bne 2)),
        valuation_order_map_mul6 v hMulNeZero2 (pow_ne_zero _ hActionNe), valuation_order_map_mul6 v hProdNe22 (bne 3), valuation_order_map_mul6 v (bne 0) (bne 1),
        valuation_order_map_pow, valuation_order_map_pow, hOrderEqUnit, hThirdOrder, h2n]
      rcases hZeroOrSevenLe with h0 | h7
      · have := E.order_nonneg_of_le_one ((hTermBound h0).2.2 c hvc).1 hActionNe
        push_cast; omega
      · by_cases hNegPowInv : m = 7
        · have hSeventhBound := hIndexEq24 (by omega); subst hSeventhBound
          have := E.neg_one_le_order_of_le_inv (hXSevenLeInv hNegPowInv) hActionNe
          push_cast; omega
        · have := E.neg_two_le_order_of_le_inv_sq (hXBound14 c hvc) hActionNe
          push_cast; omega
    unfold derivativeFourthPowerValue
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have hStrictOrderCases : secondaryOrder (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (hTripleLeQuadruple D w δ b ≠ 0 → secondaryOrder (hTripleLeQuadruple D w δ b) = 0 → secondaryOrder (w (b 0 / b 1)) = 8 ∧
        hTripleLeQuadruple D w δ b = w (b 0 * b 1 * (normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        derivativeFourthPowerValue D w b = w (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (derivativeFourthPowerValue D w b ≠ 0 → secondaryOrder (derivativeFourthPowerValue D w b) = 0 → secondaryOrder (w (b 0 / b 1)) = 8 ∧
        derivativeFourthPowerValue D w b = w (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) := by
    intro hOrderPos
    rw [hOrderRatioEqM] at hOrderPos ⊢
    have mpos : 0 < m := by omega
    have hFirstLt := hlt mpos
    obtain ⟨hn3, hPairSum2⟩ := hMaxOfFirstLt hFirstLt
    have h2n : secondaryOrder (v (b 2)) = secondaryOrder (maxCoordValuation v u) := by
      have := congrArg secondaryOrder hPairSum2
      rw [show secondaryOrder (w (b 2)) = secondaryOrder (v (b 2)) from hShiftInv7 2,
        show secondaryOrder (w (b 3)) = secondaryOrder (v (b 3)) from hShiftInv7 3] at this
      omega
    have hWeightFactored : hTripleLeQuadruple D w δ b = w (b 0 * b 1 * mixedQuadraticCorrection D δ b (1 / 7) ^ 4 / b 3 ^ 2) := by
      unfold hTripleLeQuadruple; rw [if_pos hFirstLt, hn3, ← map_pow, ← map_div₀]
    have hCubicFactored : derivativeFourthPowerValue D w b = w (b 0 * b 1 * b 3 * quadraticCorrection2 D b (1 / 7) ^ 4 / b 2 ^ 3) := by
      unfold derivativeFourthPowerValue; rw [if_pos hFirstLt]
    have hXSevenEq : quadraticCorrection2 D b (1 / 7) = quadraticCorrection2 D b (1 / 8) + normalizedLogDerivRatio D b ^ 2 / 56 := by unfold quadraticCorrection2; ring
    have hYSevenEq : mixedQuadraticCorrection D δ b (1 / 7) = mixedQuadraticCorrection D δ b (1 / 8) + normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 28 := by
      unfold mixedQuadraticCorrection; ring
    have hXSevenSameOrder := hXSameOrder (1 / 7) (by simp)
    have hXEightSameOrder := hXSameOrder (1 / 8) (by simp)
    have hYSevenSameOrder := hYSameOrder (1 / 7) (by simp)
    have hYEightSameOrder := hYSameOrder (1 / 8) (by simp)
    have hXCorrectionSameOrder : SameValuationOrder w v (normalizedLogDerivRatio D b ^ 2 / 56) := (hRatioSameOrder.pow 2).div6 hSameOrder56
    have hYCorrectionSameOrder : SameValuationOrder w v (normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 28) := (hRatioSameOrder.mul hAuxSameOrder).div6 hSameOrder28
    have dom : ∀ x : F, v x ≤ (v t)⁻¹ → ∀ y : F, y ≠ 0 → secondaryOrder (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [valuation_eq_uniformizer_zpow_order E.hDimZero5 E.tOrder hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) hPowNegOneLt
    have hEightOrderCase : m = 8 → normalizedLogDerivRatio D b ≠ 0 → secondaryOrder (v (normalizedLogDerivRatio D b)) = -1 →
        derivativeFourthPowerValue D w b = w (b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2) := by
      intro hMulLe33 hTermNe hto
      have hy : normalizedLogDerivRatio D b ^ 2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ hTermNe) (by norm_num)
      have hyo : secondaryOrder (v (normalizedLogDerivRatio D b ^ 2 / 56)) = -2 := by
        rw [norm_order_div v (pow_ne_zero _ hTermNe) (by norm_num), valuation_order_map_pow, hto, hOrder56Zero]; norm_num
      have hW : w (quadraticCorrection2 D b (1 / 7)) = w (normalizedLogDerivRatio D b ^ 2 / 56) := by
        rw [hXSevenEq]
        exact E.valuation_add_eq_right_of_lt2 hXEightSameOrder hXCorrectionSameOrder (by rw [← hXSevenEq]; exact hXSevenSameOrder) (dom _ (hXEightLeInv hMulLe33) _ hy hyo)
      have e1 : b 0 * b 1 * b 3 * quadraticCorrection2 D b (1 / 7) ^ 4 / b 2 ^ 3 =
          b 0 * b 1 / b 3 ^ 2 * (b 3 / b 2) ^ 3 * quadraticCorrection2 D b (1 / 7) ^ 4 := by
        have := bne 2; have := bne 3; field_simp
      have e2 : b 0 * b 1 * (normalizedLogDerivRatio D b ^ 2 / 8) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (normalizedLogDerivRatio D b ^ 2 / 56 * 7) ^ 4 := by ring
      have h32 : w (b 3 / b 2) = 1 := by rw [map_div₀, hPairSum2, div_self (hWCoordNeZero 3)]
      rw [hCubicFactored, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.hSevenOne]
      simp only [one_pow, mul_one]
    refine ⟨hFirstLt, ?_, ?_⟩
    · intro hy0 hyo
      have hYNeZero3 : mixedQuadraticCorrection D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [hWeightFactored, h0]; simp
      have hOrderSum5 : (m : ℤ) + 4 * secondaryOrder (v (mixedQuadraticCorrection D δ b (1 / 7))) = 0 := by
        rw [hWeightFactored, show secondaryOrder (w (b 0 * b 1 * mixedQuadraticCorrection D δ b (1 / 7) ^ 4 / b 3 ^ 2)) =
          secondaryOrder (v (b 0 * b 1 * mixedQuadraticCorrection D δ b (1 / 7) ^ 4 / b 3 ^ 2)) from
          (((hShiftInv7 0).mul (hShiftInv7 1)).mul (hYSevenSameOrder.pow 4)).div6 ((hShiftInv7 3).pow 2)] at hyo
        rw [norm_order_div v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hYNeZero3))
          (pow_ne_zero _ (bne 3)), valuation_order_map_mul6 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hYNeZero3),
          valuation_order_map_mul6 v (bne 0) (bne 1), valuation_order_map_pow, valuation_order_map_pow, hOrderEqUnit, hThirdOrder] at hyo
        push_cast at hyo; omega
      have hy2 := E.neg_two_le_order_of_le_inv_sq ((hYLocalBound _ hValSeventhEqOne.le).trans (max_le (hXBound14 _ hValSeventhEqOne.le) hπ)) hYNeZero3
      have hOrderPointLower : m = 7 → -1 ≤ secondaryOrder (v (mixedQuadraticCorrection D δ b (1 / 7))) := fun h7 =>
        E.neg_one_le_order_of_le_inv ((hYLocalBound _ hValSeventhEqOne.le).trans (max_le (hXSevenLeInv h7) le_rfl)) hYNeZero3
      have hSpecial2 : m = 8 := by
        by_cases h7 : m = 7
        · have := hOrderPointLower h7; omega
        · omega
      have hYSevenOrder : secondaryOrder (v (mixedQuadraticCorrection D δ b (1 / 7))) = -2 := by omega
      have hValPointEighthLe : v (mixedQuadraticCorrection D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (hYLocalBound _ hValEighthEqOne.le).trans (max_le (hXEightLeInv hSpecial2) le_rfl)
      have hYSevenVal : v (mixedQuadraticCorrection D δ b (1 / 7)) = v t ^ (-2 : ℤ) := by
        rw [valuation_eq_uniformizer_zpow_order E.hDimZero5 E.tOrder hYNeZero3, hYSevenOrder]
      have hValPointStrictMono : v (mixedQuadraticCorrection D δ b (1 / 8)) < v (mixedQuadraticCorrection D δ b (1 / 7)) := by
        rw [hYSevenVal]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) hPowNegOneLt
      have hValQuotientEq : v (normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 28) = v (mixedQuadraticCorrection D δ b (1 / 7)) := by
        have : normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 28 = mixedQuadraticCorrection D δ b (1 / 7) - mixedQuadraticCorrection D δ b (1 / 8) := by
          rw [hYSevenEq]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v hValPointStrictMono]
      have hQuotientNeZero : normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at hValQuotientEq; exact hYNeZero3 ((Valuation.zero_iff v).1 hValQuotientEq.symm)
      have hTermNe : normalizedLogDerivRatio D b ≠ 0 := by intro h0; apply hQuotientNeZero; rw [h0]; ring
      have hj0 : normalizedHalfSymbol D δ b ≠ 0 := by intro h0; apply hQuotientNeZero; rw [h0]; ring
      have hOrderSum3 : secondaryOrder (v (normalizedLogDerivRatio D b)) + secondaryOrder (v (normalizedHalfSymbol D δ b)) = -2 := by
        have := congrArg secondaryOrder hValQuotientEq
        rw [norm_order_div v (mul_ne_zero hTermNe hj0) (by norm_num), valuation_order_map_mul6 v hTermNe hj0, hOrder28EqZero, hYSevenOrder] at this
        omega
      have hto := E.neg_one_le_order_of_le_inv hLogDerivBound hTermNe
      have hOrderBound21 := E.neg_one_le_order_of_le_inv hDerivRatioBound hj0
      have hW : w (mixedQuadraticCorrection D δ b (1 / 7)) = w (normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 28) := by
        rw [hYSevenEq]
        exact E.valuation_add_eq_right_of_lt2 hYEightSameOrder hYCorrectionSameOrder (by rw [← hYSevenEq]; exact hYSevenSameOrder) (by rw [hValQuotientEq]; exact hValPointStrictMono)
      refine ⟨by omega, ?_, hEightOrderCase hSpecial2 hTermNe (by omega)⟩
      have hSquareIdentity : b 0 * b 1 * mixedQuadraticCorrection D δ b (1 / 7) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * mixedQuadraticCorrection D δ b (1 / 7) ^ 4 := by ring
      have hQuarticIdentity : b 0 * b 1 * (normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 4) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (normalizedLogDerivRatio D b * normalizedHalfSymbol D δ b / 28 * 7) ^ 4 := by ring
      rw [hWeightFactored, hSquareIdentity, hQuarticIdentity]
      simp only [map_mul, map_pow]
      rw [hW, E.hSevenOne]
      simp only [mul_one]
    · intro hActionNe hVanishing
      have hMatrixNeZero : quadraticCorrection2 D b (1 / 7) ≠ 0 := by intro h0; apply hActionNe; rw [hCubicFactored, h0]; simp
      have hProdNe22 := mul_ne_zero (bne 0) (bne 1)
      have hMulNeZero2 := mul_ne_zero hProdNe22 (bne 3)
      have hOrderSum5 : (m : ℤ) + 4 * secondaryOrder (v (quadraticCorrection2 D b (1 / 7))) = 0 := by
        rw [hCubicFactored, show secondaryOrder (w (b 0 * b 1 * b 3 * quadraticCorrection2 D b (1 / 7) ^ 4 / b 2 ^ 3)) =
          secondaryOrder (v (b 0 * b 1 * b 3 * quadraticCorrection2 D b (1 / 7) ^ 4 / b 2 ^ 3)) from
          ((((hShiftInv7 0).mul (hShiftInv7 1)).mul (hShiftInv7 3)).mul (hXSevenSameOrder.pow 4)).div6 ((hShiftInv7 2).pow 3)] at hVanishing
        rw [norm_order_div v (mul_ne_zero hMulNeZero2 (pow_ne_zero _ hMatrixNeZero)) (pow_ne_zero _ (bne 2)),
          valuation_order_map_mul6 v hMulNeZero2 (pow_ne_zero _ hMatrixNeZero), valuation_order_map_mul6 v hProdNe22 (bne 3), valuation_order_map_mul6 v (bne 0) (bne 1),
          valuation_order_map_pow, valuation_order_map_pow, hOrderEqUnit, hThirdOrder, h2n] at hVanishing
        push_cast at hVanishing; omega
      have hz2 := E.neg_two_le_order_of_le_inv_sq (hXBound14 _ hValSeventhEqOne.le) hMatrixNeZero
      have hOrderMatrixLower : m = 7 → -1 ≤ secondaryOrder (v (quadraticCorrection2 D b (1 / 7))) := fun h7 => E.neg_one_le_order_of_le_inv (hXSevenLeInv h7) hMatrixNeZero
      have hSpecial2 : m = 8 := by
        by_cases h7 : m = 7
        · have := hOrderMatrixLower h7; omega
        · omega
      have hXSevenOrder : secondaryOrder (v (quadraticCorrection2 D b (1 / 7))) = -2 := by omega
      have htA : normalizedLogDerivRatio D b ≠ 0 ∧ secondaryOrder (v (normalizedLogDerivRatio D b)) = -1 := by
        by_contra hc
        have hle : v (normalizedLogDerivRatio D b ^ 2 / 56) ≤ v t ^ (-1 : ℤ) := by
          rw [E.valuation_le_zpow_iff_order_ge]
          intro hx
          have hTermNe : normalizedLogDerivRatio D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.neg_one_le_order_of_le_inv hLogDerivBound hTermNe
          have h' : secondaryOrder (v (normalizedLogDerivRatio D b)) ≠ -1 := fun h => hc ⟨hTermNe, h⟩
          rw [norm_order_div v (pow_ne_zero _ hTermNe) (by norm_num), valuation_order_map_pow, hOrder56Zero]
          push_cast; omega
        have hz : v (quadraticCorrection2 D b (1 / 7)) ≤ v t ^ (-1 : ℤ) := by
          rw [hXSevenEq]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact hXEightLeInv hSpecial2) hle
        have := (E.valuation_le_zpow_iff_order_ge _).1 hz hMatrixNeZero
        omega
      exact ⟨by omega, hEightOrderCase hSpecial2 htA.1 htA.2⟩
  exact ⟨Ha, hOrderNonneg7, Hc, fun h => (hMaxOfFirstLt h).2, hNonnegOfEqual, hStrictOrderCases⟩

end

theorem sort_pairs_zero (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold orderWithinPairs; split_ifs <;> rfl

theorem sort_pairs_one (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold orderWithinPairs; split_ifs <;> rfl

theorem sort_pairs_two (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold orderWithinPairs; split_ifs <;> rfl

theorem sort_pairs_three (w : Valuation F Γ) (u : Fin 4 → F) :
    orderWithinPairs w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold orderWithinPairs; split_ifs <;> rfl

theorem sort_pairs_spec (w : Valuation F Γ) (u : Fin 4 → F) : ∃ τ : Perm (Fin 4),
    orderWithinPairs w u = u ∘ ⇑τ ∧ w (orderWithinPairs w u 0) ≤ w (orderWithinPairs w u 1) ∧ w (orderWithinPairs w u 2) ≤ w (orderWithinPairs w u 3) ∧
    orderWithinPairs w u 0 + orderWithinPairs w u 1 = u 0 + u 1 ∧ orderWithinPairs w u 2 + orderWithinPairs w u 3 = u 2 + u 3 ∧
    (w (orderWithinPairs w u 2) = w (orderWithinPairs w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold orderWithinPairs; rw [Perm.coe_mul], ?_⟩
  rw [sort_pairs_zero, sort_pairs_one, sort_pairs_two, sort_pairs_three]
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩

theorem quadrilateral_approximation_bound : DirectionalOrderEstimates := by
  unfold DirectionalOrderEstimates ArithmeticCore.QuadrilateralBound.ForallUniformValuationSteps ForallNondegenerateSolutions
  intro K F _ _ _ _ _ D u hu S L Θ hN hThetaData d q hE
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hLNe9, hLOrder2, hThetaInput, hThetaOrder2, -, -, hDescent⟩ := hN
  obtain ⟨hDegree, hS, hH, hFiltrationShift⟩ := hDescent d
  obtain ⟨v, hNegPoly, ⟨t, ht⟩, hValEq, hDeltaVal, hVZero⟩ := hE
  have hSevenOne : S.w d 7 = 1 := by
    have hSevenAlgebraMap : (7 : F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have hSevenNeZero : (7 : F) ≠ 0 := by norm_num
    have hw0 : S.projectedUnitValuation 7 = 1 := by
      have h2 : S.projectedUnitValuation 2 < 1 := S.small
      have hMulLe33 : S.projectedUnitValuation 8 < 1 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7 : F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply eq_of_dim_and_order_eq2 ((Valuation.ne_zero_iff _).2 hSevenNeZero) one_ne_zero
    · rw [S.size, hw0, dim_one11]
    · rw [hSevenAlgebraMap, S.const d, valuation_order_one5]
  have E : LocalValuationTransfer D (S.w d) v (S.δ d) t u :=
    { loc := loc_of_derivation_order_bounds hNegPoly ht hValEq (fun g => (hDeltaVal g).1)
      hDimZero5 := hNegPoly.1
      tOrder := ht
      tr := hVZero
      constOrder := S.const d
      hConstOrder := hNegPoly.2
      hSevenOne := hSevenOne
      ne := hu.ne
      off := hu.off
      assign := fun i => by have := hThetaData v hNegPoly ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, hFirstLe12, h23, hPermBound, hPermWeight, -⟩ := sort_pairs_spec (S.w d) u
  have hCoordSumZero : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB : maxCoordValuation (S.w d) (orderWithinPairs (S.w d) u) = maxCoordValuation (S.w d) u := by rw [hB, coordinate_sup_comp_perm]
  have hnA : maxCoordValuation (S.w d) (swapPairs3 (orderWithinPairs (S.w d) u)) = maxCoordValuation (S.w d) u := by
    rw [swap_pairs_eq_comp_perm, coordinate_sup_comp_perm, hnB]
  have hsB : S.w d (orderWithinPairs (S.w d) u 2 + orderWithinPairs (S.w d) u 3) =
      S.w d (orderWithinPairs (S.w d) u 0 + orderWithinPairs (S.w d) u 1) := by
    rw [hPermBound, hPermWeight, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hCoordSumZero, Valuation.map_neg]
  have hSB : S.w d (orderWithinPairs (S.w d) u 0 + orderWithinPairs (S.w d) u 1) < maxCoordValuation (S.w d) (orderWithinPairs (S.w d) u) := by
    rw [hPermBound, hnB]; exact hS
  have hLamWeightEq : S.w d (lam D (swapPairs3 (orderWithinPairs (S.w d) u))) = L := by
    have hNonzero : orderWithinPairs (S.w d) u 1 / orderWithinPairs (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have : lam D (swapPairs3 (orderWithinPairs (S.w d) u)) = -lam D (orderWithinPairs (S.w d) u) := by
      show logDeriv2 D (orderWithinPairs (S.w d) u 3 / orderWithinPairs (S.w d) u 1) = -logDeriv2 D (orderWithinPairs (S.w d) u 1 / orderWithinPairs (S.w d) u 3)
      rw [← inv_div, log_deriv_inv3 hNonzero]
    rw [this, Valuation.map_neg, hDegree]
  have hA' : swapPairs3 (orderWithinPairs (S.w d) u) = u ∘ ⇑(τ * swapPairs2) := by rw [hB, swap_pairs_comp_perm]
  have hMainEstimate := E.order_bounds_of_paired_cancellation τ hB hFirstLe12 h23 hSB hsB hH hFiltrationShift hThetaInput hThetaOrder2 hDegree hLamWeightEq hLNe9 hLOrder2
  have hTwistedEstimate := E.order_bounds_of_paired_cancellation (τ * swapPairs2) hA' h23 hFirstLe12
    (by rw [hnA]; exact hsB.trans_lt (by rw [hPermBound]; exact hS))
    hsB.symm hFiltrationShift (by rw [swap_pairs_involutive]; exact hH) hThetaInput hThetaOrder2 hLamWeightEq
    (by rw [swap_pairs_involutive]; exact hDegree) hLNe9 hLOrder2
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨params4, hParams25, hTransfer71, -, -, hSpec110⟩ := hMainEstimate
    exact ⟨params4, hParams25, hTransfer71, fun hm h1 h2 => ⟨((hSpec110 hm).2.1 h1 h2).1, ((hSpec110 hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨params4, hParams25, hTransfer71, -, -, hSpec110⟩ := hTwistedEstimate
    exact ⟨params4, hParams25, hTransfer71, fun hm h1 h2 => ⟨((hSpec110 hm).2.1 h1 h2).1, ((hSpec110 hm).2.1 h1 h2).2.1⟩⟩

end quadrilateral_local_order_reduction

theorem quadrilateral_local_order_reduction : DirectionalOrderEstimates := by
  exact quadrilateral_local_order_reduction.quadrilateral_approximation_bound

end ArithmeticCore.QuadrilateralBound
