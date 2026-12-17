/- Reading edition
Derives contradictions from weight and height bounds for auxiliary constructions over
embeddings, combining pseudometric, specialization norm and interpolation facts to
establish nonvanishing conclusions.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

omit [NumberField K] in
private theorem affine_expression_eq_normalization (τ : AffineShift K L) (s : K →+* L) (x : L) :
    (fun w => (s (τ.c w))⁻¹ * x + -s (τ.a w) / s (τ.c w)) = τ.u s x := funext fun w => by unfold AffineShift.u; ring

private theorem weight_pos_and_height_bounds (localStep : embeddingDist_pseudometric_facts) (S : PairedEmbeddingData K L) : 0 < S.Λ.wt ∧ 0 ≤ S.U ∧
    ∀ (A : HeightApproximation L S.P S.U) (s : K →+* L), A.Fits s S.X S.t → ∀ x ∈ S.X,
      S.P.s₀ * A.hh (s x) ≤ S.U ∧ S.P.s₁ * A.hh (s x) ≤ S.U ∧ S.P.s₀ * A.hh (s (S.t x)) ≤ S.U := by
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have h0 : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((localStep K L S.s S.s' S.P.p₀ S.P.D S.Λ 0 0 0).1 w hw).le
  refine ⟨h0.lt_of_ne fun h => by have := S.hwt; rw [← h] at this; linarith, by linarith, fun A s f x hx => ?_⟩
  obtain ⟨f₁, f₂, f₃⟩ := f x hx
  have hs₀ : 0 < S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  have hM : 0 < S.P.M := by have := S.P.hM; omega
  have hm : 0 < S.P.m := by have := S.P.m_ge_three; omega
  have hE : S.P.s₁ ≤ S.P.E := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) S.P.hE
  have a : (S.P.s₀ : ℝ) ≤ S.P.E * S.P.s₀ := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (by have := S.P.hs₁; omega)
  have b : (S.P.s₁ : ℝ) ≤ S.P.E * S.P.s₀ := by exact_mod_cast hE.trans (Nat.le_mul_of_pos_right _ hs₀)
  refine ⟨(mul_le_mul_of_nonneg_right a (A.nonneg _)).trans f₃, (mul_le_mul_of_nonneg_right b (A.nonneg _)).trans f₃, ?_⟩
  rw [f₂, A.mul _ f₁]
  linarith

private theorem card_mul_weight_le_twice_sum_dist (localStep : embeddingDist_pseudometric_facts) (S : PairedEmbeddingData K L) {τ : AffineShift K L} {A : Finset K} (h : S.IsBalancedSubset τ A)
    (c : FinitePlace L → L) : (S.P.m + 1) * S.Λ.wt ≤ 2 * ∑ x ∈ A.image S.s, S.Λ.averageDistance S.P.D (τ.u S.s x) c := by
  have dist := localStep K L S.s S.s' S.P.p₀ S.P.D S.Λ
  rw [sum_image fun a _ b _ e => S.s.injective e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => (dist (τ.u S.s (S.s a)) c 0).2.2.2.2) zero_le_two)
  simp only [sum_filter]
  rw [sum_comm, CongruencePlaces.wt, mul_sum, mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((dist 0 0 0).1 w hw).le
  have a := h.2.2 w hw (c w)
  have b := card_filter_add_card_filter_not (s := A) fun a => projectiveDistance w ![τ.u S.s (S.s a) w, 1] ![c w, 1] < 1
  have e := h.2.1
  exact_mod_cast (by omega : S.P.m + 1 ≤ 2 * (A.filter fun a => ¬ projectiveDistance w ![τ.u S.s (S.s a) w, 1] ![c w, 1] < 1).card)

private theorem weight_contradiction_of_bounds {j r n U Q wt T B : ℝ} (hr : 0 < r) (hwt : 0 < wt) (hn : 0 ≤ n) (hT : 0 < T) (hj : 0 ≤ j)
    (hU : U ≤ Q * wt) (h : j * B ≤ 16 * r * n * U) (hB : r * wt ≤ T * B) (hlt : 16 * T * Q * n < j) : False := by
  have a : j * (r * wt) ≤ j * (T * B) := by gcongr
  have b : T * (j * B) ≤ T * (16 * r * n * (Q * wt)) := mul_le_mul_of_nonneg_left (h.trans (by gcongr)) hT.le
  have c : 16 * T * Q * n * (r * wt) < j * (r * wt) := mul_lt_mul_of_pos_right hlt (by positivity)
  nlinarith

end

theorem exists_vanishing_relation_of_balanced : hErrorNonneg2 → embeddingDist_pseudometric_facts → PairDistanceEqZeroOnPairedImage → WeightedDistanceSumBound → BoxPolynomialBasics → ProductGridVanishing → BalancedSubsetGivesVanishingRelation := by
  intro _ localStep pairStep weighted_distance_sum_bound _ extension2 K L _ _ _ _ S τ A hA
  by_contra hn
  obtain ⟨hwt, hU, scaleChain⟩ := weight_pos_and_height_bounds localStep S
  have hImageCard : (A.image S.s).card = S.P.m + 1 := by rw [card_image_of_injective _ S.s.injective, hA.2.1]
  have hCardImage2 : (A.image S.s').card = S.P.m + 1 := by rw [card_image_of_injective _ S.s'.injective, hA.2.1]
  have hj := S.P.j_bound
  have hm := S.P.m_ge_three
  rw [mul_assoc] at hj
  have g := fun p (hp : p ≤ S.P.m) => (extension2 L p p (A.image S.s) (A.image S.s') (by omega)).1 (by omega)
  obtain ⟨T, hT, T', hT', hCard7, -, h⟩ := weighted_distance_sum_bound K L S.s S.s' S.P.p₀ S.P.D S.P.s₀ S.P.m S.P.j₀ S.Λ S.U _ _
    (A.image S.s ×ˢ A.image S.s') ((S.X ∪ S.X.image S.t).image S.pairedImage) (fun w => (S.s (τ.c w))⁻¹)
    (fun w => -S.s (τ.a w) / S.s (τ.c w)) (fun w => (S.s' (τ.c w))⁻¹) (fun w => -S.s' (τ.a w) / S.s' (τ.c w)) S.hU
    S.A.jetIndexZero S.A'.jetIndexZero S.P.hm (by omega)
    (by
      rintro z (hz | hz)
      · obtain ⟨a, ha, e⟩ := mem_image.1 (mem_product.1 hz).1
        obtain ⟨b, hb, e'⟩ := mem_image.1 (mem_product.1 hz).2
        rw [← e, ← e']
        exact ⟨(scaleChain _ _ S.fits2 a (hA.1 ha)).1, (scaleChain _ _ S.fits' b (hA.1 hb)).1⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        rcases mem_union.1 hx with hx' | hx'
        · exact ⟨(scaleChain _ _ S.fits2 x hx').1, (scaleChain _ _ S.fits' x hx').1⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
          exact ⟨(scaleChain _ _ S.fits2 y hy).2.2, (scaleChain _ _ S.fits' y hy).2.2⟩)
    (fun G hG => by
      constructor
      · intro h z _; rw [(g _ le_rfl).1 G hG h]; simp [ev]
      · intro h z _
        by_cases h0 : G = 0
        · simp [h0, ev]
        · exact absurd ⟨G, h0, hG, fun x hx => ⟨h _ (mem_image_of_mem _ (mem_union_left _ hx)),
            h _ (mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hx)))⟩⟩ hn)
    (by
      rw [(g _ le_rfl).2]
      have a := S.P.hp
      have b : (S.P.m + 1) * (S.P.m + 1) ≤ S.P.s₁ ^ 2 := by
        rw [sq]; have := S.P.hs₁; exact Nat.mul_le_mul (by omega) (by omega)
      have c : 2 * S.P.s₁ ^ 2 ≤ 4 * S.P.m * S.P.s₁ ^ 2 := Nat.mul_le_mul_right _ (by omega)
      omega)
  rw [(g _ le_rfl).2] at hCard7
  rw [(g _ le_rfl).2, (g _ (Nat.sub_le _ _)).2, eq_of_subset_of_card_le hT (by rw [card_product, hImageCard, hCardImage2, hCard7])] at h
  simp only [affine_expression_eq_normalization] at h
  rw [sum_eq_zero (s := T') fun z hz => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 (hT' hz)
    exact pairStep K L S τ x, sum_product_right] at h
  have a := sum_le_sum (s := A.image S.s') fun y _ => card_mul_weight_le_twice_sum_dist localStep S hA (τ.u S.s' y)
  rw [sum_const, hCardImage2, nsmul_eq_mul, ← mul_sum] at a
  refine weight_contradiction_of_bounds (T := 4) (by positivity) hwt (Nat.cast_nonneg _) four_pos (Nat.cast_nonneg _) S.hwt h ?_
    (by have := S.P.hJMap; norm_num; exact_mod_cast this)
  have q : (8 : ℝ) * (S.P.j₀ * S.P.D : ℕ) ≤ S.P.m + 1 := by exact_mod_cast hj
  have q0 : (0 : ℝ) ≤ (S.P.j₀ * S.P.D : ℕ) := Nat.cast_nonneg _
  have le : S.P.j₀ * S.P.D ≤ S.P.m := by omega
  generalize S.P.j₀ * S.P.D = k at *
  push_cast [Nat.cast_sub le] at a ⊢
  nlinarith [mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ (S.P.m + 1) * S.Λ.wt),
    mul_nonneg (mul_nonneg q0 q0) hwt.le]

theorem conclusion_of_auxiliary_hypotheses : hErrorNonneg2 → embeddingDist_pseudometric_facts → WeightedDistanceSumBound → BoxPolynomialBasics → ProductGridVanishing → BalancedSubsetGivesNormalization := by
  intro _ localStep weighted_distance_sum_bound _ extension2 K L _ _ _ _ S τ A hA c B hB
  by_contra hn
  obtain ⟨hwt, hU, scaleChain⟩ := weight_pos_and_height_bounds localStep S
  have hImageCard : (A.image S.s).card = S.P.m + 1 := by rw [card_image_of_injective _ S.s.injective, hA.2.1]
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < S.X.card by have := S.hX; omega)
  have hj := S.P.j_bound
  have hm := S.P.m_ge_three
  rw [mul_assoc] at hj
  have g := fun p (hp : p ≤ S.P.m) => (extension2 L p p (A.image S.s) ∅ (by omega)).2 (S.s' y)
  have g' := (extension2 L S.P.m S.P.m B ∅ (by omega)).2 (S.s' y)
  obtain ⟨T, hT, T', hT', hCard7, hCardAux, h⟩ := weighted_distance_sum_bound K L S.s S.s' S.P.p₀ S.P.D S.P.s₀ S.P.m S.P.j₀ S.Λ S.U _ _
    (A.image S.s ×ˢ {S.s' y}) (B ×ˢ {S.s' y}) (fun w => (S.s (τ.c w))⁻¹)
    (fun w => -S.s (τ.a w) / S.s (τ.c w)) (fun _ => 0) c S.hU S.A.jetIndexZero S.A'.jetIndexZero S.P.hm (by omega)
    (by
      rintro z (hz | hz)
      · obtain ⟨a, ha, e⟩ := mem_image.1 (mem_product.1 hz).1
        rw [← e, mem_singleton.1 (mem_product.1 hz).2]
        exact ⟨(scaleChain _ _ S.fits2 a (hA.1 ha)).1, (scaleChain _ _ S.fits' y hy).1⟩
      · rw [mem_singleton.1 (mem_product.1 hz).2]
        exact ⟨(hB _ (mem_product.1 hz).1).1, (scaleChain _ _ S.fits' y hy).1⟩)
    (fun G hG => by
      constructor
      · rintro h ⟨a, b⟩ hz
        rw [show b = S.s' y from mem_singleton.1 (mem_product.1 hz).2]
        exact (g _ le_rfl).2 G hG (fun x hx => h _ (mem_product.2 ⟨hx, mem_singleton_self _⟩)) a
      · rintro h ⟨a, b⟩ hz
        rw [show b = S.s' y from mem_singleton.1 (mem_product.1 hz).2]
        exact g'.2 G hG (fun x hx => h _ (mem_product.2 ⟨hx, mem_singleton_self _⟩)) a)
    (by
      rw [(g _ le_rfl).1]
      have a := S.P.hp
      have b := Nat.le_self_pow two_ne_zero S.P.s₁
      have c : 1 * S.P.s₁ ^ 2 ≤ 4 * S.P.m * S.P.s₁ ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have d := S.P.hs₁
      omega)
  rw [(g _ le_rfl).1] at hCard7 hCardAux
  rw [(g _ le_rfl).1, (g _ (Nat.sub_le _ _)).1,
    eq_of_subset_of_card_le hT (by rw [card_product, hImageCard, card_singleton, hCard7, mul_one])] at h
  simp only [affine_expression_eq_normalization, zero_mul, zero_add, sum_product, sum_singleton] at h
  have a := card_mul_weight_le_twice_sum_dist localStep S hA c
  have b := sum_le_sum (s := T') fun z hz => (hB z.1 (mem_product.1 (hT' hz)).1).2
  rw [sum_const, hCardAux, nsmul_eq_mul, ← mul_sum] at b
  refine weight_contradiction_of_bounds (T := 4) (by positivity) hwt (Nat.cast_nonneg _) four_pos (Nat.cast_nonneg _) S.hwt h ?_
    (by have := S.P.hJMap; norm_num; exact_mod_cast this)
  have q : (8 : ℝ) * (S.P.j₀ * S.P.D : ℕ) ≤ S.P.m + 1 := by exact_mod_cast hj
  have le : S.P.j₀ * S.P.D ≤ S.P.m := by omega
  generalize S.P.j₀ * S.P.D = k at *
  push_cast [Nat.cast_sub le] at b ⊢
  nlinarith [mul_le_mul_of_nonneg_right q hwt.le]

theorem hFrame6 : embeddingDist_pseudometric_facts → PairDistanceEqZeroOnPairedImage → WeightedDistanceSumBound → BoxPolynomialBasics → card_common_zeros_le_of_not_dvd → curve_evaluation_finrank → GenericCurveDistanceBound := by
  intro localStep pairStep weighted_distance_sum_bound _ c2 hRestrict K L _ _ _ _ S τ point c hN
  obtain ⟨hwt, hU, scaleChain⟩ := weight_pos_and_height_bounds localStep S
  let goodPair : L × L → Prop := fun z => ev point z = 0 ∧ S.P.s₁ * S.A.hh z.1 ≤ S.U ∧ S.P.s₁ * S.A'.hh z.2 ≤ S.U ∧
    S.Λ.wt < S.P.T * S.pairDistance τ z
  suffices h : ∀ Z : Finset (L × L), (∀ z ∈ Z, goodPair z) → Z.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 by
    have hf : {z | goodPair z}.Finite := by
      by_contra hi
      obtain ⟨Z, hDataZ, hc⟩ := Set.Infinite.exists_subset_card_eq hi (2 * S.P.m ^ 2 * S.P.s₁ ^ 2 + 1)
      have := h Z fun z hz => hDataZ hz
      omega
    exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z h₁ h₂ h₃ h₄ =>
      not_lt.1 fun h₅ => h₂ (hf.mem_toFinset.2 ⟨h₁, h₃, h₄, h₅⟩)⟩
  intro Z hDataZ
  by_contra hn
  have hm := S.P.m_ge_three
  have hs := S.P.hs₁
  have hs' := Nat.le_self_pow two_ne_zero S.P.s₁
  obtain ⟨k, hk⟩ : ∃ k, S.P.s₁ ^ 2 = k + 1 := ⟨S.P.s₁ ^ 2 - 1, by omega⟩
  have hT : 0 < S.P.T := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    exact lt_of_lt_of_le (by positivity) S.P.hT
  have hj : 4 * (S.P.T * (S.P.j₁ * S.P.D)) ≤ k + 1 := by rw [← hk]; exact le_trans (le_of_eq (by ring)) S.P.hj₁
  have hj' : S.P.j₁ * S.P.D ≤ S.P.T * (S.P.j₁ * S.P.D) := Nat.le_mul_of_pos_left _ hT
  have hBoundMono : ∀ p ≤ k, 2 * S.P.m ^ 2 * p ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 := fun p hp => Nat.mul_le_mul_left _ (by omega)
  have r₁ := hRestrict L S.P.m k point Z c (by omega) (fun z hz => (hDataZ z hz).1) (by have := hBoundMono k le_rfl; omega)
  have r₂ := hRestrict L S.P.m (k - S.P.j₁ * S.P.D) point Z c (by omega) (fun z hz => (hDataZ z hz).1)
    (by have := hBoundMono _ (Nat.sub_le k (S.P.j₁ * S.P.D)); omega)
  have inj : Function.Injective S.pairedImage := fun a b h => S.s.injective (congrArg Prod.fst h)
  have hBoxBound : ∀ Y : Finset (L × L), (∀ z ∈ Y, ev point z = 0) → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < Y.card → ∀ G ∈ box k k,
      ((∀ z ∈ Y, ev G z = 0) ↔ point ∣ G) := fun Y hY hc G hG => by
    constructor
    · intro h
      by_contra hd
      have a := c2 L S.P.m k k point G Y c hG hd fun z hz => ⟨hY z hz, h z hz⟩
      have b := hBoundMono k le_rfl
      have e : S.P.m ^ 2 * (k + k) = 2 * S.P.m ^ 2 * k := by ring
      omega
    · rintro ⟨R, rfl⟩ z hz
      have := hY z hz
      unfold ev at this ⊢
      rw [evalEval_mul, this, zero_mul]
  obtain ⟨a1, am, ha1Spec, hamSpec⟩ := c.2
  obtain ⟨T, hT₁, T', hT', hCard7, -, h⟩ := weighted_distance_sum_bound K L S.s S.s' S.P.p₀ S.P.D S.P.s₁ k S.P.j₁ S.Λ S.U _ _
    Z ((S.on point).image S.pairedImage) (fun w => (S.s (τ.c w))⁻¹)
    (fun w => -S.s (τ.a w) / S.s (τ.c w)) (fun w => (S.s' (τ.c w))⁻¹) (fun w => -S.s' (τ.a w) / S.s' (τ.c w)) S.hU
    S.A.jetIndexOne S.A'.jetIndexOne hk (by omega)
    (by
      rintro z (hz | hz)
      · exact ⟨(hDataZ z hz).2.1, (hDataZ z hz).2.2.1⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact ⟨(scaleChain _ _ S.fits2 x (mem_filter.1 hx).1).2.1, (scaleChain _ _ S.fits' x (mem_filter.1 hx).1).2.1⟩)
    (fun G hG => (hBoxBound Z (fun z hz => (hDataZ z hz).1) (by omega) G hG).trans (hBoxBound _ (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2) (by rwa [card_image_of_injective _ inj]) G hG).symm)
    (by
      have a := S.P.hp
      have b : (degreeInX point + yDegree point) * (k + 1) ≤ 2 * S.P.m * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have e : 4 * S.P.m * S.P.s₁ ^ 2 = 2 * (2 * S.P.m * (k + 1)) := by rw [hk]; ring
      omega)
  simp only [affine_expression_eq_normalization] at h
  rw [sum_eq_zero (s := T') fun z hz => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 (hT' hz)
    exact pairStep K L S τ x] at h
  have a := sum_le_sum (s := T) fun z hz => (hDataZ z (hT₁ hz)).2.2.2.le
  rw [sum_const, hCard7, nsmul_eq_mul, ← mul_sum] at a
  generalize growthRate (boxEvalSpan L k k) Z = r at *
  generalize growthRate (boxEvalSpan L (k - S.P.j₁ * S.P.D) (k - S.P.j₁ * S.P.D)) Z = r' at *
  generalize S.P.j₁ * S.P.D = q at *
  have n₁ : r = r' + (degreeInX point + yDegree point) * q := by
    have : (degreeInX point + yDegree point) * (k + 1) = (degreeInX point + yDegree point) * (k - q + 1) + (degreeInX point + yDegree point) * q := by
      rw [← mul_add]; congr 1; omega
    omega
  have n₂ : 2 * (degreeInX point * yDegree point) + 1 ≤ (degreeInX point + yDegree point) * (k + 1) := by
    have : (degreeInX point + yDegree point) * (S.P.m + 1) ≤ (degreeInX point + yDegree point) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have n₃ : 2 * S.P.T * ((degreeInX point + yDegree point) * q) ≤ r := by
    have := Nat.mul_le_mul_left (degreeInX point + yDegree point) hj
    nlinarith
  refine weight_contradiction_of_bounds (T := 2 * S.P.T) (by exact_mod_cast (by omega : 0 < r)) hwt (Nat.cast_nonneg _) (by positivity)
    (Nat.cast_nonneg _) S.hwt h ?_ ?_
  · have n₄ : (2 : ℝ) * S.P.T * (r - r') ≤ r := by
      have : (r : ℝ) - r' = ((degreeInX point + yDegree point) * q : ℕ) := by rw [sub_eq_iff_eq_add']; exact_mod_cast n₁
      rw [this]; exact_mod_cast n₃
    unfold PairedEmbeddingData.pairDistance at a
    nlinarith [mul_le_mul_of_nonneg_right n₄ hwt.le]
  · have : (32 : ℝ) * S.P.T * S.P.Q * S.P.s₁ < S.P.j₁ := by exact_mod_cast S.P.hJOneLower
    linarith

end TwoEmbeddingInterpolation.Resultant3
