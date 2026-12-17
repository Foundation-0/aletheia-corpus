/- Reading edition
Defines candidate dyadic scale differences at infinite places and combines local counting
bounds with a small sumset hypothesis to control the probability of failure.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ArchimedeanScaleDifferences
open Finset Real NumberField
open scoped Pointwise Classical

variable {K : Type} [Field K]

def embeddedSupport (w : InfinitePlace K) (B : Finset K) : Finset ℂ := B.image w.embedding

def uniformEmbeddedWeight (B : Finset K) : ℂ → ℝ := fun _ => 1 / #B

def embeddedProductSupport (w : InfinitePlace K) (A C : Finset K) : Finset ℂ :=
  (A ×ˢ C).image fun p => w.embedding (p.1 * p.2)

def embeddedProductWeight (w : InfinitePlace K) (A C : Finset K) : ℂ → ℝ := fun y =>
  (#((A ×ˢ C).filter fun p => w.embedding (p.1 * p.2) = y) : ℝ) / (#A * #C)

def scaleDifferences (θ : ℝ) (A B C : Finset K) (w : InfinitePlace K) (a b c : K) : Set ℤ :=
  Set.image2 (· - ·) (stableScales (embeddedProductSupport w A C) (embeddedProductWeight w A C) θ (w.embedding (a * c)))
    (stableScales (embeddedSupport w B) (uniformEmbeddedWeight B) θ (w.embedding b))

def hasAllPlaceScales (θ : ℝ) (A B C : Finset K) (a b c : K) : Prop :=
  ∀ w : InfinitePlace K, ⌊Real.logb 2 (w c)⌋ ∈ scaleDifferences θ A B C w a b c

theorem finite_dyadic_window (d : ℝ) : {l : ℤ | (2 : ℝ) ^ l < d ∧ d ≤ (2 : ℝ) ^ (l + 5)}.Finite := by
  rcases le_or_gt d 0 with hd | hd
  · convert Set.finite_empty
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    exact absurd (h.trans_le hd) (not_lt.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) l).le)
  · obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hd (by norm_num : (1 : ℝ) < 2)
    refine (Set.finite_Icc (n - 4) n).subset ?_
    rintro l ⟨h1, h2⟩
    have a1 : l < n + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_le hn2)
    have a2 : n < l + 5 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hn1.trans_le h2)
    exact ⟨by omega, by omega⟩

theorem finite_growth_scales (X : Finset ℂ) (ν : ℂ → ℝ) {θ : ℝ} (hθ : 0 < θ) {x : ℂ} (hx : x ∈ X)
    (hν : ∀ y ∈ X, 0 < ν y) : (stableScales X ν θ x).Finite := by
  refine (X.finite_toSet.biUnion fun y _ => finite_dyadic_window ‖y - x‖).subset ?_
  intro l hl
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
  by_contra h
  simp only [not_exists, not_and] at h
  have heq : X.filter (fun y => ‖y - x‖ ≤ (2 : ℝ) ^ l) = X.filter (fun y => ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5)) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h1⟩
      exact ⟨hy, h1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · rintro ⟨hy, h1⟩
      exact ⟨hy, not_lt.1 fun h2 => h y hy ⟨h2, h1⟩⟩
  have hpos : 0 < ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y :=
    Finset.sum_pos (fun y hy => hν y (Finset.mem_filter.1 hy).1)
      ⟨x, Finset.mem_filter.2 ⟨hx, by rw [sub_self, norm_zero]; positivity⟩⟩
  have hl' : ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤
      (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y := hl
  rw [heq] at hl'
  nlinarith [mul_pos hθ hpos]

theorem uniform_embedded_weight_lower {w : InfinitePlace K} {B : Finset K} {N : ℕ} (hBN : #B ≤ N) :
    ∀ y ∈ embeddedSupport w B, 1 / (N : ℝ) ≤ uniformEmbeddedWeight B y := by
  intro y hy
  obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hy
  have : (0 : ℝ) < #B := by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩
  exact one_div_le_one_div_of_le this (by exact_mod_cast hBN)

theorem sum_uniform_embedded_weight_le_one (w : InfinitePlace K) (B : Finset K) : ∑ y ∈ embeddedSupport w B, uniformEmbeddedWeight B y ≤ 1 := by
  simp only [uniformEmbeddedWeight, Finset.sum_const, nsmul_eq_mul, embeddedSupport]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · have : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
    rw [mul_one_div, div_le_one this]
    exact_mod_cast Finset.card_image_le

theorem embedded_product_weight_lower {w : InfinitePlace K} {A C : Finset K} {N : ℕ} (hAN : #A ≤ N) (hCN : #C ≤ N) :
    ∀ y ∈ embeddedProductSupport w A C, 1 / (N : ℝ) ^ 2 ≤ embeddedProductWeight w A C y := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
  have h1 : 1 ≤ #((A ×ˢ C).filter fun q => w.embedding (q.1 * q.2) = w.embedding (p.1 * p.2)) :=
    Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  obtain ⟨ha, hc⟩ := Finset.mem_product.1 hp
  have hA : (0 : ℝ) < #A := by exact_mod_cast Finset.card_pos.2 ⟨_, ha⟩
  have hC : (0 : ℝ) < #C := by exact_mod_cast Finset.card_pos.2 ⟨_, hc⟩
  have hAC : (#A : ℝ) * #C ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by exact_mod_cast hAN) (by exact_mod_cast hCN) hC.le (by positivity)
  calc 1 / (N : ℝ) ^ 2 ≤ 1 / (#A * #C) := one_div_le_one_div_of_le (by positivity) hAC
    _ ≤ embeddedProductWeight w A C (w.embedding (p.1 * p.2)) := by
      unfold embeddedProductWeight
      gcongr
      exact_mod_cast h1

theorem sum_embedded_product_weight_le_one (w : InfinitePlace K) (A C : Finset K) :
    ∑ y ∈ embeddedProductSupport w A C, embeddedProductWeight w A C y ≤ 1 := by
  unfold embeddedProductWeight embeddedProductSupport
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h := Finset.card_eq_sum_card_image (fun p : K × K => w.embedding (p.1 * p.2)) (A ×ˢ C)
  rw [← h, Finset.card_product, Nat.cast_mul]
  exact div_self_le_one _

theorem scale_differences_finite_and_bound (hD : ArchimedeanScaleBound) (θ : ℝ) (hθ : 0 < θ) (hThetaCondition : θ < 1 / 4)
    (A B C : Finset K) (N : ℕ) (hAN : #A ≤ N) (hBN : #B ≤ N) (hCN : #C ≤ N) (w : InfinitePlace K)
    {a b c : K} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    (scaleDifferences θ A B C w a b c).Finite ∧
      ((scaleDifferences θ A B C w a b c).ncard : ℝ) ≤ 50 * Real.log N ^ 2 / θ ^ 2 := by
  have hN : 1 ≤ N := (Finset.card_pos.2 ⟨a, ha⟩).trans_le hAN
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2, -⟩ := hD θ N (embeddedSupport w B) (embeddedProductSupport w A C) (uniformEmbeddedWeight B) (embeddedProductWeight w A C) hθ hThetaCondition hN
    (uniform_embedded_weight_lower hBN) (embedded_product_weight_lower hAN hCN) (sum_uniform_embedded_weight_le_one w B) (sum_embedded_product_weight_le_one w A C)
  have hx1 : w.embedding b ∈ embeddedSupport w B := Finset.mem_image_of_mem _ hb
  have hx2 : w.embedding (a * c) ∈ embeddedProductSupport w A C :=
    Finset.mem_image.2 ⟨(a, c), Finset.mem_product.2 ⟨ha, hc⟩, rfl⟩
  have hPosB : ∀ y ∈ embeddedSupport w B, 0 < uniformEmbeddedWeight B y := fun y hy =>
    lt_of_lt_of_le (by positivity) (uniform_embedded_weight_lower hBN y hy)
  have hPosC : ∀ y ∈ embeddedProductSupport w A C, 0 < embeddedProductWeight w A C y := fun y hy =>
    lt_of_lt_of_le (by positivity) (embedded_product_weight_lower hAN hCN y hy)
  have hGrowthTwo := finite_growth_scales _ _ hθ hx2 hPosC
  have hGrowthOne := finite_growth_scales _ _ hθ hx1 hPosB
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  refine ⟨hGrowthTwo.image2 _ hGrowthOne, ?_⟩
  have hcard : (scaleDifferences θ A B C w a b c).ncard ≤
      (stableScales (embeddedProductSupport w A C) (embeddedProductWeight w A C) θ (w.embedding (a * c))).ncard *
        (stableScales (embeddedSupport w B) (uniformEmbeddedWeight B) θ (w.embedding b)).ncard := by
    unfold scaleDifferences
    rw [← Set.image_uncurry_prod, ← Set.ncard_prod]
    exact Set.ncard_image_le (hGrowthTwo.prod hGrowthOne)
  calc ((scaleDifferences θ A B C w a b c).ncard : ℝ)
      ≤ ((stableScales (embeddedProductSupport w A C) (embeddedProductWeight w A C) θ (w.embedding (a * c))).ncard : ℝ) *
        (stableScales (embeddedSupport w B) (uniformEmbeddedWeight B) θ (w.embedding b)).ncard := by exact_mod_cast hcard
    _ ≤ (10 * Real.log N / θ) * (5 * Real.log N / θ) :=
      mul_le_mul (h2 _ hx2) (h1 _ hx1) (by positivity) (by positivity)
    _ = 50 * Real.log N ^ 2 / θ ^ 2 := by field_simp; ring

theorem uniform_prob_eq_card_filter_div_card4 {Ω : Type} (s : Finset Ω) (E : Ω → Prop) :
    (FiniteDistribution.uniform2 s).hProb2 E = (#(s.filter E) : ℝ) / #s := by
  simp [FiniteDistribution.hProb2, FiniteDistribution.uniform2, Finset.sum_const, div_eq_mul_inv]

theorem card_filter_triple_eq_sum_last {α : Type} (A B C : Finset α) (Q : α → α → α → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => Q ω.1 ω.2.1 ω.2.2) =
      ∑ c ∈ C, #((A ×ˢ B).filter fun p => Q p.1 p.2 c) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ω : α × α × α => ω.2.2) (t := C)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    refine Finset.card_nbij' (fun ω => (ω.1, ω.2.1)) (fun p => (p.1, p.2, c)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c'⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
      obtain ⟨⟨⟨ha, hb, -⟩, hQ⟩, rfl⟩ := h
      exact ⟨⟨ha, hb⟩, hQ⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1, h.1.2, hc⟩, h.2⟩, trivial⟩
    · rintro ⟨a, b, c'⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · rintro ⟨a, b⟩ -
      rfl
  · intro ω hω
    exact (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_filter.1 hω).1).2).2

theorem card_bad_scale_pairs_le (hD : ArchimedeanScaleBound) {θ : ℝ} (hθ : 0 < θ) (hThetaCondition : θ < 1 / 4) (A B C : Finset K) {N : ℕ}
    (hN : 1 ≤ N) (hAN : #A ≤ N) (hBN : #B ≤ N) (hCN : #C ≤ N) (w : InfinitePlace K) {c : K} (hc : c ∈ C)
    (hc0 : c ≠ 0) (s : K) :
    (#((A ×ˢ B).filter fun p => p.1 + p.2 = s ∧ ⌊Real.logb 2 (w c)⌋ ∉ scaleDifferences θ A B C w p.1 p.2 c) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ))) := by
  obtain ⟨-, -, h3⟩ := hD θ N (embeddedSupport w B) (embeddedProductSupport w A C) (uniformEmbeddedWeight B) (embeddedProductWeight w A C) hθ hThetaCondition hN
    (uniform_embedded_weight_lower hBN) (embedded_product_weight_lower hAN hCN) (sum_uniform_embedded_weight_le_one w B) (sum_embedded_product_weight_le_one w A C)
  refine le_trans ?_ (h3 (w.embedding s) (w.embedding c) ((map_ne_zero _).2 hc0))
  have hsub : ∀ p : K × K, p.1 + p.2 = s → w.embedding s - w.embedding p.1 = w.embedding p.2 := by
    intro p hp; rw [← hp, map_add]; ring
  exact_mod_cast Finset.card_le_card_of_injOn (fun p : K × K => w.embedding p.1) (fun (p : K × K) hp => by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨ha, hb⟩, hs, hFilterProp4⟩ := hp
    refine ⟨Finset.mem_image.2 ⟨w.embedding p.2, Finset.mem_image_of_mem _ hb, ?_⟩, ?_, ?_⟩
    · rw [← hs, map_add]; ring
    · exact Finset.mem_image.2 ⟨(p.1, c), Finset.mem_product.2 ⟨ha, hc⟩, map_mul _ _ _⟩
    · rw [InfinitePlace.norm_embedding_eq, ← map_mul w.embedding, hsub p hs]
      exact hFilterProp4)
    (fun (p : K × K) hp (q : K × K) hq hpq => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      have h1 : p.1 = q.1 := w.embedding.injective hpq
      have h2 : p.2 = q.2 := by
        have := hp.2.1.trans hq.2.1.symm
        rw [h1] at this
        exact add_left_cancel this
      exact Prod.ext h1 h2)

theorem prob_missing_place_scale_le [NumberField K] (hD : ArchimedeanScaleBound) (η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) (hThetaCondition : θ < 1 / 4)
    (A B C : Finset K) (N : ℕ) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hZeroNotMemC : (0 : K) ∉ C)
    (hAN : #A ≤ N) (hBN : #B ≤ N) (hCN : #C ≤ N) (hsum : (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η))
    (hSizeBound34 : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ (N : ℝ) ^ (η / 4)) :
    (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).hProb2 (fun ω => ¬ hasAllPlaceScales θ A B C ω.1 ω.2.1 ω.2.2) ≤
      (Fintype.card (InfinitePlace K) + 1) * (N : ℝ) ^ (-(η / 4)) := by
  have hN : 1 ≤ N := (Finset.card_pos.2 hA).trans_le hAN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPosReal : (0 : ℝ) < N := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (N : ℝ) ^ (η / 4) := ⟨_, rfl⟩
  have hOneLeQ : 1 ≤ Q := hQ ▸ Real.one_le_rpow hn (by positivity)
  have hQPos : 0 < Q := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Q * Q := ⟨_, rfl⟩
  have hTPos : 0 < T := hT ▸ mul_pos hQPos hQPos
  have hPowEtaEq : (N : ℝ) ^ η = T * T := by
    rw [hT, hQ, ← Real.rpow_add hNPosReal, ← Real.rpow_add hNPosReal]; ring_nf
  have hPowNegEtaEq : (N : ℝ) ^ (-η) = (T * T)⁻¹ := by rw [Real.rpow_neg hNPosReal.le, hPowEtaEq]
  have hRpowNeg : (N : ℝ) ^ (-(η / 4)) = Q⁻¹ := by rw [Real.rpow_neg hNPosReal.le, hQ]
  have hD' : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ Q := hQ ▸ hSizeBound34
  obtain ⟨R, hR⟩ : ∃ R : K → ℕ, R = fun s => #((A ×ˢ B).filter fun p => p.1 + p.2 = s) := ⟨_, rfl⟩
  have hSmallRCard : (#((A ×ˢ B).filter fun p => (R (p.1 + p.2) : ℝ) ≤ T) : ℝ) ≤ #A * #B * T⁻¹ := by
    set P := (A ×ˢ B).filter fun p => (R (p.1 + p.2) : ℝ) ≤ T with hP
    have h := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) P
    have h1 : (#P : ℝ) ≤ #(P.image fun p : K × K => p.1 + p.2) * T := by
      rw [h, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      refine le_trans ?_ (Finset.mem_filter.1 hp).2
      rw [hR]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have h2 : #(P.image fun p : K × K => p.1 + p.2) ≤ #(A + B) := by
      refine Finset.card_le_card fun s hs => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
      exact Finset.add_mem_add this.1 this.2
    calc (#P : ℝ) ≤ #(A + B) * T := h1.trans (by gcongr)
      _ ≤ #A * #B * (T * T)⁻¹ * T := by rw [← hPowNegEtaEq]; exact mul_le_mul_of_nonneg_right hsum hTPos.le
      _ = #A * #B * T⁻¹ := by field_simp
  have hLargeRCard : ∀ c ∈ C, ∀ w : InfinitePlace K,
      (#((A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
        ⌊Real.logb 2 (w c)⌋ ∉ scaleDifferences θ A B C w p.1 p.2 c) : ℝ) ≤ #A * #B * Q⁻¹ := by
    intro c hc w
    have hc0 : c ≠ 0 := fun h => hZeroNotMemC (h ▸ hc)
    set L := (A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
      ⌊Real.logb 2 (w c)⌋ ∉ scaleDifferences θ A B C w p.1 p.2 c with hL
    have h := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) L
    have hImageBound : ∀ s ∈ L.image (fun p : K × K => p.1 + p.2),
        (#(L.filter fun p => p.1 + p.2 = s) : ℝ) ≤ R s * Q⁻¹ := by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have hTR : T < R (p.1 + p.2) := (Finset.mem_filter.1 hp).2.1
      have hsub : L.filter (fun q => q.1 + q.2 = p.1 + p.2) ⊆ (A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2 ∧
          ⌊Real.logb 2 (w c)⌋ ∉ scaleDifferences θ A B C w q.1 q.2 c := by
        intro q hq
        simp only [hL, Finset.mem_filter] at hq ⊢
        exact ⟨hq.1.1, hq.2, hq.1.2.2⟩
      calc (#(L.filter fun q => q.1 + q.2 = p.1 + p.2) : ℝ) ≤ Q :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub)
              ((card_bad_scale_pairs_le hD hθ hThetaCondition A B C hN hAN hBN hCN w hc hc0 _).trans hD')
        _ ≤ R (p.1 + p.2) * Q⁻¹ := by
            rw [le_mul_inv_iff₀ hQPos, ← hT]; exact hTR.le
    have hRSumLe : ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ) ≤ #A * #B := by
      have h2 := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) (A ×ˢ B)
      calc ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ)
          ≤ ∑ s ∈ (A ×ˢ B).image (fun p : K × K => p.1 + p.2), (R s : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.filter_subset _ _))
              (fun _ _ _ => by positivity)
        _ = #A * #B := by rw [← Nat.cast_mul, ← Finset.card_product, h2, Nat.cast_sum, hR]
    calc (#L : ℝ) = ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (#(L.filter fun p => p.1 + p.2 = s) : ℝ) := by
          rw [h, Nat.cast_sum]
      _ ≤ ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ) * Q⁻¹ := Finset.sum_le_sum hImageBound
      _ = (∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ)) * Q⁻¹ := by rw [Finset.sum_mul]
      _ ≤ #A * #B * Q⁻¹ := by gcongr
  have hBadPairBound : ∀ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ hasAllPlaceScales θ A B C p.1 p.2 c) : ℝ) ≤
      #A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹) := by
    intro c hc
    have hsub : (A ×ˢ B).filter (fun p => ¬ hasAllPlaceScales θ A B C p.1 p.2 c) ⊆
        (A ×ˢ B).filter (fun p => (R (p.1 + p.2) : ℝ) ≤ T) ∪ Finset.univ.biUnion fun w : InfinitePlace K =>
          (A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
            ⌊Real.logb 2 (w c)⌋ ∉ scaleDifferences θ A B C w p.1 p.2 c := by
      intro p hp
      obtain ⟨hpProd, hFilterProp4⟩ := Finset.mem_filter.1 hp
      unfold hasAllPlaceScales at hFilterProp4
      simp only [not_forall] at hFilterProp4
      obtain ⟨w, hw⟩ := hFilterProp4
      rcases le_or_gt (R (p.1 + p.2) : ℝ) T with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpProd, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hpProd, h, hw⟩⟩)
    calc (#((A ×ˢ B).filter fun p => ¬ hasAllPlaceScales θ A B C p.1 p.2 c) : ℝ)
        ≤ #((A ×ˢ B).filter (fun p => (R (p.1 + p.2) : ℝ) ≤ T)) + ∑ w : InfinitePlace K,
            (#((A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
              ⌊Real.logb 2 (w c)⌋ ∉ scaleDifferences θ A B C w p.1 p.2 c) : ℝ) := by
          have := (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le))
          exact_mod_cast this
      _ ≤ #A * #B * T⁻¹ + ∑ _w : InfinitePlace K, #A * #B * Q⁻¹ :=
          add_le_add hSmallRCard (Finset.sum_le_sum fun w _ => hLargeRCard c hc w)
      _ = #A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBadTripleCount := card_filter_triple_eq_sum_last A B C (fun a b c => ¬ hasAllPlaceScales θ A B C a b c)
  have hBadSumBound : (∑ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ hasAllPlaceScales θ A B C p.1 p.2 c) : ℝ)) ≤
      #C * (#A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hBadPairBound
  have hTInvLe : T⁻¹ ≤ Q⁻¹ := by rw [hT]; exact inv_anti₀ hQPos (le_mul_of_one_le_right hQPos.le hOneLeQ)
  have hA' : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hB' : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hC' : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  rw [uniform_prob_eq_card_filter_div_card4, hBadTripleCount, Finset.card_product, Finset.card_product, hRpowNeg, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_mul, div_le_iff₀ (by positivity)]
  calc _ = (∑ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ hasAllPlaceScales θ A B C p.1 p.2 c) : ℝ)) := by congr!
    _ ≤ #C * (#A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹)) := hBadSumBound
    _ = (#A * (#B * #C)) * T⁻¹ + Fintype.card (InfinitePlace K) * Q⁻¹ * (#A * (#B * #C)) := by ring
    _ ≤ (#A * (#B * #C)) * Q⁻¹ + Fintype.card (InfinitePlace K) * Q⁻¹ * (#A * (#B * #C)) := by gcongr
    _ = (Fintype.card (InfinitePlace K) + 1) * Q⁻¹ * (#A * (#B * #C)) := by ring

end ArithmeticResults.SumProduct2.ArchimedeanScaleDifferences
