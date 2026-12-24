/- Reading edition
Combines normalized monomial estimates, denominator scaling and finite sum padding to
construct monic relations for scaled embedding expressions.
-/

import P.Arithmetic.T.TraceCoordinateDescentBoundsPart2
import P.Vojta.S.ScaledEmbeddingDifferentialLinearAlgebraPart2
import P.Vojta.P.PolynomialSupportCardinalityPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields
open Fintype (card)

private theorem exists_padded_sum_index {κ : Type} (T : Finset κ) {N : ℕ} (hT : T.card ≤ N) :
    ∃ p : Fin N → Option κ, ∀ {M : Type} [AddCommMonoid M] (h : κ → M), ∑ j, (p j).elim 0 h = ∑ α ∈ T, h α := by
  classical
  obtain ⟨emb⟩ : Nonempty (T ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hT)
  let p : Fin N → Option κ := fun j => if h : ∃ a, emb a = j then some (Classical.choose h).1 else none
  have hp : ∀ a : T, p (emb a) = some a.1 := by
    intro a
    have h : ∃ a', emb a' = emb a := ⟨a, rfl⟩
    simp only [p, h, dite_true]
    rw [emb.injective (Classical.choose_spec h)]
  refine ⟨p, fun h => ?_⟩
  rw [← Finset.sum_coe_sort T]
  have h1 : ∑ a : T, h a.1 = ∑ j ∈ Finset.univ.map emb, (p j).elim 0 h := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => by rw [hp]; rfl
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  have : ¬ ∃ a, emb a = j := fun ⟨a, ha⟩ => hj (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)
  simp only [p, this, dite_false]
  rfl

private theorem normalized_monomial_le_one {F W ι : Type} [Field F] [Fintype ι] [FunLike W F ℝ]
    [MonoidWithZeroHomClass W F ℝ] [NonnegHomClass W F ℝ] (w : W) (m : ι → F) (i₀ : ι)
    (hle : ∀ i, w (m i) ≤ w (m i₀)) (α : ι →₀ ℕ) : w (∏ i, (m i / m i₀) ^ α i) ≤ 1 := by
  rw [map_prod]
  refine Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow, map_div₀]
  exact pow_le_one₀ (div_nonneg (apply_nonneg w _) (apply_nonneg w _))
    (div_le_one_of_le₀ (hle i) (apply_nonneg w _))

private theorem scale_monic_relation {E : Type} [CommRing E] {n : ℕ} (a : Fin n → E) (x d : E)
    (h : x ^ n + ∑ k : Fin n, a k * x ^ (k : ℕ) = 0) :
    (d * x) ^ n + ∑ k : Fin n, d ^ (n - k : ℕ) * a k * (d * x) ^ (k : ℕ) = 0 := by
  have key : ∀ k : Fin n, d ^ (n - k : ℕ) * a k * (d * x) ^ (k : ℕ) = d ^ n * (a k * x ^ (k : ℕ)) := by
    intro k
    have hd : d ^ n = d ^ (n - k : ℕ) * d ^ (k : ℕ) := by rw [← pow_add, Nat.sub_add_cancel k.2.le]
    rw [hd]
    ring
  rw [mul_pow, Finset.sum_congr rfl fun k _ => key k, ← Finset.mul_sum, ← mul_add, h, mul_zero]

private theorem aeval_algebraMap_eq_support_sum {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (q : MvPolynomial ι E) (r : ι → F) :
    aeval (algebraMap F E ∘ r) q = ∑ α ∈ q.support, q.coeff α * algebraMap F E (∏ i, r i ^ α i) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [map_prod, map_pow]

private theorem integral_mul_pow_and_embedding_bound {E : Type} [Field E] {B : ℝ} {d : E} (hDIntegral3 : IsIntegral ℤ d)
    (hd : ∀ τ : E →+* ℂ, ‖τ d‖ ≤ Real.exp B) {x : E}
    (hx : IsIntegral ℤ (d * x) ∧ ∀ τ : E →+* ℂ, ‖τ (d * x)‖ ≤ 2 * Real.exp B) (m : ℕ) :
    IsIntegral ℤ (d ^ (m + 1) * x) ∧ ∀ τ : E →+* ℂ, ‖τ (d ^ (m + 1) * x)‖ ≤ 2 * Real.exp ((m + 1 : ℕ) * B) := by
  have he : d ^ (m + 1) * x = d ^ m * (d * x) := by ring
  rw [he]
  refine ⟨(hDIntegral3.pow m).mul hx.1, fun τ => ?_⟩
  rw [map_mul, map_pow, norm_mul, norm_pow, Real.exp_nat_mul, pow_succ]
  calc ‖τ d‖ ^ m * ‖τ (d * x)‖ ≤ Real.exp B ^ m * (2 * Real.exp B) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hd τ) m) (hx.2 τ) (norm_nonneg _) (by positivity)
    _ = 2 * (Real.exp B ^ m * Real.exp B) := by ring

theorem scaled_embedding_monic_relation : ClearedCoordinateIntegralEquation := by
  intro F γ σ E _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B y z q t₀ hT0 D hW hN hz hq hD hy t ϑ hreg b I u hI hu l
  set baseEmbed := algebraMap F E
  set m := 𝒮.logDerivMinor c t ϑ with hm
  set d : E := baseEmbed (D : F)
  have hPredMapped : 𝒮.Regular2 (algebraMap E E ∘ (baseEmbed ∘ c)) (baseEmbed ∘ t) (baseEmbed ϑ) :=
    ScaledEmbeddingDifferentials.regular_map2 𝒮 baseEmbed hreg
  have hIE : 𝒮.logDerivMinor (algebraMap E E ∘ (baseEmbed ∘ c)) (baseEmbed ∘ t) (baseEmbed ϑ) I ≠ 0 := by
    change 𝒮.logDerivMinor (baseEmbed ∘ c) (baseEmbed ∘ t) (baseEmbed ϑ) I ≠ 0
    rw [ScaledEmbeddingDifferentials.minor_map2]
    exact (map_ne_zero baseEmbed).2 hI
  have heq := (hW.2.2.2 E (baseEmbed ∘ t) (baseEmbed ϑ) hPredMapped b).2 I u hIE hu l
  have hRatioEq : (fun I' => 𝒮.logDerivMinor (algebraMap E E ∘ (baseEmbed ∘ c)) (baseEmbed ∘ t) (baseEmbed ϑ) I' /
      𝒮.logDerivMinor (algebraMap E E ∘ (baseEmbed ∘ c)) (baseEmbed ∘ t) (baseEmbed ϑ) I) = baseEmbed ∘ fun I' => m I' / m I := by
    funext I'
    change 𝒮.logDerivMinor (baseEmbed ∘ c) (baseEmbed ∘ t) (baseEmbed ϑ) I' / 𝒮.logDerivMinor (baseEmbed ∘ c) (baseEmbed ∘ t) (baseEmbed ϑ) I = _
    simp only [ScaledEmbeddingDifferentials.minor_map2, Function.comp_apply, map_div₀, hm]
  set v := 𝒮.logDeriv4 (baseEmbed ∘ c) (baseEmbed ∘ t) (baseEmbed ϑ) (Sum.elim (z b) u) l
  have heq' : v ^ n + ∑ k : Fin n, aeval (baseEmbed ∘ fun I' => m I' / m I) (q b I l k) * v ^ (k : ℕ) = 0 := by
    rw [← hRatioEq]
    exact heq
  have hs := scale_monic_relation _ v d heq'
  have hcard : ∀ k, (q b I l k).support.card ≤ N := fun k => by
    refine (PolynomialSupportBounds.card_support_le_of_total_degree_le10 _ (hW.1 b I l k)).trans (le_trans ?_ hN)
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
    exact Nat.pow_le_pow_right n.succ_pos (Nat.le_succ _)
  choose p hSumEq19 using fun k => exists_padded_sum_index (q b I l k).support (hcard k)
  have hDIntegral3 : IsIntegral ℤ d := (RingOfIntegers.isIntegral_coe D).algebraMap
  have hEmbedBound : ∀ τ : E →+* ℂ, ‖τ d‖ ≤ Real.exp B := fun τ => hD (τ.comp baseEmbed)
  refine ⟨fun k j => (p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α,
    fun k j => (p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i, fun k j => ?_, fun k j w hw => ?_,
    fun k j w hw => ?_, ?_⟩
  · show IsIntegral ℤ ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α) ∧
      ∀ τ : E →+* ℂ, ‖τ ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α)‖ ≤
        2 * Real.exp ((n - k : ℕ) * B)
    have hZeroIntegral : IsIntegral ℤ (0 : E) ∧ ∀ τ : E →+* ℂ, ‖τ 0‖ ≤ 2 * Real.exp ((n - k : ℕ) * B) :=
      ⟨isIntegral_zero, fun τ => by rw [map_zero, norm_zero]; positivity⟩
    rcases p k j with _ | α
    · exact hZeroIntegral
    · rcases Set.mem_insert_iff.1 (hq b I l k α) with h0 | hmem
      · simpa only [Option.elim, h0, mul_zero] using hZeroIntegral
      · obtain ⟨m', hm'⟩ : ∃ m', n - (k : ℕ) = m' + 1 := ⟨n - k - 1, by omega⟩
        simp only [Option.elim]
        rw [hm']
        exact integral_mul_pow_and_embedding_bound hDIntegral3 hEmbedBound (hy _ hmem) m'
  · show w ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) ≤ 1
    rcases p k j with _ | α
    · simp
    · exact normalized_monomial_le_one w m I hw α
  · show w ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) ≤ 1
    rcases p k j with _ | α
    · simp
    · exact normalized_monomial_le_one w m I hw α
  · refine Eq.trans ?_ hs
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hCoeffEq : ∀ j, ((p k j).elim 0 fun α => d ^ (n - k : ℕ) * (q b I l k).coeff α) *
        baseEmbed ((p k j).elim 0 fun α => ∏ i, (m i / m I) ^ α i) =
        (p k j).elim 0 fun α => d ^ (n - k : ℕ) * ((q b I l k).coeff α * baseEmbed (∏ i, (m i / m I) ^ α i)) :=
      fun j => by rcases p k j with _ | α <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => hCoeffEq j, hSumEq19, aeval_algebraMap_eq_support_sum, Finset.mul_sum]

end ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
