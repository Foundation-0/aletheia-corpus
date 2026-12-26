/- Reading edition
Defines a weighted measure of valuation closeness to one and combines exceptional tuple
counts and height estimates to bound averages of this measure over ratios.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ValuationCloseness
open Finset Real NumberField IsDedekindDomain Module ArithmeticCore.V.Vojta ArithmeticResults.SumProduct2
open scoped Classical

noncomputable def valuationCloseness {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (x - 1)), (Δ q : ℝ) / 3 * logNorm2 q / finrank ℚ K

theorem exceptional_of_comp_injective_of_le {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : Exceptional2 e (v ∘ ι)) : Exceptional2 E v := by
  obtain ⟨H, hHNeZero, ⟨hCoeffBound2, hEvalSpec⟩, hEvalZero⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply hHNeZero
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (hCoeffBound2.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact hEvalSpec.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact hEvalZero

private theorem log_norm_nonneg {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ logNorm2 q :=
  Real.log_natCast_nonneg _

private theorem valuationCloseness_le_total_third {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    valuationCloseness S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * logNorm2 q) / finrank ℚ K / 3 := by
  calc valuationCloseness S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * logNorm2 q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (log_norm_nonneg q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring

private theorem affineHeight_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ affineHeight2 x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem valuation_div {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : valuationOrder2 q (x / y) = valuationOrder2 q x - valuationOrder2 q y := by
  unfold valuationOrder2
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem sum_closeness_low_height_le {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (hInduct10 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationOrder2 q s = 0 ∧ ∀ j, valuationOrder2 q (u j) = 0) → affineHeight2 s ≤ T → (∀ j, affineHeight2 (u j) ≤ T) →
      ¬ Exceptional2 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (hvNe20 : ∀ i, v i ≠ 0) (hSUnit : ∀ i, ∀ q ∉ S, valuationOrder2 q (v i) = 0)
    (hNotExceptional : ¬ Exceptional2 E v) (hIndicatorSum : ∀ j : Fin k, v j.succ ≠ 1) (hs : affineHeight2 (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => affineHeight2 (v j.succ) ≤ T), valuationCloseness S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => affineHeight2 (v j.succ) ≤ T) with hIndexJ
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have hCardJLe : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := hInduct10 #J hCardJLe (v 0) u (hvNe20 0) (fun i => ⟨hvNe20 _, hIndicatorSum _⟩)
    (fun q hq => ⟨hSUnit 0 q hq, fun i => hSUnit _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => hNotExceptional (exceptional_of_comp_injective_of_le hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (log_norm_nonneg q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * valuationOrder2 q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (hIndicatorSum _)
  have hDeltaLeReal : (Δ q : ℝ) ≤ 3 * (valuationOrder2 q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (log_norm_nonneg q)
  exact le_max_of_le_right (by linarith)

private theorem sum_closeness_le_with_errors {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (hRhoNonneg21 : 0 ≤ ρ) (hρ : ∀ x, valuationCloseness S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (hInduct10 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationOrder2 q s = 0 ∧ ∀ j, valuationOrder2 q (u j) = 0) → affineHeight2 s ≤ T → (∀ j, affineHeight2 (u j) ≤ T) →
      ¬ Exceptional2 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (hvNe20 : ∀ i, v i ≠ 0) (hSUnit : ∀ i, ∀ q ∉ S, valuationOrder2 q (v i) = 0) :
    ∑ j : Fin k, valuationCloseness S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if Exceptional2 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight2 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight2 (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, affineHeight2 (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (affineHeight_nonneg _) hT.le
  have hExceptIndNonneg : 0 ≤ (if Exceptional2 E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hHeight0DivNonneg : 0 ≤ affineHeight2 (v 0) / T := div_nonneg (affineHeight_nonneg _) hT.le
  have hKRhoThirdNonneg : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hRhoNonneg21) (by norm_num)
  have hThirdNonneg2 : 0 ≤ ρ / 3 := by linarith
  by_cases hCases19 : Exceptional2 E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < affineHeight2 (v 0)
  · have hSumClosenessLe : ∑ j : Fin k, valuationCloseness S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => valuationCloseness S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if Exceptional2 E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight2 (v 0) / T := by
      rcases hCases19 with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < affineHeight2 (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hKRhoThirdNonneg, mul_nonneg hThirdNonneg2 hnn]
  · push Not at hCases19
    obtain ⟨hCountBound10, hIndicatorSum, hs⟩ := hCases19
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => affineHeight2 (v j.succ) ≤ T)]
    have h1 := sum_closeness_low_height_le S Δ k E T B hInduct10 v hvNe20 hSUnit hCountBound10 hIndicatorSum hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ affineHeight2 (v j.succ) ≤ T),
        valuationCloseness S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, affineHeight2 (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg hThirdNonneg2 (div_nonneg (affineHeight_nonneg _) hT.le))
      have : 1 < affineHeight2 (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc valuationCloseness S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (affineHeight2 (v j.succ) / T) := le_mul_of_one_le_right hThirdNonneg2 this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if Exceptional2 E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight2 (v 0) / T) :=
      mul_nonneg hKRhoThirdNonneg (by linarith)
    linarith

theorem average_ratio_closeness_le {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (hGammaConst : ∀ c ∈ Γ, ∀ q ∉ S, valuationOrder2 q c = valuationOrder2 q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * logNorm2 q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (hExceptionalCount : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional2 E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (hInduct10 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuationOrder2 q s = 0 ∧ ∀ j, valuationOrder2 q (u j) = 0) → affineHeight2 s ≤ T → (∀ j, affineHeight2 (u j) ≤ T) →
      ¬ Exceptional2 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, affineHeight2 (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have hCardImageEq : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have hCardQEq : #Q = #Γ := Finset.card_image_of_injOn hinj
  have hSumQEq : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have hQNeZero : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (hCardImageEq c hc) hc0
  have hQValZeroOutsideS : ∀ x ∈ Q, ∀ q ∉ S, valuationOrder2 q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [valuation_div q (hCardImageEq c hc) hc0, hGammaConst c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with hNSpec
  have hN : 1 ≤ N := hR₀.trans hR
  have hNPosReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hRZeroPosReal : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hCardPEq : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [hCardQEq]
  have hRhoNonneg21 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (log_norm_nonneg q))
      (Nat.cast_nonneg _)
  have hClosenessLeThird : ∀ x, valuationCloseness S Δ x ≤ ρ / 3 := fun x => hρ ▸ valuationCloseness_le_total_third S Δ x
  have hSumCoordEq : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, hCardQEq, hSumQEq, nsmul_eq_mul]
    simp
  have hCountBound10 : (#(P.filter fun u => Exceptional2 E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := hExceptionalCount (fun _ => Q) N hN (fun _ => hCardQEq.ge)
    rw [← hP, hCardPEq, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this hNPosReal
  have hIndicatorSum : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have hSumClosenessBound := Finset.sum_le_sum fun v (hWitness : v ∈ P) =>
    sum_closeness_le_with_errors S Δ k E ρ T B hRhoNonneg21 hClosenessLeThird hT hB hInduct10 v
      (fun i => hQNeZero _ (Fintype.mem_piFinset.1 hWitness i)) (fun i => hQValZeroOutsideS _ (Fintype.mem_piFinset.1 hWitness i))
  set G := ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀) with hG
  set hDiagSum := ∑ c ∈ Γ, affineHeight2 (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, valuationCloseness S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [hSumCoordEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if Exceptional2 E v then (1 : ℝ) else 0) = #(P.filter fun u => Exceptional2 E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hSumCoordEq (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSumHeight0 : ∑ v ∈ P, affineHeight2 (v 0) = (N : ℝ) ^ k * hDiagSum := hSumCoordEq affineHeight2 0
  have hSumHeightSuccDivT : ∑ v ∈ P, ∑ j : Fin k, affineHeight2 (v j.succ) / T = k * ((N : ℝ) ^ k * hDiagSum) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hSumCoordEq (fun x => affineHeight2 x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if Exceptional2 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight2 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight2 (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if Exceptional2 E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, affineHeight2 (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, affineHeight2 (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, hSumHeight0, hSumHeightSuccDivT, hCardPEq] at hSumClosenessBound
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hRhoNonneg21) (by norm_num)
  have hNPowPos : 0 < (N : ℝ) ^ k := pow_pos hNPosReal k
  have hHeightSumNonneg : 0 ≤ hDiagSum := Finset.sum_nonneg fun c _ => affineHeight_nonneg _
  have hm1 := mul_le_mul_of_nonneg_left hCountBound10 ha
  have hSumBound := mul_le_mul_of_nonneg_left hIndicatorSum (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) hNPowPos.le))
  have hAverage : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * hDiagSum) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * hDiagSum / T) + ρ / 3 * (k * ((N : ℝ) ^ k * hDiagSum) / T) =
        2 * k * ρ / (3 * T) * hDiagSum * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, hSumBound, hT', hB']
  have hTotalClosenessBound := le_of_mul_le_mul_right hAverage hNPowPos
  have hErrorTermMono : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hRZeroPosReal (by exact_mod_cast hR)) ha
  have hAvgClosenessBoundN : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (hDiagSum / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (hDiagSum / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * hDiagSum - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) hNPosReal.le
  linarith

theorem weighted_pair_closeness_lower_bound {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (hNonzero : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm2 q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * logNorm2 q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have hPairClosenessSumEq : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * logNorm2 q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (hNonzero Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => valuationCloseness S Δ (c / c₀))]
    simp only [valuationCloseness, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm2 q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * logNorm2 q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * logNorm2 q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationCloseness S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [hPairClosenessSumEq Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring

end ArithmeticResults.SumProduct2.ValuationCloseness
