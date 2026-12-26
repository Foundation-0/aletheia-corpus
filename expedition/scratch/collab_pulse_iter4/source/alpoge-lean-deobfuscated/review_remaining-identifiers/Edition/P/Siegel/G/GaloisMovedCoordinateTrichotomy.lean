/- Reading edition
Proves that when an inertia automorphism moves some coordinate, a normalized tuple
satisfies one of three valuation conditions at the prime, namely a Frobenius-type,
ramified-digit or high-valuation alternative.
-/

import P.Siegel.V.ValuationHeightAlternativeLemmas
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex NumberField
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
variable {g M : ℕ}

def IsDeepAtPrime (k : ComplexSubfield) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem moved_coordinate_valuation_trichotomy (M0 : 0 < M) (k : ComplexSubfield) [NumberField k] (c₀ : LayeredIndex g M) (y : LayeredIndex g M → k) (theta_mem_projective_cone : y c₀ = 1)
    (T₀ : Finset (LayeredIndex g M)) (hT₀ : IsCharacteristicCover T₀) (ten_pow_eight_le_T : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (hAPos6 : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (uniform_period_consequence2 : IsInertiaOnAlgebraic O σ)
    (c₂ : LayeredIndex g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, hSizeBound8 k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : LayeredIndex g M → Fin A) (c₁ : LayeredIndex g M), hVolumeBound k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, IsDeepAtPrime k (y c / y c') A p) := by
  classical
  have : Nonempty (LayeredIndex g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have hyPos : y c' ≠ 0 := fun e => by simpa [e, theta_mem_projective_cone] using hc' c₀
  refine ⟨c', hyPos, ?_⟩
  have hRatio : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [theta_mem_projective_cone]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (ten_pow_eight_le_T c hc) hyPos
  obtain ⟨u, hu⟩ : ∃ u : LayeredIndex g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at hRatio mem u0 ⊢
  by_cases good : ∀ b : AuxVar2 g, ∃ c, SchemeClass b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := exists_char_set_of_cover M0 _ good
    obtain ⟨c₁, hMax2⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, uniform_period_consequence2, fun _ => rfl, un,
      mem, hMax2⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := hMax2 c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [hRatio]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (valuation_comap_lt_one_iff (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, hPiFst, hPiSnd, hMax2, ord⟩ := exists_uniformizer8 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases hundred_le_lam : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := hundred_le_lam
    exact .inr ⟨c, c0, pp, _, π, wp, hPiSnd, (ha c c0).le.trans (pow_le_pow_right_of_le_one' hPiSnd.le hc)⟩
  left
  push Not at hundred_le_lam
  have pos : ∀ c, SchemeClass b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (valuation_comap_lt_one_iff (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have hFinCoe : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, hAPos6⟩ else ⟨a c, hundred_le_lam c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, hAPos6⟩ else ⟨a c, hundred_le_lam c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, hPiFst, hPiSnd, hMax2, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (hFinCoe c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (hFinCoe c c0).symm
  · exact (ha c c0).trans (congrArg _ (hFinCoe c c0).symm)

def hAInvariant (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def primaryBound (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (hAInvariant q P ^ q * q)
def totalBound3 (q P : ℕ) : ℕ := 3 * P * primaryBound q P + hAInvariant q P + P

theorem mul_div_le2 {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (hQPos20 : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ hQPos20 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

theorem height_gap_alternative_of_bounds : MainStepReduction2 := by
  intro hC h1 h2 hAux hB hH hT h5 _ g M lv
  classical
  obtain ⟨c1, hCFirst⟩ := exists_approx_closure hC hH h1 hAux hT lv
  obtain ⟨c2, hCSecond⟩ := height_sum_bound hC hH h2 lv
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (LayeredIndex g M) = q := ⟨_, rfl⟩
  have hEncLow : encodedChartWitness (hAInvariant q) := (((encodedChartWitness.const 3).mul encodedChartWitness.id2).mul (encodedChartWitness.const _)).add (encodedChartWitness.const 1)
  have hEncMid : encodedChartWitness (primaryBound q) := ((encodedChartWitness.const q).mul ((encodedChartWitness.const _).mul (encodedChartWitness.id2.mul (encodedChartWitness.const q)))).add
    ((encodedChartWitness.const q).mul ((hEncLow.pow q).mul (encodedChartWitness.const q)))
  have hEncHigh : encodedChartWitness (totalBound3 q) := ((((encodedChartWitness.const 3).mul encodedChartWitness.id2).mul hEncMid).add hEncLow).add encodedChartWitness.id2
  obtain ⟨c, hc⟩ := (hEncMid.add (encodedChartWitness.const 1)).mul (hEncHigh.pow (c1 + c2))
  refine ⟨c, fun τ k _ c₀ y 𝔥 N A P 𝒬 hRole n0 hy hYRel hden hDenAux hAPos6 AP hk hN hQ => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (compatible_of_admissible hYRel.1)).2.2.2.1 N).1 hden
  have hc' : ((primaryBound q P : ℝ) + 1) * (totalBound3 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P hDenAux
  have PQ : P ≤ totalBound3 q P := Nat.le_add_left _ _
  have hLowLeHigh : hAInvariant q P ≤ totalBound3 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hOneLeHigh : (1 : ℝ) ≤ totalBound3 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < hAInvariant q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have hPowNonneg : (0 : ℝ) ≤ (totalBound3 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (totalBound3 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ primaryBound q P * (totalBound3 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (totalBound3 q P : ℝ) ^ c1 ≤ (totalBound3 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ hOneLeHigh (Nat.le_add_right _ _)
  have t2 : (totalBound3 q P : ℝ) ^ c2 ≤ (totalBound3 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ hOneLeHigh (Nat.le_add_left _ _)
  have hYNeIff : ∀ c, y c ≠ 0 ↔ thetaConstantAtLevel M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, valueRatio, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = valueRatio M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, valueRatio, valueRatio, valueRatio, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, ten_pow_eight_le_T⟩ : ∃ T₀, IsCharacteristicCover T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, hTProp⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.ratIndicator τ hRole.1
    exact ⟨T, (hTProp T).1 hT, fun c hc => (hYNeIff c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := log_sum_le_sum_bounds (ι := (LayeredIndex g M × Finset (LayeredIndex g M) × (k →+* ℂ) × LayeredIndex g M) ⊕
      (LayeredIndex g M × (LayeredIndex g M → Fin (hAInvariant q P)) × LayeredIndex g M) ⊕ LayeredIndex g M × LayeredIndex g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ hSizeBound8 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ hVolumeBound k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => IsDeepAtPrime k (y i.2 / y i.1) (hAInvariant q P) p))
    (Sum.elim (fun _ => Height.logHeight y / totalBound3 q P + (totalBound3 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / totalBound3 q P + (totalBound3 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / hAInvariant q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, uniform_period_consequence2, c₂, mv⟩ := hQ p hp
      obtain ⟨c', hyPos, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := moved_coordinate_valuation_trichotomy (pos_of_bound lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ ten_pow_eight_le_T _ p A1 pp pM O σ vp uniform_period_consequence2 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), hyPos, h⟩, ⟨.inr (.inl (c', a, c₁)), hyPos, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((hCFirst τ k c' _ 𝔥 N (totalBound3 q P) v T φ c₁ s _ hRole ((hYNeIff c').1 (hs p hp).1) (yr c') hYRel hpr (hDenAux.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => hNotLeft (small_mono27 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((hCSecond τ k c' _ 𝔥 N (totalBound3 q P) v (fun c => a c) c₁ s _ hRole ((hYNeIff c').1 (hs p hp).1) (yr c') hYRel hpr
          (hDenAux.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (ten_pow_eight_le_T c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans hLowLeHigh) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => hNotLeft (small_mono27 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (hAInvariant q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have hSumLe : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (hAInvariant q P ^ q * q) : ℕ) : ℝ) ≤ primaryBound q P :=
    Nat.cast_le.2 (by unfold primaryBound; gcongr)
  have hMulLe := mul_le_mul_of_nonneg_right hSumLe (add_nonneg (div_nonneg h0 (zero_le_one.trans hOneLeHigh)) hPowNonneg)
  have hBoundN := mul_div_le2 (n := primaryBound q P) h0 P0 (zero_lt_one.trans_le hOneLeHigh)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hBoundQQ := mul_div_le2 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have hDivLe : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 hAPos6) (Nat.cast_le.2 AP)
  have hDivNonneg := div_nonneg h0 P0.le
  linarith
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
