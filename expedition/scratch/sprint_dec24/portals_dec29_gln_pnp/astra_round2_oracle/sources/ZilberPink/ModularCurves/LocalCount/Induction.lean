import Mathlib
import ZilberPink.ModularCurves.LocalCount.Cover
import ZilberPink.ModularCurves.LocalCount.RelationMain
import ZilberPink.ModularCurves.LocalCount.Determinant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H.RelationClassCover

open Metric Finset

noncomputable section

variable {n : ℕ}

def Setup (P : Piece n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ UpperHalfPlaneSet₅, P.β u k₀ = w) ∧ Indep P (S0 S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def Hyp (P : Piece n) (S : Finset (Fin n)) (i k i' k' : Fin n) (Sg : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (Sg : Set ℂ) ⊆ R ∧ (∀ u ∈ Sg, MobiusRel (matrixAtSlot 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ Sg, MobiusRel (matrixAtSlot 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ Sg, NotScalar (matrixAtSlot 0 (x u))) ∧ (i' = k' → ∀ u ∈ Sg, NotScalar (matrixAtSlot 1 (x u))) ∧
    (∀ u ∈ Sg, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ S0 S i k i' k', P.e s = 0) ∨ ∀ u ∈ Sg, u.im ≤ T)

theorem hyp_sub {P : Piece n} {S : Finset (Fin n)} {i k i' k' : Fin n} {Sg : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : Hyp P S i k i' k' Sg x T) {Sg' : Finset ℂ} (hs : Sg' ⊆ Sg) :
    Hyp P S i k i' k' Sg' x T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => h6 u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem rels {P : Piece n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : Setup P S i k i' k' v1 v2) {Sg : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : Hyp P S i k i' k' Sg x T) (z δ : ℕ) (hz2 : 2 ≤ z) (hz8 : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : State z δ (Sg : Set ℂ) x) :
    ∃ Q : IndexSubsets (z - 1) → (Fin 8 → ℕ) → MvPolynomial (S0 S i k i' k') ℂ,
      (∀ J' : IndexSubsets (z - 1), ∃ α ∈ MonomialExponentsOn J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : IndexSubsets (z - 1), ∀ u ∈ Sg, ∑ α ∈ MonomialExponentsOn J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : S0 S i k i' k' => P.β u s) (Q J' α) * intMonomial (x u) α = 0 := by
  obtain ⟨hc, -, hv1S, hv1, hv1i, hv1k, hv2S, hv2⟩ := hs
  obtain ⟨hR, hM0, hM1, hN0, hN1, -, -⟩ := h
  have H := fun J' : IndexSubsets (z - 1) => ZilberPinkModularCurves.H.H4_holds n P S i k i' k' v1 v2 Sg x z δ hc hv1S hv1 hv1i
    hv1k hv2S hv2 (hR.trans R_subset_Hc) hM0 hM1 hN0 hN1 hz2 hz8 hδ hst J'.1 J'.2
  choose Q hQ1 hQ2 hQ3 using H
  exact ⟨Q, hQ1, hQ2, hQ3⟩

theorem base_zero (P : Piece n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : IndexSubsets 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : IndexSubsets 1, ∑ α ∈ MonomialExponentsOn J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * intMonomial (x u) α = 0)
    (U : Set ℂ) (hcl : Class (cQ P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := hcl
  funext j0
  let a : IndexSubsets 1 := ⟨{j0}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have hlow : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have hne : cQ P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, cQ P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb hne => absurd (monomials_singleton_unique j0 d b hb α.1 α.2) hne)] at hr
  have hx : intMonomial (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold intMonomial at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, hαj⟩ := pow_eq_zero_iff'.1 hj
  have hjj : j = j0 := by
    by_contra hne'
    have hαm := α.2
    simp only [MonomialExponentsOn, Finset.mem_filter] at hαm
    exact hαj (hαm.2 j (by simp [a, hne']))
  subst hjj
  simpa using hxj

theorem claim {P : Piece n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : Setup P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (Sg : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → Hyp P S i k i' k' Sg x T → State (w + 2) δ (Sg : Set ℂ) x →
        (Sg.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨Cc, hCc0, hcov⟩ := cover P (S0 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨Cc * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T Sg x hT h hst
    obtain ⟨Q, hQne, hQdeg, hQrel⟩ := rels hs h 2 δ le_rfl (by norm_num) hδ hst
    have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, hcv, hW⟩ := hcov (2 - 1) Q hQdeg hQne Sg T (1 / 8) (1 / 8) h.1 hT2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((Sg.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : Sg.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu huW
          have h0 := base_zero P _ Q x u (fun J' => hQrel J' u hu) _ hc ⟨huW, hu⟩
          have hdet := (h.2.1 u hu).1
          rw [h0] at hdet
          simp [matrixAtSlot, Matrix.det_fin_two] at hdet
        rw [hempty]
        norm_num
      · exact hc
    have hcard := card_le_sum Sg m W hcv 3 hB
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hlog : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have e8 : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have h8 : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, e8]
        apply Real.log_le_log (by positivity)
        have h83 : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 3
          norm_num at this
          linarith
        have h43 : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [e8]; linarith)
      have := log_sq_le_rpow T (3 * ε) hT1 (by positivity)
      nlinarith
    calc (Sg.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (Cc * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (Cc * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hCc0 (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have hd1 : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨ρ1, hρ1, T0, hdet6⟩ := ZilberPinkModularCurves.H.H6_holds (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε hd1 hε
    have hD1 : 1 ≤ EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ hH6 ε := by
        unfold hH6
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ hd1
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * hH6 ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold EightfoldAuxiliaryExponent AuxiliaryExponent
      omega
    obtain ⟨C', T1', hIH⟩ := ih (by omega) (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨Cc, hCc0, hcov⟩ := cover P (S0 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have hρ'0 : 0 < min ρ1 (1 / 2) := lt_min hρ1 (by norm_num)
    refine ⟨Cc * (4 / (min ρ1 (1 / 2)) ^ 2) *
      ((2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max T0 T1') 2, ?_⟩
    intro T Sg x hT h hst
    have hT0 : T0 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hT1' : T1' ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT
    have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    have hParameterPos : (0 : ℝ) < T := by linarith
    obtain ⟨Q, hQne, hQdeg, hQrel⟩ := rels hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have htε := Real.rpow_pos_of_pos hParameterPos (-ε)
    have htε1 : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min ρ1 (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have hr4 : min ρ1 (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right ρ1 (1 / 2 : ℝ)
      nlinarith
    have hη0 : 0 < (T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos hParameterPos _
    have hη4 : (T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg hParameterPos.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, hcv, hW⟩ := hcov (w + 1 + 2 - 1) Q hQdeg hQne Sg T
      (min ρ1 (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 hTr hr0 hr4 hη0 hη4 h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((Sg.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((Sg.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ Sg := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := ZilberPinkModularCurves.A.Class_mono_holds _ _ (cQ P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min ρ1 (1 / 2) * (T : ℝ) ^ (-ε) / 2) (ρ1 * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) htε.le)
          le_rfl hUs hc
        obtain ⟨t, ch, hcw⟩ := (class_iff _ _ _ _).1 hc'
        have hrel : RelOn (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (cQ P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((Sg.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ Sg := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (MonomialExponentsOn J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : S0 S i k i' k' => P.β u s) (Q J' α) *
              intMonomial (x u) α)).trans (hQrel J' u hu')
        have hxb : ∀ u ∈ ((Sg.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have hstU := hdet6 (w + 1 + 2) x T _ (cQ P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => card_monomialType_le J'.1 _) hT0 hxb hrel hcw
        have hIHU := hIH T (Sg.filter (fun u => u ∈ W j)) x hT1'
          (hyp_sub h (Finset.filter_subset _ _)) hstU
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := hIHU
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := card_le_sum Sg m W hcv _ hB
    have hte := Real.rpow_pos_of_pos hParameterPos ε
    have hr2 : (min ρ1 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min ρ1 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg hParameterPos.le ε
      have ht2 : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul hParameterPos.le, Real.rpow_two]
      rw [ht, ht2]
      have h1 : min ρ1 (1 / 2) ≠ 0 := hρ'0.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have hlog : Real.log (T / (T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div hParameterPos.ne' hη0.ne', Real.log_rpow hParameterPos]
      ring
    have hls := log_sq_le_rpow T ε (by linarith) hε
    have hexp : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add hParameterPos, ← Real.rpow_add hParameterPos]
      congr 1
      push_cast
      ring
    have hA0 : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (Sg.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (Cc * (min ρ1 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm hA0
      _ = Cc * (4 / (min ρ1 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [hr2, hlog]; ring
      _ ≤ Cc * (4 / (min ρ1 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ hA0
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCc0 (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (Cc * (4 / (min ρ1 (1 / 2)) ^ 2) *
            ((2 * (EightfoldAuxiliaryExponent (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [hexp]

end

end ZilberPinkModularCurves.H.RelationClassCover
