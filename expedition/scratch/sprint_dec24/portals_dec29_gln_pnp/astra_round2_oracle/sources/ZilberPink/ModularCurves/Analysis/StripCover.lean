import Mathlib
import ZilberPink.ModularCurves.Analysis.BoxCover
import ZilberPink.ModularCurves.Analysis.CuspCover
import ZilberPink.ModularCurves.Analysis.DominantTerm
import ZilberPink.ModularCurves.Analysis.GridCover
import ZilberPink.ModularCurves.Analysis.SpanOrderEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.DominationCoverEstimate

open Metric ZilberPinkModularCurves.A.FlatTaylorEstimate

theorem log_bounds (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  have hYη : Y / η = Y * (1 / η) := by ring
  have h8 : 4 * Y ≤ Y / η := by rw [hYη]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [hYη]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have hL1 : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ hη0]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg hL1, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [hYη]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem count_bound {D C1 Zm E ℓ R2 Λ lL lY lg2 Zc cz c2 P2 Kc Kp G : ℝ} (hD : 0 ≤ D) (hR2 : 0 ≤ R2)
    (hΛ0 : 0 ≤ Λ) (hΛle : Λ ≤ D * R2 * ℓ) (hℓ2 : 2 ≤ ℓ) (hC10 : 0 ≤ C1 + 1) (hlL0 : 0 ≤ lL)
    (hlL : lL ≤ C1 * ℓ) (hc2 : c2 ≤ P2) (hc20 : 0 ≤ c2) (hcz : cz = Zc) (hZn : Zc ≤ Zm)
    (hZ0 : 0 ≤ Zc) (hKp : Kc ≤ Kp) (hKc0 : 0 ≤ Kc) (hG : G ≤ E * R2) (hG0 : 0 ≤ G)
    (hY1 : lY / lg2 + 2 ≤ 3 * ℓ) (hY0 : 0 ≤ lY / lg2 + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + cz * (4 * Λ) +
      Zc * (lY / lg2 + 2) * Kc * G ≤
      ((C1 + 1) * D + P2 * (C1 + 1) * D + 2 * Zm * D + 2 * Zm * Kp * E) * R2 * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have hlLπ : lL / Real.pi ≤ lL := div_le_self hlL0 (by linarith)
  have hlL2π : lL / (2 * Real.pi) ≤ lL := div_le_self hlL0 (by linarith)
  have hZm0 : 0 ≤ Zm := hZ0.trans hZn
  have hDR : 0 ≤ D * R2 := mul_nonneg hD hR2
  have hCl : 0 ≤ (C1 + 1) * ℓ := mul_nonneg hC10 (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * R2 * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg hlL0 (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * R2 * ℓ) := mul_le_mul hm1 hΛle hΛ0 hCl
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ P2 * (C1 + 1) * D * R2 * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * R2 * ℓ) := mul_le_mul hm hΛle hΛ0 hCl
    calc _ ≤ P2 * (((C1 + 1) * ℓ) * (D * R2 * ℓ)) :=
          mul_le_mul hc2 this (by positivity) (hc20.trans hc2)
      _ = _ := by ring
  have t3 : cz * (4 * Λ) ≤ 2 * Zm * D * R2 * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * R2 * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 hDR
      nlinarith
    calc _ ≤ Zm * (2 * (D * R2 * ℓ ^ 2)) := mul_le_mul hZn this (by positivity) hZm0
      _ = _ := by ring
  have t4 : Zc * (lY / lg2 + 2) * Kc * G ≤ 2 * Zm * Kp * E * R2 * ℓ ^ 2 := by
    have h3l : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ Zm * (2 * ℓ ^ 2) * Kp * (E * R2) := by
          refine mul_le_mul ?_ hG hG0 (mul_nonneg (mul_nonneg hZm0 (by positivity)) (hKc0.trans hKp))
          refine mul_le_mul ?_ hKp hKc0 (mul_nonneg hZm0 (by positivity))
          exact mul_le_mul hZn (hY1.trans h3l) hY0 hZm0
      _ = _ := by ring
  have : ((C1 + 1) * D + P2 * (C1 + 1) * D + 2 * Zm * D + 2 * Zm * Kp * E) * R2 * ℓ ^ 2 =
      (C1 + 1) * D * R2 * ℓ ^ 2 + P2 * (C1 + 1) * D * R2 * ℓ ^ 2 + 2 * Zm * D * R2 * ℓ ^ 2 +
        2 * Zm * Kp * E * R2 * ℓ ^ 2 := by ring
  linarith

end ZilberPinkModularCurves.A.DominationCoverEstimate

namespace ZilberPinkModularCurves.A

open Metric ZilberPinkModularCurves.A.FlatTaylorEstimate ZilberPinkModularCurves.A.DominationCoverEstimate

set_option maxHeartbeats 400000 in
theorem halfStripCover_of_localCover (h6 : A6) (h7 : TaylorDominationHalfStrip) : HalfStripCover := by
  intro N δ g m p hg
  classical
  obtain ⟨K, CT, hCT, hT⟩ := spanOrderEstimate_holds N δ g hg
  obtain ⟨D, hD, hstrip⟩ := strip_cover h6 h7 N δ g m p hg
  set A : ℝ := max 4 ((CT + K) * m * (δ + 1) * 2 ^ δ) with hAdef
  have hA4 : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with hC1
  set Zm : ℝ := 1 + p * m * (K + 1) * δ with hZm
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * Zm * D + 2 * Zm * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι hJ hc hne hr0 hr1 hη0 hη1 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with hLdef
  obtain ⟨hℓ2, hlη0, hlη, hlY1, hlL0, hlL⟩ := log_bounds Y η A δ hY hη0 hη1 hA4
  set ℓ := Real.log (Y / η) with hℓdef
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have hηL : η * L = A * (Y + 2) ^ (2 * δ) := by rw [hLdef]; field_simp
  have hL4 : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [hLdef, le_div_iff₀ hη0]
    linarith
  have hLbig : (CT + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [hηL]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, taylorCoeffTupleAtZero K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, hne⟩ := hne a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := high_cover gridCover_holds g c w r η L CT Y m hr0 hη0.le hL4 hCT (by linarith) hJ hLbig
    (fun a α => (hT (w a α)).1) hne' hc
  have hb0 : ∀ a l, 0 ≤ bW K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (NatExponents K) := fun x y h => Fin.ext (by simpa [NatExponents] using h)
  have hA2 := fun a => dominanceExceptionalIntervals_holds (Fin (K + 1)) (bW K g w a) (NatExponents K) L (hb0 a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, Cov c r η (U t) M) →
      Cov c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := Cov_iUnion_holds ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine cov_mono_set c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have hstrip' := hstrip ι J c w r η hι hJ hc hne hr0 hr1 hη0 hη1
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := hstrip' 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => cov_mono_set c r η (hstrip' _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg hlL0 hπ.le)]))
  have h3 := hfin {z // z ∈ LeadingPolynomialRoots K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => cov_mono_set c r η (hstrip' _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have hall := cov_union_two c r η (cov_union_two c r η (cov_union_two c r η h1 h2) h3) hH
  refine cov_mono_set c r η hall ?_ ?_
  ·
    rintro u ⟨hR, hYu⟩
    have him1 : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖ee u‖ ≤ 1
    · by_cases hg' : ∀ a, Good (bW K g w a) (NatExponents K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ LeadingPolynomialRoots K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, hYu, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, hzZ, hz1⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, hzZ⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [norm_expTwoPiI₄] at hq
      have hlog := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have hR2 : 0 ≤ r⁻¹ ^ 2 := by positivity
    have hΛle : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left hlη (by positivity)
    have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
    have hlLπ : Real.log L / Real.pi ≤ Real.log L := div_le_self hlL0 (by linarith [Real.pi_gt_three])
    have hlL2π : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self hlL0 (by linarith [Real.pi_gt_three])
    have hZn : ((LeadingPolynomialRoots K g w).card : ℝ) ≤ Zm := by
      have hn : (LeadingPolynomialRoots K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold LeadingPolynomialRoots
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (TaylorCoeffPolynomial K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (polyOfCoeffs_natDegree_le _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hJ a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [hZm]
      exact_mod_cast hn
    have hZ0 : (0 : ℝ) ≤ (LeadingPolynomialRoots K g w).card := by positivity
    have hZm0 : 0 ≤ Zm := hZ0.trans hZn
    have hc2 : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have hKp : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have hrE : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hY1 : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have h22 : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hC10 : 0 ≤ C1 + 1 := by rw [hC1]; linarith [hA4, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact count_bound hD hR2 hΛ0 hΛle hℓ2 hC10 hlL0 hlL hc2 (by positivity) (by rw [Fintype.card_coe]) hZn
      hZ0 hKp (by positivity) hrE (by positivity) hY1
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end ZilberPinkModularCurves.A
