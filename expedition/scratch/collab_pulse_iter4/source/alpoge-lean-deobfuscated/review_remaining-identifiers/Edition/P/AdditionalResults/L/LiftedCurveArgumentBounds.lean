/- Reading edition
Shows that frame levels are monotone in the level. Under the assumed analytic inputs, a
codimension-one fibre is covered by finitely many lifted curves whose argument derivatives
are controlled by a bounded potential.
-/

import Mathlib
import P.AdditionalResults.C.ChartFunctionCalculusRules

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K.ChartCalculus

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem mass_normalized_level_mono {C : LocalAlgebraicChart X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : AdmissibleFrame C α ξ) (hα : α ≤ α') :
    AdmissibleFrame C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.boundedCoannihilator
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem hRoots3 (h1 : AdjointPairs) (hAckInput : ChartCountingTransferProperties) (h2b : AlgebraicAdjoinRules) (hIterInput2 : FrameStabilityRules) (hChartInput4 : LocalSectionProperty) (h5 : BoundedLiftCover) (C : LocalAlgebraicChart X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (hBounded20 : HasZeroCountBound C b) (hN : AdmissibleFrame C α ξ) (hFI : FiniteIndexZilberPink C α ξ K c) (hF : IsPolyMap C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (stripRegion : Set X) (hKc : IsCompact stripRegion) (hKU : stripRegion ⊆ C.U)
    (hZeroMem11 : ∀ x ∈ C.U, F' x = 0 → x ∈ stripRegion)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' derivFun : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (derivFun t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(derivFun t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, hMuRegular, hμ, hA, hg, hIntegralRelation⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, hTProperty⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => poly_map_fderiv_frame h1 hN hF e)).2 hdim
  obtain ⟨N, hNEqCube⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have hTwiceAlphaLeN : 2 * α ≤ N := by rw [hNEqCube]; nlinarith
  have hTControl : IsPolyMap C (6 * N) t := poly_map_mono_degree ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [hNEqCube]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have hFDerivTZero : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (hTProperty x).1
  have hTNeZeroOn : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (hTProperty x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have hATNeZeroOn : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    hTNeZeroOn x hx (hinj x (hE x hx).1 _ (hFDerivTZero x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, hUProperty⟩ := exists_separating_chart_fn h1 hN T E fun x hx => ⟨(hE x hx).1, hTNeZeroOn x hx⟩
  obtain ⟨l, -, -, hl⟩ := card_avoiding_permutations_bound E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact hATNeZeroOn x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have hReANeZeroOn : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have hAControl : IsPolyMap C (7 * N) a := by
    have e1 : IsPolyMap C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA hTControl
    exact poly_map_mono_degree ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set derivUAlongT : X → ℝ := fun x => fderiv ℝ u x (T x) with hUDerivDef
  set derivAAlongT : X → ℂ := fun x => fderiv ℝ a x (T x) with hEvalNe
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with hDEq10
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have hFormArithmetic : ArithmeticCompatibleForms C (8 * N) derivUAlongT := .mono (by omega) ((hR _ _).1 (poly_map_fderiv_frame_comp h1 hN (decode2 h1 hu) hTControl))
  have hDgArithmetic : ∀ i, ArithmeticCompatibleForms C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (poly_map_fderiv_frame_comp h1 hN (decode2 h1 (hg i).1) hTControl))
  have hFormControl : IsPolyMap C (14 * N) derivAAlongT := poly_map_mono_degree (poly_map_fderiv_frame_comp h1 hN hAControl hTControl) (by omega)
  obtain ⟨hDerivUFirst, hDerivUSecond⟩ := (hC _ _).1 hAControl
  obtain ⟨hDerivAFirst, hDerivASecond⟩ := (hC _ _).1 hFormControl
  obtain ⟨uBound, hNormUBound⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (decode2 h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (derivAAlongT x).im + (-1) * ((a x).im * (derivAAlongT x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * derivUAlongT x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, hEtaPos, hEtaLt, hη⟩ := card_avoiding_permutations_bound (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -derivUAlongT y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (hReANeZeroOn x hy1)) (hUProperty x hy1))
      · exact neg_ne_zero.2 (hUProperty x hy1))
    (1 / (2 * (|uBound| + 1) * (k + 1))) (by positivity)
  have hEtaProductLeOne : 2 * η * |uBound| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hEtaLt
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => derivUAlongT x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * derivUAlongT x) with hP
  have hPControl : ArithmeticCompatibleForms C (M ^ 7) P := by
    have p1 : ArithmeticCompatibleForms C (22 * N) ψ := .mono (by omega) (chart_fn_add_smul (.mul hDerivUFirst hDerivASecond) (.mul hDerivUSecond hDerivAFirst) (-1))
    have p2 : ArithmeticCompatibleForms C (22 * N) χ := .mono (by omega) (.mul (.add (.mul hDerivUFirst hDerivUFirst) (.mul hDerivUSecond hDerivUSecond)) hFormArithmetic)
    refine .mono ?_ (.mul (.mul (.mul hFormArithmetic hDerivUFirst) (chart_fn_add_smul p1 p2 (-η)))
      (chart_fn_finset_prod fun i => chart_fn_add_smul (hDgArithmetic i) hFormArithmetic (-η)))
    have hHundredLeMSq : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [hNEqCube]; ring
  have hPNeZeroOn : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hUProperty x hx) (hReANeZeroOn x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have hThreeMSqAddThreeLePow : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have hTenMulSeventhLeEighth : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have hTenMulEighthLeNinth : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : AdmissibleFrame (C.localize P) (M ^ 8) ξ :=
    mass_normalized_level_mono ((hIterInput2 X X C α ξ hα2 hN).1 _ P hPControl).1 (by omega)
  have hPowerEstimate10 : UniformQuantitativeBounds (C.localize P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (hAckInput X X (C.localize P) (C.localize P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P hPControl hBounded20) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(differentiable_at_of_poly_map h1 hS hF hx).fderiv_prodMk (differentiable_at_of_poly_map h1 hS (decode2 h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → derivUAlongT x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * derivUAlongT x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have hPairRegular : IsLocalDiffeo (C.localize P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (poly_map_prod hF
      (poly_map_mono_degree (decode2 h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have hTxNeZero : t x ≠ 0 := fun h => hD (by simp [hUDerivDef, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((hTProperty x).2.2 hTxNeZero)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / derivUAlongT x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, hFDerivTZero, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / derivUAlongT x * derivUAlongT x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.localize P) (M ^ 8) _ ξ F' u E hN2 hPowerEstimate10
    (fun l => chart_fn_of_invert P (.mono (by omega) (hF l))) hPairRegular fun x hx =>
      ⟨⟨(hE x hx).1, hPNeZeroOn x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have hSigmaOnClosed : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(hSigmaOnClosed s hs).1, (hSigmaOnClosed s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (derivUAlongT (σ j s))⁻¹ • T (σ j s) with hζ
  have hSigmaHasDerivAt : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, hZProperty, hz2⟩ := (hChartInput4 X _ _ _ hPairRegular).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := hSigmaOnClosed s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (hPairRegular.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, hFDerivTZero, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ hZProperty
  obtain ⟨derivFun, Φ, Φ', hPhiProperties⟩ := exists_phase_bound (a0 j) (a1 j) K |uBound| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => derivUAlongT (σ j s)) (fun s => fderiv ℝ derivUAlongT (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) hEtaPos.le (inv_ne_zero hw0) hEtaProductLeOne fun s hs => by
      obtain ⟨e1, e2, hFSigmaZero, hUSigmaEq⟩ := hSigmaOnClosed s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, hPFactor, hPFinalFactor⟩ := hPx _ e2
      refine ⟨(hMuRegular.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (hSigmaHasDerivAt s hs),
        (differentiable_at_of_poly_map h1 hS hAControl e1).hasFDerivAt.comp_hasDerivAt s (hSigmaHasDerivAt s hs),
        (differentiable_at_of_poly_map h1 hS (decode2 h1 hFormArithmetic) e1).hasFDerivAt.comp_hasDerivAt s (hSigmaHasDerivAt s hs),
        (hμ _ e1).1, p2, p1, hIntegralRelation _ e1 _, ?_, ?_, fun i => ⟨(differentiable_at_of_poly_map h1 hS (decode2 h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (hSigmaHasDerivAt s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply hPFactor
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (derivUAlongT (σ j s))⁻¹ • derivAAlongT (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := hNormUBound _ (hZeroMem11 _ e1 hFSigmaZero)
        rw [hUSigmaEq, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply hPFinalFactor i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (derivUAlongT (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (derivUAlongT (σ j s) : ℂ), derivFun, Φ, Φ', fun s hs => ?_⟩
  obtain ⟨hMuCompDeriv, hCurveCondition, hCurveBound, hCurveRelation, hCurveConclusion⟩ := hPhiProperties s hs
  obtain ⟨e1, e2, -, -⟩ := hSigmaOnClosed s (Ioo_subset_Icc_self hs)
  refine ⟨?_, hMuCompDeriv, hCurveCondition, hCurveBound, hCurveRelation, hCurveConclusion.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (hSigmaHasDerivAt s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (derivUAlongT (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end EffectiveZilberPink.K.ChartCalculus
