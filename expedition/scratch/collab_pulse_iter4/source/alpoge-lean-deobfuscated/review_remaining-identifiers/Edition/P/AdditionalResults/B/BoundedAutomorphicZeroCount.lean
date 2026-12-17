/- Reading edition
Bounds the number of common zeros of a polynomial-type map and a controlled complex
function by an explicit constant. These estimates are combined to derive the seven-level
Ackermann domination statement.
-/

import Mathlib
import P.AdditionalResults.L.LiftedCurveArgumentBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K.ChartCalculus

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem zero_card_le (h1 : AdjointPairs) (hAckInput : ChartCountingTransferProperties) (h2b : AlgebraicAdjoinRules) (hIterInput2 : FrameStabilityRules) (hChartInput4 : LocalSectionProperty) (hPrereq : SimultaneousTransverseLift) (h5 : BoundedLiftCover)
    (h6 : separated_point_count_bound) (C : LocalAlgebraicChart X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (hBounded20 : HasZeroCountBound C b) (hN : AdmissibleFrame C α ξ) (hFI : FiniteIndexZilberPink C α ξ K c) (hF : IsPolyMap C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : IsLocalDiffeo C.U (fun x => (F x, c x)))
    (hDataZ : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, hRhoNonneg, hRhoSublevelCompact⟩ := hN.boundedCoannihilator
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have hRhoLeSum : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => hRhoNonneg y (hDataZ y hy).1) hx
  set rhoSublevel : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : rhoSublevel ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, hEpsSpec⟩ := (hChartInput4 X _ _ _ hH).2.2 rhoSublevel (hRhoSublevelCompact _) hKU
  obtain ⟨B, hB⟩ := (hRhoSublevelCompact (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(differentiable_at_of_poly_map h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have hWNonneg : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, hRBound, hex⟩ := hPrereq X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (decode2 h1 hρ)) hRhoSublevelCompact fun i => ⟨(hDataZ _ i.1.2).1, hRhoLeSum _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 heEq2 ζ hζ1 hDerivNe10 using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(hDataZ _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have hEMemSublevel : ∀ i, e i ∈ rhoSublevel := fun i => ⟨(heU i).1, by rw [heEq2 i]; exact hRBound.le⟩
    have hRhoSubRRegular : IsPolyMap C α (fun x => ρ x - R) :=
      decode2 h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have hFderivPair : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(differentiable_at_of_poly_map h1 hS hF hx).fderiv_prodMk (differentiable_at_of_poly_map h1 hS hRhoSubRRegular hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, hSectionSpec⟩ := hRoots3 h1 hAckInput h2b hIterInput2 hChartInput4 h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb hBounded20 hN hFI (poly_map_prod hF hRhoSubRRegular)
      (by rw [finrank_prod, finrank_self]; omega) rhoSublevel (hRhoSublevelCompact _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z hZEq hz2 => (hH.2.2 x hx).1 (by
        rw [hFderivPair x hx] at hZEq
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst hZEq]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, heEq2 i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have k1_2 : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have k2 : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := hDerivNe10 i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [hFderivPair _ (heU i).1, map_add, map_add, map_smul, map_smul, k1_2, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose tag3 tt hTLe21 hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' cartanForm_map_one complement_mul_add hHundredLe10 hSectionAtP hSectionAtPPrime
      have := sector_and_auxiliary_inputs hChartInput4 hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' cartanForm_map_one complement_mul_add hHundredLe10 hSectionAtP hSectionAtPPrime
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => tag3 (p, g) = j).image fun p => tt (p, g) with hE
    have hEMemWitness : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, hTLe21 _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => tag3 (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have hEValuesEq : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', cartanForm_map_one, complement_mul_add, hHundredLe10⟩ := hEpsSpec _ (hEMemSublevel (p, g))
        exact hsep p p' g s' cartanForm_map_one complement_mul_add hHundredLe10 (by rw [hEValuesEq]; exact mem_ball_self hε) (by rw [hEValuesEq]; exact complement_mul_add.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have hSumCardELe : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', hKappaSpec, Φ, Φ', hk⟩ := hSectionSpec j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine h6 (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' hKappaSpec Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨k1_2, k2, hLower, hFirstTerm, hMulLe, hLeMulL⟩ := hk t ht
        obtain ⟨u1, hWitness35⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨k1_2, k2, hLower, hFirstTerm, hMulLe, hLeMulL, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd hWitness35
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, hWitness35⟩ := hEMemWitness j g t ht
        refine ⟨u1, ?_⟩
        have hCEPolar : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [hWitness35, hCEPolar, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := hEMemWitness j g t ht
        obtain ⟨p', hTimeEq, hTimeMemIoo, hSectionEq⟩ := hEMemWitness j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le hTimeMemIoo.2.le
        obtain ⟨s', cartanForm_map_one, complement_mul_add, hHundredLe10⟩ := hEpsSpec _ (hEMemSublevel (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (hChartInput4 X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (cartanForm_map_one.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (hHundredLe10 _ (hball x hx)).1, (hHundredLe10 _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact complement_mul_add.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' cartanForm_map_one complement_mul_add hHundredLe10 (by rw [← hSectionEq]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← hSectionEq]; exact this)
        rw [← v0, ← hTimeEq, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => hSumCardELe j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end EffectiveZilberPink.K.ChartCalculus

namespace EffectiveZilberPink.K

open Module ChartCalculus

theorem dominates_ack_seven_proof (h1 : AdjointPairs) (hAckInput : ChartCountingTransferProperties) (h2b : AlgebraicAdjoinRules) (hIterInput2 : FrameStabilityRules) (hChartInput4 : LocalSectionProperty) (hPrereq : SimultaneousTransverseLift) (h5 : BoundedLiftCover)
    (h6 : separated_point_count_bound) : ComplexEquationZeroCount := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb hBounded20 hN hFI hF hDataZ
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (hDataZ x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, hJSpec, hJBound⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => poly_map_prod (poly_map_fderiv_frame h1 hN hF e) (poly_map_mono_degree (hA e) (by omega)))).1 hdim
  have hJ2 : ArithmeticCompatibleForms C (2 * M ^ 2) J := .mono (by nlinarith) hJSpec
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(differentiable_at_of_poly_map h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [hJBound x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, hNBound14⟩ := (hIterInput2 X X C M ξ (by omega) hN).1 _ J hJ2
  have hHundredLeMSq : 100 ≤ M ^ 2 := by nlinarith
  have hTenMulMLeMSq : 10 * M ≤ M ^ 2 := by nlinarith
  have hCardEstimate := zero_card_le h1 hAckInput h2b hIterInput2 hChartInput4 hPrereq h5 h6 (C.localize J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 hBounded20) hN1 (hNBound14 K c hFI)
    (fun l => chart_fn_of_invert J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(hDataZ x hx).1, (hiff x (hDataZ x hx).1).2 (hDataZ x hx).2.2⟩, (hDataZ x hx).2.1⟩
  have hCardZLe : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast hCardEstimate
  have hMSqLeMNinth : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hTenMulMNinthLeMTenth : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine hCardZLe.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have hMFourthEqSqMulSq : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have cartanForm_map_one : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have complement_mul_add : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [hMFourthEqSqMulSq]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have hHundredLe10 : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end EffectiveZilberPink.K
