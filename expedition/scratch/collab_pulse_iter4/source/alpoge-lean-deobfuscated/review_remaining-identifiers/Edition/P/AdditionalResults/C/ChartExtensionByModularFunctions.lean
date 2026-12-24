/- Reading edition
Develops closure rules for polynomial-in-generators maps under pullback, adjunction and
products, and uses them to extend nice charts so they carry modular functions with
controlled zero-count bounds.
-/

import Mathlib
import P.AdditionalResults.D.DefinableChartsAndModularIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Set ContinuousLinearMap

namespace JInvariantProperties

section
variable {X Y : Type} {C : LocalAlgebraicChart X} {D : LocalAlgebraicChart Y} {d e : ℕ} {f g : X → ℂ}

theorem pull (φ : Y → X) (h1 : MapsTo φ D.U C.U) (h2 : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {f : X → ℝ}
    (h : ArithmeticCompatibleForms C d f) : ArithmeticCompatibleForms D d fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen h => exact .gen (h2 _ h)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | mono h _ h' => exact h'.mono h
  | congr h _ h' => exact h'.congr fun y hy => h _ (h1 hy)

theorem adjoin_eq_ev (r : X → ℂ) {f : X → ℝ} (h : ArithmeticCompatibleForms C d f) : ArithmeticCompatibleForms (C.adjoinComplex r) d f :=
  pull (C := C) (D := C.adjoinComplex r) id (fun _ h => h) (fun _ h => .inr (.inr h)) h

theorem ext {f : X → ℝ} (h : ArithmeticCompatibleForms C d f) : ArithmeticCompatibleForms (C.ext ℂ) d fun p => f p.1 :=
  pull (C := C) (D := C.ext ℂ) Prod.fst (fun _ h => h.1) (fun g h => .inl ⟨g, h, rfl⟩) h

theorem isPolyMap_adjoin (r : X → ℂ) (h : IsPolyMap C d f) : IsPolyMap (C.adjoinComplex r) d f := fun l => adjoin_eq_ev r (h l)
theorem isPolyMap_ext_fst (h : IsPolyMap C d f) : IsPolyMap (C.ext ℂ) d fun p => f p.1 := fun l => ext (h l)
theorem isPolyMap_ext_snd : IsPolyMap (C.ext ℂ) 1 fun p => p.2 := fun l => .gen (.inr ⟨l, rfl⟩)
theorem mono (h : IsPolyMap C d f) (h' : d ≤ e := by norm_num) : IsPolyMap C e f := fun l => (h l).mono h'
theorem constantLift (c : ℂ) : IsPolyMap C d fun _ => c := fun _ => (ArithmeticCompatibleForms.const _).mono d.zero_le
theorem of_eqOn (h : IsPolyMap C d f) (h' : ∀ x ∈ C.U, g x = f x) : IsPolyMap C d g :=
  fun l => (h l).congr fun x hx => congrArg l (h' x hx)
theorem add (h : IsPolyMap C d f) (h' : IsPolyMap C d g) : IsPolyMap C d fun x => f x + g x :=
  fun l => ((h l).add (h' l)).congr fun _ _ => map_add l _ _
theorem const_mul5 (h : IsPolyMap C d f) (c : ℂ) : IsPolyMap C d fun x => c * f x := fun l => h (l.comp (mul ℝ ℂ c))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem mul4 (k1_2 : AdjointPairs) (h : IsPolyMap C d f) (h' : IsPolyMap C e g) : IsPolyMap C (d + e) fun x => f x * g x :=
  (k1_2 X C).2.2.2.2.2.2 d e f g h h'
theorem self (k1_2 : AdjointPairs) (r : X → ℂ) : IsPolyMap (C.adjoinComplex r) 1 r :=
  ((k1_2 X _).2.2.2.1 1 r).2 ⟨.gen (.inl rfl), .gen (.inr (.inl rfl))⟩

end

variable {D : LocalAlgebraicChart ℂ} {r r' : ℂ → ℂ}

theorem bijective_of_eq_mul {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (h : ∀ e, L e = w * e) : Function.Bijective L :=
  (funext h : ⇑L = _) ▸ mulLeft_bijective₀ w hw

theorem contDiffOn_of_hasDerivAt {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt r (r' z) z) : ContDiffOn ℝ 1 r U :=
  (DifferentiableOn.contDiffOn (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    hU).restrict_scalars ℝ

theorem shiftDerivation (k1_2 : AdjointPairs) (hs : ∀ z ∈ D.U, twoPiI * widthBound z ≠ 0) (hN : AdmissibleFrame D 10 etaFrame) (h : IsPolyMap D 2 r)
    (h' : DifferentiableOn ℂ r D.U) : ∃ r', IsPolyMap D 12 r' ∧ ∀ z ∈ D.U, HasDerivAt r (twoPiI * widthBound z * r' z) z :=
  have h1 := fun z hz => h'.hasDerivAt (hN.smooth.1.mem_nhds (x := z) hz)
  ⟨fun z => (twoPiI * widthBound z)⁻¹ * deriv r z, fun l => ((k1_2 ℂ D).2.1 10 etaFrame 2 _ hN (h l) 1).congr fun z hz => by
    rw [show fderiv ℝ (fun x => l (r x)) z = _ from (l.hasFDerivAt.comp z (h1 z hz).complexToReal_fderiv).fderiv]
    simp [etaFrame, mul_comm], fun z hz => (h1 z hz).congr_deriv (mul_inv_cancel_left₀ (hs z hz) _).symm⟩

theorem adjoin_preserves_level (k2 : ChartClosureRules) (hs : ∀ z ∈ D.U, twoPiI * widthBound z ≠ 0) (hN : AdmissibleFrame D 20 etaFrame)
    (h : ∀ z ∈ D.U, HasDerivAt r (twoPiI * widthBound z * r' z) z) (h' : IsPolyMap (D.adjoinComplex r) 20 r') : AdmissibleFrame (D.adjoinComplex r) 20 etaFrame :=
  (k2.1 ℂ D 20 etaFrame).2.1 r hN (contDiffOn_of_hasDerivAt hN.smooth.1 h) fun e => of_eqOn (const_mul5 h' e) fun z hz => by
    have := hs z hz
    rw [(h z hz).complexToReal_fderiv.fderiv]
    change _ * (_ * e) = _
    generalize twoPiI * widthBound z = w at *
    field_simp

theorem hasZeroCountBound_adjoin_eq_ev (hcAux7 : FrameStabilityRules) (hHeightBound47 : ChartClosureRules) (hMulBound7 : DominatesAckEight) (hs : ∀ z ∈ D.U, twoPiI * widthBound z ≠ 0) (hN : AdmissibleFrame D 20 etaFrame)
    (hr : ContDiffOn ℝ 1 r D.U) {g : ℂ × ℂ → ℝ} (hg : ArithmeticCompatibleForms (D.ext ℂ) 2 g) {c μ A B : ℂ × ℂ → ℂ}
    (hc : ContDiffOn ℝ 1 c {p | p.1 ∈ D.U ∧ 0 < g p}) (hA : IsPolyMap (D.ext ℂ) 30 A) (hB : IsPolyMap (D.ext ℂ) 30 B)
    {k : ℕ} (hk : k ≤ 30) {G : Fin k → ℂ × ℂ → ℝ} (hG : ∀ i, ArithmeticCompatibleForms (D.ext ℂ) 2 (G i))
    (H : ∀ p : ℂ × ℂ, p.1 ∈ D.U → 0 < g p → μ p ≠ 0 ∧ B p ≠ 0 ∧ (∀ i, |G i p| ≤ 1) ∧ ∃ c' μ' : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt c c' p ∧ HasFDerivAt μ μ' p ∧ ∀ ζ, c' ζ = μ p * (A p * (twoPiI * widthBound p.1) * ζ.1 + B p * ζ.2) ∧
        |(μ' ζ / μ p).im| ≤ ∑ i, |fderiv ℝ (G i) p ζ|) (h0 : ∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : LocalAlgebraicChart X}
    {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (hC : AdmissibleFrame C 30 ξ) (h : Monotone b ∧ HasZeroCountBound (C.abelianProd D) b) :
    (Monotone fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11)) ∧
      HasZeroCountBound (C.abelianProd (D.adjoinComplex r)) fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11) := by
  have h1 := (hcAux7 ℂ ℂ D 20 etaFrame (by norm_num) hN).2.1
  have h2 := (hHeightBound47.1 _ _ _ _).2.2 2 g h1.smooth hg ((hHeightBound47.1 _ _ _ _).1 30 (by norm_num)
    ((hcAux7 _ ℂ _ 20 _ (by norm_num) h1).1 2 g hg).1)
  rw [show {x | x ∈ (D.ext ℂ).U ∧ 0 < g x} = {p | p.1 ∈ D.U ∧ 0 < g p} by simp [LocalAlgebraicChart.ext]] at h2
  have h3 : ∀ {d f}, ArithmeticCompatibleForms (D.ext ℂ) d f → ArithmeticCompatibleForms ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).localize g).G⟩ d f :=
    pull (C := D.ext ℂ) (D := ⟨_, ((D.ext ℂ).localize g).G⟩) id (fun _ h => ⟨And.left h, trivial⟩) fun _ h => .inr h
  choose h4 h5 h6 c' μ' h7 hInv20 hInvSq using H
  refine ⟨fun M N e => Nat.mul_le_mul (by gcongr) (h.1 (by gcongr)), hMulBound7 X C D 1 b ξ _ r g c le_rfl h.1 hC
    hN.smooth hr hg h2 ⟨hc, μ, fun p => (A p * (twoPiI * widthBound p.1)) • fst ℝ ℂ ℂ + B p • snd ℝ ℂ ℂ, k, G, hk,
      fun p hp => (hInv20 p hp.1 hp.2).differentiableAt.differentiableWithinAt,
      fun p hp => ⟨h4 p hp.1 hp.2, fun ζ => (h7 p hp.1 hp.2).fderiv ▸ (hInvSq p hp.1 hp.2 ζ).1⟩,
      fun e => of_eqOn (fun l => h3 (add (const_mul5 hA e.1) (const_mul5 hB e.2) l)) fun p hp => ?_,
      fun i => ⟨h3 ((hG i).mono (by norm_num)), fun p hp => (h6 p hp.1 hp.2 i).trans_eq Nat.cast_one.symm⟩,
      fun p hp ζ => (hInv20 p hp.1 hp.2).fderiv ▸ (hInvSq p hp.1 hp.2 ζ).2⟩ (fun z hz => ⟨(h0 z hz).1, (h0 z hz).2,
      bijective_of_eq_mul (mul_ne_zero (h4 (z, _) hz (h0 z hz).1) (h5 (z, _) hz (h0 z hz).1)) fun e => ?_⟩) h.2⟩
  · change _ * (_ * e.1) + _ * e.2 = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hs _ hp.1), mul_comm, mul_comm (B p)]
  · rw [show fderiv ℝ (fun y => c (z, y)) _ = _ from ((h7 (z, _) hz (h0 z hz).1).comp _
      (hasFDerivAt_prodMk_right z (r z))).fderiv]
    simp [(hInvSq _ _ _ _).1, mul_assoc]

theorem up {N x k : ℕ} (hN : 100 ≤ N) (h : x ≤ N ^ (k + 1)) : x ^ 11 + 100 ≤ N ^ ((k + 1) * 11 + 1) := by
  have h1 := Nat.pow_le_pow_left h 11
  have h2 := Nat.le_self_pow (n := (k + 1) * 11) (by omega) N
  rw [← pow_mul] at h1
  rw [pow_succ N]
  nlinarith

theorem exists_scheme_bound_of_orthogonality {κ s L L' T' y q e e' w : ℂ} (hκ : ‖κ‖ ≤ 1) (h0 : κ * s ≠ 0) (hL : ‖L‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1)
    (hq : 1 / 2 ≤ ‖q‖) : |((κ * s * (-(2 * q) / (q ^ 2) ^ 2 * -(κ * (L * e' + y * (L' * e) - T' * e))) +
      (q ^ 2)⁻¹ * (κ * (s * w * e))) / (κ * s * (q ^ 2)⁻¹)).im| ≤
      |e'.re| + (|e'.im| + (|(w * e).im| + 4 * (‖L'‖ + ‖T'‖) * ‖e‖)) := by
  have h1 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 := norm_mul_le_of_le hκ (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hL (le_refl ‖e'‖))
    (norm_mul_le_of_le hy (norm_mul_le L' e))) (norm_mul_le T' e))
  generalize κ * (L * e' + y * (L' * e) - T' * e) = x at h4
  have h5 : ‖2 * x / q‖ ≤ 4 * ‖x‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith), Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  rw [show _ / (κ * s * (q ^ 2)⁻¹) = w * e + 2 * x / q by field_simp; ring, Complex.add_im]
  linarith [abs_add_le (w * e).im (2 * x / q).im, Complex.abs_im_le_norm (2 * x / q),
    Complex.norm_le_abs_re_add_abs_im e']

end JInvariantProperties

open JInvariantProperties

theorem chart_extension_holds : ModularDifferentialIdentities → AdjointPairs → ChartCountingTransferProperties → AlgebraicAdjoinRules → FrameStabilityRules → ChartClosureRules → DominatesAckEight → JInvariantProperties := by
  rintro ⟨hInvJNonneg, -⟩ k1_2 - hDefinedOver hcAux7 hHeightBound47 hMulBound7 D ⟨hU, hB, hN, p2, hTwoPowLeAck, baseFn, lam, alpha, a, g, hBoundedDef, hScalarsFormula, hAdEqNeg, d1, d2, hg, H⟩
  replace hInvJNonneg := fun z hz => hInvJNonneg z (hU hz)
  have t0 : twoPiI ≠ 0 := Complex.two_pi_I_ne_zero
  have hs := fun z hz => mul_ne_zero t0 (hInvJNonneg z hz).1
  have hO := hN.smooth.1
  have hNeZero := fun z hz => left_ne_zero_of_mul_eq_one (H z hz).1
  obtain ⟨Y, hYMem, hYDeriv⟩ := shiftDerivation k1_2 hs hN hBoundedDef d1
  obtain ⟨Λ, hLambdaMem, hLambdaSpec2⟩ := shiftDerivation k1_2 hs hN hScalarsFormula d2
  obtain ⟨Λ', hLambdaPrime, hLambdaPrimeSpec⟩ := shiftDerivation k1_2 hs hN hAdEqNeg ((d2.inv hNeZero).congr fun z hz => eq_inv_of_mul_eq_one_right (H z hz).1)
  have hTagFirst := fun z hz => (hInvJNonneg z hz).2.2.2.2.1
  have hTagSecond := fun z hz => (hInvJNonneg z hz).2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = fun z => (taggedConsistencyRows z - baseFn z) * alpha z := ⟨_, rfl⟩
  have hTagEq : ∀ z ∈ D.U, taggedConsistencyRows z = baseFn z + lam z * r z := fun z hz => by
    rw [hr, mul_left_comm, (H z hz).1]; ring
  have r1 := mul4 k1_2 (isPolyMap_adjoin r hScalarsFormula) (self k1_2 r)
  have r2 : IsPolyMap (D.adjoinComplex r) 3 taggedConsistencyRows := of_eqOn (add (mono (isPolyMap_adjoin r hBoundedDef)) r1) hTagEq
  have hRDeriv : ∀ z ∈ D.U, HasDerivAt r (twoPiI * widthBound z * ((-1 / 12 * (taggedConsistencyRows z * taggedConsistencyRows z + complex_rho_grade_two_blocks z) + -1 * Y z) * alpha z +
      lam z * r z * Λ' z)) z := fun z hz => (hr ▸ ((hTagSecond z hz).fun_sub (hYDeriv z hz)).fun_mul (hLambdaPrimeSpec z hz) :
    HasDerivAt r _ z).congr_deriv (by rw [sub_eq_of_eq_add' (hTagEq z hz)]; ring)
  have hInvWidthDeriv : ∀ z ∈ D.U, HasDerivAt (fun z => (widthBound z)⁻¹) (twoPiI * widthBound z * (-1 / 6 * ((widthBound z)⁻¹ * taggedConsistencyRows z))) z :=
    fun z hz => ((hTagFirst z hz).fun_inv (hInvJNonneg z hz).1).congr_deriv (by have := (hInvJNonneg z hz).1; field_simp)
  have hBoundTwenty := (hHeightBound47.1 _ _ _ _).1 20 (by norm_num) hN
  have hGrowthBound := adjoin_preserves_level hHeightBound47 hs hBoundTwenty hRDeriv (mono (add (mono (mul4 k1_2 (add (mono (const_mul5 (add (mul4 k1_2 r2 r2)
    (mono (isPolyMap_adjoin r p2))) _)) (const_mul5 (isPolyMap_adjoin r hYMem) _)) (isPolyMap_adjoin r hAdEqNeg))) (mul4 k1_2 r1 (isPolyMap_adjoin r hLambdaPrime))))
  have N2 := adjoin_preserves_level hHeightBound47 (D := D.adjoinComplex r) hs hGrowthBound hInvWidthDeriv (mono (const_mul5 (mul4 k1_2 (self k1_2 _) (isPolyMap_adjoin _ r2)) _))
  have hInvChart := adjoin_preserves_level hHeightBound47 (D := (D.adjoinComplex r).adjoinComplex fun z => (widthBound z)⁻¹) (r := id) (r' := fun z => twoPiI⁻¹ * (widthBound z)⁻¹) hs N2
    (fun z hz => (hasDerivAt_id z).congr_deriv (by rw [← mul_inv, mul_inv_cancel₀ (hs z hz)]))
    (mono (const_mul5 (isPolyMap_adjoin _ (self k1_2 _)) _))
  have hSelfBound := self k1_2 (C := ((D.adjoinComplex r).adjoinComplex fun z => (widthBound z)⁻¹).adjoinComplex id) widthBound
  have hDominates := mul4 k1_2 hSelfBound (isPolyMap_adjoin _ (isPolyMap_adjoin _ (isPolyMap_adjoin _ r2)))
  have hInvSelf := isPolyMap_adjoin id (self k1_2 (C := D.adjoinComplex r) fun z => (widthBound z)⁻¹)
  have hDomTriple := mul4 k1_2 hInvSelf (mul4 k1_2 hInvSelf hInvSelf)
  have hFderivFst : ∀ i (p : ℂ × ℂ), p.1 ∈ D.U → ∀ ζ, fderiv ℝ (fun p : ℂ × ℂ => g i p.1) p ζ = fderiv ℝ (g i) p.1 ζ.1 :=
    fun i p hp ζ => DFunLike.congr_fun (((((k1_2 ℂ D).1 hN.smooth ℝ 2 _ (((k1_2 ℂ D).2.2.2.2.1 2 _).2
      (hg i))).differentiableOn one_ne_zero).hasFDerivAt (hO.mem_nhds hp)).comp p hasFDerivAt_fst).fderiv ζ
  have F : ∀ {f : ℂ → ℂ} {w} {p : ℂ × ℂ}, HasDerivAt f w p.1 → HasFDerivAt (fun p : ℂ × ℂ => f p.1)
    (w • fst ℝ ℂ ℂ) p := fun h => h.comp_hasFDerivAt _ hasFDerivAt_fst
  have cf : ∀ {f f' : ℂ → ℂ} {G : ℂ × ℂ → Prop}, (∀ z ∈ D.U, HasDerivAt f (f' z) z) →
      ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.1) {p | p.1 ∈ D.U ∧ G p} :=
    fun h => (contDiffOn_of_hasDerivAt hO h).comp contDiffOn_fst fun _ h => h.1
  have hMulIdentity : ∀ z ∈ D.U, twoPiI * widthBound z * (widthBound z * taggedConsistencyRows z / 6) = widthBound z * (twoPiI * hParam3 z / 6) := fun z hz => by
    rw [taggedConsistencyRows, mul_div_cancel₀ _ (hInvJNonneg z hz).1]; ring
  refine ⟨(((D.adjoinComplex r).adjoinComplex fun z => (widthBound z)⁻¹).adjoinComplex id).adjoinComplex widthBound, rfl, (hHeightBound47.1 _ _ _ _).1 30 (by norm_num) (adjoin_preserves_level hHeightBound47
      hs hInvChart hTagFirst (mono (of_eqOn (const_mul5 hDominates 6⁻¹) fun _ _ => div_eq_inv_mul _ _))), mono (isPolyMap_adjoin _ (self k1_2 _)),
    mono (of_eqOn hDominates fun z hz => (mul_div_cancel₀ _ (hInvJNonneg z hz).1).symm),
    mono (of_eqOn (mul4 k1_2 (mul4 k1_2 hSelfBound hSelfBound) (isPolyMap_adjoin _ (isPolyMap_adjoin _ (isPolyMap_adjoin _ (isPolyMap_adjoin _ p2))))) fun z hz => by
      have := (hInvJNonneg z hz).1; rw [complex_rho_grade_two_blocks]; field_simp),
    mono (of_eqOn (mul4 k1_2 (mul4 k1_2 hSelfBound (mul4 k1_2 hSelfBound hSelfBound)) (isPolyMap_adjoin _ (isPolyMap_adjoin _ (isPolyMap_adjoin _ (isPolyMap_adjoin _ hTwoPowLeAck))))) fun z hz => by
      have := (hInvJNonneg z hz).1; rw [hComp10]; field_simp),
    of_eqOn (isPolyMap_adjoin _ (mul4 k1_2 hDomTriple hDomTriple)) fun z hz => by rw [← (hInvJNonneg z hz).2.1]; ring, fun X _ _ _ C ξ b hb hC hK => ?_⟩
  have hκ : ‖twoPiI / 12‖ ≤ 1 := by
    simp [twoPiI, abs_of_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have n1 : ∀ {y : ℂ}, 0 < 1 + -1 * (y.re * y.re + y.im * y.im) ↔ ‖y‖ < 1 := fun {y} => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← sq_lt_one_iff₀ (norm_nonneg y)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hq : ∀ p : ℂ × ℂ, p.1 ∈ D.U → ‖p.2‖ < 1 → 1 / 2 ≤ ‖1 - twoPiI / 12 * ((p.1 - a) * widthBound p.1 * lam p.1 * p.2 -
      (p.1 - a) * widthBound p.1 * (taggedConsistencyRows p.1 - baseFn p.1))‖ := fun p h1 h2 => by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [sub_eq_of_eq_add' (hTagEq _ h1), ← mul_assoc, ← mul_sub, norm_one, hr]
    linarith [norm_mul_le_of_le hκ (norm_mul_le_of_le (H _ h1).2.2.2.1 (norm_sub_le_of_le h2.le (H _ h1).2.1.le))]
  have hq' := fun p h1 h2 => norm_pos_iff.1 (one_half_pos.trans_le (hq p h1 h2))
  have L2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (hTagFirst z hz)).fun_mul (hLambdaSpec2 z hz)
  have hDerivMul := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (hTagFirst z hz)).fun_mul
    ((hTagSecond z hz).fun_sub (hYDeriv z hz))
  have y2 := add (mono (isPolyMap_ext_fst hBoundedDef)) (mul4 k1_2 (isPolyMap_ext_fst hScalarsFormula) isPolyMap_ext_snd)
  have K1 := hasZeroCountBound_adjoin_eq_ev hcAux7 hHeightBound47 hMulBound7 hs hBoundTwenty (contDiffOn_of_hasDerivAt hO hRDeriv) (g := fun p => 1 + -1 * (p.2.re * p.2.re + p.2.im * p.2.im))
    (((ArithmeticCompatibleForms.const 1).mono zero_le_two).add ((ArithmeticCompatibleForms.const _).mul (((isPolyMap_ext_snd Complex.reCLM).mul
      (isPolyMap_ext_snd Complex.reCLM)).add ((isPolyMap_ext_snd Complex.imCLM).mul (isPolyMap_ext_snd Complex.imCLM)))))
    (μ := fun p => twoPiI / 12 * widthBound p.1 * ((1 - twoPiI / 12 * ((p.1 - a) * widthBound p.1 * lam p.1 * p.2 -
      (p.1 - a) * widthBound p.1 * (taggedConsistencyRows p.1 - baseFn p.1))) ^ 2)⁻¹)
    ((((contDiffOn_const (c := twoPiI / 12)).mul (cf hTagFirst)).mul (((cf hYDeriv).add ((cf hLambdaSpec2).mul contDiffOn_snd)).sub
      (cf hTagSecond))).mul ((contDiffOn_const.sub (contDiffOn_const.mul (((cf L2).mul contDiffOn_snd).sub
        (cf hDerivMul)))).inv fun p hp => hq' p hp.1 (n1.1 hp.2)))
    (add (add (mono (isPolyMap_ext_fst hYMem)) (mono (mul4 k1_2 (isPolyMap_ext_fst hLambdaMem) isPolyMap_ext_snd)))
      (mono (const_mul5 (add (mul4 k1_2 y2 y2) (mono (isPolyMap_ext_fst p2))) 12⁻¹))) (mono (isPolyMap_ext_fst hScalarsFormula)) (k := 5) (by norm_num)
    (G := Fin.cons (Complex.reCLM.comp (snd ℝ ℂ ℂ)) (Fin.cons (Complex.imCLM.comp (snd ℝ ℂ ℂ)) fun i p => g i p.1))
    (Fin.cases (mono isPolyMap_ext_snd one_le_two Complex.reCLM) (Fin.cases (mono isPolyMap_ext_snd one_le_two Complex.imCLM)
      fun i => ext (hg i)))
    (fun p h1 h2 => by
      have h3 := n1.1 h2
      have h4 := hq' p h1 h3
      have h5 := mul_ne_zero (div_ne_zero t0 (by norm_num : (12 : ℂ) ≠ 0)) (hInvJNonneg _ h1).1
      have h6 := ((((F (L2 _ h1)).fun_mul hasFDerivAt_snd).fun_sub (F (hDerivMul _ h1))).const_mul (twoPiI / 12)).const_sub 1
      have h7 := (F (hTagFirst _ h1)).const_mul (twoPiI / 12)
      have hInv20 := (hasDerivAt_inv h4).comp_hasFDerivAt p h6
      have hInvSq := (HasDerivAt.fun_inv (c := fun x => x ^ 2) (hasDerivAt_pow 2 _)
        (pow_ne_zero 2 h4)).comp_hasFDerivAt p h6
      have hFDerivComb := (h7.fun_mul (((F (hYDeriv _ h1)).fun_add ((F (hLambdaSpec2 _ h1)).fun_mul hasFDerivAt_snd)).fun_sub
        (F (hTagSecond _ h1)))).fun_mul hInv20
      refine ⟨mul_ne_zero h5 (inv_ne_zero (pow_ne_zero 2 h4)), hNeZero _ h1, Fin.cases
        ((Complex.abs_re_le_norm _).trans h3.le) (Fin.cases ((Complex.abs_im_le_norm _).trans h3.le)
          (H _ h1).2.2.1), _, _, hFDerivComb, (h7.fun_mul hInvSq :), fun ζ => ⟨?_, ?_⟩⟩
      · simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd',
          Function.comp_apply]
        generalize hQ : (1 : ℂ) - twoPiI / 12 * _ = Q at h4
        rw [show Q⁻¹ = Q * (Q ^ 2)⁻¹ by field_simp]
        generalize (Q ^ 2)⁻¹ = W
        rw [← hQ]
        ring
      · rw [← (L2 _ h1).deriv, ← (hDerivMul _ h1).deriv, hMulIdentity _ h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hFderivFst _ p h1, ContinuousLinearMap.fderiv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]
        exact (exists_scheme_bound_of_orthogonality hκ h5 (H _ h1).2.2.2.1 h3.le (hq p h1 h3)).trans
          (add_le_add_right (add_le_add_right ((H _ h1).2.2.2.2 ζ.1) _) _))
    (fun z hz => ⟨n1.2 (hr ▸ (H z hz).2.1), by simp only [← hTagEq z hz, sub_self, mul_zero, zero_mul]⟩) hC
    ⟨fun _ _ h => hb (Nat.add_le_add_right h 100), hB X C b hC.smooth hb hK⟩
  have K2 := hasZeroCountBound_adjoin_eq_ev hcAux7 hHeightBound47 hMulBound7 (D := D.adjoinComplex r) hs hGrowthBound (contDiffOn_of_hasDerivAt hO hInvWidthDeriv) ((ArithmeticCompatibleForms.const 1).mono zero_le_two)
    (μ := fun p => widthBound p.1) ((contDiffOn_snd.mul (cf hTagFirst)).sub (contDiffOn_const (c := 1)))
    (mono (const_mul5 (mul4 k1_2 isPolyMap_ext_snd (isPolyMap_ext_fst r2)) 6⁻¹)) (constantLift 1) (by norm_num) (fun i => ext (adjoin_eq_ev r (hg i)))
    (fun p h1 _ => ⟨(hInvJNonneg _ h1).1, one_ne_zero, (H _ h1).2.2.1, _, _,
      (hasFDerivAt_snd.fun_mul (F (hTagFirst _ h1))).sub_const 1, F (hTagFirst _ h1), fun ζ => ⟨by simp; ring, by
        simp only [hFderivFst _ p h1, hMulIdentity _ h1, smul_apply, smul_eq_mul, mul_assoc (widthBound _), mul_div_cancel_left₀ _ (hInvJNonneg _ h1).1]
        exact (le_add_of_nonneg_right (by positivity)).trans ((H _ h1).2.2.2.2 ζ.1)⟩⟩)
    (fun z hz => ⟨one_pos, sub_eq_zero.2 (inv_mul_cancel₀ (hInvJNonneg z hz).1)⟩) hC K1
  have hContDiff := hasZeroCountBound_adjoin_eq_ev hcAux7 hHeightBound47 hMulBound7 (D := (D.adjoinComplex r).adjoinComplex fun z => (widthBound z)⁻¹) hs N2 contDiffOn_id
    ((ArithmeticCompatibleForms.const 1).mono zero_le_two) (μ := fun _ => 1) (contDiffOn_snd.sub contDiffOn_fst)
    (mono (const_mul5 (isPolyMap_ext_fst (self k1_2 _)) (-twoPiI⁻¹))) (constantLift 1) (G := Fin.elim0) (Nat.zero_le _) (fun i => i.elim0)
    (fun p h1 _ => ⟨one_ne_zero, one_ne_zero, fun i => i.elim0, _, _, hasFDerivAt_snd.fun_sub hasFDerivAt_fst,
      hasFDerivAt_const _ _, fun ζ => ⟨by
        rw [neg_mul, neg_mul, ← mul_inv, inv_mul_cancel₀ (hs _ h1)]; simp [neg_add_eq_sub], by simp⟩⟩)
    (fun z _ => ⟨one_pos, sub_self z⟩) hC K2
  have hDefined := (hDefinedOver _ _ _ 2 ((hcAux7 X ℂ C 30 ξ (by norm_num) hC).2.2 _ _ ((hHeightBound47.1 _ _ _ _).1 30 (by norm_num)
    hInvChart)).1.smooth).1 (fun p => widthBound p.2) _ ((contDiffOn_of_hasDerivAt hO hTagFirst).comp contDiffOn_snd fun _ h => h.2)
    (add (mul4 k1_2 (isPolyMap_ext_fst (f := fun p : X × ℂ => (widthBound p.2)⁻¹) fun l => pull (D := C.abelianProd _) Prod.snd (fun _ h => h.2) (fun g h => .inr ⟨g, h, rfl⟩)
      (hInvSelf l)) isPolyMap_ext_snd)
      (constantLift (-1))) (fun p hp => ⟨add_neg_eq_zero.2 (inv_mul_cancel₀ (hInvJNonneg _ hp.2).1),
        bijective_of_eq_mul (inv_ne_zero (hInvJNonneg _ hp.2).1) fun e => DFunLike.congr_fun (((hasDerivAt_id' _).const_mul
          (widthBound p.2)⁻¹).add_const (-1)).complexToReal_fderiv.fderiv e |>.trans (by simp)⟩) hContDiff.2
  rw [show ∀ D : LocalAlgebraicChart ℂ, C.abelianProd (D.adjoinComplex widthBound) = (C.abelianProd D).adjoinComplex fun p => widthBound p.2 from fun D => congrArg (LocalAlgebraicChart.mk _)
    (Set.ext fun h => by simp [LocalAlgebraicChart.adjoinComplex, LocalAlgebraicChart.abelianProd, or_left_comm])]
  refine fun M W _ _ _ h V _ _ _ F hF Z hZProp => (hDefined M W h V F hF Z hZProp).trans ?_
  have e0 : 100 ≤ M + 100 := by omega
  have e1 : M + 2 + 2 + 30 ≤ (M + 100) ^ (0 + 1) := by simp
  have e2 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (JInvariantProperties.up e0 e1)
  have hBoundLe := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (JInvariantProperties.up e0 e2)
  simp only [one_mul, ← mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) hBoundLe) 4).trans ?_)
    (hb ((JInvariantProperties.up e0 hBoundLe).trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

end EffectiveZilberPink.K
