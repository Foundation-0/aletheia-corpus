import Mathlib
import ZilberPink.ModularCurves.GeneralField.Statements
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

open Polynomial UpperHalfPlane

noncomputable section

namespace TorsionBoundAndJInvariantImage

theorem sl2_countable : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem fibre_countable (hJ3c : ZilberPinkModularCurves.P.J3c) (N : ℕ) (x : ℂ) :
    {y | ModRel N x y}.Countable := by
  have := sl2_countable
  by_cases h : ∃ τ0 : ℍ, modularJ τ0 = x
  · obtain ⟨τ0, hτ0⟩ := h
    have hsub : {y | ModRel N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => modularJComplex₂ ((N : ℂ) * ((γ • τ0 : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := hJ3c τ0 τ (hτ0.trans hx)
      refine ⟨γ, ?_⟩
      show modularJComplex₂ ((N : ℂ) * ((γ • τ0 : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', jC_coe_eq_jF, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | ModRel N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem fibre_finite (hJ3c : ZilberPinkModularCurves.P.J3c) (hJ4b : ZilberPinkModularCurves.J.J4b) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | ModRel N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := hJ4b N hN
  have hset : {y | ModRel N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have hne : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | ModRel N x y} := by
      rw [hset]
      ext y
      simp [h0]
    rw [this]
    exact fibre_countable hJ3c N x
  rw [hset]
  exact Polynomial.finite_setOfPred_isRoot hne

end TorsionBoundAndJInvariantImage

theorem modularRelAlgebraic_of_transport
    (hG1b : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), ModRel N x y → ModRel N (σ x) (σ y))
    (hC1 : C1) : ModularRelAlgebraic := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (not_modRel_zero _ _)
  have hfin := TorsionBoundAndJInvariantImage.fibre_finite ZilberPinkModularCurves.J.J3c_holds ZilberPinkModularCurves.J.modularPolynomialExists_holds N hN x
  have hyK : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra htr
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := hC1 (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y htr m
    have hσx : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : ModRel N (σ x) (σ y) := hG1b (σ : ℂ →+* ℂ) N x y hxy
    rw [hσx, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact hyK.restrictScalars ℚ

end

end ZilberPinkModularCurves.C


namespace ZilberPinkModularCurves.C

open Polynomial

noncomputable section

theorem coefficientDescent_holds : CoefficientSpanDescent := by
  intro k _ _ Φ
  classical
  let cs : Finset ℂ :=
    Φ.support.biUnion (fun i => (Φ.coeff i).support.image (fun l => (Φ.coeff i).coeff l))
  let W : Submodule k ℂ := Submodule.span k (cs : Set ℂ)
  have hmem : ∀ i l, (Φ.coeff i).coeff l ∈ W := by
    intro i l
    by_cases h : (Φ.coeff i).coeff l = 0
    · rw [h]
      exact W.zero_mem
    · apply Submodule.subset_span
      have hi : i ∈ Φ.support := by
        rw [mem_support_iff]
        intro h'
        apply h
        rw [h', coeff_zero]
      have hl : l ∈ (Φ.coeff i).support := mem_support_iff.2 h
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  have hfd : FiniteDimensional k W := FiniteDimensional.span_finset k cs
  let bW := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => bW.repr ⟨_, hmem i l⟩ j
  have hf0 : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
    intro i l j h
    have h0 : (⟨_, hmem i l⟩ : W) = 0 := Subtype.ext h
    simp only [f, h0, map_zero, Finsupp.zero_apply]
  let Ψ : Fin (Module.finrank k W) → Polynomial (Polynomial k) := fun j =>
    ∑ i ∈ Φ.support, monomial i (∑ l ∈ (Φ.coeff i).support, monomial l (f i l j))
  have hΨ : ∀ j i l, ((Ψ j).coeff i).coeff l = f i l j := by
    intro j i l
    have h1 : (Ψ j).coeff i = if i ∈ Φ.support then
        ∑ l ∈ (Φ.coeff i).support, monomial l (f i l j) else 0 := by
      simp only [Ψ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [h1]
    split_ifs with hi
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact (hf0 i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (hf0 i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (bW j : ℂ), Ψ, ?_, ?_⟩
  · exact bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (bW j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, bW.repr ⟨_, hmem i l⟩ j • bW j : W) : ℂ) := by rw [bW.sum_repr]
        _ = ∑ j, f i l j • (bW j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, mapBivariatePolynomial, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end ZilberPinkModularCurves.C


namespace ZilberPinkModularCurves.C

open Polynomial UpperHalfPlane

noncomputable section

namespace TorsionBoundAndJInvariantImage

theorem continuous_evalEval2 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => evalEval z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem exists_alg_near (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
      refine mem_algebraicClosure_iff.2 ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
      simp
    exact add_mem (SubfieldClass.ratCast_mem _ p) (mul_mem (SubfieldClass.ratCast_mem _ q) hI)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem isOpen_Hc : IsOpen UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem convex_Hc : Convex ℝ UpperHalfPlaneSet₅ := by
  intro u hu v hv a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := hv
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem isOpen_jInvariant_image : ∀ s ⊆ UpperHalfPlaneSet₅, IsOpen s → IsOpen (modularJComplex₂ '' s) := by
  have han : AnalyticOnNhd ℂ modularJComplex₂ UpperHalfPlaneSet₅ := (ZilberPinkModularCurves.J.J1_holds.1.1).analyticOnNhd isOpen_Hc
  rcases han.is_constant_or_isOpen convex_Hc.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := ZilberPinkModularCurves.J.J2_holds (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [jC_coe_eq_jF, hτ] at this
    simp at this
  · exact h

end TorsionBoundAndJInvariantImage

theorem modularPolynomialDecomposition_of_algebraic (hG : ModularRelAlgebraic) : ModularPolynomialDecomposition := by
  intro N hN Φ hΦ q b Ψ hb hdec
  subst hdec
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (modularJComplex₂ u) (modularJComplex₂ ((N : ℂ) * u)) (mapBivariatePolynomial Qb (Ψ j))
    have hjc : ContinuousOn modularJComplex₂ UpperHalfPlaneSet₅ := (ZilberPinkModularCurves.J.J1_holds.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) UpperHalfPlaneSet₅ UpperHalfPlaneSet₅ := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g UpperHalfPlaneSet₅ :=
      (TorsionBoundAndJInvariantImage.continuous_evalEval2 (mapBivariatePolynomial Qb (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have hzero : ∀ u ∈ UpperHalfPlaneSet₅, g u = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨u0, hu0, hg0⟩ := hne
      set s : Set ℂ := UpperHalfPlaneSet₅ ∩ g ⁻¹' {0}ᶜ with hs_def
      have hs : IsOpen s := hcont.isOpen_inter_preimage TorsionBoundAndJInvariantImage.isOpen_Hc isOpen_compl_singleton
      have hopen := TorsionBoundAndJInvariantImage.isOpen_jInvariant_image s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (modularJComplex₂ u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, hwalg, hwd⟩ := TorsionBoundAndJInvariantImage.exists_alg_near (modularJComplex₂ u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball hwd
      have hu1' : 0 < u1.im := hu1
      have hNu1 : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : ModRel N (modularJComplex₂ u1) (modularJComplex₂ ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 hu1', UpperHalfPlane.mk _ hNu1, ?_, ?_, ?_⟩
        · simp only
        · rw [← jC_coe_eq_jF, UpperHalfPlane.coe_mk]
        · rw [← jC_coe_eq_jF, UpperHalfPlane.coe_mk]
      have hx1 : modularJComplex₂ u1 ∈ algebraicClosure ℚ ℂ := hw ▸ hwalg
      have hy1 : modularJComplex₂ ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_of_modRel hG N _ _ hrel hx1
      have hΦ1 := (hΦ _ _).2 hrel
      have hall := (descPoint Qb b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 hΦ1 j
      apply hg1
      show evalEval (modularJComplex₂ u1) (modularJComplex₂ ((N : ℂ) * u1)) (mapBivariatePolynomial Qb (Ψ j)) = 0
      have he := evalEval_mapBivariatePolynomial Qb ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [hall, map_zero] at he
      exact he
    have h0 := hzero (τ : ℂ) τ.im_pos
    have hτ'' : modularJComplex₂ ((N : ℂ) * (τ : ℂ)) = modularJ τ' := by rw [← hτ', jC_coe_eq_jF]
    show evalEval (modularJ τ) (modularJ τ') (mapBivariatePolynomial Qb (Ψ j)) = 0
    rw [← hτ'', ← jC_coe_eq_jF]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem C3_of_G1b
    (hG1b : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), ModRel N x y → ModRel N (σ x) (σ y))
    (hC1 : C1) : C3 :=
  c3_of_dec ZilberPinkModularCurves.J.modularPolynomialExists_holds coefficientDescent_holds (modularPolynomialDecomposition_of_algebraic (modularRelAlgebraic_of_transport hG1b hC1))

end

end ZilberPinkModularCurves.C
