import Mathlib
import ZilberPink.ModularCurves.Counting.Statements
import ZilberPink.ModularCurves.LocalBranches.Dichotomy
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.E.GenericState

open Metric

noncomputable section

theorem hc_isOpen : IsOpen UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem hc_isPreconnected : IsPreconnected UpperHalfPlaneSet₅ := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem I_mem_Hc : Complex.I ∈ UpperHalfPlaneSet₅ := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem indep_empty {n : ℕ} (P : Piece n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I I_mem_Hc
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def psi {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem eval_inner {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem eval_psi {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (psi Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold psi
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, eval_inner]

def lin {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem eval_lin {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (lin ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold lin
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem aeval_toComplex {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem I_mem_range (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Complex.I ∈ Set.range (algebraMap K ℂ) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have h : (algebraMap K ℂ t) ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have h2 : (algebraMap K ℂ t - Complex.I) * (algebraMap K ℂ t + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨t, sub_eq_zero.1 h3⟩
  · refine ⟨-t, ?_⟩
    rw [map_neg]
    linear_combination -h3

theorem dense_range_alg (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := I_mem_range K
  let g : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hgs : Function.Surjective g := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hd : DenseRange (g ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hgs.denseRange.comp hq hg
  apply Dense.mono _ hd
  rintro _ ⟨q, rfl⟩
  refine ⟨(q.1 : K) + (q.2 : K) * ι, ?_⟩
  simp [g, map_add, map_mul, map_ratCast, hι]

theorem inf_of_open_dense {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem isOpen_jInvariant_image_of_nonconstant (hJ1 : ZilberPinkModularCurves.P.J1) (hJ2 : ZilberPinkModularCurves.P.J2) : ∀ s ⊆ UpperHalfPlaneSet₅, IsOpen s → IsOpen (modularJComplex₂ '' s) := by
  have han : AnalyticOnNhd ℂ modularJComplex₂ UpperHalfPlaneSet₅ := hJ1.1.1.analyticOnNhd hc_isOpen
  rcases han.is_constant_or_isOpen hc_isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [jC_coe_eq_jF, hτ] at this
    simp at this
  · exact h

theorem differentiable_expTwoPiI : Differentiable ℂ ee := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem image_open {n : ℕ} (hJ1 : ZilberPinkModularCurves.P.J1) (hJ2 : ZilberPinkModularCurves.P.J2) (C : Curve n) (P : Piece n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => modularJComplex₂ (P.β u k)) '' UpperHalfPlaneSet₅) ∧ ((fun u => modularJComplex₂ (P.β u k)) '' UpperHalfPlaneSet₅).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) UpperHalfPlaneSet₅ :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (ee u)) UpperHalfPlaneSet₅ :=
    (P.diff k).comp differentiable_expTwoPiI.differentiableOn
      (fun _ hu => ZilberPinkModularCurves.P.LocalBranches.expTwoPiI_mem_ball₂ hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) UpperHalfPlaneSet₅ := h1.add h2
  rcases (hd.analyticOnNhd hc_isOpen).is_constant_or_isOpen hc_isPreconnected with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' UpperHalfPlaneSet₅) := ho UpperHalfPlaneSet₅ subset_rfl hc_isOpen
  have hVs : (fun u => P.β u k) '' UpperHalfPlaneSet₅ ⊆ UpperHalfPlaneSet₅ := by
    rintro _ ⟨u, hu, rfl⟩
    exact ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu k
  have hVn : ((fun u => P.β u k) '' UpperHalfPlaneSet₅).Nonempty := ⟨_, Complex.I, I_mem_Hc, rfl⟩
  have heq : (fun u => modularJComplex₂ (P.β u k)) '' UpperHalfPlaneSet₅ = modularJComplex₂ '' ((fun u => P.β u k) '' UpperHalfPlaneSet₅) :=
    (Set.image_image modularJComplex₂ (fun u => P.β u k) UpperHalfPlaneSet₅).symm
  rw [heq]
  exact ⟨isOpen_jInvariant_image_of_nonconstant hJ1 hJ2 _ hVs hV, ZilberPinkModularCurves.P.LocalBranches.jInvariant_image_infinite_of_isOpen hJ1 hV hVs hVn⟩

theorem core {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (hAS : ZilberPinkModularCurves.I.AxSchanuelForPieces) (hJ4b : ZilberPinkModularCurves.J.J4b) (hModularRelOfMatrix : ZilberPinkModularCurves.J.ModularRelOfMatrix) (hJ1 : ZilberPinkModularCurves.P.J1) (hJ2 : ZilberPinkModularCurves.P.J2)
    (hE1a : E1a) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (hNS : NotSpecialOn T p) (C : Curve n) (hCV : C.V = ComplexZeroSet p) (P : Piece n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    exact indep_empty P
  rcases hAS n C P (C.S ∩ T) hP hne Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have hiT : i ∈ T := (Finset.mem_inter.1 hi).2
  have hkT : k ∈ T := (Finset.mem_inter.1 hk).2
  have hkS : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ UpperHalfPlaneSet₅, ModRel N (modularJComplex₂ (P.β u k)) (modularJComplex₂ (P.β u i)) :=
    ⟨_, fun u hu => hModularRelOfMatrix g _ _ (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    not_modRel_zero _ _ (h0 ▸ hrel Complex.I I_mem_Hc))
  obtain ⟨Φ, -, hΦ⟩ := hJ4b N hN
  obtain ⟨y, hy, hny⟩ := hNS.2 k hkT i hiT N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have hFz : ∀ z : Fin n → K, MvPolynomial.eval z (lin ℓ (psi Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [eval_lin, eval_psi]
    rfl
  have hFp : lin ℓ (psi Φ k i) ∉ p := fun h => hℓ (by rw [← hFz]; exact hy _ h)
  have hfin := (hE1a K n p hp hdim _ hFp).1
  obtain ⟨hWo, hWi⟩ := image_open hJ1 hJ2 C P hP k hkS
  apply inf_of_open_dense hWo hWi (dense_range_alg K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : modularJTuple₂ (P.β u) ∈ ComplexZeroSet p := hCV ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply hWi
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (hCV ▸ hP.1 u' hu' : modularJTuple₂ (P.β u') ∈ ComplexZeroSet p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : modularJTuple₂ (P.β u) ∈ ComplexPointsZeroLocus p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (hE1a K n p hp hdim _ hnp).2 _ hx0
  refine ⟨modularJTuple₂ (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = modularJComplex₂ (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = modularJComplex₂ (P.β u i) := (congrFun hxy i).symm
  rw [hxy, aeval_toComplex, hFz, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end ZilberPinkModularCurves.E.GenericState

namespace ZilberPinkModularCurves.E

theorem E2_given_holds : E2_given := by
  intro hAS hJ4b hJ5b _ hJ1 hJ2 hE1a K _ _ _ n p hp hdim T hNS C hCV P hP
  exact GenericState.core hAS hJ4b hJ5b.1 hJ1 hJ2 hE1a p hp hdim T hNS C hCV P hP

theorem nondegeneracy_of_axSchanuel (hAS : ZilberPinkModularCurves.I.AxSchanuelForPieces) (hE1a : E1a) : E2 :=
  E2_given_holds hAS ZilberPinkModularCurves.J.modularPolynomialExists_holds ZilberPinkModularCurves.J.J5b_holds ZilberPinkModularCurves.J.J5c_holds ZilberPinkModularCurves.J.J1_holds
    ZilberPinkModularCurves.J.J2_holds hE1a

end ZilberPinkModularCurves.E
