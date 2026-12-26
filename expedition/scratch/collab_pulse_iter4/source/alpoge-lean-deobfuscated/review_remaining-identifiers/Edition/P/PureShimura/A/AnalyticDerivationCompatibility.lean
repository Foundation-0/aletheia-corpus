/- Reading edition
Shows rational polynomial evaluations stay in the generated subalgebra, and that iterated
directional derivatives of analytic evaluations eventually agree with evaluating iterated
derivation operators near the base point, giving derivative bounds.
-/

import P.PureShimura.W.WronskianIterationAndValuations
import P.PureShimura.F.FrameVarietyAndIteratedDerivatives

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.IsNoetherNormal
open Matrix MvPolynomial Function Filter Topology
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} [Fintype L]
  {w x x' : Fin s → K} {β : smallCols s → L → ℂ} {p : smallCols s} {q : K} {n : ℕ}

lemma hasFDerivAt_aeval {σ : Type} [Fintype σ] {u : smallCols s → σ → ℂ} {u' : σ → smallCols s →L[ℂ] ℂ} (h : ∀ o, HasFDerivAt (u · o) (u' o) p)
    (Q : MvPolynomial σ ℚ) : HasFDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u p) (pderiv o Q) • u' o) p := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (a : ℂ) p
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, Finset.smul_sum, mul_smul, apply_ite (aeval (u p))]
lemma analyticAt_ev (a : AnalyticAt ℂ β p) (q : K) : AnalyticAt ℂ (fun z => ev (β z) q) p :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _
lemma aeval_mem_generated {σ : Type} {u : σ → K} (m : ∀ i, u i ∈ generatedSubalgebra L) (G : MvPolynomial σ ℚ) : aeval u G ∈ generatedSubalgebra L := by
  have := MixedShimura2.Special2.aeval_comp_alg_hom2 (generatedSubalgebra L).val (fun i => ⟨u i, m i⟩) G
  exact (show aeval u G = _ from this) ▸ Subtype.prop _
abbrev lowerUnit (y : L → ℂ) (a : K) : ℝ := NormedField.toAbsoluteValue ℂ (ev y a)
variable (δ L₀ n β p) in
def IsAnalyticDerivationGerm : Prop := ∀ᶠ z in 𝓝 p, AnalyticAt ℂ β z ∧ CoordinateFamily (β z) ∧ ∀ q ∈ BoxOutputIndex δ L₀ n, ∀ a,
  fderiv ℂ (fun z => ev (β z) q) z (Pi.single a 1) = ev (β z) (δ a q)

variable (S : HasLocalProductExpansion δ L₀ w) (hL : BoxOutputIndex δ L₀ (n + 1) ⊆ L)
include S hL
lemma HasLocalProductExpansion.fderiv_ev_single_eq_ev_deriv (hAnalytic2 : AnalyticAt ℂ β p) (h : ∀ᶠ z in 𝓝 p, CoordinateFamily (β z) ∧ ∀ a, ev (β z) (w a) = z a) (m : q ∈ BoxOutputIndex δ L₀ n)
    {Q : MvPolynomial (Option (Fin s)) ℚ} (e : aeval (fun o : Option _ => o.elim q w) Q = 0)
    (ne : ev (β p) (aeval (fun o : Option _ => o.elim q w) (pderiv none Q)) ≠ 0) (a : Fin s) :
    fderiv ℂ (fun z => ev (β z) q) p (Pi.single a 1) = ev (β p) (δ a q) := by
  have hMax2 : ∀ o : Option (Fin s), o.elim q w ∈ BoxOutputIndex δ L₀ n := Option.rec m (S.mem' n)
  have hOpen := fun o => mem_ratAdjoin_of_mem (hL (.inl (hMax2 o)))
  have t := h.self_of_nhds.1
  have z0 : ∀ y : L → ℂ, CoordinateFamily y → ev y 0 = 0 := fun y t => by simpa using t.right_base_of_compatible_forms 0
  have d := (hasFDerivAt_aeval (fun o : Option _ => (analyticAt_ev hAnalytic2 (o.elim q w)).differentiableAt.hasFDerivAt) Q).unique
    ((hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq (h.mono fun z c => (c.1.comp hOpen Q).symm.trans (by rw [e, z0 _ c.1])))
  have d1 := congrArg (fun T : smallCols s →L[ℂ] ℂ => T (Pi.single a 1)) d
  have d2 := congrArg (ev (β p)) (MixedShimura2.K.derivation_aeval_chain_rule8 (δ a) (fun o : Option _ => o.elim q w) Q)
  rw [e, map_zero, z0 _ t, t.ev_sum_mul (fun _ => aeval_mem_generated hOpen _) fun o => mem_ratAdjoin_of_mem (hL (S.deriv_mem_succ (hMax2 o) a))] at d2
  have d3 : ∀ b, fderiv ℂ (fun z => ev (β z) (w b)) p (Pi.single a 1) = ev (β p) (δ a (w b)) := fun b => by
    rw [EventuallyEq.fderiv_eq (h.mono fun z c => c.2 b), (hasFDerivAt_apply b p).fderiv,
      show δ a (w b) = (1 : Matrix _ _ K) a b from congrFun (congrFun S.dual a) b, one_apply]
    split_ifs with c
    · simpa [c] using (t.right_base_of_compatible_forms 1).symm
    · simp [c, z0 _ t]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Fintype.sum_option, Option.elim_none,
    Option.elim_some, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, d3, ← t.comp hOpen] at d1 d2
  exact mul_left_cancel₀ ne (add_right_cancel (d1.trans d2))
lemma HasLocalProductExpansion.iterate_deriv_eventuallyEq_eval (G : IsAnalyticDerivationGerm δ L₀ β p n) {j : ℕ} (hx : ∀ a, x a ∈ BoxOutputIndex δ L₀ j) (x0 : coeffwiseDerivative3 δ x ≠ 0) (hq : q ∈ BoxOutputIndex δ L₀ j) :
    ∀ l : List (Fin s), j + l.length ≤ n → saturation5 (fun z b a => ev (β z) (dualDeriv δ x b (w a))) l (fun z => ev (β z) q) =ᶠ[𝓝 p]
      fun z => ev (β z) (scale2 δ x l q)
  | [], _ => .rfl
  | b :: l, hl => by
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have m := mono hl' (tensorPow_mem_add_length hx hq l)
    filter_upwards [(HasLocalProductExpansion.iterate_deriv_eventuallyEq_eval G hx x0 hq l hl').fderiv (𝕜 := ℂ), G] with z c d
    refine (congrArg (fun T : smallCols s →L[ℂ] ℂ => T fun a => ev (β z) (dualDeriv δ x b (w a))) c).trans ?_
    rw [scale2, S.dualDeriv_eq_sum_mul x0, d.2.1.ev_sum_mul (fun a => mem_ratAdjoin_of_mem (hL (dualDeriv_mem_succ (fun a => mono ((Nat.le_add_right _ _).trans hl) (hx a))
      (S.mem' n a) b))) fun a => mem_ratAdjoin_of_mem (hL (S.deriv_mem_succ m a)), pi_eq_sum_univ' fun a => ev (β z) (dualDeriv δ x b (w a))]
    simp only [map_sum, map_smul, smul_eq_mul, d.2.2 _ m]
lemma HasLocalProductExpansion.bound (G : IsAnalyticDerivationGerm δ L₀ β p n) {T C : ℝ} {m i e : ℕ} (ten_pow_eight_le_T : 0 ≤ T) (C0 : 0 ≤ C)
    (H : ∀ A (x : ℝ), AnalyticAt ℂ A p → 1 ≤ x → (∀ q ∈ L₀, lowerUnit (β p) q ≤ 1 → DerivBounded A i (fun z => ev (β z) q) p x) →
      ‖(of (A p)).det‖ ^ m * T ≤ C * x ^ e) {x₀ : Fin s → K} (t₀ : Top δ L₀ (lowerUnit (β p)) 0 x₀) (t' : Top δ L₀ (lowerUnit (β p)) n x') :
    ∀ k, k * i ≤ n → ∀ x, Top δ L₀ (lowerUnit (β p)) (k * i) x → T ^ k * lowerUnit (β p) (coeffwiseDerivative3 δ x₀) ^ (3 ^ i * e) ≤
      (C * lowerUnit (β p) (coeffwiseDerivative3 δ x') ^ m) ^ k * lowerUnit (β p) (coeffwiseDerivative3 δ x) ^ (3 ^ i * e) := by
  obtain ⟨hAnalytic2, pt, -⟩ := G.self_of_nhds
  have V := pt.eigenvalue_integral_of_conj (NormedField.toAbsoluteValue ℂ)
  have r : ∀ j ≤ n, ∀ a ∈ BoxOutputIndex δ L₀ (j + 1), a ∈ generatedSubalgebra L := fun j h a c => mem_ratAdjoin_of_mem (hL (mono (Nat.succ_le_succ h) c))
  intro k
  induction k with
  | zero => exact fun _ x t => by simpa using pow_le_pow_left₀ (V.nn _) (t.le fun a => ⟨mono (by simp) (t₀.1 a).1, (t₀.1 a).2⟩) _
  | succ k ih =>
    intro hk x₂ t₂
    rw [Nat.succ_mul] at hk t₂
    have hk' : k * i ≤ n := (Nat.le_add_right _ _).trans hk
    obtain ⟨x, t⟩ := S.top V (r _ hk')
    have p0 := S.scaled_adjoint_product_nonneg V t
    have x0 : coeffwiseDerivative3 δ x ≠ 0 := fun c => by rw [c, V.zero] at p0; exact p0.false
    have hMax2 := fun a => (t.1 a).1
    have o : 1 ≤ lowerUnit (β p) (coeffwiseDerivative3 δ x₂) / lowerUnit (β p) (coeffwiseDerivative3 δ x) :=
      (one_le_div p0).2 (t₂.le fun a => ⟨mono (Nat.le_add_right _ _) (hMax2 a), (t.1 a).2⟩)
    have b := H (fun z b a => ev (β z) (dualDeriv δ x b (w a))) _ (analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => analyticAt_ev hAnalytic2 _)
      (one_le_pow₀ (n := 3 ^ i) o) fun q hq hqProp l hl => by
        rw [(S.iterate_deriv_eventuallyEq_eval hL G hMax2 x0 (mono (Nat.zero_le _) hq) l (by omega)).self_of_nhds]
        exact (S.jets V (r _ hk) t t₂ (mono (Nat.zero_le _) hq) hqProp l (by omega)).trans
          (pow_le_pow_right₀ o (Nat.pow_le_pow_right three_pos hl))
    have d : _ = (of fun b a => ev (β p) (dualDeriv δ x b (w a))).det := pt.det (M := of fun b a => dualDeriv δ x b (w a)) fun b a => r _ hk' _ (dualDeriv_mem_succ hMax2 (S.mem' _ a) b)
    rw [S.relativeWronskian_matrix_inv x0, det_nonsing_inv, Ring.inverse_eq_inv] at d
    have d' : ‖(of fun b a => ev (β p) (dualDeriv δ x b (w a))).det‖ = (lowerUnit (β p) (coeffwiseDerivative3 δ x))⁻¹ :=
      (congrArg norm d.symm).trans (V.inv2 (r _ hk' _ (S.derivCoeffs_mem_succ hMax2)) (r _ hk' _ (S.inv' _ _ (S.derivCoeffs_mem_succ hMax2))))
    rw [d', ← pow_mul, div_pow, inv_pow, inv_mul_le_iff₀ (pow_pos p0 m), ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (pow_pos p0 _)] at b
    have c := pow_le_pow_left₀ (V.nn _) (t'.le fun a => ⟨mono hk' (hMax2 a), (t.1 a).2⟩) m
    have n1 := V.nn (coeffwiseDerivative3 δ x')
    have hNonneg := V.nn (coeffwiseDerivative3 δ x₂)
    calc _ = T * (T ^ k * lowerUnit (β p) (coeffwiseDerivative3 δ x₀) ^ (3 ^ i * e)) := by ring
      _ ≤ T * _ := mul_le_mul_of_nonneg_left (ih hk' x t) ten_pow_eight_le_T
      _ = (C * lowerUnit (β p) (coeffwiseDerivative3 δ x') ^ m) ^ k * (T * lowerUnit (β p) (coeffwiseDerivative3 δ x) ^ (3 ^ i * e)) := by ring
      _ ≤ _ * (lowerUnit (β p) (coeffwiseDerivative3 δ x') ^ m * C * lowerUnit (β p) (coeffwiseDerivative3 δ x₂) ^ (3 ^ i * e)) :=
        mul_le_mul_of_nonneg_left (b.trans (by gcongr)) (by positivity)
      _ = _ := by ring

end PureShimura2.Z.IsNoetherNormal
