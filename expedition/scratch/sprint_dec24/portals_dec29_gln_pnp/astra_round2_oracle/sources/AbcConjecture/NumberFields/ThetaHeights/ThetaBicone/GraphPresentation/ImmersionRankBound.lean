module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPresentation
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.DenseOffDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial Filter Topology

private theorem contDiff_eval_poly {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem evalPair_eq_sum {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    evalPair F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold evalPair
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem contDiff_evalPair {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2) := by
  simp_rw [evalPair_eq_sum]
  exact ContDiff.sum fun i _ => ((contDiff_eval_poly _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem fderiv_evalPair_inr {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2) (s, y)) (s, y) :=
    ((contDiff_evalPair (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, evalPair] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem finrank_le_of_disc_ne_zero {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} (𝒢 : GraphData ι d) (hpres : 𝒢.IsPresentation P h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E) (hV : IsOpen V) (hw₀ : w₀ ∈ V)
    (hΦ : ContDiffOn ℂ 1 Φ V) (hinj : Function.Injective (fderiv ℂ Φ w₀))
    (hZ : ∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) (hdisc : eval (𝒢.coords (Φ w₀)) 𝒢.disc ≠ 0) :
    Module.finrank ℂ E ≤ d := by
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have hcoords : ContDiff ℂ 1 𝒢.coords := contDiff_pi.2 fun j => contDiff_eval_poly (𝒢.coord j)
  have hsepc : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := contDiff_eval_poly _
  have hΦa : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have hΦd : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (hΦa.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.coords (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.coords (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.coords (Φ w₀)).comp Φ') w₀ :=
    ((hcoords.differentiable one_ne_zero _).hasFDerivAt).comp w₀ hΦd
  set c' := (fderiv ℂ 𝒢.coords (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((hsepc.differentiable one_ne_zero _).hasFDerivAt).comp w₀ hΦd
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have hc'inj : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set G := fun p : (Fin d → ℂ) × ℂ => evalPair 𝒢.eqn p.1 p.2 with hGdef
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((contDiff_evalPair (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (hZ w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hv,
      zero_apply] at h2
    rw [hGdef, fderiv_evalPair_inr] at h2
    have hder : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (hZ w₀ hw₀))
    have hσv : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right hder
    apply hinj
    rw [map_zero]
    funext i
    set Gi := fun p : (Fin d → ℂ) × ℂ => evalPair (𝒢.numer i) p.1 p.2
    have hGi : HasFDerivAt Gi (fderiv ℂ Gi (s₀, y₀)) (s₀, y₀) :=
      ((contDiff_evalPair (n := 1) (𝒢.numer i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := hGi.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.disc)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.disc) s₀).comp c') w₀ :=
      (((contDiff_eval_poly (n := 1) 𝒢.disc).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 hΦd i)
    have heq : (fun w => eval (c w) 𝒢.disc * Φ w i) =ᶠ[𝓝 w₀] fun w => Gi (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w hwd hwV
      exact (hnum _ (hZ w hwV) hwd).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, hv, hσv, map_zero, smul_eq_mul, mul_zero,
      add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) hc'inj

public theorem immersionRankBound_holds : ImmersionRankBound := by
  intro ι _ P h d 𝒢 hP hpres E _ _ _ Φ V w₀ hV hw₀ hΦ hinj hZ hcov
  have hfc : ContinuousOn (fderiv ℂ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  have hU : V ∩ {w | Function.Injective (fderiv ℂ Φ w)} ∈ 𝓝 w₀ :=
    inter_mem (hV.mem_nhds hw₀) ((hfc.continuousAt (hV.mem_nhds hw₀)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj))
  obtain ⟨O, hO, hsub⟩ := hcov _ hU
  obtain ⟨x, hxO, hxZ, hxd⟩ := mem_closure_iff_nhds.1
    (zeroLocusClosureOffDisc_holds ι P h d 𝒢 hP hpres (hZ w₀ hw₀)) O hO
  obtain ⟨w, ⟨hwV, hwinj⟩, rfl⟩ := hsub ⟨hxZ, hxO⟩
  exact finrank_le_of_disc_ne_zero 𝒢 hpres Φ V w hV hwV hΦ hwinj hZ hxd

end AbcNumberFields.ThetaHeights
