module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.Statement
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul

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

private theorem exists_nhds_root_unique {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (hsep : (F.map (MvPolynomial.eval s₀)).Separable)
    (hroot : evalPair F s₀ y₀ = 0) :
    ∃ W ∈ 𝓝 (s₀, y₀), ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → evalPair F p.1 p.2 = 0 →
      evalPair F q.1 q.2 = 0 → p = q := by
  set G := fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2 with hGdef
  set Ψ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p)
  have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    ((contDiff_evalPair (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  set L := (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀))
  have hΨ : HasFDerivAt Ψ L (s₀, y₀) := hasFDerivAt_fst.prodMk hG
  have hder : (F.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) hroot
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hw
    have hu : u = 0 := congrArg Prod.fst hw
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, t) = 0 := congrArg Prod.snd hw
    rw [hGdef, fderiv_evalPair_inr] at h2
    simp [(mul_eq_zero.1 h2).resolve_right hder]
  let e := ((L : (Fin d → ℂ) × ℂ →ₗ[ℂ] (Fin d → ℂ) × ℂ).linearEquivOfInjective hLinj
    rfl).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hc : ContDiff ℂ 1 Ψ := contDiff_fst.prodMk (contDiff_evalPair F)
  have hs : HasStrictFDerivAt Ψ (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) (s₀, y₀) :=
    hc.contDiffAt.hasStrictFDerivAt' (he ▸ hΨ) one_ne_zero
  refine ⟨(hs.toOpenPartialHomeomorph Ψ).source,
    (hs.toOpenPartialHomeomorph Ψ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    fun p hp q hq h1 hp0 hq0 => (hs.toOpenPartialHomeomorph Ψ).injOn hp hq ?_⟩
  show Ψ p = Ψ q
  exact Prod.ext h1 (hp0.trans hq0.symm)

public theorem immersionOpenIntoGraph_holds : ImmersionOpenIntoGraph := by
  intro ι _ P h d 𝒢 hpres E _ _ _ hdim Φ V w₀ hV hw₀ hΦ hinj hZ hdisc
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
    simp only [add_apply, smul_apply, Prod.mk_zero_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply,
      hv, hσv, map_zero, smul_eq_mul, mul_zero, add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  have hle : Module.finrank ℂ E ≤ d := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) hc'inj
  let e := ((c' : E →ₗ[ℂ] Fin d → ℂ).linearEquivOfInjective hc'inj
    (by simp only [Module.finrank_fin_fun]; omega)).toContinuousLinearEquiv
  have he : (e : E →L[ℂ] Fin d → ℂ) = c' := ContinuousLinearMap.ext fun _ => rfl
  have hcA : ContDiffAt ℂ 1 c w₀ := hcoords.contDiffAt.comp w₀ hΦa
  have hcs : HasStrictFDerivAt c (e : E →L[ℂ] Fin d → ℂ) w₀ :=
    hcA.hasStrictFDerivAt' (he ▸ hc') one_ne_zero
  obtain ⟨W, hW, hWu⟩ := exists_nhds_root_unique 𝒢.eqn s₀ y₀ (hsep _ hdisc) (hF _ (hZ w₀ hw₀))
  set U := V ∩ (fun w => (c w, σ w)) ⁻¹' W
  have hU : U ∈ 𝓝 w₀ := inter_mem hVn (hgd.continuousAt.preimage_mem_nhds hW)
  have hN : c '' U ∈ 𝓝 s₀ := by
    rw [← hcs.map_nhds_eq_of_equiv]
    exact image_mem_map hU
  have hxd : ContinuousAt (fun x : ι → ℂ => eval (𝒢.coords x) 𝒢.disc) (Φ w₀) :=
    ((contDiff_eval_poly (n := 1) 𝒢.disc).continuous.comp hcoords.continuous).continuousAt
  refine ⟨((fun x => (𝒢.coords x, eval x 𝒢.sep)) ⁻¹' W ∩ 𝒢.coords ⁻¹' (c '' U)) ∩
      {x | eval (𝒢.coords x) 𝒢.disc ≠ 0},
    inter_mem (inter_mem
      ((hcoords.continuous.prodMk hsepc.continuous).continuousAt.preimage_mem_nhds hW)
      (hcoords.continuous.continuousAt.preimage_mem_nhds hN)) (hxd.eventually_ne hdisc), ?_⟩
  rintro x ⟨hxZ, ⟨hxW, hxN⟩, hxd⟩
  obtain ⟨w, ⟨hwV, hwW⟩, hcw⟩ := hxN
  have hpq := hWu _ hxW _ hwW hcw.symm (hF x hxZ) (hF _ (hZ w hwV))
  have hs : eval x 𝒢.sep = eval (Φ w) 𝒢.sep := congrArg Prod.snd hpq
  have hcw' : 𝒢.coords (Φ w) = 𝒢.coords x := hcw
  refine ⟨w, hwV, funext fun i => ?_⟩
  have e1 := (hnum x hxZ hxd).2 i
  have e2 := (hnum (Φ w) (hZ w hwV) (hcw' ▸ hxd)).2 i
  rw [hcw', ← hs, ← e1] at e2
  exact mul_left_cancel₀ hxd e2

end AbcNumberFields.ThetaHeights
