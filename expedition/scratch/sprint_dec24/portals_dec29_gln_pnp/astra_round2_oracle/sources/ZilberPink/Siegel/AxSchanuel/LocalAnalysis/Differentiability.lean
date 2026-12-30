import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
set_option linter.deprecated false
namespace SiegelZilberPink.AxSchanuelOnArc
open Filter Topology
open scoped ContDiff

section AnalyticDerivativeLemmas
variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem hasFDerivAt_fderiv_of_analyticAt {g : E → 𝕜} {x : E} (h : AnalyticAt 𝕜 g x) : HasFDerivAt g (fderiv 𝕜 g x) x :=
  h.differentiableAt.hasFDerivAt

theorem U1_mulAt {l m n : Type} [Fintype m] {f : E → Matrix l m 𝕜} {f' : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) (hf' : ∀ i j, AnalyticAt 𝕜 (fun y => f' y i j) x)
    (i : l) (j : n) : AnalyticAt 𝕜 (fun y => (f y * f' y) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum (f := fun k y => f y i k * f' y k j) _
    (fun k _ => (hf i k).fun_mul (hf' k j))

theorem dM_mul₂ {l m n : Type} [Fintype m] {f : E → Matrix l m 𝕜} {f' : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) (hf' : ∀ i j, AnalyticAt 𝕜 (fun y => f' y i j) x)
    (v : E) : entrywiseDirectionalDeriv 𝕜 (fun y => f y * f' y) x v = entrywiseDirectionalDeriv 𝕜 f x v * f' x + f x * entrywiseDirectionalDeriv 𝕜 f' x v := by
  ext i j
  have h : HasFDerivAt (fun y => ∑ k, f y i k * f' y k j)
      (∑ k, (f x i k • fderiv 𝕜 (fun y => f' y k j) x + f' x k j • fderiv 𝕜 (fun y => f y i k) x)) x :=
    HasFDerivAt.fun_sum (fun k _ => (hasFDerivAt_fderiv_of_analyticAt (hf i k)).fun_mul (hasFDerivAt_fderiv_of_analyticAt (hf' k j)))
  simp only [entrywiseDirectionalDeriv, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem U1_dAn {g : E → 𝕜} {x : E} (h : AnalyticAt 𝕜 g x) (v : E) :
    AnalyticAt 𝕜 (fun y => fderiv 𝕜 g y v) x :=
  ((ContinuousLinearMap.apply 𝕜 𝕜 v).analyticAt _).comp h.fderiv

theorem U1_symm {g : E → 𝕜} {x : E} (h : AnalyticAt 𝕜 g x) (v v' : E) :
    fderiv 𝕜 (fun y => fderiv 𝕜 g y v) x v' = fderiv 𝕜 (fun y => fderiv 𝕜 g y v') x v := by
  have hd : DifferentiableAt 𝕜 (fderiv 𝕜 g) x := h.fderiv.differentiableAt
  have hs : IsSymmSndFDerivAt 𝕜 g x := (h.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega
  rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_clm_apply hd (differentiableAt_const v')]
  simpa using hs v' v

theorem U1_detAt {n : Type} [Fintype n] [DecidableEq n] {f : E → Matrix n n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) : AnalyticAt 𝕜 (fun y => (f y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.analyticAt_fun_sum
    (f := fun σ y => ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, f y (σ i) i) _
    (fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod (f := fun i y => f y (σ i) i) _ (fun i _ => hf (σ i) i)))

theorem U1_adjAt {n : Type} [Fintype n] [DecidableEq n] {f : E → Matrix n n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) (i j : n) :
    AnalyticAt 𝕜 (fun y => (f y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine U1_detAt (f := fun y => (f y).updateRow j (Pi.single i 1)) (fun a b => ?_)
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hf a b

theorem U1_invAt {n : Type} [Fintype n] [DecidableEq n] {f : E → Matrix n n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) (hd : (f x).det ≠ 0) (i j : n) :
    AnalyticAt 𝕜 (fun y => (f y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((U1_detAt hf).inv hd).fun_mul (U1_adjAt hf i j)

end AnalyticDerivativeLemmas

theorem U1_holds : U1 := by
  intro 𝕜 _ E _ _ s
  refine ⟨fun l m n _ f f' hf hf' => ⟨fun i j x hx => U1_mulAt (fun a b => hf a b x hx)
      (fun a b => hf' a b x hx) i j, fun x hx v => dM_mul₂ (fun a b => hf a b x hx)
      (fun a b => hf' a b x hx) v⟩,
    fun m n f hf v => ⟨fun i j x hx => U1_dAn (hf i j x hx) v, fun x hx v' => ?_⟩,
    fun n _ _ f hf => ⟨fun x hx => U1_detAt (fun a b => hf a b x hx),
      fun i j x hx => U1_adjAt (fun a b => hf a b x hx) i j,
      fun hd i j x hx => U1_invAt (fun a b => hf a b x hx) (hd x hx) i j⟩⟩
  ext i j
  simp only [entrywiseDirectionalDeriv, Matrix.of_apply]
  exact U1_symm (hf i j x hx) v v'

section ProductUpdateLemmas
variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem prod_ite_eq_mul_prod_erase {n : Type} [Fintype n] [DecidableEq n] (a b : n → 𝕜) (i : n) :
    ∏ j, (if j = i then b j else a j) = b i * ∏ j ∈ Finset.univ.erase i, a j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [if_pos rfl]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))

theorem U2_detDeriv {n : Type} [Fintype n] [DecidableEq n] {f : E → Matrix n n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) (v : E) :
    fderiv 𝕜 (fun y => (f y).det) x v =
      ∑ i, ((f x).updateCol i (fun k => entrywiseDirectionalDeriv 𝕜 f x v k i)).det := by
  have h : HasFDerivAt (fun y => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, f y (σ i) i)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕜) •
        ∑ i, (∏ j ∈ Finset.univ.erase i, f x (σ j) j) • fderiv 𝕜 (fun y => f y (σ i) i) x) x :=
    HasFDerivAt.fun_sum (fun σ _ =>
      (HasFDerivAt.finsetProd (fun i _ => hasFDerivAt_fderiv_of_analyticAt (hf (σ i) i))).const_mul _)
  have e : (fun y => (f y).det) =
      fun y => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, f y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.updateCol_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun σ _ => ?_))
  rw [prod_ite_eq_mul_prod_erase (fun j => f x (σ j) j) (fun j => entrywiseDirectionalDeriv 𝕜 f x v (σ j) i) i]
  simp only [entrywiseDirectionalDeriv, Matrix.of_apply]
  ring

theorem U2_sum_cramer {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n 𝕜) :
    ∑ i, (A.updateCol i (fun k => B k i)).det = (A.adjugate * B).trace := by
  simp only [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]

end ProductUpdateLemmas

theorem U2_holds : U2 := by
  intro 𝕜 _ E _ _ n _ _ f x v hf hd
  have hfx : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x := fun i j => hf i j x (Set.mem_singleton x)
  have hinv : ∀ i j, AnalyticAt 𝕜 (fun y => (f y)⁻¹ i j) x := U1_invAt hfx hd
  have hu : IsUnit (f x).det := isUnit_iff_ne_zero.mpr hd
  have hev : ∀ᶠ y in 𝓝 x, f y * (f y)⁻¹ = 1 := by
    have hc : ContinuousAt (fun y => (f y).det) x := (U1_detAt hfx).continuousAt
    filter_upwards [hc.eventually_ne hd] with y hy
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)
  have h1 : entrywiseDirectionalDeriv 𝕜 (fun y => f y * (f y)⁻¹) x v = 0 := by
    ext i j
    simp only [entrywiseDirectionalDeriv, Matrix.of_apply, Matrix.zero_apply]
    have e : (fun y => (f y * (f y)⁻¹) i j) =ᶠ[𝓝 x] fun _ => (1 : Matrix n n 𝕜) i j :=
      hev.mono (fun y hy => by simp only [hy])
    rw [e.fderiv_eq]
    simp
  have h2 := dM_mul₂ (f' := fun y => (f y)⁻¹) hfx hinv v
  rw [h1] at h2
  refine ⟨?_, ?_⟩
  · have h3 : f x * entrywiseDirectionalDeriv 𝕜 (fun y => (f y)⁻¹) x v = -(entrywiseDirectionalDeriv 𝕜 f x v * (f x)⁻¹) :=
      eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h2.symm)
    calc entrywiseDirectionalDeriv 𝕜 (fun y => (f y)⁻¹) x v = (f x)⁻¹ * (f x * entrywiseDirectionalDeriv 𝕜 (fun y => (f y)⁻¹) x v) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by rw [h3, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [U2_detDeriv hfx v, U2_sum_cramer]
    have hadj : (f x).adjugate = (f x).det • (f x)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hd, one_smul]
    rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem U2_of_holds : U2_of := fun _ => U2_holds

end SiegelZilberPink.AxSchanuelOnArc
