import Ising.PaperII.DifferentialAlgebra.Closure.Torus
import Ising.PaperII.DifferentialAlgebra.Closure.Physical

set_option autoImplicit false

/-!
# Paper II, Appendix I: the analytic convention (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.341-354 (the analytic convention) and
l.531-549 (cor:physicalexclusion).

* `p2R_anRing c ε m`: the ring of the functions holomorphic, jointly in `ξ` and `z_1, …, z_m`, on
  the neighbourhood `|ξ - c| < ε`, `1 - ε < |z_j| < 1 + ε` of the torus `{c} × 𝕋^m`, with the
  partial derivatives `p2R_anD`.
* `p2R_analyticInt c ε m`: **the analytic convention** as a convention of angular integration in the
  sense of `p2R_TorusInt`: the residue of `F` is the germ at `c` of
  `ξ ↦ ∮ F dz_1/(2πi) ⋯ dz_m/(2πi)`, with values in `ℂ((ξ - c))`.
* `p2R_analytic_mean`: the mean `⟨Φ⟩_m` is the germ of `ξ ↦ (2π)^{-m} ∫_{[0,2π]^m} Φ(ξ, e^{iθ}) dθ`.
* `p2R_thmA_analytic`: cor:physicalexclusion for the class `𝒪`, written out for integrals of
  holomorphic branches of logarithms.
-/

open Filter Topology MeasureTheory

namespace Ising3D

noncomputable section

variable {c : ℂ} {ε : ℝ} {m : ℕ}

/-! ## The ring of integrands -/

/-- The extension by zero of a function on the neighbourhood of the torus. -/
def p2R_ext (g : p2R_nbhd c ε m → ℂ) : (Option (Fin m) → ℂ) → ℂ :=
  Function.extend Subtype.val g 0

/-- The extension has the values of the function. -/
theorem p2R_ext_apply (g : p2R_nbhd c ε m → ℂ) {x : Option (Fin m) → ℂ}
    (hx : x ∈ p2R_nbhd c ε m) : p2R_ext g x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩

/-- A function on the neighbourhood is holomorphic as soon as it is the restriction of a
function holomorphic there. -/
theorem p2R_ext_analytic (g : p2R_nbhd c ε m → ℂ) {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) (h : ∀ x : p2R_nbhd c ε m, F x = g x) :
    AnalyticOnNhd ℂ (p2R_ext g) (p2R_nbhd c ε m) :=
  hF.congr (p2R_isOpen_nbhd c ε m) fun x hx ↦ (h ⟨x, hx⟩).trans (p2R_ext_apply g hx).symm

variable (c ε m) in
/-- **The ring of functions holomorphic near the torus** `{c} × 𝕋^m`, on the neighbourhood
`p2R_nbhd c ε m`. -/
def p2R_anRing : Subalgebra ℂ (p2R_nbhd c ε m → ℂ) where
  carrier := {g | AnalyticOnNhd ℂ (p2R_ext g) (p2R_nbhd c ε m)}
  mul_mem' {f g} hf hg := p2R_ext_analytic _ (AnalyticOnNhd.mul hf hg) fun x ↦ by
    change p2R_ext f x * p2R_ext g x = f x * g x
    rw [p2R_ext_apply f x.2, p2R_ext_apply g x.2]
  add_mem' {f g} hf hg := p2R_ext_analytic _ (AnalyticOnNhd.add hf hg) fun x ↦ by
    change p2R_ext f x + p2R_ext g x = f x + g x
    rw [p2R_ext_apply f x.2, p2R_ext_apply g x.2]
  algebraMap_mem' a := p2R_ext_analytic _ (F := fun _ ↦ a) analyticOnNhd_const fun _ ↦ rfl

/-- The holomorphic function on the neighbourhood given by a function holomorphic there. -/
def p2R_mkAn (F : (Option (Fin m) → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) :
    p2R_anRing c ε m :=
  ⟨fun x ↦ F x, p2R_ext_analytic _ hF fun _ ↦ rfl⟩

/-- The extension of `p2R_mkAn F` agrees with `F` on the neighbourhood. -/
theorem p2R_ext_mkAn (F : (Option (Fin m) → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) :
    Set.EqOn (p2R_ext (p2R_mkAn F hF : p2R_nbhd c ε m → ℂ)) F (p2R_nbhd c ε m) := fun _ hx ↦
  p2R_ext_apply _ hx

/-- Two elements of the ring are equal if their extensions agree on the neighbourhood. -/
theorem p2R_anRing_ext {f g : p2R_anRing c ε m}
    (h : Set.EqOn (p2R_ext (f : p2R_nbhd c ε m → ℂ)) (p2R_ext (g : p2R_nbhd c ε m → ℂ))
      (p2R_nbhd c ε m)) : f = g := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have h1 := h x.2
  rwa [p2R_ext_apply _ x.2, p2R_ext_apply _ x.2] at h1

/-- The torus point `(c, 1, …, 1)` lies in the neighbourhood. -/
theorem p2R_nbhd_nonempty (h0 : 0 < ε) : (p2R_nbhd c ε m).Nonempty :=
  ⟨_, p2R_pt_mem h0 (Metric.mem_ball_self h0) 0⟩

/-- **The ring has no zero divisors** (identity theorem on the connected neighbourhood). -/
theorem p2R_anRing_isDomain (h0 : 0 < ε) (h1 : ε < 1) : IsDomain (p2R_anRing c ε m) := by
  have hne : Nonempty (p2R_nbhd c ε m) := (p2R_nbhd_nonempty h0).to_subtype
  have hnt : Nontrivial (p2R_anRing c ε m) := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    obtain ⟨x⟩ := hne
    have h2 := congrFun (congrArg Subtype.val h) x
    exact zero_ne_one h2
  have hnz : NoZeroDivisors (p2R_anRing c ε m) := by
    refine ⟨fun {f g} hfg ↦ ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    -- a point where `f` does not vanish
    obtain ⟨x, hx⟩ : ∃ x : p2R_nbhd c ε m, (f : p2R_nbhd c ε m → ℂ) x ≠ 0 := by
      by_contra h2
      push Not at h2
      exact hf (Subtype.ext (funext h2))
    have hfx : p2R_ext (f : p2R_nbhd c ε m → ℂ) x ≠ 0 := by rwa [p2R_ext_apply _ x.2]
    have hev : p2R_ext (g : p2R_nbhd c ε m → ℂ) =ᶠ[𝓝 (x : Option (Fin m) → ℂ)] 0 := by
      filter_upwards [(f.2 x x.2).continuousAt.eventually_ne hfx,
        (p2R_isOpen_nbhd c ε m).mem_nhds x.2] with y hy hyW
      rw [p2R_ext_apply _ hyW] at hy ⊢
      have h3 := congrFun (congrArg Subtype.val hfg) ⟨y, hyW⟩
      exact (mul_eq_zero.mp h3).resolve_left hy
    have hzero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero g.2
      (p2R_nbhd_preconnected c h0 h1 m) x.2 hev
    refine hg (Subtype.ext (funext fun y ↦ ?_))
    have h4 := hzero y.2
    rwa [p2R_ext_apply _ y.2] at h4
  exact NoZeroDivisors.to_isDomain _

/-! ## Partial derivatives -/

/-- The partial derivative of a function holomorphic on the neighbourhood is holomorphic. -/
theorem p2R_partial_analytic {F : (Option (Fin m) → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (p2R_nbhd c ε m)) (i : Option (Fin m)) :
    AnalyticOnNhd ℂ (fun x ↦ fderiv ℂ F x (Pi.single i 1)) (p2R_nbhd c ε m) := by
  intro x hx
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) :
    Option (Fin m) → ℂ)).analyticAt _).comp (hF.fderiv x hx)

/-- Functions that agree on the neighbourhood have the same partial derivatives there. -/
theorem p2R_partial_congr {F G : (Option (Fin m) → ℂ) → ℂ}
    (h : Set.EqOn F G (p2R_nbhd c ε m)) {x : Option (Fin m) → ℂ} (hx : x ∈ p2R_nbhd c ε m) :
    fderiv ℂ F x = fderiv ℂ G x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(p2R_isOpen_nbhd c ε m).mem_nhds hx] with y hy
  exact h hy

/-- **The partial derivatives `∂_ξ`, `∂_{z_j}`** on the ring of functions holomorphic near the
torus. -/
def p2R_anD (i : Option (Fin m)) : Derivation ℂ (p2R_anRing c ε m) (p2R_anRing c ε m) :=
  Derivation.mk'
    { toFun := fun f ↦ p2R_mkAn _ (p2R_partial_analytic f.2 i)
      map_add' := fun f g ↦ by
        refine Subtype.ext (funext fun x ↦ ?_)
        have h1 : Set.EqOn (p2R_ext ((f + g : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ))
            (p2R_ext (f : p2R_nbhd c ε m → ℂ) + p2R_ext (g : p2R_nbhd c ε m → ℂ))
            (p2R_nbhd c ε m) := fun y hy ↦ by
          rw [Pi.add_apply, p2R_ext_apply _ hy, p2R_ext_apply _ hy, p2R_ext_apply _ hy]
          rfl
        change fderiv ℂ (p2R_ext ((f + g : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ)) x
          (Pi.single i 1) = fderiv ℂ (p2R_ext (f : p2R_nbhd c ε m → ℂ)) x (Pi.single i 1) +
            fderiv ℂ (p2R_ext (g : p2R_nbhd c ε m → ℂ)) x (Pi.single i 1)
        rw [p2R_partial_congr h1 x.2, fderiv_add (f.2 x x.2).differentiableAt
          (g.2 x x.2).differentiableAt]
        rfl
      map_smul' := fun a f ↦ by
        refine Subtype.ext (funext fun x ↦ ?_)
        have h1 : Set.EqOn (p2R_ext ((a • f : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ))
            (a • p2R_ext (f : p2R_nbhd c ε m → ℂ)) (p2R_nbhd c ε m) := fun y hy ↦ by
          rw [Pi.smul_apply, p2R_ext_apply _ hy, p2R_ext_apply _ hy]
          rfl
        change fderiv ℂ (p2R_ext ((a • f : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ)) x
          (Pi.single i 1) = a * fderiv ℂ (p2R_ext (f : p2R_nbhd c ε m → ℂ)) x (Pi.single i 1)
        rw [p2R_partial_congr h1 x.2, fderiv_const_smul (f.2 x x.2).differentiableAt]
        rfl }
    fun f g ↦ by
      refine Subtype.ext (funext fun x ↦ ?_)
      have h1 : Set.EqOn (p2R_ext ((f * g : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ))
          (p2R_ext (f : p2R_nbhd c ε m → ℂ) * p2R_ext (g : p2R_nbhd c ε m → ℂ))
          (p2R_nbhd c ε m) := fun y hy ↦ by
        rw [Pi.mul_apply, p2R_ext_apply _ hy, p2R_ext_apply _ hy, p2R_ext_apply _ hy]
        rfl
      change fderiv ℂ (p2R_ext ((f * g : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ)) x
        (Pi.single i 1) = (f : p2R_nbhd c ε m → ℂ) x *
          fderiv ℂ (p2R_ext (g : p2R_nbhd c ε m → ℂ)) x (Pi.single i 1) +
            (g : p2R_nbhd c ε m → ℂ) x *
              fderiv ℂ (p2R_ext (f : p2R_nbhd c ε m → ℂ)) x (Pi.single i 1)
      rw [p2R_partial_congr h1 x.2, fderiv_mul (f.2 x x.2).differentiableAt
        (g.2 x x.2).differentiableAt, p2R_ext_apply _ x.2, p2R_ext_apply _ x.2]
      rfl

/-- The values of the partial derivatives. -/
theorem p2R_anD_apply (i : Option (Fin m)) (f : p2R_anRing c ε m) (x : p2R_nbhd c ε m) :
    (p2R_anD i f : p2R_nbhd c ε m → ℂ) x =
      fderiv ℂ (p2R_ext (f : p2R_nbhd c ε m → ℂ)) x (Pi.single i 1) :=
  rfl

/-- The coordinate functions `ξ`, `z_j`. -/
def p2R_anV (i : Option (Fin m)) : p2R_anRing c ε m :=
  p2R_mkAn (fun x ↦ x i) fun x _ ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) i).analyticAt x

/-- The extension of a coordinate function. -/
theorem p2R_ext_anV (j : Option (Fin m)) :
    Set.EqOn (p2R_ext ((p2R_anV j : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ)) (fun x ↦ x j)
      (p2R_nbhd c ε m) := fun _ hx ↦ p2R_ext_apply _ hx

/-- The extension of a partial derivative. -/
theorem p2R_ext_anD (i : Option (Fin m)) (f : p2R_anRing c ε m) :
    Set.EqOn (p2R_ext ((p2R_anD i f : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ))
      (fun x ↦ fderiv ℂ (p2R_ext (f : p2R_nbhd c ε m → ℂ)) x (Pi.single i 1))
      (p2R_nbhd c ε m) := fun _ hx ↦ p2R_ext_apply _ hx

/-- `∂_i v_j = δ_{ij}`. -/
theorem p2R_anD_V (i j : Option (Fin m)) :
    p2R_anD i (p2R_anV j : p2R_anRing c ε m) = if i = j then 1 else 0 := by
  classical
  refine Subtype.ext (funext fun x ↦ ?_)
  have h1 : (p2R_anD i (p2R_anV j : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ) x =
      (Pi.single i (1 : ℂ) : Option (Fin m) → ℂ) j := by
    rw [p2R_anD_apply, p2R_partial_congr (p2R_ext_anV j) x.2]
    have h2 : fderiv ℂ (fun y : Option (Fin m) → ℂ ↦ y j) (x : Option (Fin m) → ℂ) =
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j).fderiv
    rw [h2]
    rfl
  rw [h1]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Pi.single_eq_same]
    rfl
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, ↓reduceIte, Pi.single_eq_of_ne hji]
    rfl

/-- The partial derivatives commute (symmetry of the second derivative). -/
theorem p2R_anD_comm (i j : Option (Fin m)) (f : p2R_anRing c ε m) :
    p2R_anD i (p2R_anD j f) = p2R_anD j (p2R_anD i f) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  set F := p2R_ext (f : p2R_nbhd c ε m → ℂ) with hF
  have hsecond : ∀ i j : Option (Fin m), (p2R_anD i (p2R_anD j f) : p2R_nbhd c ε m → ℂ) x =
      fderiv ℂ (fderiv ℂ F) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    rw [p2R_anD_apply, p2R_partial_congr (p2R_ext_anD j f) x.2]
    have h1 : HasFDerivAt (fderiv ℂ F) (fderiv ℂ (fderiv ℂ F) x) (x : Option (Fin m) → ℂ) :=
      ((f.2.fderiv x x.2).differentiableAt).hasFDerivAt
    have h2 := (h1.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℂ))
      (x : Option (Fin m) → ℂ))).fderiv
    rw [← hF, h2]
    simp
  rw [hsecond i j, hsecond j i]
  have hsymm : IsSymmSndFDerivAt ℂ F (x : Option (Fin m) → ℂ) :=
    ((f.2 x x.2).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  exact hsymm _ _

/-- The angular variables do not vanish near the torus, hence are invertible. -/
theorem p2R_anV_isUnit (h1 : ε < 1) (j : Fin m) :
    IsUnit (p2R_anV (some j) : p2R_anRing c ε m) := by
  have hne : ∀ x ∈ p2R_nbhd c ε m, x (some j) ≠ 0 := by
    intro x hx h0
    have h2 := ((p2R_mem_nbhd.mp hx).2 j).1
    rw [h0, norm_zero] at h2
    linarith
  have hinv : AnalyticOnNhd ℂ (fun x : Option (Fin m) → ℂ ↦ (x (some j))⁻¹)
      (p2R_nbhd c ε m) := fun x hx ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (some j)).analyticAt x).inv (hne x hx)
  refine IsUnit.of_mul_eq_one (p2R_mkAn _ hinv) (Subtype.ext (funext fun x ↦ ?_))
  exact mul_inv_cancel₀ (hne x x.2)

/-! ## The residue -/

/-- The residue of an integrand as a function of `ξ`. -/
def p2R_anRes (f : p2R_anRing c ε m) : ℂ → ℂ := p2R_resInt (p2R_ext (f : p2R_nbhd c ε m → ℂ))

/-- The residue is holomorphic in the parameter. -/
theorem p2R_anRes_analytic (h0 : 0 < ε) (f : p2R_anRing c ε m) :
    AnalyticOnNhd ℂ (p2R_anRes f) (Metric.ball c ε) :=
  p2R_resInt_analytic h0 f.2

/-- The germ at `c` of the residue, as a linear map with values in `ℂ((ξ - c))`. -/
def p2R_anResLin (c : ℂ) (h0 : 0 < ε) (m : ℕ) :
    p2R_anRing c ε m →ₗ[ℂ] (p2R_laurent ℂ c).K where
  toFun f := p2R_germAt c (p2R_anRes f)
  map_add' f g := by
    have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self h0
    have h1 : p2R_anRes (f + g) =ᶠ[𝓝 c] fun ξ ↦ p2R_anRes f ξ + p2R_anRes g ξ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hc] with ξ hξ
      refine (p2R_resInt_congr h0 (fun x hx ↦ ?_) hξ).trans
        (p2R_resInt_add h0 f.2.continuousOn g.2.continuousOn hξ)
      rw [p2R_ext_apply _ hx, p2R_ext_apply _ hx, p2R_ext_apply _ hx]
      rfl
    have h2 : p2R_taylor c (fun ξ ↦ p2R_anRes f ξ + p2R_anRes g ξ) =
        p2R_taylor c (p2R_anRes f) + p2R_taylor c (p2R_anRes g) := by
      refine p2R_taylor_unique ((p2R_anRes_analytic h0 f c hc).fun_add
        (p2R_anRes_analytic h0 g c hc)) ?_
      filter_upwards [p2R_taylor_eval (p2R_anRes_analytic h0 f c hc),
        p2R_taylor_eval (p2R_anRes_analytic h0 g c hc)] with z h3 h4
      exact (blockEq_series_eval_add h3 h4).2
    rw [p2R_germAt, p2R_taylor_congr h1, h2, map_add]
    rfl
  map_smul' a f := by
    have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self h0
    have h1 : p2R_anRes (a • f) =ᶠ[𝓝 c] fun ξ ↦ a * p2R_anRes f ξ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hc] with ξ hξ
      refine (p2R_resInt_congr h0 (fun x hx ↦ ?_) hξ).trans (p2R_resInt_mul (fun _ ↦ a) _ ξ)
      rw [p2R_ext_apply _ hx, p2R_ext_apply _ hx]
      rfl
    have h2 : p2R_taylor c (fun ξ ↦ a * p2R_anRes f ξ) =
        PowerSeries.C a * p2R_taylor c (p2R_anRes f) := by
      refine p2R_taylor_unique (analyticAt_const.fun_mul (p2R_anRes_analytic h0 f c hc)) ?_
      filter_upwards [p2R_taylor_eval (p2R_anRes_analytic h0 f c hc)] with z h3
      exact (blockEq_series_eval_mul (blockEq_series_eval_C a z) h3).2
    rw [p2R_germAt, p2R_taylor_congr h1, h2, ← PowerSeries.smul_eq_C_mul, map_smul]
    rfl

/-- **The analytic convention** (l.348-350). For `0 < ε < 1` the functions holomorphic on
`|ξ - c| < ε`, `1 - ε < |z_j| < 1 + ε`, with the germ at `c` of the contour integral over `𝕋^m` as
residue, are a convention of angular integration with values in the germs `ℂ((ξ - c))`. -/
def p2R_analyticInt (c : ℂ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (m : ℕ) :
    p2R_TorusInt (p2R_laurent ℂ c) m where
  H := p2R_anRing c ε m
  ring := inferInstance
  domain := p2R_anRing_isDomain h0 h1
  algebra := inferInstance
  v := p2R_anV
  D := p2R_anD
  D_v := p2R_anD_V
  D_comm := p2R_anD_comm
  isUnit_z := p2R_anV_isUnit h1
  res := p2R_anResLin c h0 m
  res_xi := fun f ↦ by
    have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self h0
    have h2 : p2R_anRes (p2R_anV none * f) =ᶠ[𝓝 c] fun ξ ↦ ξ * p2R_anRes f ξ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hc] with ξ hξ
      refine (p2R_resInt_congr h0 (fun x hx ↦ ?_) hξ).trans (p2R_resInt_mul (fun z ↦ z) _ ξ)
      rw [p2R_ext_apply _ hx, p2R_ext_apply _ hx]
      rfl
    have h3 : p2R_taylor c (fun ξ ↦ ξ * p2R_anRes f ξ) =
        (PowerSeries.C c + PowerSeries.X) * p2R_taylor c (p2R_anRes f) := by
      refine p2R_taylor_unique (analyticAt_id.fun_mul (p2R_anRes_analytic h0 f c hc)) ?_
      filter_upwards [p2R_taylor_eval (p2R_anRes_analytic h0 f c hc)] with z h4
      exact (blockEq_series_eval_mul (blockEq_series_eval_add (blockEq_series_eval_C c z)
        (blockEq_series_eval_X z)) h4).2
    change p2R_germAt c (p2R_anRes (p2R_anV none * f)) =
      (p2R_laurent ℂ c).x * p2R_germAt c (p2R_anRes f)
    rw [p2R_germAt, p2R_taylor_congr h2, h3, map_mul, p2R_ofPS_x]
    rfl
  res_dxi := fun f ↦ by
    have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self h0
    have h2 : p2R_anRes (p2R_anD none f) =ᶠ[𝓝 c] deriv (p2R_anRes f) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hc] with ξ hξ
      refine (p2R_resInt_congr h0 (fun x hx ↦ ?_) hξ).trans
        (p2R_resInt_hasDerivAt h0 f.2 hξ).deriv.symm
      rw [p2R_ext_apply _ hx]
      rfl
    change p2R_germAt c (p2R_anRes (p2R_anD none f)) =
      (p2R_laurent ℂ c).d (p2R_germAt c (p2R_anRes f))
    rw [p2R_germAt, p2R_taylor_congr h2, p2R_taylor_deriv, p2R_ofPS_d]
    rfl
  res_dz := fun j f ↦ by
    have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self h0
    have h2 : p2R_anRes (p2R_anD (some j) f) =ᶠ[𝓝 c] fun _ ↦ 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hc] with ξ hξ
      refine (p2R_resInt_congr h0 (fun x hx ↦ ?_) hξ).trans (p2R_resInt_dz h0 f.2 j hξ)
      rw [p2R_ext_apply _ hx]
      rfl
    have h3 : p2R_taylor c (fun _ ↦ (0 : ℂ)) = 0 :=
      (p2R_taylor_eq_zero_iff analyticAt_const).mpr (Eventually.of_forall fun _ ↦ rfl)
    change p2R_germAt c (p2R_anRes (p2R_anD (some j) f)) = 0
    rw [p2R_germAt, p2R_taylor_congr h2, h3, map_zero]

/-! ## The normalized angular integral -/

/-- **The normalized angular integral** `⟨Φ⟩_m(ξ) = (2π)^{-m} ∫_{[0,2π]^m} Φ(ξ, e^{iθ}) dθ` of a
function of `ξ` and the angular variables (l.344-347). -/
def p2R_torusMean (m : ℕ) (Φ : (Option (Fin m) → ℂ) → ℂ) (ξ : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ m * ∫ θ in p2R_cube m, Φ (p2R_pt ξ θ)

/-- The function `(z_1 ⋯ z_m)⁻¹` on the neighbourhood of the torus. -/
def p2R_anZinv (h0 : 0 < ε) (h1 : ε < 1) : p2R_anRing c ε m :=
  p2R_zinv (p2R_analyticInt c ε h0 h1 m)

/-- The value of `(z_1 ⋯ z_m)⁻¹` at a point of the torus is the inverse of the weight. -/
theorem p2R_zinv_torus (h0 : 0 < ε) (h1 : ε < 1) {ξ : ℂ} (hξ : ξ ∈ Metric.ball c ε)
    (θ : Fin m → ℝ) :
    (p2R_anZinv h0 h1 : p2R_anRing c ε m).1 ⟨p2R_pt ξ θ, p2R_pt_mem h0 hξ θ⟩ * p2R_wt θ = 1 := by
  let ev : p2R_anRing c ε m →+* ℂ :=
    (Pi.evalRingHom (fun _ : p2R_nbhd c ε m ↦ ℂ) ⟨p2R_pt ξ θ, p2R_pt_mem h0 hξ θ⟩).comp
      (p2R_anRing c ε m).val.toRingHom
  have h2 : (p2R_anZinv h0 h1 : p2R_anRing c ε m) * ∏ j, p2R_anV (some j) = 1 :=
    p2R_zinv_mul (p2R_analyticInt c ε h0 h1 m)
  have h3 := congrArg ev h2
  rw [map_mul, map_one, map_prod] at h3
  exact h3

/-- **The mean of the analytic convention** is the germ at `c` of the angular integral
`ξ ↦ (2π)^{-m} ∫_{[0,2π]^m} Φ(ξ, e^{iθ}) dθ`. -/
theorem p2R_analytic_mean (h0 : 0 < ε) (h1 : ε < 1) (Φ : (Option (Fin m) → ℂ) → ℂ)
    (hΦ : AnalyticOnNhd ℂ Φ (p2R_nbhd c ε m)) :
    p2R_mean (p2R_analyticInt c ε h0 h1 m) (p2R_mkAn Φ hΦ) =
      p2R_germAt c (p2R_torusMean m Φ) := by
  set w : p2R_anRing c ε m := p2R_anZinv h0 h1 with hw
  have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self h0
  have h2 : p2R_anRes (p2R_mkAn Φ hΦ * w) =ᶠ[𝓝 c] p2R_torusMean m Φ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hc] with ξ hξ
    rw [p2R_anRes, p2R_resInt, p2R_torusMean]
    congr 2
    funext θ
    rw [p2R_ext_apply _ (p2R_pt_mem h0 hξ θ)]
    change Φ (p2R_pt ξ θ) * w.1 ⟨p2R_pt ξ θ, p2R_pt_mem h0 hξ θ⟩ *
      p2R_wt θ = Φ (p2R_pt ξ θ)
    rw [mul_assoc, p2R_zinv_torus h0 h1 hξ θ, mul_one]
  change p2R_germAt c (p2R_anRes (p2R_mkAn Φ hΦ * w)) = _
  rw [p2R_germAt, p2R_taylor_congr h2]
  rfl

/-- The angular integral of a function holomorphic near the torus is holomorphic near `c`. -/
theorem p2R_torusMean_analytic (h0 : 0 < ε) (h1 : ε < 1) (Φ : (Option (Fin m) → ℂ) → ℂ)
    (hΦ : AnalyticOnNhd ℂ Φ (p2R_nbhd c ε m)) : AnalyticAt ℂ (p2R_torusMean m Φ) c := by
  set w : p2R_anRing c ε m := p2R_anZinv h0 h1 with hw
  have hc : c ∈ Metric.ball c ε := Metric.mem_ball_self h0
  refine (p2R_anRes_analytic h0 (p2R_mkAn Φ hΦ * w) c hc).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hc] with ξ hξ
  rw [p2R_anRes, p2R_resInt, p2R_torusMean]
  congr 2
  funext θ
  rw [p2R_ext_apply _ (p2R_pt_mem h0 hξ θ)]
  change Φ (p2R_pt ξ θ) * w.1 ⟨p2R_pt ξ θ, p2R_pt_mem h0 hξ θ⟩ *
    p2R_wt θ = Φ (p2R_pt ξ θ)
  rw [mul_assoc, p2R_zinv_torus h0 h1 hξ θ, mul_one]

/-! ## Algebraic functions and logarithms -/

/-- An integrand that satisfies a nonzero polynomial equation with coefficients in `E[ξ, z]` is
algebraic over `E(ξ, z)`. -/
theorem p2R_algFun_of_poly {E : Type*} [Field E] [CharZero E] {𝒦 : p2R_GermField E} {m : ℕ}
    (S : p2R_TorusInt 𝒦 m) (P : S.H) (Q : Polynomial (MvPolynomial (Option (Fin m)) E))
    (hQ0 : Q ≠ 0) (hQ : Q.eval₂ (p2R_ev S).toRingHom P = 0) :
    p2R_AlgFun S P := by
  set φ : MvPolynomial (Option (Fin m)) E →+* FractionRing S.H :=
    ((p2R_fr S).comp (p2R_ev S)).toRingHom with hφ
  have hinj : Function.Injective φ := (p2R_fr_injective S).comp (p2R_ev_injective S)
  refine movPC_isAlgebraic_of_coeffs (Q.map φ) ((Polynomial.map_ne_zero_iff hinj).mpr hQ0) ?_
    fun n ↦ ?_
  · rw [Polynomial.eval_map]
    have h1 := congrArg (p2R_fr S) hQ
    rw [map_zero] at h1
    rw [← h1]
    exact (Polynomial.hom_eval₂ Q (p2R_ev S).toRingHom (p2R_fr S).toRingHom P).symm
  · rw [Polynomial.coeff_map]
    exact ⟨⟨_, p2R_ev_mem S (Q.coeff n)⟩, rfl⟩

/-- **A holomorphic branch of the logarithm** near the torus is a branch in the sense of
`p2R_IsLog`: if `e^Λ = P` on the neighbourhood, then `P ∂_i Λ = ∂_i P` for every variable. -/
theorem p2R_isLog_of_exp (h0 : 0 < ε) (h1 : ε < 1) (P Λ : (Option (Fin m) → ℂ) → ℂ)
    (hP : AnalyticOnNhd ℂ P (p2R_nbhd c ε m)) (hΛ : AnalyticOnNhd ℂ Λ (p2R_nbhd c ε m))
    (hexp : ∀ x ∈ p2R_nbhd c ε m, Complex.exp (Λ x) = P x) :
    p2R_IsLog (p2R_analyticInt c ε h0 h1 m) (p2R_mkAn Λ hΛ) (p2R_mkAn P hP) := by
  constructor
  · intro h2
    have h2' : p2R_mkAn P hP = (0 : p2R_anRing c ε m) := h2
    obtain ⟨x, hx⟩ := p2R_nbhd_nonempty (c := c) (m := m) h0
    have h3 : P x = 0 := congrFun (congrArg Subtype.val h2') ⟨x, hx⟩
    exact Complex.exp_ne_zero _ ((hexp x hx).trans h3)
  · intro i
    change p2R_mkAn P hP * p2R_anD i (p2R_mkAn Λ hΛ) = p2R_anD i (p2R_mkAn P hP)
    refine Subtype.ext (funext fun x ↦ ?_)
    change P x * fderiv ℂ (p2R_ext ((p2R_mkAn Λ hΛ : p2R_anRing c ε m) : p2R_nbhd c ε m → ℂ)) x
      (Pi.single i 1) = fderiv ℂ (p2R_ext ((p2R_mkAn P hP : p2R_anRing c ε m) :
        p2R_nbhd c ε m → ℂ)) x (Pi.single i 1)
    rw [p2R_partial_congr (p2R_ext_mkAn Λ hΛ) x.2, p2R_partial_congr (p2R_ext_mkAn P hP) x.2,
      ← p2R_partial_congr (F := fun x ↦ Complex.exp (Λ x)) hexp x.2,
      ((hΛ x x.2).differentiableAt.hasFDerivAt.cexp).fderiv, hexp x x.2]
    rfl

/-- Algebraicity over `ℂ(ξ, z)` in the analytic convention: a nonzero polynomial `Q` with
coefficients in `ℂ[ξ, z]` and `Q(x, P(x)) = 0` for all `x` near the torus. -/
theorem p2R_algFun_analytic (h0 : 0 < ε) (h1 : ε < 1) (P : (Option (Fin m) → ℂ) → ℂ)
    (hP : AnalyticOnNhd ℂ P (p2R_nbhd c ε m)) (Q : Polynomial (MvPolynomial (Option (Fin m)) ℂ))
    (hQ0 : Q ≠ 0)
    (hQ : ∀ x ∈ p2R_nbhd c ε m, (Q.map (MvPolynomial.eval x)).eval (P x) = 0) :
    p2R_AlgFun (p2R_analyticInt c ε h0 h1 m) (p2R_mkAn P hP) := by
  set S := p2R_analyticInt c ε h0 h1 m with hS
  refine p2R_algFun_of_poly S _ Q hQ0 ?_
  have hzero : ∀ T : S.H, (∀ x : p2R_nbhd c ε m,
      (show p2R_anRing c ε m from T).1 x = 0) → T = 0 := fun T h ↦
    (Subtype.ext (funext h) : (show p2R_anRing c ε m from T) = 0)
  refine hzero _ fun x ↦ ?_
  let ev : S.H →+* ℂ := show p2R_anRing c ε m →+* ℂ from
    (Pi.evalRingHom (fun _ : p2R_nbhd c ε m ↦ ℂ) x).comp (p2R_anRing c ε m).val.toRingHom
  have h2 : ev.comp (p2R_ev S).toRingHom = MvPolynomial.eval (x : Option (Fin m) → ℂ) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · rw [MvPolynomial.eval_C]
      have h3 : p2R_ev S (MvPolynomial.C a) = algebraMap ℂ S.H a := MvPolynomial.aeval_C _ _
      change ev (p2R_ev S (MvPolynomial.C a)) = a
      rw [h3]
      rfl
    · rw [MvPolynomial.eval_X]
      have h3 : p2R_ev S (MvPolynomial.X i) = S.v i := MvPolynomial.aeval_X _ _
      change ev (p2R_ev S (MvPolynomial.X i)) = _
      rw [h3]
      rfl
  have h4 := Polynomial.hom_eval₂ Q (p2R_ev S).toRingHom ev (p2R_mkAn P hP)
  rw [h2, ← Polynomial.eval_map] at h4
  exact h4.trans (hQ x x.2)

/-- A linear differential equation with polynomial coefficients near `c` makes the germ at `c`
D-finite. -/
theorem p2R_linearODE_germ {c : ℂ} {A : ℂ → ℂ} (hA : AnalyticAt ℂ A c) (r : ℕ)
    (p : Fin (r + 1) → Polynomial ℂ) (hp : p ≠ 0)
    (hAp : ∀ᶠ ξ in 𝓝 c, ∑ j, (p j).eval ξ * iteratedDeriv j A ξ = 0) :
    p2R_DFinx (p2R_laurent ℂ c) (p2R_germAt c A) := by
  refine (p2R_DFinx_iff_poly _).mpr ⟨r, p, hp, ?_⟩
  let F : p2R_anAlg c := ∑ j, p2R_polyHom c (p j) *
    ⟨iteratedDeriv j A, p2R_iteratedDeriv_analytic hA j⟩
  have hval : ∀ ξ, (F : ℂ → ℂ) ξ = ∑ j, (p j).eval ξ * iteratedDeriv j A ξ := by
    intro ξ
    let ev : p2R_anAlg c →+* ℂ :=
      (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) ξ).comp (p2R_anAlg c).val.toRingHom
    have h1 : ev F = ∑ j, (p j).eval ξ * iteratedDeriv j A ξ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_mul ev _ _
    exact h1
  have h0 : p2R_taylorHom c F = 0 := by
    rw [p2R_taylorHom_apply]
    refine (p2R_taylor_eq_zero_iff F.2).mpr ?_
    filter_upwards [hAp] with ξ hξ
    rw [hval, hξ]
  have h1 := congrArg (p2R_ofPS ℂ c) h0
  rw [map_zero, map_sum, map_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, p2R_germ_poly, p2R_germAt_iterate, p2R_taylorHom_apply,
    p2R_taylor_iteratedDeriv]

/-! ## cor:physicalexclusion for the class `𝒪`, written out -/

/-- **cor:physicalexclusion for classical representations, written out in the analytic
convention** (audit I.55; l.356-362 and l.531-549). Let `0 < y₀ < 1` be transcendental over `ℚ`,
`ξ₀ = (1 - y₀)/4`, let `J ⊆ (0, ξ₀)` be open and `c ∈ J`. Let

* `A` be analytic at `c` with `Σ_j p_j(ξ) A^{(j)}(ξ) = 0` near `c` for polynomials `p_j`, not all
  zero;
* `c_1, …, c_N ∈ ℂ`; and for each `ℓ`, on a neighbourhood `|ξ - c| < ε`, `1 - ε < |z_j| < 1 + ε` of
  the torus `𝕋^{m_ℓ}`, `P_ℓ` a holomorphic function of `ξ, z_1, …, z_{m_ℓ}` that is algebraic over
  `ℂ(ξ, z)` (`Q_ℓ(ξ, z, P_ℓ) = 0`, `Q_ℓ ≠ 0`), and `Λ_ℓ` a holomorphic branch of `log P_ℓ`.

Then neither `𝓕(·, y₀)` nor `𝓑(·, y₀)` agrees on `J` with
`A(ξ) + Σ_ℓ c_ℓ (2π)^{-m_ℓ} ∫_{[0,2π]^{m_ℓ}} log P_ℓ(ξ, e^{iθ}) dθ`. -/
theorem p2R_physicalexclusion_analytic {y₀ : ℝ} (hy0 : 0 < y₀) (hy1 : y₀ < 1)
    (hy : Transcendental ℚ y₀) {J : Set ℝ} (hJ : IsOpen J)
    (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4)) {c : ℝ} (hc : c ∈ J)
    (A : ℂ → ℂ) (hA : AnalyticAt ℂ A c) (r : ℕ) (p : Fin (r + 1) → Polynomial ℂ) (hp : p ≠ 0)
    (hAp : ∀ᶠ ξ in 𝓝 (c : ℂ), ∑ j, (p j).eval ξ * iteratedDeriv j A ξ = 0)
    (N : ℕ) (a : Fin N → ℂ) (m : Fin N → ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (P Λ : ∀ l, (Option (Fin (m l)) → ℂ) → ℂ)
    (hP : ∀ l, AnalyticOnNhd ℂ (P l) (p2R_nbhd c ε (m l)))
    (hΛ : ∀ l, AnalyticOnNhd ℂ (Λ l) (p2R_nbhd c ε (m l)))
    (hexp : ∀ l, ∀ x ∈ p2R_nbhd c ε (m l), Complex.exp (Λ l x) = P l x)
    (Q : ∀ l, Polynomial (MvPolynomial (Option (Fin (m l))) ℂ)) (hQ0 : ∀ l, Q l ≠ 0)
    (hQ : ∀ l, ∀ x ∈ p2R_nbhd c ε (m l),
      ((Q l).map (MvPolynomial.eval x)).eval (P l x) = 0) :
    ∀ G ∈ ({p2Q_calF ℂ (y₀ : ℂ), p2Q_calB ℂ (y₀ : ℂ)} : Set (PowerSeries ℂ)),
      ¬ ∀ ξ ∈ J, p2R_sum G (ξ : ℂ) = A ξ + ∑ l, a l * p2R_torusMean (m l) (Λ l) ξ := by
  intro G hG hrep
  have hT : ∀ l, AnalyticAt ℂ (p2R_torusMean (m l) (Λ l)) (c : ℂ) := fun l ↦
    p2R_torusMean_analytic h0 h1 (Λ l) (hΛ l)
  -- the representation as an element of the algebra of functions analytic at `c`
  let R : p2R_anAlg (c : ℂ) := ⟨A, hA⟩ + ∑ l, a l • ⟨p2R_torusMean (m l) (Λ l), hT l⟩
  have hRval : ∀ ξ, (R : ℂ → ℂ) ξ = A ξ + ∑ l, a l * p2R_torusMean (m l) (Λ l) ξ := by
    intro ξ
    let ev : p2R_anAlg (c : ℂ) →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ (fun _ : ℂ ↦ ℂ) ξ).comp (p2R_anAlg (c : ℂ)).val
    have h2 : ev R = A ξ + ∑ l, a l * p2R_torusMean (m l) (Λ l) ξ := by
      rw [map_add, map_sum]
      exact congrArg (A ξ + ·) (Finset.sum_congr rfl fun l _ ↦ map_smul ev _ _)
    exact h2
  refine (p2R_physicalexclusion hy0 hy1 hy hJ hJs hc R.2 G hG
    fun ξ hξ ↦ (hRval ξ).trans (hrep ξ hξ).symm).1 ?_
  refine ⟨p2R_germAt c A, N, a, m, fun l ↦ p2R_analyticInt c ε h0 h1 (m l),
    fun l ↦ p2R_mkAn (P l) (hP l), fun l ↦ p2R_mkAn (Λ l) (hΛ l),
    p2R_linearODE_germ hA r p hp hAp, fun l ↦
      ⟨p2R_algFun_analytic h0 h1 (P l) (hP l) (Q l) (hQ0 l) (hQ l),
        p2R_isLog_of_exp h0 h1 (P l) (Λ l) (hP l) (hΛ l) (hexp l)⟩, ?_⟩
  have h3 : p2R_germAt c (R : ℂ → ℂ) = p2R_ofPS ℂ c (p2R_taylorHom c R) := rfl
  rw [h3, map_add, map_add, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [p2R_analytic_mean, map_smul, map_smul]
  rfl

end

end Ising3D
