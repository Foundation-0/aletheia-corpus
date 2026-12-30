module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace AbcNumberFields.Preliminaries₃

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def smoothRing (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def smoothRing.ofFunction (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : smoothRing U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def smoothRing.extend (f : smoothRing U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem smoothRing.extend_coe (f : smoothRing U) (x : U) : smoothRing.extend f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem smoothRing.contDiffOn_extend (f : smoothRing U) : ContDiffOn ℂ ∞ (smoothRing.extend f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (smoothRing.extend_coe f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem smoothRing.differentiableAt_extend (f : smoothRing U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (smoothRing.extend f) x :=
  ((smoothRing.contDiffOn_extend f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem smoothRing.continuous (f : smoothRing U) : Continuous f.1 := by
  have h := (smoothRing.contDiffOn_extend f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem smoothRing.fderiv_extend (f : smoothRing U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (smoothRing.extend f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (smoothRing.extend_coe f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem smoothRing.contDiffOn_fderiv_extend (f : smoothRing U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (smoothRing.extend f) x v) U := by
  exact ((smoothRing.contDiffOn_extend f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def smoothRing.derivation (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (smoothRing U) (smoothRing U) where
  toFun f := smoothRing.ofFunction _ (smoothRing.contDiffOn_fderiv_extend f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (smoothRing.extend (f + g)) x v =
      fderiv ℂ (smoothRing.extend f) x v + fderiv ℂ (smoothRing.extend g) x v
    rw [smoothRing.fderiv_extend (f + g) (F := smoothRing.extend f + smoothRing.extend g)
      (fun y => by simp) x, ((smoothRing.differentiableAt_extend f x.2).hasFDerivAt.add
      (smoothRing.differentiableAt_extend g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (smoothRing.extend (c • f)) x v = c * fderiv ℂ (smoothRing.extend f) x v
    rw [smoothRing.fderiv_extend (c • f) (F := fun y => c * smoothRing.extend f y) (fun y => by simp) x,
      ((smoothRing.differentiableAt_extend f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (smoothRing.extend 1) x v = 0 by
    rw [smoothRing.fderiv_extend 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (smoothRing.extend (f * g)) x v =
      f.1 x * fderiv ℂ (smoothRing.extend g) x v + g.1 x * fderiv ℂ (smoothRing.extend f) x v by
    rw [smoothRing.fderiv_extend (f * g) (F := smoothRing.extend f * smoothRing.extend g)
      (fun y => by simp) x, ((smoothRing.differentiableAt_extend f x.2).hasFDerivAt.mul
      (smoothRing.differentiableAt_extend g x.2).hasFDerivAt).fderiv]
    simp

theorem smoothRing.derivation_apply (v : ι → ℂ) (f : smoothRing U) (x : U) :
    (smoothRing.derivation U v f).1 x = fderiv ℂ (smoothRing.extend f) x v := rfl

theorem smoothRing.derivation_apply_of_hasDerivAt (v : ι → ℂ) (f : smoothRing U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (smoothRing.derivation U v f).1 x = d := by
  rw [smoothRing.derivation_apply, smoothRing.fderiv_extend f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (smoothRing.differentiableAt_extend f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (smoothRing.extend_coe f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def smoothRing.value (x : U) : smoothRing U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (smoothRing U).val

def smoothRing.pullback (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    smoothRing V →ₐ[ℂ] smoothRing U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => smoothRing.extend f (Φ x),
    (smoothRing.contDiffOn_extend f).comp hΦ hm, fun x => (smoothRing.extend_coe f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def smoothRing.jacobian [DecidableEq ι] (f : ι → smoothRing U) : smoothRing U :=
  (Matrix.of fun s t : ι => smoothRing.derivation U (Pi.single t 1) (f s)).det

theorem smoothRing.jacobian_apply [DecidableEq ι] (f : ι → smoothRing U) (x : U) :
    (smoothRing.jacobian f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (smoothRing.extend (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (smoothRing.value x) (Matrix.of fun s t : ι => smoothRing.derivation U (Pi.single t 1) (f s))

theorem smoothRing.jacobian_pullback [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → smoothRing U') (x : U) :
    (smoothRing.jacobian fun s => smoothRing.pullback Φ hΦ hm (f s)).1 x =
      (smoothRing.jacobian f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (smoothRing.extend (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have hΦx : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (smoothRing.extend (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [smoothRing.jacobian_apply, smoothRing.jacobian_apply, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have hfs : ∀ y : U, (smoothRing.pullback Φ hΦ hm (f s)).1 y = (smoothRing.extend (f s) ∘ Φ) y :=
    fun y => (smoothRing.extend_coe (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, smoothRing.fderiv_extend _ hfs x,
    fderiv_comp (x : ι → ℂ) (smoothRing.differentiableAt_extend (f s) (hm x.2)) hΦx]
  simp [LinearMap.toMatrix'_apply, L]

theorem smoothRing.eq_zero_of_eventually_eq_zero (hU : Convex ℝ (U : Set (ι → ℂ))) (f : smoothRing U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage hℓc
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ hθμ
    have hθμ' : (θ : ℂ) + μ = 1 := by exact_mod_cast hθμ
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * hθμ'.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ hθμ
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => smoothRing.extend f (ℓ t)) S := fun t ht =>
    ((smoothRing.differentiableAt_extend f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, smoothRing.extend f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz hzU
    rw [show z = (⟨z, hzU⟩ : U).1 from rfl, smoothRing.extend_coe]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using hℓc.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem smoothRing.isDomain (hU : Convex ℝ (U : Set (ι → ℂ))) (hne : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (smoothRing U) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nontrivial (smoothRing U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : smoothRing U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (smoothRing U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (smoothRing.eq_zero_of_eventually_eq_zero hU g x ?_)
    filter_upwards [(smoothRing.continuous f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : smoothRing U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end AbcNumberFields.Preliminaries₃
