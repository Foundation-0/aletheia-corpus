import PCurvature.TraceFormula.DeterminantalWeights.TensorStabiliser
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.Flat.TorsionFree

namespace PCurvatureTheory.Trace

open Polynomial Matrix
open scoped PowerSeries TensorProduct

namespace Weights

variable {K ι J : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

theorem exists_point {S : J → Sys K ι} (irred : ∀ j, (S j).Irred) {c : (J → ι) → K} {u : K[X]} (hu : u ≠ 0) {P : (J → ι) → K[X]}
    (inv : (fun a => (P a : K⟦X⟧)) ᵥ* tensor (fun j => (S j).fund) = fun a => (u : K⟦X⟧) * PowerSeries.C (c a)) :
    ∃ g : Point (K⟦X⟧ ⊗[K[X]] K⟦X⟧) c, g.Spans := by
  have : Module.IsTorsionFree K[X] K⟦X⟧ := .of_smul_eq_zero fun p y h => by simpa [Fund.poly_smul] using h
  let R := K⟦X⟧ ⊗[K[X]] K⟦X⟧
  let Y (f : K⟦X⟧ →ₐ[K[X]] R) (j) := (S j).fund.map f
  have unit (f j) : IsUnit (Y f j).det := (isUnit_iff_isUnit_det _).1 ((S j).isUnit_fund.map f.mapMatrix)
  have hY (f) : (algebraMap K[X] R ∘ P) ᵥ* tensor (Y f) = u • (algebraMap K R ∘ c) := by
    have coe (p : K[X]) : f p = algebraMap K[X] R p := by
      rw [← mul_one (p : K⟦X⟧), ← Fund.poly_smul, map_smul, map_one, Algebra.algebraMap_eq_smul_one]
    ext a
    have := congrArg f (congrFun inv a)
    simp only [vecMul, dotProduct, tensor, of_apply, map_sum, map_mul, map_prod, ← Polynomial.coe_C, coe] at this
    exact this.trans ((Algebra.smul_def _ _).symm.trans (congrArg (u • ·) (IsScalarTower.algebraMap_apply K K[X] R (c a)).symm))
  let s : K⟦X⟧ →ₐ[K[X]] R := Algebra.TensorProduct.includeLeft
  let t : K⟦X⟧ →ₐ[K[X]] R := Algebra.TensorProduct.includeRight
  let γ (j) := (Y s j)⁻¹ * Y t j
  have hγ (j) : Y s j * γ j = Y t j := mul_nonsing_inv_cancel_left _ _ (unit s j)
  refine ⟨⟨γ, fun j => (Y t j)⁻¹ * Y s j, fun j => mul_eq_one_comm.1 (by rw [mul_assoc, hγ, nonsing_inv_mul _ (unit t j)]), ?_⟩, fun j M => ?_⟩
  · refine smul_right_injective _ hu ?_
    have : (u • (algebraMap K R ∘ c)) ᵥ* tensor γ = (algebraMap K[X] R ∘ P) ᵥ* tensor (Y t) := by
      rw [← hY s, vecMul_vecMul, tensor_mul, funext hγ]
    exact (smul_vecMul ..).symm.trans (this.trans (hY t))
  have free : LinearIndependent K fun ab : ι × ι => γ j ab.1 ab.2 := by
    refine Fintype.linearIndependent_iff.2 fun h e => ?_
    obtain ⟨Z, hZ⟩ := (S j).isUnit_fund.exists_left_inv
    have eq : γ j = Z.map s * Y t j := by rw [← hγ, ← mul_assoc, ← Matrix.map_mul, hZ]; simp
    let H : Matrix ι ι K⟦X⟧ := .of fun b a => PowerSeries.C (h (a, b))
    have := Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := K⟦X⟧) ((S j).irred_iff.1 (irred j)))
      (fun kb => (H * Z) kb.2 kb.1) (by
        simp only [← e, eq, Fintype.sum_prod_type_right, mul_apply, Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans ?_
        simp [H, Y, s, t, R, TensorProduct.smul_tmul', PowerSeries.smul_eq_C_mul])
    have zero : H = 0 := by rw [← mul_one H, ← hZ, ← mul_assoc, show H * Z = 0 from ext fun b k => this (k, b), zero_mul]
    exact fun ab => by simpa [H] using congrFun₂ zero ab.2 ab.1
  obtain ⟨l, hl⟩ := LinearMap.exists_extend ((Module.Basis.span free).constr K fun ab => M ab.1 ab.2)
  refine ⟨l, ext fun a b => ?_⟩
  have := LinearMap.congr_fun hl (Module.Basis.span free (a, b))
  rw [Module.Basis.constr_basis] at this
  simpa [Module.Basis.span_apply] using this

theorem torsion_of_logs {G : Type*} [CommGroup G] {x : G} (h : ∀ w : Additive G →+ K, w (.ofMul x) = 0) : IsOfFinOrder x := by
  by_contra hx
  obtain ⟨w, hw⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom (zmultiplesHom _ (Additive.ofMul x))
    (injective_zsmul_iff_not_isOfFinAddOrder.2 (mt isOfFinAddOrder_ofMul_iff.1 hx)) (Int.castAddHom K)
  simpa [h] using DFunLike.congr_fun hw 1

end Weights

open Weights in
theorem invariant_weight {K ι : Type*} {J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {S : J → Sys K ι} (irred : ∀ j, (S j).Irred) {c : (J → ι) → K} (hc : c ≠ 0) {u : K[X]} (hu : u ≠ 0) {P : (J → ι) → K[X]}
    (inv : (fun a => (P a : K⟦X⟧)) ᵥ* tensor (fun j => (S j).fund) = fun a => (u : K⟦X⟧) * PowerSeries.C (c a))
    {φ : J → Matrix ι ι K} (hφ : ∀ j, (φ j).det ≠ 0) {β : K} (eigen : c ᵥ* tensor φ = β • c) :
    ∃ m > 0, (β ^ Fintype.card ι) ^ m = (∏ j, (φ j).det) ^ m := by
  obtain ⟨g, hg⟩ := exists_point irred hu inv
  have p j := (nonempty_jordan (φ j)).some
  lift β to Kˣ using Ne.isUnit fun e => hc (eq_zero_of_vecMul_eq_zero (det_tensor_ne_zero hφ) (by simp [eigen, e]))
  have unit (j i) : IsUnit ((p j).d i) := (Finset.prod_ne_zero_iff.1 ((p j).det_eq (hφ j) ▸ hφ j) i (Finset.mem_univ _)).isUnit
  choose d hd using unit
  have : IsOfFinOrder (β ^ Fintype.card ι / ∏ j, ∏ i, d j i) := torsion_of_logs (K := K) fun w => by
    obtain ⟨f, hf⟩ : ∃ f : K → K, ∀ x : Kˣ, f x = w (.ofMul x) := ⟨_, Units.val_injective.extend_apply (fun x : Kˣ => w (.ofMul x)) fun _ => 0⟩
    have := hg.trace_eq hc (eigen_of_prod p f (fun a => by simp only [← hd, ← Units.coe_prod, hf, ofMul_prod, map_sum]) eigen)
    simpa [Jordan.trace_fn, ← hd, hf, sub_eq_zero] using this.symm
  obtain ⟨m, hm, e⟩ := this.exists_pow_eq_one
  rw [div_pow, div_eq_one] at e
  exact ⟨m, hm, by simpa [hd, fun j => (p j).det_eq (hφ j)] using congrArg Units.val e⟩

end PCurvatureTheory.Trace
