import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm.AlgebraAtPrime (twist)

namespace BarRelMem

theorem bar_map_twist_eq_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (Letter r) (WittVector p K)) :
    bar p (depOne r m) K (map (twist p K m) f) =
      (eval₂ (WittVector.map (C : K →+* O K (depOne r m))) (uni p (depOne r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (O K (depOne r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (O K (depOne r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (bar p (depOne r m) K).toRingHom.comp (map (twist p K m)) =
      (iterateFrobenius (O K (depOne r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* O K (depOne r m))) (uni p (depOne r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [twist, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [bar, iterateFrobenius_def, WittVector.constantCoeff_apply, depOne]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem deg_single_bottom (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : Var (fun _ : ι => m + 1))
    (hv : v.1.2 = 0) : deg p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [dv, nsmul_eq_mul, Nat.cast_pow, hv, zero_add]
  field_simp
  ring

end BarRelMem

open BarRelMem in
theorem barRelMem : BarRelMem := by
  intro p _ K _ _ r m k ρ j hk
  let v : Var (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : O K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdeg := deg_single_bottom p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_dGe (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdeg.ge
  · refine (mem_dLe (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdeg]
    exact_mod_cast hk
  · rw [bar_map_twist_eq_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
