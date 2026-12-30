import AbcConjecture.NumberFields.AlgebraAtPrime.Statement

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

theorem bar_map_eq_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (FieldLetter r) ℤ) :
    bar p (depOne r m) K (map (Int.castRingHom K) f) =
      ((aeval (uni p (depOne r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (O K (depOne r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (O K (depOne r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (bar p (depOne r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (O K (depOne r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (uni p (depOne r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((bar p (depOne r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (O K (depOne r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (uni p (depOne r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, bar, depOne, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def vb (m : ℕ) (j : Fin 7) : Var (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem deg_single_bot (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    deg p (1 : Fin 7 → ℝ) (Finsupp.single (vb m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [dv, vb, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem barRelMem : BarRelMem := by
  intro p _ r m k j hk
  haveI : CharP (AbcFoundations.JetTheory.Kb p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AbcFoundations.JetTheory.Kb p)).injective p
  let v := vb m j
  have hsupp : (X v ^ p ^ m : O (AbcFoundations.JetTheory.Kb p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdeg := deg_single_bot p m j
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
  · rw [bar_map_eq_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

end AbcNumberFields.A
