/- Reading edition
Proves nondegeneracy of the symplectic pairing and constructs integral symplectic adjoints
of period endomorphisms using compatible complex structures.
-/

import P.Periods.I.IntegralPeriodMapsAndThetaValueConditions
import P.Periods.T.ThetaTranslateSeparationByDuality

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Torsion5 Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
  {x z : V (Fin h)} {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem exists_sym_representing (φ : V (Fin h) →ₗ[ℝ] ℝ) : ∃ x, ∀ c, sym x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : V (Fin h)) + ∑ i, c.1 i • (Pi.single i 1, 0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [sym, dotProduct, mul_comm]

private theorem exists_complex_structure (hW : CellAssignment W) : ∃ J : V (Fin h) → V (Fin h),
    (∀ a, remaining_condition W (J a) = Complex.I • remaining_condition W a) ∧ (∀ a b, sym (J a) b = sym (J b) a) ∧
      ∀ a, sym (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.exists_differential_equiv_rat
  obtain ⟨J, hIndexJ⟩ : ∃ J : V (Fin h) → V (Fin h), ∀ a, remaining_condition W (J a) = Complex.I • remaining_condition W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (remaining_condition W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← im_mulVec_complexify]
    funext i
    simp [remaining_condition, hcLe2]
  have re : ∀ a, (fun i => (remaining_condition W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, hIndexJ]
    funext i
    simp
  have hJJNeg : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, hIndexJ, hIndexJ, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, sym a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (dotProduct_mulVec_symm hW.1 (hcLe2 a.1) (hcLe2 b.1))
    rw [← re, ← re]
    simp only [remaining_condition, hcLe2, dotProduct, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, sym] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, sym (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, hJJNeg, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, hIndexJ, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem map_commutes_complex_structure (hW : CellAssignment W) {J : V (Fin g) → V (Fin g)} {J' : V (Fin h) → V (Fin h)}
    (hIndexJ : ∀ a, remaining_condition Ω (J a) = Complex.I • remaining_condition Ω a) (hJ' : ∀ a, remaining_condition W (J' a) = Complex.I • remaining_condition W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, remaining_condition W (N a) = M *ᵥ remaining_condition Ω a) (a : V (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.exists_differential_equiv_rat
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, hIndexJ, hJ', hM, mulVec_smul])

theorem eq_of_sym_pairings_eq (e : ∀ a, sym x a = sym z a) : x = z := by
  ext i
  · simpa [sym, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem isIntegralPeriodEndomorphism_zero : IsIntegralPeriodEndomorphism W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, latticePoint_zero.symm⟩⟩
  funext i
  simp [remaining_condition, hcLe2, mulVec, dotProduct]

theorem IsIntegralPeriodEndomorphism.comp (hWitness : IsIntegralPeriodEndomorphism W v) (hw : IsIntegralPeriodEndomorphism W w) : IsIntegralPeriodEndomorphism W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := hWitness.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact hWitness.integral m

theorem IsIntegralPeriodEndomorphism.exists_adjoint (hWitness : IsIntegralPeriodEndomorphism W v) (hW : CellAssignment W) :
    ∃ w, IsIntegralPeriodEndomorphism W w ∧ ∀ a c, sym (w a) c = sym a (v c) := by
  choose u hu using fun a : V (Fin h) => exists_sym_representing
    { toFun c := sym a (v c)
      map_add' c d := by rw [map_add, sym_add_right]
      map_smul' t c := by rw [map_smul, sym_smul_right]; rfl }
  replace hu : ∀ a c, sym (u a) c = sym a (v c) := hu
  let w : V (Fin h) →ₗ[ℝ] V (Fin h) :=
    { toFun := u
      map_add' a b := eq_of_sym_pairings_eq fun c => by rw [sym_add_left, hu, hu, hu, sym_add_left]
      map_smul' t a := eq_of_sym_pairings_eq fun c => by rw [sym_smul_left, hu, hu, sym_smul_left]; rfl }
  refine ⟨w, ⟨?_, fun l => exists_int_pair_of_integral_symp fun m => ?_⟩, hu⟩
  · obtain ⟨J, hIndexJ, symm, -⟩ := exists_complex_structure hW
    obtain ⟨P, hP⟩ := hW.exists_differential_equiv_rat
    have comm : ∀ a, w (J a) = J (w a) := fun a => eq_of_sym_pairings_eq fun c => by
      change sym (u _) _ = sym (J (u a)) c
      rw [hu, symm, ← map_commutes_complex_structure hW hIndexJ hIndexJ hWitness.complex, sym_antisymm, ← hu, ← sym_antisymm, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, hIndexJ, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, hIndexJ]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := hWitness.integral m
    exact ⟨_, by rw [sym_antisymm]; change -sym (u _) _ = _; rw [hu, e, ← sym_antisymm, sym_latticePoint]⟩

theorem ArithmeticThetaSystem.IsogenyEmbeddingData.exists_adjoint (r : X.IsogenyEmbeddingData W N Q' Q q n) : IsIntegralPeriodEndomorphism W (N ∘ₗ Q) ∧
    ∃ w, IsIntegralPeriodEndomorphism W w ∧ (∀ a c, sym (w a) c = sym a (N (Q c))) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have hWComp : IsIntegralPeriodEndomorphism W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.hLattice10.1.1
    obtain ⟨M', hM'⟩ := r.hLattice10.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.jet_block_map_eq_top l
    rw [LinearMap.comp_apply, e]
    exact r.lattice_to_shift m hm
  obtain ⟨w, hw, adj⟩ := hWComp.exists_adjoint r.siegelProof
  have e : ∀ a, w (N a) = Q' a := fun a => eq_of_sym_pairings_eq fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨hWComp, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, hIndexJ, -⟩ := exists_complex_structure X.siegelProof
    obtain ⟨J', hJ', -, pos⟩ := exists_complex_structure r.siegelProof
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← map_commutes_complex_structure r.siegelProof hIndexJ hJ' r.hLattice10.2.1.1, r.adjoint, r.square]
      simp [sym])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := eq_of_sym_pairings_eq fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [sym, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end PeriodLatticeRealization
