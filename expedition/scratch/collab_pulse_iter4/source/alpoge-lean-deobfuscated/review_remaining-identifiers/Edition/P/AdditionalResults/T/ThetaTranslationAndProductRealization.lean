/- Reading edition
Proves translation invariance for theta products pulled back along compatible maps and
relates translated theta values to algebraic expressions with a nonvanishing half-period
choice.
-/

import P.AdditionalResults.R.RationalLatticeResiduesAndCharacters
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.T.TorsionActionsAndPeriodMapFamilies
import P.AdditionalResults.S.SymplecticPeriodMatrixTransformation
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace Jacobian2

open AbelianVarietyArithmetic ThetaArithmetic Torsion5 Transcendence.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : ComplexSubfield}
  [NumberField M] {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers} {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ Torsion5.intLattice n)}
  {θ' : RatCharSpace n' → AlgNumbers} {Φ' : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n' ⧸ Torsion5.intLattice n')} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem withTensor_nsmul (k : ℕ) (a : RatCharSpace n) : withTensor (k • a) = (k : ℝ) • withTensor a := by ext <;> simp [withTensor]

omit [DecidableEq n'] [Fintype n'] in
theorem exists_continuous_real_extension (φ : RatCharSpace n →ₗ[ℚ] RatCharSpace n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (withTensor a) = withTensor (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => withTensor (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' withTensor withTensor_add).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' withTensor withTensor_add).toRatLinearMap.comp φ) fun i => by
      have : withTensor (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [withTensor, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (withTensor (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem theta_invariant_double_lattice (h : CellAssignment Ω) (l : (n → ℤ) × (n → ℤ)) : translateWitt 1 ((2 : ℝ) • localShiftPoint l) (thetaChar Ω) = thetaChar Ω := by
  have := h.translate_lattice_thetaChar ((2 : ℤ) • l)
  rw [PiIExponential.latticePoint_zsmul, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem half_shift_invariant_double_lattice (h : CellAssignment Ω) {u l : RatCharSpace n} (hu : 2 • u ∈ Torsion5.intLattice n) (hl : l ∈ Torsion5.intLattice n) :
    translateWitt 1 (withTensor (2 • l)) (translateWitt 1 (withTensor u) (thetaChar Ω)) = translateWitt 1 (withTensor u) (thetaChar Ω) := by
  obtain ⟨z, hz⟩ := LatticeResidues.symplectic_pairing_integral hu hl
  obtain ⟨x, hx⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 hl
  have := translate_translate2 1 (withTensor u) (withTensor (2 • l)) (thetaChar Ω)
  rw [withTensor_nsmul 2 l, hx, Nat.cast_ofNat, theta_invariant_double_lattice h] at this
  rw [translate_translate2, withTensor_nsmul 2 l, hx, Nat.cast_ofNat, this, add_comm, PiIExponential.sym_antisymm (withTensor u)]
  congr 1
  refine PiIExponential.ex_eq_of_sub_even z ?_
  rw [← hx, PiIExponential.sym_smul_left, PiIExponential.sym_antisymm, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← sym_withTensor, withTensor_nsmul, PiIExponential.sym_smul_left]
  push_cast
  ring

theorem exists_holomorphic_periodic_product (h : EquivariantBasisChanges Ω Ω' φ N) (hPos22 : CellAssignment Ω) (hCellOmegaPrime : CellAssignment Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (withTensor a) = withTensor (φ i a)) ∧ ∀ u : ι → RatCharSpace n', (∀ i, 2 • u i ∈ Torsion5.intLattice n') →
      IsHolomorphicAtIdentity Ω 1 (fun a => ∏ i, translateWitt 1 (withTensor (u i)) (thetaChar Ω') (T i a)) ∧ ∀ l, translateWitt 1 (((2 * N : ℕ) : ℝ) • localShiftPoint l)
        (fun a => ∏ i, translateWitt 1 (withTensor (u i)) (thetaChar Ω') (T i a)) = fun a => ∏ i, translateWitt 1 (withTensor (u i)) (thetaChar Ω') (T i a) := by
  choose T hT using fun i => exists_continuous_real_extension (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => denseRange_withTensor.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, sym_withTensor]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨IsHolomorphicAtIdentity.abelianProd hPos22 (l := fun _ => 1) (fun _ => hCellOmegaPrime)
    (fun _ => hCellOmegaPrime.holomorphic.translateWitt hCellOmegaPrime _) (fun i => (T i).toLinearMap) A (fun i x => denseRange_withTensor.induction_on
      (p := fun x => remaining_condition Ω' (T i x) = A i *ᵥ remaining_condition Ω x) x
      (isClosed_eq (by unfold remaining_condition hcLe2; fun_prop) (by unfold remaining_condition hcLe2; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := RationalLattice.exists_rational_preimage (PiIExponential.isRat_latticePoint l)
  have hEq := RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, hw⟩
  rw [translateWitt, ← s, ← hw, ← withTensor_nsmul, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (half_shift_invariant_double_lattice hCellOmegaPrime (hu i) (h.den i w hEq)) _

noncomputable def algebraicThetaTranslate (E : ℚ → AlgNumbers) (θ : RatCharSpace n → AlgNumbers) (b a : RatCharSpace n) : AlgNumbers := E (hyPolar b a) * θ (a + b)

omit [DecidableEq n] in
theorem theta_translate_eq_algebraic (k : ArithmeticThetaValues e Ω c E θ) (b a : RatCharSpace n) :
    translateWitt 1 (withTensor b) (thetaChar Ω) (withTensor a) = c * e (algebraicThetaTranslate E θ b a) := by
  rw [translateWitt, ← withTensor_add, k.exceptionRateNNReal, algebraicThetaTranslate, map_mul, k.ex, sym_withTensor, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem withTensor_ratTorsionRep2 {m : ℕ} (b : LayeredIndex n m) : withTensor (hpq2 b) = point2 b := by ext <;> simp [withTensor, hpq2, point2]

theorem level_two_eval_eq_theta_translate (k : ArithmeticThetaValues e Ω c E θ) (a : RatCharSpace n) (b : LayeredIndex n 2) :
    Transcendence.K.scaledTranslatedThetaChar 2 Ω (withTensor ((2 : ℚ)⁻¹ • a)) b = c * e (algebraicThetaTranslate E θ (hpq2 b) a) := by
  rw [Transcendence.K.scaledTranslatedThetaChar, ← withTensor_nsmul, ← withTensor_ratTorsionRep2, theta_translate_eq_algebraic k, two_nsmul, ← add_smul]
  norm_num

theorem exists_nonzero_half_translate (k : ArithmeticThetaValues e Ω c E θ) (a : RatCharSpace n) : ∃ b : LayeredIndex n 2, c * e (algebraicThetaTranslate E θ (hpq2 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.thetaTorsion_ne_zero even_two two_ne_zero _)).imp fun b h => level_two_eval_eq_theta_translate k a b ▸ h

theorem EquivariantBasisChanges.left_common_of_level_four_rigidity (h : EquivariantBasisChanges Ω Ω' φ N) (hPos22 : CellAssignment Ω) (k' : ArithmeticThetaValues e Ω' c' E θ') :
    ∃ (y : RatCharSpace n) (u : RatCharSpace n') (d : ℂ), (2 * N) • y ∈ Torsion5.intLattice n ∧ 2 • u ∈ Torsion5.intLattice n' ∧
      ∀ a, thetaChar Ω (withTensor a) = d * e (∑ b : LayeredIndex n (2 * N),
        let x := (2 * N) • hpq2 b
        E (x.1 ⬝ᵥ x.2 + hyPolar x a + hyPolar y (a + x)) *
          ∏ i, E (hyPolar u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := exists_holomorphic_periodic_product h hPos22 k'.sg
  obtain ⟨β, hβ⟩ := exists_nonzero_half_translate k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => hpq2 β) fun i => LatticeResidues.nsmul_torsion_rep_mem two_ne_zero _
  have v : ∀ a, ∏ i, translateWitt 1 (withTensor (hpq2 β)) (thetaChar Ω') (T i (withTensor a)) =
      c' ^ Fintype.card ι * e (∏ i, algebraicThetaTranslate E θ' (hpq2 β) (φ i a)) := fun a => by
    simp only [t1, theta_translate_eq_algebraic k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, translateWitt 1 (withTensor (hpq2 β)) (thetaChar Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (withTensor a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using PiIExponential.projection_eq_smul_translate_theta hPos22 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (PiIExponential.sum_projections_eq_card_smul (m := 2 * N) (F := F)) (withTensor 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-hpq2 b, hpq2 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (LatticeResidues.nsmul_torsion_rep_mem N2 b), LatticeResidues.nsmul_torsion_rep_mem two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (withTensor (a - hpq2 b))
  rw [Pi.smul_apply, translateWitt, ← withTensor_ratTorsionRep2, ← withTensor_add, sub_add_cancel, sym_withTensor, smul_eq_mul, PiIExponential.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (PiIExponential.ex_ne_zero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : localShiftPoint (PiIExponential.up x) = withTensor ((2 * N) • hpq2 x) := by
    rw [withTensor_nsmul, withTensor_ratTorsionRep2, PiIExponential.torsionPoint_eq_inv_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((PiIExponential.up x).1 ⬝ᵥ (PiIExponential.up x).2 : ℤ) : ℂ) =
      (((2 * N) • hpq2 x).1 ⬝ᵥ ((2 * N) • hpq2 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • hpq2 x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [PiIExponential.up, dotProduct]
  simp only [Pi.smul_apply, PiIExponential.S, translateWitt, smul_eq_mul, e₁, e₂, ← withTensor_ratTorsionRep2, ← withTensor_add, sym_withTensor, v]
  generalize (2 * N) • hpq2 x = w, hpq2 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← PiIExponential.ex_add, ← PiIExponential.ex_add, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← PiIExponential.ex_add]
  congr 2
  simp only [hyPolar, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end Jacobian2
