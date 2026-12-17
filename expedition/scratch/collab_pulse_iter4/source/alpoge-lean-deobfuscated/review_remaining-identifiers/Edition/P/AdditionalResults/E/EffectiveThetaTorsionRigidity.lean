/- Reading edition
Combines theta cone estimates and torsion vanishing criteria to obtain a computable
divisibility condition ensuring a compatible symplectic transformation congruent to the
identity.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.P.ProjectiveCoversAndDensityDefs
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.C.ComplexUniformizationAndTorsionStatements
import P.AdditionalResults.A.AnalyticThetaLiftsAndLinearization
import P.AdditionalResults.E.EffectiveHomogeneousConeRelations

namespace Model4.H

open NumberField AbelianVarietyArithmetic Hypotheses Matrix Complex
open Transcendence.K (V LayeredIndex CellAssignment thetaChar translateWitt point2 localShiftPoint sym remaining_condition Cone scaledTranslatedThetaChar ex IsHolomorphicAtIdentity)
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' u : Matrix ν ν ℂ} {T : V ν →ₗ[ℝ] V ν} {N : ℕ}

theorem even_form_eq_zero_of_torsion (s : CellAssignment Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : IsHolomorphicAtIdentity Ω (2 * k : ℕ) F) (h₃ : ∀ l, translateWitt (2 * k : ℕ) (localShiftPoint l) F = F)
    (h₄ : ∀ a, IsTorsionOfOrder m a → F a = 0) : F = 0 :=
  eq_zero_of_vanish_on_torsion s h₀ h₁ h₂ h₃ h₄

theorem theta_level_two_cone_and_bounds (s : CellAssignment Ω) : Cone Set.univ (Transcendence.K.thetaLevel 2 Ω) ∧
    Torsion5.IsLocallyOpenModuloScalars Set.univ (fun _ : Unit => Transcendence.K.thetaLevel 2 Ω) ∧ HasPolynomialDimensionBound Set.univ (Transcendence.K.thetaLevel 2 Ω) 4 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, analyticOnNhd_theta_level_two s, fun u _ => theta_level_two_ne_zero s u, (exists_compact_period_cover s).imp fun K k =>
    ⟨k.1, Set.subset_univ _, fun u _ => (k.2 u).imp fun x m => ⟨m.1, (exists_smul_theta_eq_iff s).2 m.2⟩⟩,
    fun u _ t c => s.eq_zero_of_fderiv_levelTwo_proportional⟩, fun u _ u' _ h N hN => ?_, fun k r P a b => ?_⟩
  · obtain ⟨l, rfl⟩ := (exists_smul_theta_eq_iff s).1 (h ())
    filter_upwards [(continuous_sub_right (remaining_condition Ω (localShiftPoint l))).continuousAt.preimage_mem_nhds
      (by rwa [add_sub_cancel_right])] with w m
    exact ⟨_, m, fun _ => (exists_smul_theta_eq_iff s).2 ⟨l, (sub_add_cancel _ _).symm⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.thetaTorsion_ne_zero even_two two_ne_zero 0)
  obtain ⟨Q, hQ⟩ := s.exists_differential_equiv_rat
  have f := fun a' => homogeneous_eval_theta_form s ((a a').mul (MvPolynomial.isHomogeneous_X ℂ i))
  have := s.ring_krull_dim_le_of_trdeg_le (k := 2 * (2 * (k + 1))) (by omega) (fun a => (f a).1) (fun a l => by
    rw [(f a).2, Even.neg_one_zpow (by push_cast; exact (even_two_mul _).mul_right _), one_smul])
    (Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 b g ?_)
  · simpa [← mul_assoc] using this
  have m : (∑ a, MvPolynomial.C (g a) * P a).IsHomogeneous k :=
    .sum _ _ _ fun j _ => (a j).C_mul _
  have z := not_not.1 fun n => IsHolomorphicAtIdentity.mul_ne_zero2 s (homogeneous_eval_theta_form s m).1
    (homogeneous_eval_theta_form s (MvPolynomial.isHomogeneous_X ℂ i)).1 n (fun z => hi (by simpa using congrFun z 0))
    (funext fun y => by simpa [Finset.sum_mul, mul_assoc] using congrFun e y)
  funext ⟨u, _⟩
  obtain ⟨y, rfl⟩ := Q.surjective u
  obtain ⟨c, -, p⟩ := theta_level_two_eq_smul_coords s y
  have := CellAssignment.eval_smul_of_isHomogeneous2 m c (scaledTranslatedThetaChar 2 Ω y)
  rw [congrFun z y, ← p, ← hQ] at this
  simpa using this

theorem exists_symplectic_theta_lift (s : CellAssignment Ω) (s' : CellAssignment Ω') (h : ∀ a, ∃ (a' : V ν) (x : ℂ), scaledTranslatedThetaChar 2 Ω a = x • scaledTranslatedThetaChar 2 Ω' a')
    (h₀ : ∃ x : ℂ, scaledTranslatedThetaChar 2 Ω 0 = x • scaledTranslatedThetaChar 2 Ω' 0) :
    ∃ T u, IsSymplecticLevelMap 1 T Ω Ω' u ∧ ∀ a, ∃ x : ℂ, scaledTranslatedThetaChar 2 Ω a = x • scaledTranslatedThetaChar 2 Ω' (T a) := by
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨P', hP'⟩ := s'.exists_differential_equiv_rat
  have v : ∀ a a', (∃ x : ℂ, scaledTranslatedThetaChar 2 Ω a = x • scaledTranslatedThetaChar 2 Ω' a') ↔
      ∃ x : ℂ, Transcendence.K.thetaLevel 2 Ω (P a) = x • Transcendence.K.thetaLevel 2 Ω' (P' a') := fun a a' => by
    obtain ⟨c, p, q⟩ := theta_level_two_eq_smul_coords s a
    obtain ⟨c', p', q'⟩ := theta_level_two_eq_smul_coords s' a'
    rw [hP, hP', q, q']
    exact ⟨fun ⟨x, e⟩ => ⟨c * x * c'⁻¹, by rw [e, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩,
      fun ⟨x, e⟩ => ⟨c⁻¹ * (x * c'), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p]⟩⟩
  obtain ⟨u, hu⟩ := exists_linear_theta_lift s s' (fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    exact (h a).elim fun a' e => ⟨_, (v a a').1 e⟩) (by simpa using (v 0 0).1 h₀)
  let T : V ν →ₗ[ℝ] V ν := P'.symm.toLinearMap ∘ₗ u.toLinearMap.restrictScalars ℝ ∘ₗ P.toLinearMap
  have t : ∀ a, P' (T a) = u (P a) := fun a => P'.apply_symm_apply _
  have k : ∀ a, ∃ x : ℂ, scaledTranslatedThetaChar 2 Ω a = x • scaledTranslatedThetaChar 2 Ω' (T a) := fun a => (v _ _).2 (t a ▸ hu _)
  have n := s.thetaTorsion_ne_zero even_two two_ne_zero
  have n' := s'.thetaTorsion_ne_zero even_two two_ne_zero
  choose x hx using id k
  have x0 : ∀ a, x a ≠ 0 := fun a z => n a (by rw [hx, z, zero_smul])
  have i : ∀ l, ∃ l', T (localShiftPoint l) = localShiftPoint l' := fun l => by
    have := s.thetaTorsion_add_lattice even_two 0 l
    rw [zero_add, hx, hx 0, map_zero, smul_smul, ← eq_inv_smul_iff₀ (x0 _), smul_smul] at this
    simpa using s'.exists_lattice_of_levelTwo_proportional this
  have hContSection : ∀ {W : Matrix ν ν ℂ}, CellAssignment W → ∀ b, Continuous (scaledTranslatedThetaChar 2 W · b) := fun w b =>
    (w.holomorphic.translateWitt w _).continuous2.comp (continuous_const_smul _)
  have c : Continuous x := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (n' (T a))
    have c' := ((hContSection s' j).comp T.continuous_of_finiteDimensional).continuousAt (x := a)
    refine ((hContSection s j).continuousAt.div c' hj).congr ((c'.eventually_ne hj).mono fun y e => ?_)
    exact (div_eq_iff e).2 (congrFun (hx y) j)
  let β : V ν →ₗ[ℝ] V ν →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => sym a b - sym (T a) (T b))
    (fun _ _ _ => by simp only [map_add, Transcendence.K.PiIExponential.sym_add_left]; ring)
    (fun _ _ _ => by simp only [map_smul, Transcendence.K.PiIExponential.sym_smul_left, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, Transcendence.K.PiIExponential.sym_add_right]; ring)
    (fun _ _ _ => by simp only [map_smul, Transcendence.K.PiIExponential.sym_smul_right, smul_eq_mul]; ring)
  have q : ∀ l a, x (a + localShiftPoint l) = exp (Real.pi * I * 4 * β a (localShiftPoint l)) * x a := fun l a => by
    obtain ⟨l', e⟩ := i l
    have := s.thetaTorsion_add_lattice even_two a l
    rw [hx, hx a, map_add, e, s'.thetaTorsion_add_lattice even_two, smul_smul, smul_smul, ← e] at this
    rw [eq_div_of_mul_eq (Transcendence.K.PiIExponential.ex_ne_zero _) (smul_left_injective ℂ (n' _) this), mul_div_right_comm,
      ex, ex, ← exp_sub]
    congr 2
    simp only [β, LinearMap.mk₂_apply]
    push_cast
    ring
  have z : ∀ l l', β (localShiftPoint l) (localShiftPoint l') = 0 := fun l l' => by
    have := symmetric_of_exp_translation_laws c x0 (β := fun a b => Real.pi * I * 4 * β a b) (fun l => continuous_const.mul
      (continuous_ofReal.comp (β.flip l).continuous_of_finiteDimensional))
      (fun a b l => by simp [mul_add]) (q l) (q l')
    have := ofReal_injective (mul_left_cancel₀ (by simp) this)
    simp only [β, LinearMap.mk₂_apply] at this ⊢
    rw [Transcendence.K.PiIExponential.sym_antisymm (localShiftPoint l'), Transcendence.K.PiIExponential.sym_antisymm (T (localShiftPoint l'))] at this
    linarith
  refine ⟨T, LinearMap.toMatrix' u.toLinearMap, ⟨one_ne_zero, fun a b => ?_, fun a => ?_, fun l => ?_⟩, k⟩
  · exact (sub_eq_zero.1 (LinearMap.congr_fun (Transcendence.K.linearMap_eq_zero_of_lattice (N := β.flip b) fun l =>
      LinearMap.congr_fun (Transcendence.K.linearMap_eq_zero_of_lattice (z l)) b) a)).symm
  · rw [← hP', t, hP, LinearMap.toMatrix'_mulVec]
    rfl
  · simpa using i l

theorem exists_torsion_rigidity_bound : ∃ Φ, IsComputableIncreasingBound Φ ∧ ∀ (n m : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν]
    (Ω Ω' : Matrix ν ν ℂ), Fintype.card ν ≤ n → m ≠ 0 → Φ n ∣ m → CellAssignment Ω → CellAssignment Ω' →
    (∀ b : LayeredIndex ν m, ∃ x : ℂ, scaledTranslatedThetaChar 2 Ω (point2 b) = x • scaledTranslatedThetaChar 2 Ω' (point2 b)) →
      ∃ T u, IsSymplecticLevelMap 1 T Ω Ω' u ∧ One m T := by
  obtain ⟨Φ, ⟨c₁, c₂, c₃⟩, h⟩ := power2
  refine ⟨fun n => 2 * (2 * Φ (n + 4)), ⟨Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (c₁.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)))),
    fun a b k => by have := c₂ (Nat.add_le_add_right k 4); beta_reduce; omega,
    fun n => by have := c₃ (n + 4); beta_reduce; omega⟩, fun n m ν _ _ Ω Ω' g m0 d s s' k => ?_⟩
  have := NeZero.mk m0
  have n₀ := s.thetaTorsion_ne_zero even_two two_ne_zero
  have k' : ∀ a, IsTorsionOfOrder m a → ∃ x : ℂ, scaledTranslatedThetaChar 2 Ω a = x • scaledTranslatedThetaChar 2 Ω' a := fun a ⟨_, l, e⟩ => by
    obtain ⟨r, hr⟩ := Transcendence.K.PiIExponential.reduce2 (m := m) l
    obtain ⟨l', e'⟩ := hr 0
    rw [show Transcendence.K.PiIExponential.up (0 : LayeredIndex ν m) = 0 from rfl, zero_add, zero_add] at e'
    obtain rfl : a = point2 r + localShiftPoint l' := by
      rw [Transcendence.K.PiIExponential.torsionPoint_eq_inv_smul, ← inv_smul_smul₀ (NeZero.ne (m : ℝ)) a, e, e', Transcendence.K.PiIExponential.latticePoint_add,
        Transcendence.K.PiIExponential.latticePoint_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _)]
    obtain ⟨x, hx⟩ := k r
    exact ⟨x, by rw [s.thetaTorsion_add_lattice even_two, s'.thetaTorsion_add_lattice even_two, hx, smul_comm]⟩
  obtain ⟨P', hP'⟩ := s'.exists_differential_equiv_rat
  obtain ⟨T, u, r, t⟩ := exists_symplectic_theta_lift s s' (fun a => by
    by_contra! no
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (n₀ a)
    obtain ⟨Q, q₁, q₂, q₃⟩ := h (n + 4) _ _ _ _ (Set.range fun p : LayeredIndex ν 2 × LayeredIndex ν 2 =>
      MvPolynomial.C (scaledTranslatedThetaChar 2 Ω a p.1) * .X p.2 - .C (scaledTranslatedThetaChar 2 Ω a p.2) * .X p.1) (by simp; omega)
      (theta_level_two_cone_and_bounds s').1 (fun k r P a b => ((theta_level_two_cone_and_bounds s').2.2 k r P a b).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨1, by omega, (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ _)⟩) (fun z _ => by
        by_contra! w
        obtain ⟨y, rfl⟩ := P'.surjective z
        obtain ⟨x, e⟩ := (exists_smul_iff_cross_mul (x := scaledTranslatedThetaChar 2 Ω a) (theta_level_two_ne_zero s' (P' y))).2 fun i j => by
          simpa [sub_eq_zero] using w _ ⟨(i, j), rfl⟩
        obtain ⟨c, -, e'⟩ := theta_level_two_eq_smul_coords s' y
        exact no y _ (by rw [e, hP', e', smul_smul])) i
    have m := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (Φ (n + 4))).sub q₂
    have := congrFun (even_form_eq_zero_of_torsion s m0 d (homogeneous_eval_theta_form s m).1 (homogeneous_eval_theta_form s m).2 fun b o => by
      obtain ⟨x, e⟩ := k' b o
      rw [e, s'.shifted_eq_exp_smul, smul_smul, CellAssignment.eval_smul_of_isHomogeneous2 m, map_sub, ← q₃ _ trivial]
      simp) a
    rw [map_sub, (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (scaledTranslatedThetaChar 2 Ω a)))).2 (by
      rintro _ ⟨p, rfl⟩
      simp [mul_comm]) q₁] at this
    exact pow_ne_zero _ hi (by simpa using this)) (k' 0 ⟨m0, 0, by simp [Transcendence.K.PiIExponential.latticePoint_zero]⟩)
  refine ⟨T, u, r, fun l => ?_⟩
  obtain ⟨x, p⟩ := t ((m : ℝ)⁻¹ • localShiftPoint l)
  obtain ⟨y, q⟩ := k' ((m : ℝ)⁻¹ • localShiftPoint l) ⟨m0, l, smul_inv_smul₀ (NeZero.ne _) _⟩
  have x0 : x ≠ 0 := fun z => n₀ _ (by rw [p, z, zero_smul])
  refine (s'.exists_lattice_of_levelTwo_proportional (c := x⁻¹ * y) (by rw [mul_smul, ← q, p, inv_smul_smul₀ x0])).imp fun l' e => ?_
  rw [map_smul, inv_smul_eq_iff₀ (NeZero.ne _), smul_add, smul_inv_smul₀ (NeZero.ne _)] at e
  exact e

end Model4.H
