/- Reading edition
Establishes polynomial composition bounds and a directional derivative formula, then
constructs bounded polynomial representatives of projective inverses that are nonzero at
prescribed cone points.
-/

import P.SpecialPoints.P.ProjectiveModelReductionCriteria
import P.SpecialPoints.P.ProjectiveModelDescentConstructibility
import P.SpecialPoints.P.ProjectiveConeZeroLoci
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.B.BoundedRootCountsForSpecializations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction.satisfiesChartEquations
open PureShimura2 MvPolynomial Closure3 PureShimuraBounds2.termModel PureShimuraBounds2.K Setup6
variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

theorem exists_bounded_polynomial_composition (b : ScaleAtLeast65536 N) (c : Fintype.card τ ≤ N) (c' : Fintype.card σ ≤ N) {P : σ → MvPolynomial τ ℂ} (p : ∀ i, productCoeff N (P i))
    {H : MvPolynomial σ ℂ} (h : productCoeff N H) : ∃ Q, productCoeff (A 1 N) Q ∧ ∀ x, eval x Q = eval (evalFamily4 P x) H := by
  obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := (everyAtom.right_base_of_compatible_forms ℂ _ _ N b ((Q.H.complex_dimension_pi_eq_card _).trans_le c) ((Q.H.complex_dimension_pi_eq_card _).trans_le c')).2.2.2.2.1 _ _ _ (FinitenessProof.ProjectiveModelDescent.weightedCopies_bounded p)
    (FinitenessProof.ProjectiveModelDescent.weightedCopies_bounded (a := fun _ : Unit => H) fun _ => h) ((), ())
  exact ⟨rename (Prod.fst : τ × Unit → τ) Q, AlgebraicHeight.boundedPoly_rename (fun _ _ e => Prod.ext e rfl) cartanForm_map_one, fun x =>
    (eval_rename (Prod.fst : τ × Unit → τ) x Q).trans (complement_mul_add x).symm⟩
theorem hInvol (p v : σ → ℂ) (g : MvPolynomial σ ℂ) : HasDerivAt (fun t : ℂ => eval (p + t • v) g) (∑ i, eval p (pderiv i g) * v i) 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add f g a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X f j a =>
    convert a.fun_mul (((hasDerivAt_id' (0 : ℂ)).mul_const (v j)).const_add (p j)) using 1
    · simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, zero_smul, add_zero, zero_mul,
      one_mul, Finset.sum_mul]
    rw [add_comm, Finset.sum_eq_single j (f := fun i => eval p f * eval p (pderiv i (X j)) * v i) (fun i _ n => by simp [pderiv_X_of_ne n.symm])
      (by simp), pderiv_X_self, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bounded_projective_inverse_polynomials : boundedProjectiveInversePolynomials := by
  rintro B ι κ _ _ Y Z Θ b hb c d hYData _ ⟨y₀, u₀, s₀, s0, rfl⟩
  classical
  have c' : Fintype.card (κ ⊕ ι) ≤ b := Fintype.card_sum.trans_le (by omega)
  have I := by
    have : levelPowerOperator (hFrame7 hb) (Fintype.card κ) 0 := ⟨le_add_self.trans c⟩
    have : levelPowerOperator (hFrame7 hb) (Fintype.card ι) 0 := ⟨le_self_add.trans c⟩
    have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 hb) d).comp
    exact ((everyAtom.defectIdeal Unit (κ ⊕ ι) (A 1 b) (fun p => ∃ z : ι → ℂ, scaledThetaPairs Y Θ Z (fun k => p.2 (.inl k), z) ∧ ∑ i, p.2 (.inr i) * z i = 0) () (hundred_le_lam hb)
      (Nat.zero_le _) (standardProductBasis c') (predicate_bound_ack_six hb)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  rw [A_comp_eq_add] at I
  generalize hT : {x : κ ⊕ ι → ℂ | _} = T at I
  have hSumElimMemT : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → ∀ w : ι → ℂ, ∑ i, w i * Z y i = 0 → Sum.elim (s • Θ y) w ∈ T := fun y u s z w e =>
    hT.le ⟨Z y, ⟨y, u, s, 1, z, one_ne_zero, Prod.ext rfl (one_smul _ _).symm⟩, e⟩
  obtain ⟨-, t, e, P, p1, p2, hPSpec⟩ := hYData y₀ u₀
  have m₀ := hSumElimMemT y₀ u₀ s₀ s0 0 (by simp)
  obtain ⟨g, ⟨g1, g2⟩, hEvalPderivNeZero⟩ : ∃ g ∈ {f ∈ vanishingIdeal ℂ T | productCoeff (A (9 + 1) b) f}, eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) g) ≠ 0 := by
    by_contra! k
    have f : rename .inl (P t) * ∑ i, rename .inl (P i) * X (.inr i) ∈ vanishingIdeal ℂ T := by
      rw [← hT]
      rintro x ⟨_, ⟨y, u, s, s', -, s1, q⟩, w⟩
      obtain ⟨cartanForm_map_one, rfl⟩ := Prod.mk.inj q
      have r : ∀ i, eval x (rename .inl (P i)) = s ^ e * eval (Θ y) (P i) := fun i =>
        (eval_rename _ _ _).trans ((congrArg (eval · _) cartanForm_map_one).trans (MixedShimura2.toFiltration_smul2 (p1 i) s _))
      change eval x _ = 0
      simp only [map_mul, map_sum, r, eval_X]
      by_cases z : eval (Θ y) (P t) = 0
      · rw [z, mul_zero, zero_mul]
      refine mul_eq_zero_of_right _ (mul_left_cancel₀ (mul_ne_zero s1 ((hPSpec y u).2 z)) ?_)
      rw [mul_zero, Finset.mul_sum, ← mul_zero (s ^ e * eval (Θ y) (P t)), ← w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul]; linear_combination -(s' * s ^ e * x (.inr i)) * (hPSpec y u).1 i
    rw [I] at f
    have := (Submodule.span_induction (p := fun f _ => eval (Sum.elim (s₀ • Θ y₀) 0) f = 0 ∧
      eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) f) = 0) (fun f m => ⟨m.1 _ m₀, k f m⟩) (by simp)
      (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) f).2
    have r : eval (Sum.elim (s₀ • Θ y₀) (0 : ι → ℂ)) (rename .inl (P t)) ≠ 0 :=
      ((eval_rename Sum.inl (Sum.elim (s₀ • Θ y₀) 0) _).trans (MixedShimura2.toFiltration_smul2 (p1 t) s₀ _)).trans_ne (mul_ne_zero (pow_ne_zero _ s0) p2)
    simp [Pi.single_apply, apply_ite, r] at this
  have hRadiusAtEleven := hundred_le_lam (j := 11) hb
  choose Q cartanForm_map_one complement_mul_add using fun i => exists_bounded_polynomial_composition hRadiusAtEleven (standardProductBasis (le_add_self.trans c)) (standardProductBasis c') (P := Sum.elim X 0) (H := pderiv (.inr i) g)
    (Sum.rec (AlgebraicHeight.poly_bound_X (constantLift hb (by decide))) fun _ => ⟨Nat.zero_le _, fun _ => AlgebraicHeight.bounded_zero3 (constantLift hb (by decide))⟩)
    (polynomial_bound_mono2 (FieldClosureComparison.bounded_derivative_coeff g2 (constantLift hb (by decide)) _) ((AlgebraicHeight.iterate_le_A_one_of_large (hundred_le_lam hb)).trans A_comp_eq_add.le))
  have hQEqEvalPderiv : ∀ x i, evalFamily4 Q x i = eval (Sum.elim x 0) (pderiv (.inr i) g) := fun x i =>
    (complement_mul_add i x).trans (congrArg (eval · _) (funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
  refine ⟨Q, fun i => polynomial_bound_mono2 (cartanForm_map_one i) (A_comp_eq_add.le.trans (ack_iterate_mono_index (by decide))), fun z => hEvalPderivNeZero ((hQEqEvalPderiv _ t).symm.trans (congrFun z t)), fun y u s z => ?_⟩
  obtain ⟨-, t', _, _, -, o, o'⟩ := hYData y u
  have n := (o' y u).2 o
  refine ⟨evalFamily4 Q (s • Θ y) t' / Z y t', funext fun i => ?_⟩
  have := (hInvol (Sum.elim (s • Θ y) 0) (Sum.elim 0 (Pi.single i (Z y t') - Pi.single t' (Z y i))) g).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun a => Eq.trans
      (congrArg (eval · g) (funext (Sum.rec (fun _ => by simp) fun _ => by simp)))
      (g1 _ (hSumElimMemT y u s z (a • (Pi.single i (Z y t') - Pi.single t' (Z y i))) (by simp [mul_sub, sub_mul, Pi.single_apply]; ring)))))
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hQEqEvalPderiv, hQEqEvalPderiv]
  simpa [mul_sub, Pi.single_apply, sub_eq_zero] using this
end PureShimuraBounds2.ProjectiveModelReduction.satisfiesChartEquations
