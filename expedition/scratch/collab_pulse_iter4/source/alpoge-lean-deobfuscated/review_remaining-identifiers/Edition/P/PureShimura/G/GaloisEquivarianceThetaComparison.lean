/- Reading edition
Proves automorphism equivariance for homogeneous polynomial evaluations and paired
automorphic sections, then combines multiplier bound shifts with uniform lifting to
establish a theta comparison theorem.
-/

import P.PureShimura.A.ApproxClosureCongruenceLemmas
import P.PureShimura.E.EquivariantPullbackAndIntegralBounds
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex PureShimura2.Z.logT
open MvPolynomial hiding funext
open W (IntegralBoundedRelation IsBoundedAlgebraic HasBoundedRepresentative Le)
open W.BoundedIntegralClosure (bounded_integrality_closure)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix)
open Siegel2.F (AlgNumbers)
variable {D : Datum2} {κ : Type} {M k w : ℕ} {f : Vec2 D.n ℝ → ℂ}

theorem const_mul_automorphic (h : D.IsAutomorphicForm M k f) (c : ℂ) : D.IsAutomorphicForm M k fun x => c * f x :=
  ⟨(relMatrix D).smul_mem h.1 c, fun γ g x q => (congrArg (c * ·) (h.2 γ g x q)).trans (mul_left_comm _ _ _)⟩
def pairPowerProduct (k : ℕ) (z : κ → ℂ) (I : κ × κ) : ℂ := z I.1 * z I.2 ^ k
theorem shear_smul_conj (b : ℂ) (σ : ℂ ≃+* ℂ) (z : κ → ℂ) (I : κ × κ) : pairPowerProduct k (b • σ ∘ z) I = b ^ (k + 1) * σ (pairPowerProduct k z I) := by
  simp only [pairPowerProduct, Pi.smul_apply, smul_eq_mul, Function.comp, map_mul, map_pow]; ring
theorem eval_smul_aut_of_isHomogeneous [Fintype κ] (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (c : ∀ μ, σ (P.coeff μ) = P.coeff μ)
    (a : ℂ) (u : κ → ℂ) : eval (a • fun i => σ (u i)) P = a ^ k * σ (eval u P) := by
  rw [isHomogeneous_eval_smul h, LinearGroup.FunctionalRelations.ringEquiv_eval, show map (σ : ℂ →+* ℂ) P = P from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans (c μ)]
theorem exists_aut_conjugate_point_scaling (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (C : D.ThetaFamilyData) (wt : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) (k + 1)) {z : Vec2 D.n ℝ → κ → ℂ}
    (coordForm : ∀ i, D.IsAutomorphicForm 3 w (z · i)) (nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0) (modular_form_division_statement : ∀ k f g φ, D.IsAutomorphicForm 3 k f → D.IsAutomorphicForm 3 k g → D.IsHolomorphicAtIdentity φ →
      (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨ ∀ y ∈ D.X, φ y = φ D.y₀) {e : ℕ}
    {P : κ → MvPolynomial (Fin (C.r 3)) ℂ} (hP : ∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ))
    (P0 : ∃ y ∈ D.X, ∃ i, eval (C.θ 3 y) (P i) ≠ 0) (par : ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (C.θ 3 y) (P i)) = s • z y)
    {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (hs : ∀ i, s * C.θ 3 y i ∈ AlgNumbers) {i₀ : κ} (n : s ^ w * pairPowerProduct k (z y) (i₀, i₀) = 1)
    {σ : ℂ ≃+* ℂ} (hσ : ∀ a ∈ AlgNumbers, σ a = a) : ∀ x ∈ D.X, ∃ x' ∈ D.X, ∃ a : ℂ, a ≠ 0 ∧ C.θ 3 x' = a • σ ∘ C.θ 3 x ∧
      ∀ I, pairPowerProduct k (z x') I = a ^ w * σ (pairPowerProduct k (z x) I) := by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have hSigmaProp := hσ _ (rootOfUnity_mem_algebraic C three_pos dvd_rfl)
  have ex := C.ex 3 σ three_pos dvd_rfl hSigmaProp
  have hAllIProp : ∀ I, D.IsAutomorphicForm 3 ((k + 1) * w) fun x => pairPowerProduct k (z x) I := fun I => by
    rw [add_one_mul, add_comm, mul_comm]; exact homogeneous_mul (coordForm _) (homogeneous_pow3 (coordForm _) k)
  obtain ⟨G, hGAllI, g1⟩ : ∃ G : κ × κ → Vec2 D.n ℝ → ℂ, (∀ I, D.IsAutomorphicForm 3 ((k + 1) * w) (G I)) ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      C.θ 3 x' = a • σ ∘ C.θ 3 x → ∀ I, G I x' = a ^ w * σ (pairPowerProduct k (z x) I) := by
    choose Q cartanForm_map_one complement_mul_add using fun I => (wt.2 _ _).1 (hAllIProp I)
    choose Q' hQMem17 fourCoordinateTensor using fun I => right_base_of_compatible_forms 1 σ (cartanForm_map_one I)
    exact ⟨fun I x => eval (C.θ 3 x) (Q' I), fun I => (wt.2 _ _).2 ⟨_, hQMem17 I, fun _ _ => rfl⟩, fun x q x' a b I =>
      (fourCoordinateTensor I (C.θ 3 x) (C.θ 3 x') a ((one_mulVec _).trans b)).trans (by rw [complement_mul_add I x q])⟩
  have cr : ∀ I J, ∀ x ∈ D.X, G I x * pairPowerProduct k (z x) J - G J x * pairPowerProduct k (z x) I = 0 := fun I J => by
    obtain ⟨y, hy, i, n⟩ := P0
    refine (heightSubmodule.P.eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity (fun x => eval (C.θ 3 x) (P i)) ((wt.2 _ _).2 ⟨_, (hP i).1, fun _ _ => rfl⟩).1
      (fun x => G I x * pairPowerProduct k (z x) J - G J x * pairPowerProduct k (z x) I) ((relMatrix D).sub_mem (homogeneous_mul (hGAllI I) (hAllIProp J)).1 (homogeneous_mul (hGAllI J) (hAllIProp I)).1)
      fun x' q => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)).resolve_left fun h => n (h y hy)
    obtain ⟨x, u, m, b⟩ := heightSubmodule.P.eq_of_comp_equiv_symm_eq C three_pos dvd_rfl hSigmaProp x' q
    obtain ⟨hx, -, a, -, hExProp⟩ := ex.2 x x' u m b
    obtain ⟨t, ht⟩ := par x hx
    obtain ⟨t', ht'⟩ := par x' q
    replace ht : ∀ j, eval (C.θ 3 x) (P j) = t * z x j := congrFun ht
    replace ht' : ∀ j, eval (C.θ 3 x') (P j) = t' * z x' j := congrFun ht'
    have t0 := left_ne_zero_of_mul ((ht' i).symm.trans_ne n)
    have : z x' = (t'⁻¹ * (a ^ e * σ t)) • σ ∘ z x := funext fun j => by
      have := ht' j
      rw [hExProp, eval_smul_aut_of_isHomogeneous σ (hP j).1 fun μ => hσ _ (heightSubmodule.P.mem_algebraicNumbers_iff3.2 ((hP j).2 μ)), ht, map_mul, ← mul_assoc] at this
      exact ((eq_inv_mul_iff_mul_eq₀ t0).2 this.symm).trans (mul_assoc _ _ _).symm
    rw [g1 x hx x' a hExProp, g1 x hx x' a hExProp, this, shear_smul_conj, shear_smul_conj]
    ring
  haveI : Nonempty κ := ⟨i₀⟩
  choose! j hj using nz
  have m0 : ∀ x ∈ D.X, pairPowerProduct k (z x) (j x, j x) ≠ 0 := fun x q => mul_ne_zero (hj x q) (pow_ne_zero _ (hj x q))
  have g2 : ∀ x ∈ D.X, ∀ I, G (j x, j x) x / pairPowerProduct k (z x) (j x, j x) * pairPowerProduct k (z x) I = G I x :=
    fun x q I => by rw [div_mul_eq_mul_div, sub_eq_zero.1 (cr _ I x q), mul_div_cancel_right₀ _ (m0 x q)]
  have hRightNeZero := right_ne_zero_of_mul_eq_one n
  have hDiagQuotProp := (modular_form_division_statement _ _ _ (fun x => G (j x, j x) x / pairPowerProduct k (z x) (j x, j x)) (hGAllI (i₀, i₀)) (hAllIProp (i₀, i₀)) (isHolomorphic_of_mul_eq c (fun I => (hGAllI I).1.1) (fun I => (hAllIProp I).1.1)
    (fun x q => ⟨_, m0 x q⟩) g2) fun x q => (g2 x q _).symm).resolve_left fun h => hRightNeZero (h y hy)
  have hDiagEq := (g2 y hy (i₀, i₀)).trans (g1 y hy y (s⁻¹ * σ s) (funext fun i => ((eq_inv_mul_iff_mul_eq₀ s0).2
    ((hσ _ (hs i)).symm.trans (map_mul σ _ _))).trans (mul_assoc _ _ _).symm) _)
  rw [mul_pow, mul_assoc, ← map_pow, ← map_mul, n, map_one, mul_one, inv_pow, ← eq_inv_of_mul_eq_one_right n,
    mul_eq_right₀ hRightNeZero] at hDiagEq
  intro x hx
  obtain ⟨x', u, m, b⟩ := ex.1 x hx
  obtain ⟨-, q, a, a0, e⟩ := ex.2 x x' u m b
  exact ⟨x', q, a, a0, e, fun I => by rw [← g1 x hx x' a e, ← g2 x' q I, (hDiagQuotProp x' q).trans ((hDiagQuotProp y hy).symm.trans hDiagEq), one_mul]⟩
theorem scale_multiplier_add_bound {A : Type} [Fintype κ] {X : Set A} {B B' : ℝ} {d : ℕ} {a : A → ℂ} {b : A → κ → ℂ}
    (h : IntegralBoundedRelation X B k (fun x => d * a x) b) (e : ℕ) (l : B + e ≤ B') : IntegralBoundedRelation X B' k (fun x => (d * e : ℕ) * a x) b :=
  mono37 ((bounded_integrality_closure _ _ κ _ _ e _ 1 _ _ 0 one_pos h).2.2.2.1 e ⟨isIntegral_natCast e, fun σ => by
    rw [map_natCast, norm_natCast]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)⟩) l
      fun _ _ => by push_cast; ring
theorem exists_uniform_params {ι : Type} [Fintype ι] {p : ι → ℕ → ℝ → Prop} (m : ∀ i d B, p i d B → ∀ (e : ℕ) B', B + e ≤ B' → p i (d * e) B')
    (h : ∀ i, ∃ d B, 0 < d ∧ p i d B) : ∃ d B, 0 < d ∧ ∀ i, p i d B := by
  choose d B d0 h using h
  choose e he using fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range fun i => B i + e i
  exact ⟨_, A, Finset.prod_pos fun i _ => d0 i, fun i => he i ▸ m i _ _ (h i) _ _ (hA ⟨i, rfl⟩)⟩

theorem seq2 (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (iq : GaloisStableDenominatorBound) : thetaComparisonOfDegreeBounds := by
  rintro D C r w z Δ ⟨y, hy, η, -, s, s0, hs⟩ em ⟨hInitProp, -, e, P, hP, P0, par⟩
  obtain ⟨k, wt⟩ := (first_index_card_le_two_pow_T C).full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0 := fun x q => (em.exists_uniform_bound8 x q).elim fun a h =>
    Function.ne_iff.1 fun e => h.1 ((congrArg _ e).trans (dotProduct_zero a))
  obtain ⟨i₀, n⟩ := nz y hy
  have n := mul_ne_zero (pow_ne_zero w s0) (mul_ne_zero n (pow_ne_zero k n))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w * pairPowerProduct k (z y) (i₀, i₀))⁻¹ wt.1
  have hPowNeZero := ne_zero_pow k.succ_ne_zero (hρ.trans_ne (inv_ne_zero n))
  have coordForm := fun i => const_mul_automorphic (em.coordForm i) ρ
  replace nz := fun x q => (nz x q).imp fun i => mul_ne_zero hPowNeZero
  have key := @exists_aut_conjugate_point_scaling D _ k w height_bound_of_offdiag overflow_le_bucket_capacity C wt (fun x => ρ • z x) coordForm nz em.modular_form_division_statement e P hP P0 (fun x q => (par x q).elim fun t h =>
    ⟨t / ρ, by rw [smul_smul, div_mul_cancel₀ _ hPowNeZero, h]⟩) y hy s s0 (fun i => heightSubmodule.P.mem_algebraicNumbers_iff3.2 (hs i).1.tower_top.isAlgebraic) i₀ (by
      rw [show pairPowerProduct k (ρ • z y) _ = _ from shear_smul_conj ρ (.refl ℂ) _ _, hρ, mul_left_comm]; exact inv_mul_cancel₀ n)
  have it : ∀ i, W.Int D.X Set.univ (k + 1) (fun x => C.θ 3 x i ^ w) fun x => ρ • z x := fun i =>
    (em.int 3 (k + 1) _ three_pos (const_mul_automorphic (heightSubmodule.P.automorphic_pow (heightSubmodule.P.automorphic_of_tuple_coord wt i) w) (ρ ^ (k + 1))⁻¹)).imp fun _ q => ⟨q.1, q.2.1, fun x m => by
      have := (W.liftData7.hScale9 (RingHom.id ℂ) (fun n => (q.2.1 n).1) ρ _ _).trans (mul_eq_zero_of_right _ (q.2.2 x m))
      rwa [mul_inv_cancel_left₀ (pow_ne_zero _ hPowNeZero)] at this⟩
  change ∀ i, D.IsAutomorphicForm 3 w fun x => (ρ • z x) i at coordForm
  change ∀ x ∈ D.X, ∃ i, (ρ • z x) i ≠ 0 at nz
  obtain ⟨d, B, d0, h⟩ := exists_uniform_params (p := Sum.elim (fun i d B => IntegralBoundedRelation D.X B w (fun x => d * (ρ • z x) i ^ (k + 1)) (C.θ 3))
    fun i d B => IntegralBoundedRelation D.X B (k + 1) (fun x => d * C.θ 3 x i ^ w) fun x => ρ • z x)
    (by rintro (i | i) d B h e B' l <;> exact scale_multiplier_add_bound h e l) (by
      rintro (i | i)
      · obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := (wt.2 _ _).1 (heightSubmodule.P.automorphic_pow (coordForm i) (k + 1))
        refine iq _ _ _ _ _ _ ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
          fun x q => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_eq_zero.2 (complement_mul_add x q)⟩ fun σ c x q => ?_
        · rw [Polynomial.natDegree_X_sub_C]
          rcases m with _ | _ | m
          exacts [by simpa using cartanForm_map_one.neg, by simpa using isHomogeneous_one _ _, by
            simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]
        · obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
          exact ⟨x', q', a⁻¹, by rw [e1, inv_smul_smul₀ a0], by
            rw [pow_succ', pow_succ', inv_pow]; exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ a0)).2 (e2 (i, i)).symm⟩
      refine iq _ _ _ _ _ _ (it i) fun σ c x q => ?_
      obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
      obtain ⟨j, n⟩ := nz x' q'
      generalize ρ • z x = u at e2 ⊢
      refine ⟨x', q', σ (u j) / (ρ • z x') j, ?_⟩
      generalize ρ • z x' = u' at e2 n ⊢
      simp only [pairPowerProduct, map_mul, map_pow] at e2
      have n' := (e2 (j, j)).symm.trans_ne (mul_ne_zero n (pow_ne_zero k n))
      refine ⟨funext fun l => ?_, ?_⟩
      · show σ (u l) = _ * u' l
        rw [div_mul_eq_mul_div, eq_div_iff n]
        exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (u l) * e2 (j, j) - σ (u j) * e2 (l, j))
      · rw [e1, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ n), pow_succ' (u' j), e2 (j, j), map_pow]
        show _ = _ * (a * σ (C.θ 3 x i)) ^ w
        ring)
  exact ⟨ρ, d, k + 1, B, hPowNeZero, d0, wt.1, fun i => h (.inl i), fun i => h (.inr i)⟩

end PureShimura2.AlgebraicIdempotentExists.Q
