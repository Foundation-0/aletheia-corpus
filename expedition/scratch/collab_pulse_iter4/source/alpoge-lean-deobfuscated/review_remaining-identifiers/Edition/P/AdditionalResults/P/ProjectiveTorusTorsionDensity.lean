/- Reading edition
Establishes density of torsion representatives, projective image criteria, and
simultaneous polynomial nonvanishing at a scaled torsion representative for a holomorphic
torus parametrization.
-/

import P.AdditionalResults.A.AnalyticProjectiveDependence
import P.AdditionalResults.M.MultihomogeneousPolynomialEval
import P.AdditionalResults.P.ProjectiveTorusParametrizationAxioms
import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives

namespace ThetaArithmetic.T

open CategoryTheory Matrix MvPolynomial AbelianVarietyArithmetic Transcendence.K Torsion5
variable {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype ι] {e : k →+* ℂ} {Λ : AddSubgroup E} {X : E → ι → ℂ}
set_option linter.unusedSectionVars false
open Algebraization Filter Topology

theorem smul_factor_ne_zero (h : IsProjectiveTorusParametrization e Λ X) {z : E} {c : ℂ} {y : ι → ℂ} (k : X z = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (k.trans (zero_smul _ _))

theorem IsProjectiveTorusParametrization.dense_torsion_representatives (h : IsProjectiveTorusParametrization e Λ X) : Dense {z : E | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ} := by
  obtain ⟨C, c1, c2⟩ := h.hCompact2
  obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
  refine fun z => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (R / ε))
  have n0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  obtain ⟨w, hMem115, hNotMemRange⟩ := c2 (n • z)
  refine ⟨z - (n : ℝ)⁻¹ • w, ⟨n, by exact_mod_cast n0.ne', ?_⟩, ?_⟩
  · rwa [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n (_ • w), smul_inv_smul₀ n0.ne']
  · rw [dist_self_sub_right, norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ n0]
    exact (hR w hMem115).trans_lt ((div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn))

theorem IsProjectiveTorusParametrization.hasMultihomogeneousRepresentation_comp_linear (h : IsProjectiveTorusParametrization e Λ X) {J : Type} [Fintype J] (T : (J → E) →L[ℂ] E)
    (hT : ∀ z, (∀ j, z j ∈ Λ) → T z ∈ Λ) :
    HasMultihomogeneousRepresentation e (fun (z : J → E) j => X (z j)) fun z => X (T z) := by
  have a1 : ∀ j, AnalyticOnNhd ℂ (fun z : J → E => X (z j)) Set.univ := fun j =>
    analyticOnNhd_of_differentiableOn2 isOpen_univ (h.diff.comp (differentiable_apply j)).differentiableOn
  have R := multihomogeneous_law_of_analytic (U := Set.univ) (ι := fun _ : J => ι) (g := fun j (z : J → E) => X (z j))
    (f := fun z => X (T z)) ⟨isOpen_univ, isPreconnected_univ, a1, fun u _ j => h.ne _, by
      obtain ⟨C, c1, c2⟩ := h.hCompact2
      choose w hMem115 hNotMemRange using c2
      exact ⟨_, isCompact_univ_pi fun _ => c1, Set.subset_univ _, fun u _ =>
        ⟨fun j => w (u j), fun j _ => hMem115 _, fun j => (h.inj _ _).2 (hNotMemRange _)⟩⟩, fun u _ t k => by
      funext j
      obtain ⟨c, hc⟩ := k j
      rw [show fderiv ℂ (fun z : J → E => X (z j)) u = _ from
        ((h.diff (u j)).hasFDerivAt.comp u (hasFDerivAt_apply j u)).fderiv] at hc
      exact h.hFderivInj _ _ c hc⟩
    (fun u _ u' _ k N hN => by
      have : Tendsto (fun w => w + (u - u')) (𝓝 u') (𝓝 u) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      refine (this.eventually hN).mono fun w hw => ⟨_, hw, fun j => (h.inj _ _).2 ?_⟩
      simpa using (h.inj _ _).1 (k j))
    (analyticOnNhd_of_differentiableOn2 isOpen_univ (h.diff.comp T.differentiable).differentiableOn)
    (fun u _ => h.ne _) fun u _ u' _ k => (h.inj _ _).2 (by
      rw [← map_sub]
      exact hT _ fun j => (h.inj _ _).1 (k j))
  intro a₀
  obtain ⟨p, d, p1, p2, hPSpec⟩ := R ⟨a₀, trivial⟩
  obtain ⟨B, l, π, l1, hCoeffProj, hSlot5, hDecomp42⟩ := exists_coefficient_projections (σ := Σ _ : J, ι) e
  obtain ⟨k₀, h₀⟩ := Function.ne_iff.1 p2
  obtain ⟨b, hb⟩ := not_forall.1 (mt (hDecomp42 (p k₀) _) h₀)
  have hHomogeneous15 : ∀ k, IsWeightedHomogeneous (fun s : Σ _ : J, ι => Finsupp.single s.1 1) (π b (p k)) d :=
    fun k m hm => p1 k fun c => hm (by rw [hCoeffProj, c, map_zero])
  refine ⟨fun k => π b (p k), d, hHomogeneous15, Function.ne_iff.2 ⟨k₀, hb⟩, fun a => ?_⟩
  have key : ∀ k k', eval₂ e (fun s => X (a s.1) s.2) (π b (p k)) * X (T a) k' =
      eval₂ e (fun s => X (a s.1) s.2) (π b (p k')) * X (T a) k := fun k k' => by
    have c1 : ∀ s : Σ _ : J, ι, Continuous fun a : J → E => X (a s.1) s.2 := fun s =>
      (continuous_apply s.2).comp (h.diff.continuous.comp (continuous_apply s.1))
    have c2 : ∀ k, Continuous fun a : J → E => X (T a) k := fun k =>
      (continuous_apply k).comp (h.diff.continuous.comp T.continuous)
    refine congrFun (((continuous_level_four_map e c1 _).mul (c2 k')).ext_on (dense_pi Set.univ fun _ _ => h.dense_torsion_representatives)
      ((continuous_level_four_map e c1 _).mul (c2 k)) fun a ha => ?_) a
    choose n n0 hn using fun j => ha j trivial
    choose c x hx using fun j => h.alg _ _ (n0 j) (hn j)
    obtain ⟨c', y, hy⟩ := h.alg (T a) (∏ j, n j) (Finset.prod_ne_zero_iff.2 fun j _ => n0 j) (by
      rw [← map_nsmul]
      refine hT _ fun j => ?_
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
      rw [hm, mul_comm, Pi.smul_apply, mul_smul]
      exact Λ.nsmul_mem (hn j) m)
    obtain ⟨r, hr⟩ := hPSpec ⟨a, trivial⟩
    have c0 := fun j => smul_factor_ne_zero h (hx j)
    obtain ⟨t, t0, ht⟩ := exists_nonzero_scale_multihomogeneous (ι := fun _ => ι) (RingHom.id ℂ) c0 d
    obtain ⟨t', -, ht'⟩ := exists_nonzero_scale_multihomogeneous (ι := fun _ => ι) e c0 d
    have e1 : ∀ k, t * eval (fun s => e (x s.1 s.2)) (p k) = r * (c' * e (y k)) := fun k => by
      have := congrFun hr k
      simp only [hx, hy, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, ht _ _ (p1 k)]
      rfl
    have e2 : e (y k') * eval (fun s => e (x s.1 s.2)) (p k) =
        e (y k) * eval (fun s => e (x s.1 s.2)) (p k') :=
      mul_left_cancel₀ t0 (by linear_combination e (y k') * e1 k - e (y k) * e1 k')
    have hCoordEq19 := congrArg (fun z => e (l b z)) e2
    simp only [l1, ← hSlot5, map_mul] at hCoordEq19
    simp only [Pi.mul_apply, hx, hy, Pi.smul_apply, smul_eq_mul]
    rw [ht' _ _ (hHomogeneous15 k), ht' _ _ (hHomogeneous15 k'), eval_commutes_with_ring_hom e fun s : Σ _ : J, ι => x s.1 s.2,
      eval_commutes_with_ring_hom e fun s : Σ _ : J, ι => x s.1 s.2]
    linear_combination t' * c' * hCoordEq19
  obtain ⟨k', hk⟩ := Function.ne_iff.1 (h.ne (T a))
  exact ⟨eval₂ e (fun s => X (a s.1) s.2) (π b (p k')) / X (T a) k', funext fun k => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ hk]⟩

theorem IsProjectiveTorusParametrization.closure_subset2 (h : IsProjectiveTorusParametrization e Λ X) {y : ι → ℂ} (hy : y ≠ 0) (k : ∀ (p : MvPolynomial ι k) d,
    p.IsHomogeneous d → (∀ z, eval₂ e (X z) p = 0) → eval₂ e y p = 0) :
    ∃ (z : E) (c : ℂ), y = c • X z := by
  have C : Cone Set.univ X := ⟨isOpen_univ, isPreconnected_univ, analyticOnNhd_of_differentiableOn2 isOpen_univ h.diff.differentiableOn, fun u _ => h.ne u, by
    obtain ⟨C, c1, c2⟩ := h.hCompact2
    exact ⟨C, c1, Set.subset_univ _, fun u _ => (c2 u).imp fun w k => ⟨k.1, (h.inj _ _).2 k.2⟩⟩,
    fun u _ => h.hFderivInj u⟩
  obtain ⟨B, l, π, -, routing_lower_bound, hSlot5, hDecomp42⟩ := exists_coefficient_projections (σ := ι) e
  refine (C.exists_defining_polynomials hy fun P hP => ?_).imp fun _ k => k.2
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun d hd => hDecomp42 _ _ fun b => ?_
  have q0 := homogeneousComponent_isHomogeneous d P
  have hHomogeneous15 : (π b (homogeneousComponent d P)).IsHomogeneous d :=
    fun m hm => q0 fun c => hm (by rw [routing_lower_bound, c, map_zero])
  refine k _ d hHomogeneous15 fun z => congrFun ((continuous_level_four_map e (fun i => (continuous_apply i).comp
    h.diff.continuous) _).ext_on h.dense_torsion_representatives continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨c, x, hx⟩ := h.alg z n n0 hn
  have : ∑ i ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial i (eval (X z) (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← hP z trivial t, Polynomial.eval_finsetSum]
      conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (eval2_smul_of_homogeneous2 (RingHom.id ℂ) t _ (homogeneousComponent_isHomogeneous i P)).symm
  have e1 := congrArg (Polynomial.coeff · d) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hd,
    Polynomial.coeff_zero] at e1
  have e2 := eval2_smul_of_homogeneous2 (RingHom.id ℂ) c (fun i => e (x i)) q0
  rw [← hx] at e2
  have hCoordEq19 : eval (fun i => e (x i)) (homogeneousComponent d P) = 0 :=
    (mul_eq_zero.1 (e2.symm.trans e1)).resolve_left (pow_ne_zero _ (smul_factor_ne_zero h hx))
  change eval₂ e (X z) _ = 0
  rw [hx, eval2_smul_of_homogeneous2 e c _ hHomogeneous15, eval_commutes_with_ring_hom, hSlot5, hCoordEq19, map_zero, map_zero, mul_zero]

theorem IsProjectiveTorusParametrization.exists_torsion_mul_eval_ne_zero (h : IsProjectiveTorusParametrization e Λ X) {p q : MvPolynomial ι ℂ} (hp : ∃ (z : E) (c : ℂ), eval (c • X z) p ≠ 0)
    (hq : ∃ (z : E) (c : ℂ), eval (c • X z) q ≠ 0) : ∃ (z : E) (n : ℕ) (c : ℂ), n ≠ 0 ∧ n • z ∈ Λ ∧
      eval (c • X z) (p * q) ≠ 0 := by
  by_contra! n
  obtain ⟨z, c, h1⟩ := hp
  obtain ⟨z', c', h2⟩ := hq
  have c1 : ∀ (c : ℂ) (s : ι), Differentiable ℂ fun z => (c • X z) s := fun c s =>
    (differentiable_pi.1 h.diff s).const_smul c
  have k : ∀ (c : ℂ) z, eval (c • X z) (p * q) = 0 := fun c z => by
    have c2 : Continuous fun z => eval (c • X z) (p * q) :=
      continuous_level_four_map (RingHom.id ℂ) (g := fun z => c • X z) (fun s => (c1 c s).continuous) (p * q)
    exact congrFun (c2.ext_on h.dense_torsion_representatives (continuous_const (y := (0 : ℂ)))
      fun z ⟨m, m0, hm⟩ => n z m c m0 hm) z
  have d : ∀ r : MvPolynomial ι ℂ, AnalyticOnNhd ℂ
      (fun t : ℂ => eval ((c + t * (c' - c)) • X (z + t • (z' - z))) r) Set.univ := fun r =>
    Complex.analyticOnNhd_univ_iff_differentiable.2 (by
      have : ∀ s, Differentiable ℂ fun t : ℂ => ((c + t * (c' - c)) • X (z + t • (z' - z))) s :=
        fun s => by
          have := differentiable_pi.1 h.diff s
          simp only [Pi.smul_apply, smul_eq_mul]
          exact Differentiable.mul (by fun_prop) (this.comp (by fun_prop))
      simp only [eval_eq]
      exact Differentiable.fun_sum fun m _ => (Differentiable.fun_finsetProd
        fun i _ => (this i).fun_pow _).const_mul _)
  rcases (d p).eq_zero_or_eq_zero_of_mul_eq_zero (d q) (fun t _ => by
    rw [← map_mul, k]) isPreconnected_univ with a | a
  · exact h1 (by simpa using a 0 trivial)
  · exact h2 (by simpa using a 1 trivial)

end ThetaArithmetic.T
