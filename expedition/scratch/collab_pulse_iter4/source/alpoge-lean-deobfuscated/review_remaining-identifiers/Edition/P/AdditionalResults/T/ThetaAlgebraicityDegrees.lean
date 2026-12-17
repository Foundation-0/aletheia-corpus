/- Reading edition
Shows theta coordinate functions are analytic, their polynomial relations form a prime
ideal, and Wronskians, products and exponentials lie in low-degree spans, yielding
annihilating polynomials of bounded degree.
-/

import P.AdditionalResults.F.FilteredPolynomialDependence
import P.AdditionalResults.T.ThetaMomentAndDerivativeIdentities
import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.A.AlgebraicIndependenceFromInjectiveDerivative

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.ThetaAlgebraicity
open Siegel2 Matrix Complex MvPolynomial GrowthBounds.P Filter Topology
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym heightSubmodule thetaGradient)
variable {g M b : ℕ}

theorem eval_smul_homogeneous2 {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by
    rw [← hP (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem total_degree_le_of_growth {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {D : ℕ} {B : ℝ}
    (h : ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖eval t P‖ ≤ B * ρ ^ D) : P.totalDegree ≤ D := by
  by_contra! hD
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hD
  have h0 : P ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
  refine mem_support_iff.1 hm ?_
  suffices homogeneousComponent P.totalDegree P = 0 by
    have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff m) this
    simp only [coeff_homogeneousComponent] at this
    rw [if_pos (show m.degree = P.totalDegree from e.symm)] at this
    simpa using this
  refine MvPolynomial.funext fun t => ?_
  let F : ℝ → ℂ := fun y => ∑ i ∈ Finset.range (P.totalDegree + 1),
    (y : ℂ) ^ (P.totalDegree - i) * eval t (homogeneousComponent i P)
  have h1 : F 0 = eval t (homogeneousComponent P.totalDegree P) := by
    simp only [F]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), zero_mul]]
    simp
  have h2 : Tendsto (fun y => ‖F y‖) (𝓝[>] 0) (𝓝 ‖F 0‖) :=
    (show Continuous fun y => ‖F y‖ by fun_prop).continuousWithinAt
  have h3 : Tendsto (fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1)) (𝓝[>] 0) (𝓝 (B * (‖t‖ + 1) ^ D * 0 ^ (r + 1))) :=
    (show Continuous fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1) by fun_prop).continuousWithinAt
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e1 : F y = (y : ℂ) ^ P.totalDegree * eval (fun i => (y : ℂ)⁻¹ * t i) P := by
      rw [← congrArg (eval _) (sum_homogeneousComponent P), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [eval_smul_homogeneous2 (homogeneousComponent_isHomogeneous i P), ← mul_assoc, inv_pow,
        pow_sub₀ _ hy0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hy1 := hy.1
    have := h (fun i => (y : ℂ)⁻¹ * t i) (y⁻¹ * (‖t‖ + 1))
      (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hy.1).2 hy.2.le) (by simp)) fun i => by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy.1.le]
        gcongr
        linarith [norm_le_pi_norm t i]
    rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy.1.le, hr]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_pow, inv_pow]
    field_simp
    ring)
  rw [h1] at h4
  simpa using h4

theorem det_sum_expand {κ : Type} [Fintype κ] (Z : Fin g → κ → ℂ) (w : κ → Fin g → ℂ) :
    (of fun i => ∑ d, Z i d • w d).det = ∑ e : Fin g → κ, (∏ i, Z i (e i)) * (of fun j a => w (e a) j).det := by
  refine ((detRowAlternating (n := Fin g) (R := ℂ)).toMultilinearMap.map_sum fun i d => Z i d • w d).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [MultilinearMap.map_smul_univ, ← det_transpose]
  rfl

abbrev U (g : ℕ) := ↥(Prod.fst ⁻¹' LevelFunction g : Set (Point3 g × ℂ))
def coordFunction (M : ℕ) (x : Point3 g × ℂ) : LayeredIndex g M ⊕ (Fin g → LayeredIndex g M) → ℂ :=
  Sum.elim (fun c => exp x.2 * thetaConstantAtLevel M (sym x.1) c) fun e => exp x.2 ^ (g + 2) * hRelation3 M e (sym x.1)
def Y (g M : ℕ) (a : LayeredIndex g M ⊕ (Fin g → LayeredIndex g M)) (x : U g) : ℂ := coordFunction M x.1 a

theorem aeval_pi_apply2 {σ X : Type} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) : aeval z P x = eval (fun a => z a x) P :=
  comp_aeval_apply z (Pi.evalAlgHom ℂ (fun _ => ℂ) x) P
theorem mem_nonzero_divisors_of_ne_zero {X : Type} {f : X → ℂ} (h : ∀ x, f x ≠ 0) : f ∈ nonZeroDivisors (X → ℂ) :=
  (Pi.isUnit_iff.2 fun x => (h x).isUnit).mem_nonZeroDivisors

theorem ker_aeval_prime_analytic {E ν : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} (f : E → ν → ℂ) (ho : IsOpen s)
    (hc : IsPreconnected s) (hf : ∀ x ∈ s, ∀ a, AnalyticAt ℂ (f · a) x) (x₀ : s) :
    (RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _)).IsPrime := by
  have hk : ∀ P, P ∈ RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _) ↔
      ∀ x ∈ s, aeval (f x) P = 0 := fun P => by
    simp only [RingHom.mem_ker, funext_iff, aeval_pi_apply2, Subtype.forall, aeval_eq_eval, Pi.zero_apply]
  refine ⟨fun h => ?_, fun {P Q} h => or_iff_not_imp_left.2 fun hP => ?_⟩
  · simpa using (hk 1).1 (h.ge Submodule.mem_top) _ x₀.2
  rw [hk] at h hP ⊢
  push Not at hP
  obtain ⟨x₁, h0, h1⟩ := hP
  have hAnalytic2 : ∀ R : MvPolynomial ν ℂ, AnalyticOnNhd ℂ (fun x => aeval (f x) R) s := fun R x hx =>
    .aeval_mvPolynomial (hf x hx) R
  refine (hAnalytic2 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h0 ?_
  filter_upwards [(hAnalytic2 P x₁ h0).continuousAt.eventually_ne h1, ho.mem_nhds h0] with x h2 h3
  have := h x h3
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2
theorem sym_add_smul (v Δ : Point3 g) (t : ℂ) : sym (v + t • Δ) = sym v + t • sym Δ := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> rfl
theorem sym_isSymm (Δ : Point3 g) : (sym Δ).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with a a' a'
  · cases le_antisymm a a'
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge a) a'
theorem exists_alg_indep_coords {ι κ : Type} [Fintype ι] [Fintype κ] (n : (ι → ℂ) → κ → ℂ) {s : Set (ι → ℂ)} (ho : IsOpen s)
    (hn : ∀ u ∈ s, ∀ c, DifferentiableAt ℂ (n · c) u) {v : ι → ℂ} (hWitness : v ∈ s) {c : κ} (hc : n v c ≠ 0)
    (theta_tangent_eq_zero_of_proportional : ∀ (Δ : ι → ℂ) (z : ℂ), (∀ c, deriv (fun t : ℂ => n (v + t • Δ) c) 0 = z * n v c) → Δ = 0) :
    ∃ j : Option ι → κ, ∀ P : MvPolynomial (Option ι) ℂ,
      (∀ u ∈ s, ∀ ζ, eval (fun o => exp ζ * n u (j o)) P = 0) → P = 0 := by
  have e := Fintype.equivFin (Option ι)
  have hΦ : Differentiable ℂ fun w : Fin _ → ℂ => v + fun p => w (e (some p)) := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hΦ.continuous) 0 (show v + 0 ∈ s by rwa [add_zero])
  have hd : ∀ w ∈ Metric.ball 0 r, DifferentiableAt ℂ
      (fun (w : Fin _ → ℂ) c => exp (w (e none)) * n (v + fun p => w (e (some p))) c) w := fun w hw =>
    differentiableAt_pi.2 fun c => DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := (n · c)) w (hn _ (hb hw) c) (hΦ w))
  obtain ⟨j, hj⟩ := coordinates_algebraically_independent _ _ _ r hr (fun w hw => (hd w hw).differentiableWithinAt)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ => by
      have h1 := (hd 0 (Metric.mem_ball_self hr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).smul_const ξ) (by simp)
      rw [one_smul, hξ] at h1
      have h2 : ∀ c, deriv (fun t : ℂ => n (v + t • fun p => ξ (e (some p))) c) 0 = -ξ (e none) * n v c := fun c => by
        have h3 : HasDerivAt (fun t : ℂ => exp (t * ξ (e none)) * n (v + t • fun p => ξ (e (some p))) c) 0 0 :=
          hasDerivAt_pi.1 h1 c
        simpa [← mul_assoc, ← Complex.exp_add] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (ξ (e none))).fun_neg.cexp.fun_mul h3).deriv
      have h3 := theta_tangent_eq_zero_of_proportional _ _ h2
      funext i
      obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none => simpa [h3, hc] using h2 c
      | some p => exact congrFun h3 p)
  refine ⟨j ∘ e, fun P hP => rename_injective e e.injective ((hj _ fun w hw => ?_).trans (map_zero _).symm)⟩
  rw [eval_rename]
  exact hP _ (hb hw) _
theorem mul_mem_degree_two {ν F : Type} [CommRing F] [Algebra ℂ F] {y : ν → F} {a a' : F} (h : a ∈ boundedDegreeSpan3 ℂ y 1) (h' : a' ∈ boundedDegreeSpan3 ℂ y 1) :
    a * a' ∈ boundedDegreeSpan3 ℂ y 2 := eval_space_mono (e := 1 + 1) le_rfl (SetLike.mul_mem_graded (A := boundedDegreeSpan3 ℂ y) h h')

variable (profileMoment : ThetaAnalyticFoundations)
include profileMoment
theorem theta_one_eq (c : LayeredIndex g M) (v : Point3 g) : InputCodeIndex M c 1 v = thetaConstantAtLevel M (sym v) c := ((profileMoment g).2.2.2.2.2.2.2 M c v).2.1
theorem wronskian_det_eq (e : Fin g → LayeredIndex g M) (v : Point3 g) : hRelation3 M e (sym v) = (of fun j a => InputCodeIndex M (e a) (fun u => u j) v).det := by
  simp only [hRelation3, fun c => ((profileMoment g).2.2.2.2.2.2.2 M c v).2.2]

theorem coord_analytic {x : Point3 g × ℂ} (hx : x.1 ∈ LevelFunction g) (a) : AnalyticAt ℂ (coordFunction M · a) x := by
  have h : ∀ (c : LayeredIndex g M) F, HasExpGrowthOnReals F → AnalyticAt ℂ (fun x : Point3 g × ℂ => InputCodeIndex M c F x.1) x := fun c F hF =>
    AnalyticAt.comp (f := Prod.fst) ((theta_moment_properties profileMoment M c).hAnalytic2 F hF _ (mem_analytic_domain_of_mem_level_set profileMoment hx)) analyticAt_fst
  rcases a with c | e
  · simp only [coordFunction, Sum.elim_inl, ← theta_one_eq profileMoment]
    exact analyticAt_snd.cexp'.fun_mul (h c 1 (exp_growth_one profileMoment))
  · simp only [coordFunction, Sum.elim_inr, wronskian_det_eq profileMoment, det_apply', of_apply]
    exact (analyticAt_snd.cexp'.fun_pow _).fun_mul (Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ => h _ _ (exp_growth_coord profileMoment _)))

theorem ker_aeval_Y_prime (x₀ : U g) : (RingHom.ker (aeval (Y g M) : MvPolynomial _ ℂ →ₐ[ℂ] _)).IsPrime := by
  have h1 := (profileMoment g).2.2.2.2.2.1.isPreconnected.prod (isPreconnected_univ (α := ℂ))
  rw [Set.prod_univ] at h1
  have h2 := ker_aeval_prime_analytic (coordFunction M) ((profileMoment g).2.2.2.2.1.preimage continuous_fst) h1 (fun x hx a => coord_analytic profileMoment hx a) x₀
  unfold Y
  exact h2

theorem exists_independent_coords (h : Good g M b) {v : Point3 g} (hWitness : v ∈ LevelFunction g) : ∃ j : Option (archimedeanSum g) → LayeredIndex g M,
    ∀ P : MvPolynomial (Option (archimedeanSum g)) ℂ, aeval (Y g M ∘ Sum.inl ∘ j) P = 0 → P = 0 := by
  obtain ⟨T, hT, h4⟩ := h.base.ratIndicator _ (mem_analytic_domain_of_mem_level_set profileMoment hWitness)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 ((h.base.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  obtain ⟨j, hj⟩ := exists_alg_indep_coords (fun u => thetaConstantAtLevel M (sym u)) (profileMoment g).2.2.2.2.1 (fun u hu c => by
    simp only [← theta_one_eq profileMoment]
    exact ((theta_moment_properties profileMoment M c).hAnalytic2 1 (exp_growth_one profileMoment) _ (mem_analytic_domain_of_mem_level_set profileMoment hu)).differentiableAt) hWitness (Finset.prod_ne_zero_iff.1 h4 c hc)
    fun Δ s h2 => by
      simp only [sym_add_smul] at h2
      have h3 := h.base.theta_tangent_eq_zero_of_proportional _ (mem_analytic_domain_of_mem_level_set profileMoment hWitness) _ _ (sym_isSymm Δ) h2
      funext p
      simpa [sym, p.2] using congrFun (congrFun h3 p.1.1) p.1.2
  refine ⟨j, fun P hP => hj P fun u hu ζ => ?_⟩
  have := congrFun hP ⟨(u, ζ), hu⟩
  rw [aeval_pi_apply2] at this
  simpa only [Function.comp_apply, Y, coordFunction, Sum.elim_inl, Pi.zero_apply] using this

theorem exists_annihilating_poly (h : Good g M b) (j : Option (archimedeanSum g) → LayeredIndex g M) (a) : ∃ P : MvPolynomial (Option (Option (archimedeanSum g))) ℂ, P ≠ 0 ∧
    P.totalDegree ≤ b ∧ aeval (fun o : Option (Option (archimedeanSum g)) => o.elim (Y g M a) (Y g M ∘ Sum.inl ∘ j)) P = 0 := by
  rcases a with c | e
  · obtain ⟨P, p1, p2, hStep16⟩ := h.vanishing_polynomial_linear_combination fun o => o.elim c j
    refine ⟨map (algebraMap ℤ ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 p1,
      total_degree_le_of_growth fun t ρ a a' => (congrArg _ (eval_map _ _ _)).trans_le (p2 t ρ a a'), funext fun x => ?_⟩
    rw [aeval_pi_apply2, eval_map, ← aeval_def]
    convert hStep16 _ (mem_analytic_domain_of_mem_level_set profileMoment x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl
  · obtain ⟨P, p1, p2, hStep16⟩ := h.identity_intertwines e j
    refine ⟨P, p1, p2, funext fun x => ?_⟩
    rw [aeval_pi_apply2]
    convert hStep16 _ (mem_analytic_domain_of_mem_level_set profileMoment x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl

theorem wronskian_mem_degree_one (Z : Fin g → LayeredIndex g M → ℂ) : (fun x : U g => exp x.1.2 ^ (g + 2) *
    (of fun i => ∑ d, Z i d • fun j => InputCodeIndex M d (fun u => u j) x.1.1).det) ∈ boundedDegreeSpan3 ℂ (Y g M) 1 := by
  convert sum_mem (t := Finset.univ) fun (e : Fin g → LayeredIndex g M) _ =>
    Submodule.smul_mem _ (∏ i, Z i (e i)) (coord_mem_eval_space_one (k := ℂ) (y := Y g M) (.inr e)) using 1
  funext x
  simp only [det_sum_expand, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, coordFunction, Sum.elim_inr, wronskian_det_eq profileMoment,
    mul_left_comm]

variable (thetaDecomposition_holds : ThetaDecomposition2) (auxInput5 : NormalizedThetaEstimates) (hM : 0 < M) (hL : BoxInputIndex g M)
include thetaDecomposition_holds hM hL
theorem theta_mem_degree_one (k c) : (fun x : U g => exp x.1.2 * thetaChar M k c 1 x.1.1) ∈ boundedDegreeSpan3 ℂ (Y g M) 1 := by
  obtain ⟨z, -, hz⟩ := thetaDecomposition_holds g M k c hM (dvd_trans (by norm_num) hL.2)
  convert sum_mem (t := Finset.univ) fun (d : LayeredIndex g M) _ =>
    Submodule.smul_mem _ (z d) (coord_mem_eval_space_one (k := ℂ) (y := Y g M) (.inl d)) using 1
  funext x
  simp only [hz 1 (exp_growth_one profileMoment) _ (mem_analytic_domain_of_mem_level_set profileMoment x.2), Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, coordFunction,
    Sum.elim_inl, theta_one_eq profileMoment, mul_left_comm]

include auxInput5
omit profileMoment thetaDecomposition_holds hM in
theorem theta_zero_ne_zero (x : U g) (i) : thetaChar M (hIdem4 i) 0 1 x.1.1 ≠ 0 := by
  simpa only [show hIdem4 (none : Option (Fin g)) = 0 from rfl, add_zero] using ((auxInput5 g M hL).2.2 _ x.2).1 i none 0

theorem twisted_block_degree_two (a) : DescentData ℂ (Y g M) 2 fun x => twistedBlock M a x.1.1 := by
  classical
  have hT : ∀ x : U g, zeroCharTheta M x.1.1 ≠ 0 := fun x => theta_zero_ne_zero auxInput5 hL x none
  have m0 : (fun x : U g => exp x.1.2 * zeroCharTheta M x.1.1) ∈ boundedDegreeSpan3 ℂ (Y g M) 1 := theta_mem_degree_one profileMoment thetaDecomposition_holds hM hL 0 0
  rcases a with c | ⟨c, i⟩ | ⟨k, c⟩
  · refine DescentData.mono ⟨_, m0, mem_nonzero_divisors_of_ne_zero fun x => mul_ne_zero (exp_ne_zero _) (hT x), ?_⟩ one_le_two
    convert coord_mem_eval_space_one (k := ℂ) (y := Y g M) (.inl c) using 1
    funext x
    simp only [Pi.mul_apply, twistedBlock, Y, coordFunction, Sum.elim_inl, theta_one_eq profileMoment, mul_assoc, mul_div_cancel₀ _ (hT x)]
  · choose Z _ hDataZ using fun i => thetaDecomposition_holds g M (hIdem4 (some i)) 0 hM (dvd_trans (by norm_num) hL.2)
    have key : ∀ x : U g, (of fun i => ∑ d, Z i d • fun j => InputCodeIndex M d (fun u => u j) x.1.1) =
        diagonal (fun i => thetaChar M (hIdem4 (some i)) 0 1 x.1.1) * firstMomentMatrix M x.1.1 := fun x => by
      ext i j
      simp only [of_apply, diagonal_mul, firstMomentMatrix, mul_div_cancel₀ _ (theta_zero_ne_zero auxInput5 hL x _), hDataZ i _ (exp_growth_coord profileMoment j) _ (mem_analytic_domain_of_mem_level_set profileMoment x.2),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, mul_mem_degree_two m0 (wronskian_mem_degree_one profileMoment Z), mem_nonzero_divisors_of_ne_zero fun x => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hT x))
      (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) ?_), ?_⟩
    · rw [key, det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => theta_zero_ne_zero auxInput5 hL x _) ((auxInput5 g M hL).2.2 _ x.2).2.1
    convert mul_mem_degree_two (theta_mem_degree_one profileMoment thetaDecomposition_holds hM hL (hIdem4 (some i)) 0)
      (wronskian_mem_degree_one profileMoment (Function.update Z i (Pi.single c 1))) using 1
    funext x
    obtain ⟨w, hw⟩ : ∃ w : LayeredIndex g M → Fin g → ℂ, ∀ d, (fun j => InputCodeIndex M d (fun u => u j) x.1.1) = w d := ⟨_, fun _ => rfl⟩
    have h1 : InputCodeIndex M c (hLt2 M x.1.1 i) x.1.1 = (w c ᵥ* (firstMomentMatrix M x.1.1)⁻¹) i := by
      rw [← hw, show hLt2 M x.1.1 i = fun u => ∑ j, (firstMomentMatrix M x.1.1)⁻¹ j i * u j from
        _root_.funext fun u => by simp only [hLt2, vecMul, dotProduct, mul_comm],
        (theta_moment_properties profileMoment M c).sum2 profileMoment (mem_analytic_domain_of_mem_level_set profileMoment x.2) _ _ (exp_growth_coord profileMoment)]
      simp only [vecMul, dotProduct, mul_comm]
    have hKeyAtX := key x
    simp only [hw] at hKeyAtX
    have h2 : (of fun i' => ∑ d, Function.update Z i (Pi.single c 1) i' d • w d) = (of fun i => ∑ d, Z i d • w d).updateRow i
        (∑ l, ((w c ᵥ* (firstMomentMatrix M x.1.1)⁻¹) l / thetaChar M (hIdem4 (some l)) 0 1 x.1.1) • (of fun i => ∑ d, Z i d • w d) l) := by
      ext i' j
      by_cases h : i' = i
      · have := congrFun (vecMul_vecMul (w c) (firstMomentMatrix M x.1.1)⁻¹ (firstMomentMatrix M x.1.1)) j
        rw [nonsing_inv_mul _ (((auxInput5 g M hL).2.2 _ x.2).2.1).isUnit, vecMul_one] at this
        rw [h, updateRow_self, hKeyAtX]
        simp only [of_apply, Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonal_mul, ← mul_assoc,
          div_mul_cancel₀ _ (theta_zero_ne_zero auxInput5 hL x _)]
        exact Eq.trans (by simp [Pi.single_apply]) this.symm
      · rw [updateRow_ne h]
        simp only [of_apply, Function.update_of_ne h]
    have h3 := hT x
    have h4 := theta_zero_ne_zero auxInput5 hL x (some i)
    simp only [Pi.mul_apply, twistedBlock, hw, h1, h2, det_updateRow_sum, smul_eq_mul]
    field_simp
  · have h1 := fun x : U g => ((auxInput5 g M hL).2.2 _ x.2).1 k.1 k.2 fun i => c i
    refine DescentData.mono ⟨_, theta_mem_degree_one profileMoment thetaDecomposition_holds hM hL _ _, mem_nonzero_divisors_of_ne_zero fun x => mul_ne_zero (exp_ne_zero _) (h1 x), ?_⟩ one_le_two
    convert m0 using 1
    funext x
    simp only [Pi.mul_apply, twistedBlock, mul_assoc, mul_div_cancel₀ _ (h1 x)]

theorem exp_energy_degree_two (p : archimedeanSum g) : DescentData ℂ (Y g M) 2 fun x => ex (x.1.1 p + energy M x.1.1 p) := by
  refine ⟨_, mul_mem_degree_two (theta_mem_degree_one profileMoment thetaDecomposition_holds hM hL (hIdem4 (some p.1.1)) 0) (theta_mem_degree_one profileMoment thetaDecomposition_holds hM hL (hIdem4 (some p.1.2)) 0),
    mul_mem (mem_nonzero_divisors_of_ne_zero fun x => mul_ne_zero (exp_ne_zero _) (theta_zero_ne_zero auxInput5 hL x _))
      (mem_nonzero_divisors_of_ne_zero fun x => mul_ne_zero (exp_ne_zero _) (theta_zero_ne_zero auxInput5 hL x _)), ?_⟩
  convert mul_mem_degree_two (theta_mem_degree_one profileMoment thetaDecomposition_holds hM hL (hIdem4 (some p.1.1) + hIdem4 (some p.1.2)) 0)
    (theta_mem_degree_one profileMoment thetaDecomposition_holds hM hL 0 0) using 1
  funext x
  have h1 := theta_zero_ne_zero auxInput5 hL x (some p.1.1)
  have h2 := theta_zero_ne_zero auxInput5 hL x (some p.1.2)
  simp only [Pi.mul_apply, ((auxInput5 g M hL).2.2 _ x.2).2.2.2 p, P.zeroCharTheta]
  field_simp

omit profileMoment thetaDecomposition_holds auxInput5 hM hL in
theorem algebraic_degree_proof : AlgebraicDependenceFromInputs := by
  rintro profileMoment thetaDecomposition_holds auxInput5 g M b h f f' ⟨P, p1, p2⟩ ⟨P', p1', p2'⟩ h0
  rcases (LevelFunction g).eq_empty_or_nonempty with hR | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp, by simp [hR]⟩
  have hL : BoxInputIndex g M := ⟨h.low, dvd_trans (by norm_num) h.dvd⟩
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.hundred_le_lam
  obtain ⟨j, hj⟩ := exists_independent_coords profileMoment h hv₀
  have q := twisted_block_degree_two profileMoment thetaDecomposition_holds auxInput5 h.scaled_adjoint_product_nonneg hL
  have hRatioRelation := (DescentData.doubleCoverPoly q p1).isBetweenAt_of_affine (DescentData.doubleCoverPoly q p1') (z := fun x => f x.1.1 / f' x.1.1)
    (mem_nonzero_divisors_of_ne_zero fun x => by rw [aeval_pi_apply2, ← p2' _ x.2]; exact h0 _ x.2)
    (funext fun x => by rw [Pi.mul_apply, aeval_pi_apply2, aeval_pi_apply2, ← p2 _ x.2, ← p2' _ x.2, mul_div_cancel₀ _ (h0 _ x.2)])
  obtain ⟨Q, r1, r2, hQConclusion⟩ := exists_nonzero_relation_of_bounded_degree (tagCoordMap (ker_aeval_Y_prime profileMoment ⟨(v₀, 0), hv₀⟩) (Sum.inl ∘ j) hj hb (exists_annihilating_poly profileMoment h j))
    (Fintype.card_option (α := Option (archimedeanSum g))) (e := b * (Fintype.card (hPos13 g M) * 2) + b * (Fintype.card (hPos13 g M) * 2) + 2)
    (z := fun o => o.elim (fun x => exp x.1.2 * zeroCharTheta M x.1.1) fun o => o.elim (fun x => f x.1.1 / f' x.1.1)
      fun p x => ex (x.1.1 p + energy M x.1.1 p)) (by
      rintro (_ | _ | p)
      · exact DescentData.mono (e := 1) ⟨1, eval_space_mono zero_le_one (SetLike.one_mem_graded _), one_mem _,
          by rw [one_mul]; exact theta_mem_degree_one profileMoment thetaDecomposition_holds h.scaled_adjoint_product_nonneg hL 0 0⟩ (by omega)
      · exact hRatioRelation.mono (by omega)
      · exact (exp_energy_degree_two profileMoment thetaDecomposition_holds auxInput5 h.scaled_adjoint_product_nonneg hL p).mono (by omega))
  refine ⟨(optionEquivLeft ℂ _ Q).leadingCoeff, by simpa using r1,
    (totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans (r2.trans (le_E_one_of_Le h.hundred_le_lam ?_)), fun v hWitness => ?_⟩
  · have a1 : Fintype.card (LayeredIndex g M) ≤ b := by simpa [two_mul] using h.le.2
    have a2 := h.le_bound
    have a3 : ∀ j, Le (j + 1) b (Fintype.card (archimedeanSum g)) := fun j =>
      ((Le.pairSub a2).mul (Le.pairSub a2)).of_le2 ((Fintype.card_subtype_le _).trans (by simp))
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := Fin g), Fintype.card_fin]
    generalize Fintype.card (LayeredIndex g M) = m at a1
    generalize Fintype.card (archimedeanSum g) = n at a3
    repeat' first
      | exact Le.pairSub a1 | exact Le.pairSub a2 | exact Le.pairSub le_rfl | exact a3 _ | (apply Le.of_nat2; decide) | apply Le.add
      | apply Le.mul | apply Le.pow
  · have hT : zeroCharTheta M v ≠ 0 := theta_zero_ne_zero auxInput5 hL ⟨(v, 0), hWitness⟩ none
    have : (optionEquivLeft ℂ _ Q).map (eval fun o : Option (archimedeanSum g) => o.elim (f v / f' v) fun p => ex (v p + energy M v p)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      have := congrFun hQConclusion ⟨(v, log (t / zeroCharTheta M v)), hWitness⟩
      rw [aeval_pi_apply2] at this
      refine (optionEquivLeft_elim_eval _ _ _ _ _).symm.trans (Eq.trans ?_ this)
      congr 2
      funext o
      rcases o with _ | _ | p
      · exact ((congrArg (· * zeroCharTheta M v) (exp_log (div_ne_zero ht hT))).trans (div_mul_cancel₀ _ hT)).symm
      · rfl
      · rfl
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

end GrowthBounds.ThetaAlgebraicity
