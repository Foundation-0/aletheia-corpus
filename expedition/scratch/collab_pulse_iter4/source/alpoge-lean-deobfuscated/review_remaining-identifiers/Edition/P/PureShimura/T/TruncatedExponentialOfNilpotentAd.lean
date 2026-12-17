/- Reading edition
Defines the truncated exponential 1 + ad w + ½ ad w² for elements with ad w cubed zero,
proving it is a Lie automorphism with inverse, Galois equivariant, and satisfies explicit
sl2 conjugation formulas.
-/

import P.PureShimura.G.GaloisTwistedSplitGadgets
import P.PureShimura.E.ExponentialAdjointAutomorphisms
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.C.CartanInvolutionSl2Decomposition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex Filter Topology
open NormedSpace (exp)
variable {n r : ℕ} {L : LieLattice2 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

open scoped Matrix.Norms.Operator in
theorem exp_mulVec_of_eigenvector {M : SquareMatrix n ℝ} {v : Vec2 n ℝ} {a : ℝ} (h : M *ᵥ v = a • v) : exp M *ᵥ v = Real.exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Real.exp_eq_exp_ℝ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

theorem pos_and_hyperbola_branch_mem_hermitianDomain2 {y u k w : Vec2 n ℝ} {c μ : ℝ} (h : y ∈ periodPoints2 L) (a1 : ad L ℝ y *ᵥ k = 0) (a2 : ad L ℝ u *ᵥ k = w)
    (a3 : ad L ℝ u *ᵥ w = (4 * c) • k) (hMulLeftLe : ad L ℝ u *ᵥ y = μ • w) (ack_iterate_bound : ad L ℝ y *ᵥ ad L ℝ y *ᵥ w = -w) (hK6 : k ≠ 0)
    (c0 : c ≠ 0) : 0 < c ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * c * q ^ 2 = 1 → y + μ • ((p - 1) • k + q • w) ∈ hermitianDomain2 L y := by
  have c1 : 0 < c := by
    have hPosDot := (hodgeMetric_posDef2 h).dotProduct_mulVec_pos hK6
    have hNonnegDot := (hodgeMetric_posDef2 h).posSemidef.dotProduct_mulVec_nonneg w
    have hAdjEq := killing_ad_mulVec_left (L := L) u k w
    rw [star_trivial, PureShimura2.L.extendModuli, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at hPosDot hNonnegDot
    rw [show twistMatrix L y *ᵥ w = -w from isOdd_iff_ad_sq.2 ack_iterate_bound, mulVec_neg, dotProduct_neg, neg_neg] at hNonnegDot
    rw [twistMatrix, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, one_mulVec] at hPosDot
    rw [a2, a3, mulVec_smul, dotProduct_smul, smul_eq_mul] at hAdjEq
    exact c0.symm.lt_of_le (by_contra fun z => by nlinarith [not_le.1 z])
  refine ⟨c1, fun p q p0 e => ?_⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a ≠ 0 ∧ 4 * c = a * a :=
    ⟨_, (Real.sqrt_pos.2 (by positivity)).ne', (Real.mul_self_sqrt (by positivity)).symm⟩
  rw [ha] at a3 e
  have ρ : 0 < p + a * q := by_contra fun z => by nlinarith [not_lt.1 z]
  have d := exp_ad_mem_hermitianDomain ((Real.log (p + a * q) / a) • u) (mem_connectedComponentIn h : y ∈ hermitianDomain2 L y)
  have f : ∀ (b : ℝ) v, ad L ℝ u *ᵥ v = (b * a) • v →
      exp (ad L ℝ ((Real.log (p + a * q) / a) • u)) *ᵥ v = Real.exp (b * Real.log (p + a * q)) • v := fun b v s =>
    exp_mulVec_of_eigenvector (by rw [ad_smul, smul_mulVec, s, smul_smul]; congr 1; field_simp)
  have hFZero := f 0 (y - μ • k) (by rw [mulVec_sub, mulVec_smul, a2, hMulLeftLe]; simp)
  have f1 := f 1 (a • k + w) (by rw [mulVec_add, mulVec_smul, a2, a3]; module)
  have f2 := f (-1) (a • k - w) (by rw [mulVec_sub, mulVec_smul, a2, a3]; module)
  rw [zero_mul, Real.exp_zero, mulVec_sub, mulVec_smul] at hFZero
  rw [one_mul, Real.exp_log ρ, mulVec_add, mulVec_smul] at f1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log ρ, mulVec_sub, mulVec_smul,
    inv_eq_of_mul_eq_one_right (show (p + a * q) * (p - a * q) = 1 by linear_combination e)] at f2
  convert d using 1
  refine smul_right_injective _ a0 ?_
  beta_reduce
  linear_combination (norm := module) -(a • hFZero) - (μ / 2) • f1 - (μ / 2) • f2

theorem complexify_add3 (x y : Vec2 n ℝ) : permutationTags (x + y) = permutationTags x + permutationTags y := funext fun _ => ofReal_add _ _
theorem complexify_neg2 (x : Vec2 n ℝ) : permutationTags (-x) = -permutationTags x := funext fun _ => ofReal_neg _
theorem complexify_smul3 (a : ℝ) (x : Vec2 n ℝ) : permutationTags (a • x) = (a : ℂ) • permutationTags x := funext fun _ => ofReal_mul _ _
theorem exists_rotated_element {y : Vec2 n ℝ} {e f h : Vec2 n ℂ} {c : ℝ} {μ : ℤ} (hy : y ∈ periodPoints2 L) (hEq6 : B L e f = h) (he : B L h e = (2 : ℂ) • e)
    (hf : B L h f = -(2 : ℂ) • f) (isFormula_set_eq : S powAct e = (c : ℂ) • f) (sh : S powAct h = -h) (ye : B L (permutationTags y) e = (I * μ) • e)
    (hEigenF : B L (permutationTags y) f = -(I * μ) • f) (h0 : h ≠ 0) (c0 : c ≠ 0) (m0 : μ ≠ 0) : (μ : ℂ) ^ 2 = 1 ∧ 0 < c ∧ ∀ p q : ℝ, 0 < p →
      p ^ 2 - 4 * c * q ^ 2 = 1 → ∃ y' ∈ hermitianDomain2 L y, permutationTags y' = permutationTags y + (μ * I / 2) • ((p - 1 : ℂ) • h - (2 * q : ℂ) • (e - (c : ℂ) • f)) := by
  have sf : S powAct ((c : ℂ) • f) = e := by rw [← isFormula_set_eq, conjMap_conjMap]
  have m1 : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (· *ᵥ e) (ad_complex_cube hy)
    simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ← bracket_apply, ye, map_smul, smul_smul, ← neg_smul] at this
    have := smul_left_injective ℂ (fun z : e = 0 => h0 (by rw [← hEq6, z]; simp)) this
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0)) (by linear_combination -this + I * μ ^ 3 * I_sq)
  obtain ⟨u, hu⟩ := real_ceiling_bound (x := e + (c : ℂ) • f) (by rw [map_add, isFormula_set_eq, sf, add_comm])
  obtain ⟨k, hk⟩ := real_ceiling_bound (x := I • h) (by rw [galoisMap_smul, sh, sq_sub_mem_ideal]; simp)
  obtain ⟨w, hw⟩ := real_ceiling_bound (x := (-2 * I) • (e - (c : ℂ) • f)) (by rw [galoisMap_smul, map_sub, isFormula_set_eq, sf, sq_sub_mem_ideal]; simp; module)
  have hEqOfFEq : B L f e = -h := by rw [bracket_antisymm, hEq6]
  have hBlockE := (bracket_antisymm e h).trans (congrArg _ he)
  have exists_point_coord := (bracket_antisymm f h).trans (congrArg _ hf)
  have hEApply := (bracket_antisymm e _).trans (congrArg _ ye)
  have hFApply := (bracket_antisymm f _).trans (congrArg _ hEigenF)
  have yh : B L (permutationTags y) h = 0 := by rw [← hEq6, map_log_jacobian_det, ye, hEigenF]; simp
  have := pos_and_hyperbola_branch_mem_hermitianDomain2 (u := u) (k := k) (w := w) (c := c) (μ := μ / 2) hy (ofReal_injective2 ?_) (ofReal_injective2 ?_) (ofReal_injective2 ?_) (ofReal_injective2 ?_) (ofReal_injective2 ?_)
    (fun z => smul_ne_zero I_ne_zero h0 (by rw [← hk, z]; rfl)) c0
  · refine ⟨m1, this.1, fun p q a b => ⟨_, this.2 p q a b, ?_⟩⟩
    simp only [complexify_add3, complexify_smul3, hk, hw]
    push_cast; module
  all_goals simp only [ofReal_ad_mulVec, complexify_smul3, complexify_neg2, hu, hk, hw, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hEq6, hEqOfFEq,
    hBlockE, exists_point_coord, hEApply, hFApply, ye, hEigenF, yh, bracket_self]
  · rw [smul_zero]; rfl
  · module
  · push_cast; module
  · push_cast; module
  · have : (I * μ) ^ 2 = -1 := by rw [mul_pow, m1, I_sq, mul_one]
    linear_combination (norm := module) this • ((-2 * I) • (e - (c : ℂ) • f))

variable (L) in
def X (w : Vec2 n ℂ) : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ := LinearMap.id + B L w + (2 : ℂ)⁻¹ • B L w ∘ₗ B L w
variable (L) in
def eventuallyDivisible (w : Vec2 n ℂ) : Prop := ∀ v, B L w (B L w (B L w v)) = 0
section
variable {w z v : Vec2 n ℂ}
theorem apply_eq_sum_subst (w v : Vec2 n ℂ) : X L w v = v + B L w v + (2 : ℂ)⁻¹ • B L w (B L w v) := rfl
theorem exp_ad_bracket (N : eventuallyDivisible L w) (u v : Vec2 n ℂ) : X L w (B L u v) = B L (X L w u) (X L w v) := by
  have d := map_log_jacobian_det (L := L) w
  simp only [apply_eq_sum_subst]
  unfold eventuallyDivisible at N
  generalize B L w = D at *
  have a := N (B L u v)
  simp only [d, map_add] at a
  simp only [N, map_zero, LinearMap.zero_apply] at a
  have b := congrArg D a
  simp only [d, map_add, N, map_zero, LinearMap.zero_apply] at b
  simp only [d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -((6 : ℂ)⁻¹ • a) - (24 : ℂ)⁻¹ • b
theorem exp_ad_neg_inverse (N : eventuallyDivisible L w) (v : Vec2 n ℂ) : X L w (X L (-w) v) = v := by
  simp only [apply_eq_sum_subst, map_add, map_neg, map_smul, LinearMap.neg_apply, N v, N (B L w v), map_zero]
  module
theorem galois_exp_ad (σ : IsIntegralAutomorph) (w v : Vec2 n ℂ) : S σ (X L w v) = X L (S σ w) (S σ v) := by
  simp only [apply_eq_sum_subst, map_add, galoisMap_smul, galoisMap_bracket, map_inv₀, map_ofNat]
theorem bracket_exp_ad_of_commute (h : B L z w = 0) (v : Vec2 n ℂ) : B L z (X L w v) = X L w (B L z v) := by
  have : ∀ v, B L z (B L w v) = B L w (B L z v) := fun v => by rw [map_log_jacobian_det, h]; simp
  simp only [apply_eq_sum_subst, map_add, map_smul, this]
theorem bracket_mem {W : Submodule ℂ (Vec2 n ℂ)} (s : Lie.Sub L W) (a : w ∈ W) (b : v ∈ W) : X L w v ∈ W :=
  add_mem (add_mem b (s _ a _ b)) (W.smul_mem _ (s _ a _ (s _ a _ b)))
theorem supported_exp_ad (a : Support2 E w) (b : Support2 E v) : Support2 E (X L w v) :=
  (b.add (a.monoElt b)).add ((a.monoElt (a.monoElt b)).smul (inv_mem (ofNat_mem E 2)))
theorem eventuallyDivisible.smul (N : eventuallyDivisible L w) (c : ℂ) : eventuallyDivisible L (c • w) := fun v => by simp only [map_smul, LinearMap.smul_apply, N v, smul_zero]
theorem eventuallyDivisible.powAct (N : eventuallyDivisible L w) (σ : IsIntegralAutomorph) : eventuallyDivisible L (S σ w) := fun v => by rw [← galoisMap_galoisMap_symm σ v, ← galoisMap_bracket, ← galoisMap_bracket, ← galoisMap_bracket, N, map_zero]
theorem ad_cube_nilpotent_of_eigen_neg_I {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) (e : B L (permutationTags y) w = -I • w) : eventuallyDivisible L w := fun v => by
  have k := ad_iad_mulVec_commutator (L := L) (permutationTags y) w
  rw [show iSmulAd L (permutationTags y) *ᵥ w = w by rw [iSmulAd, smul_mulVec, ← bracket_apply, e, smul_smul]; simp] at k
  have c := tripotent_of_mem_period h
  unfold IsNilpotentCube at c
  have := (weight_relations (H := -iSmulAd L (permutationTags y)) (W := ad L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  rw [bracket_apply, bracket_apply, bracket_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', this, zero_mulVec]
end

section
variable {e f h v : Vec2 n ℂ} {c x l : ℂ} (hEq6 : B L e f = h) (hf : B L h f = -(2 : ℂ) • f) (hl : l * (1 - c * x ^ 2) = 1)
include hEq6 hf hl
theorem hGDivSub (N : eventuallyDivisible L f) {m : ℂ} (ev : B L e v = 0) (hWitness : B L h v = m • v) :
    ∃ t : ℂ, X L (x • e) (X L ((x * l * c) • f) v) = t • X L ((c * x) • f) (X L ((x * l) • e) v) := by
  have w : ∀ (a : ℂ) u, B L h u = a • u → B L h (B L f u) = (a - 2) • B L f u := fun a u k => by
    rw [map_log_jacobian_det, hf, k, map_smul, map_smul, LinearMap.smul_apply]; module
  have s1 : B L e (B L f v) = m • v := by rw [map_log_jacobian_det, hEq6, hWitness, ev, map_zero, add_zero]
  have s2 : B L e (B L f (B L f v)) = (2 * m - 2) • B L f v := by rw [map_log_jacobian_det, hEq6, w _ _ hWitness, s1, map_smul]; module
  have hSmulZero : (3 * (m - 2)) • B L f (B L f v) = 0 := by
    rw [← map_zero (B L e), ← N v, map_log_jacobian_det e, hEq6, w _ _ (w _ _ hWitness), s2, map_smul]; module
  simp only [apply_eq_sum_subst, map_add, map_smul, LinearMap.smul_apply, ev, s1, s2, map_zero, smul_zero, add_zero]
  by_cases a : m = 2
  · exact ⟨l ^ 2, by subst a; match_scalars <;> grind⟩
  have hBZero := (smul_eq_zero.1 hSmulZero).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 a))
  rw [hBZero, map_zero] at s2
  by_cases b : m = 1
  · exact ⟨l, by subst b; rw [hBZero]; match_scalars <;> grind⟩
  have hSZero := (smul_eq_zero.1 s2.symm).resolve_left fun k => b (by linear_combination k / 2)
  rw [hSZero, map_zero] at s1
  exact ⟨1, by simp only [hSZero, ← s1, map_zero, smul_zero, add_zero, one_smul]⟩
theorem hRatioLe5 (he : B L h e = (2 : ℂ) • e) :
    X L (x • e) (X L ((x * l * c) • f) f) = (1 - c * x ^ 2) ^ 2 • X L ((c * x) • f) (X L ((x * l) • e) f) ∧
    X L ((c * x) • f) (X L ((x * l) • e) h) = (2 * l - 1) • h - (2 * (x * l)) • (e - c • f) := by
  have hEqOfFEq : B L f e = -h := by rw [bracket_antisymm, hEq6]
  have hBlockE := (bracket_antisymm e h).trans (congrArg _ he)
  have exists_point_coord := (bracket_antisymm f h).trans (congrArg _ hf)
  simp only [apply_eq_sum_subst, map_add, map_neg, map_smul, LinearMap.smul_apply, hEq6, hEqOfFEq, hBlockE, exists_point_coord, bracket_self, map_zero, smul_zero, add_zero, neg_zero]
  constructor <;> match_scalars <;> grind
end

theorem exists_rat_ne_of_eventually {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, p x) : ∃ q : ℚ, (q : ℝ) ≠ t ∧ p q := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨q, hLtQ, hQLt⟩ := exists_rat_btwn d
  exact ⟨q, hLtQ.ne', e ⟨c.trans hLtQ, hQLt⟩⟩
theorem auxiliary_bound_of_function_estimate {ι : Type} (T : Finset ι) (t κ : ι → ℝ) {t₀ level8 : ℝ} (k : 0 < level8) : ∃ s q : ℚ, 1 < level8 * (s / (t₀ - q)) ^ 2 ∧
    ∀ σ ∈ T, t σ ≠ t₀ → |κ σ * (s / (t σ - q)) ^ 2| < 1 := by
  obtain ⟨s, s0, hs⟩ := exists_rat_ne_of_eventually (t := 0) (p := fun s => ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - t₀) ^ 2)
    ((eventually_all_finset T).2 fun σ _ => eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.2 d)))
  have a : ∀ᶠ q in 𝓝 t₀, (t₀ - q) ^ 2 < level8 * s ^ 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    (by simpa using mul_pos k (sq_pos_of_ne_zero s0))
  have b : ∀ᶠ q in 𝓝 t₀, ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - q) ^ 2 := (eventually_all_finset T).2 fun σ m =>
    eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hs σ m d)
  obtain ⟨q, q0, h1, h2⟩ := exists_rat_ne_of_eventually (a.and b)
  refine ⟨s, q, ?_, fun σ m d => ?_⟩
  · rwa [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.2 q0.symm))]
  · rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) (h2 σ m d))).2 (h2 σ m d)

end PureShimura2.LT.A
