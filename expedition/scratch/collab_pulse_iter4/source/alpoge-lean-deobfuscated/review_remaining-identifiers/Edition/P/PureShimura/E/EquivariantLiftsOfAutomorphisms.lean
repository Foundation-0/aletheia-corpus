/- Reading edition
Studies determinants and eigenvalues of matrices restricted by a projector, then lifts
automorphisms of a subdomain to compatible automorphisms of the ambient domain by
generating from exponentials of adjoint actions.
-/

import P.PureShimura.I.IntertwinerAlgebraAndSubdomainEmbeddings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A Filter Topology
open NormedSpace (exp)
open W (FrameworkConditions)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (liftToGenericFiber E base_point_mem_domain)
open N (isAutomorphismMatrix movesTo)
open Z.Lattice5 (map_ofReal movesTo_map_ofReal familySize_mul)

section
variable {n : ℕ} {P A B : SquareMatrix n ℂ}
theorem det_restrict_mul (p : P * P = P) (b : P * B * P = B * P) : (liftToGenericFiber P (A * B)).det = (liftToGenericFiber P A).det * (liftToGenericFiber P B).det := by
  rw [← det_mul, ← EntrywiseAnalyticAt.P.lift_mul_of_idempotent p]
  exact congrArg det (EntrywiseAnalyticAt.P.liftToGenericFiber_congr (by simp only [mul_assoc] at b ⊢; rw [b]))
theorem exists_root_of_pow_eq {μ : ℂ} : μ ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (b := A *ᵥ _)]
theorem root_of_restricted_charpoly_cases (p : P * P = P) (a : P * A * P = A * P) {μ : ℂ} (m : μ ∈ (liftToGenericFiber P A).charpoly.roots) :
    μ = 1 ∨ ∃ v ≠ 0, P *ᵥ v = v ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, v0, e⟩ := exists_root_of_pow_eq.1 m
  have k := congrArg (P *ᵥ ·) e
  simp only [liftToGenericFiber, a, mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, p, mul_one, sub_self, add_zero, mulVec_smul] at k
  rw [liftToGenericFiber, a, add_mulVec, k, sub_mulVec, one_mulVec] at e
  refine (smul_eq_zero.1 (show (μ - 1) • (P *ᵥ v - v) = 0 by linear_combination (norm := module) e)).imp sub_eq_zero.1 fun f => ?_
  rw [← mulVec_mulVec, sub_eq_zero.1 f] at k
  exact ⟨v, v0, sub_eq_zero.1 f, k⟩
theorem det_restrict_mem_of_eigenvalues (S : Submonoid ℂ) (p : P * P = P) (a : P * A * P = A * P) (h : ∀ μ v, v ≠ 0 → A *ᵥ v = μ • v → μ ∈ S) :
    (liftToGenericFiber P A).det ∈ S := by
  rw [det_eq_prod_roots_charpoly]
  exact multiset_prod_mem _ fun μ m => (root_of_restricted_charpoly_cases p a m).elim (· ▸ one_mem S) fun ⟨v, v0, _, e⟩ => h μ v v0 e
end
theorem induction_on_exp_ad2 {H : Datum2} {P : SquareMatrix H.n ℝ → Prop} (o : P 1) (m : ∀ g x, P g → P (g * exp (ad H.L ℝ x))) {g : SquareMatrix H.n ℝ} (hg : g ∈ FrameworkConditions H) :
    P g := by
  refine (isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a ha => ?_) (fun _ _ _ _ _ _ p r => r ∘ p)
    one_mem_component hg) o
  have u := (isAut_of_mem_component ha).1.1
  have c : Tendsto (a⁻¹ * ·) (𝓝[FrameworkConditions H] a) (𝓝 1) :=
    ((continuous_const.matrix_mul continuous_id).tendsto' a 1 (nonsing_inv_mul a u)).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (controlled_approx_of_same_point univ_mem), self_mem_nhdsWithin] with b k hb
  obtain ⟨x, -, e⟩ := k (isAut_of_mem_component (mul_mem_component (inv_mem_component ha) hb)).1
  obtain rfl : a * exp (ad H.L ℝ x) = b := by rw [e, mul_nonsing_inv_cancel_left _ _ u]
  exact ⟨m a x, fun p => by simpa only [mul_assoc, ad_neg, exp_mul_exp_neg, mul_one] using m _ (-x) p⟩

variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : Vec2 D.n ℝ} {q : ℝ} {x y : Vec2 H.n ℝ} {a b : ℕ} {g k : SquareMatrix D.n ℝ}
  {g' k' : SquareMatrix H.n ℝ}
def IsAdInvariantProjection (D : Datum2) {m : ℕ} (φ : Matrix (Fin D.n) (Fin m) ℂ) (P : SquareMatrix D.n ℂ) : Prop :=
  P * P = P ∧ ∀ Z, P * ad D.L ℂ (φ *ᵥ Z) * P = ad D.L ℂ (φ *ᵥ Z) * P
structure Lift (H D : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : Vec2 D.n ℝ) (a b : ℕ) (g : SquareMatrix D.n ℝ) (g' : SquareMatrix H.n ℝ) : Prop where
  hZero5 : hasFamilySizeWithAdvice D g ∧ hasFamilySizeWithAdvice H g'
  intertwines : g * φ = φ * g' ∧ g *ᵥ z = z
  j : ∀ y ∈ H.X, realScaledPeriod D g (φ *ᵥ y + z) ^ b = realScaledPeriod H g' y ^ a
  st : ∀ P, IsAdInvariantProjection D (φ.map ofReal) P → P * g.map ofReal * P = g.map ofReal * P ∧ (liftToGenericFiber P (g.map ofReal)).det = 1
  cm : ∀ T, scaleFactor5.SpanProjection.IsAdCompatible D T → g * T = T * g
theorem mulVec_affine_eq (i : g * φ = φ * g' ∧ g *ᵥ z = z) (y : Vec2 H.n ℝ) : g *ᵥ (φ *ᵥ y + z) = φ *ᵥ g' *ᵥ y + z := by
  rw [mulVec_add, intertwines_mulVec i.1, i.2]
namespace IsEquivariantEmbedding2
variable (h : IsEquivariantEmbedding2 H D φ z q)
include h
theorem mul (l : Lift H D φ z a b g g') (m : Lift H D φ z a b k k') : Lift H D φ z a b (g * k) (g' * k') where
  hZero5 := ⟨familySize_mul l.hZero5.1 m.hZero5.1, familySize_mul l.hZero5.2 m.hZero5.2⟩
  intertwines := ⟨mul_intertwine3 l.intertwines.1 m.intertwines.1, by rw [← mulVec_mulVec, m.intertwines.2, l.intertwines.2]⟩
  j y hy := by
    rw [realScaledPeriod, realScaledPeriod, complexMatrix_mul, complexMatrix_mul, point_map_mul_real m.hZero5.1 (h.mem y hy), point_map_mul_real m.hZero5.2 hy, mul_pow, mul_pow, m.j y hy, mulVec_affine_eq m.intertwines]
    exact congrArg (· * _) (l.j _ (m.hZero5.2.2 y hy))
  st P p := by
    rw [complexMatrix_mul, det_restrict_mul p.1 (m.st P p).1, (m.st P p).2, (l.st P p).2, mul_assoc, mul_assoc, ← (m.st P p).1]
    exact ⟨by simp only [← mul_assoc, (l.st P p).1], mul_one _⟩
  cm T t := by rw [mul_assoc, m.cm T t, ← mul_assoc, l.cm T t, mul_assoc]
theorem ex (x : Vec2 H.n ℝ) : exp (ad D.L ℝ (φ *ᵥ x)) * φ = φ * exp (ad H.L ℝ x) ∧ exp (ad D.L ℝ (φ *ᵥ x)) *ᵥ z = z :=
  ⟨exp_mem_subalgebra (intertwinerSubalgebra φ) (h.hom x), funext fun i => by
    have : _ * _ = _ * _ := exp_mem_subalgebra (intertwinerSubalgebra (replicateCol (Fin 1) z)) (A := ad D.L ℝ (φ *ᵥ x)) (B := 0)
      (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun (h.domainActionMatrix x) i).trans (by simp))
    rw [NormedSpace.exp_zero, Matrix.mul_one] at this
    exact congrFun (congrFun this i) 0⟩
variable (cn : ProjectiveThetaImageInvariance) (bs : D.y₀ = φ *ᵥ H.y₀ + z) (exists_fourth_roots : b * q = a)
include cn bs exists_fourth_roots
theorem lift_exp_ad2 (x : Vec2 H.n ℝ) : Lift H D φ z a b (exp (ad D.L ℝ (φ *ᵥ x))) (exp (ad H.L ℝ x)) := by
  have d := exp_isOneParamSubgroup (ad D.L ℝ (φ *ᵥ x))
  have d' := exp_isOneParamSubgroup (ad H.L ℝ x)
  rw [← ad_complexify] at d d'
  rw [complexify_mulVec2] at d
  refine ⟨⟨exp_ad_preserves_domain D _, exp_ad_preserves_domain H _⟩, h.ex x, fun y hy => ?_, fun P p => ?_, fun T t => exp_mem_subalgebra (intertwinerSubalgebra T) (t _)⟩
  · simpa only [one_smul, realScaledPeriod] using h.automorphy_factor_pow_eq cn bs exists_fourth_roots d d' hy fun t _ => by
      rw [← ad_smul, ← ad_smul, ← mulVec_smul]
      exact ⟨map_ofReal (exp_ad_preserves_domain D _).1, map_ofReal (exp_ad_preserves_domain H _).1, _, movesTo_map_ofReal (exp_ad_preserves_domain H _) hy,
        mulVec_affine_eq (h.ex (t • x)) y ▸ movesTo_map_ofReal (exp_ad_preserves_domain D _) (h.mem y hy)⟩
  let S : Subalgebra ℝ (SquareMatrix D.n ℝ × SquareMatrix D.n ℝ) :=
    { carrier := {M | P * M.1.map ofReal * P = M.1.map ofReal * P}
      mul_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 * N.1).map _ * P = (M.1 * N.1).map _ * P by
        rw [complexMatrix_mul, mul_assoc, mul_assoc, ← v]; simp only [← mul_assoc, u]
      add_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 + N.1).map _ * P = (M.1 + N.1).map _ * P by
        rw [Matrix.map_add _ ofReal_add, mul_add, add_mul, add_mul, u, v]
      algebraMap_mem' := fun c => show P * (diagonal fun _ => c).map _ * P = (diagonal fun _ => c).map _ * P by
        rw [diagonal_map ofReal_zero, ← smul_one_eq_diagonal]; simp [p.1] }
  have s : ∀ t : ℝ, _ * _ = _ * _ := fun t => exp_mem_subalgebra S (A := t • ad D.L ℝ (φ *ᵥ x)) (B := t • 0) (S.smul_mem (x := (ad D.L ℝ (φ *ᵥ x), 0))
    (show _ * _ = _ * _ by rw [← ad_complexify, complexify_mulVec2]; exact p.2 _) t)
  have t := hasDerivAt_det_restricted_flow d (show P * 1 * P = P by rw [mul_one, p.1])
  replace t := t.congr_deriv (exists_pth_power_decomp (((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ P).comp
    (LinearMap.mulRight ℂ 1)))).comp ((adLinear D.L ℂ).comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change trace (P * (ad D.L ℂ (_ *ᵥ _) * 1) * P) = 0
      rw [← intertwines_mulVec (h.ad_complexified_intertwines u).1, ad_bracket_eq_commutator, mul_one, mul_sub, sub_mul, trace_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← p.2,
        ← p.2 u, sub_eq_zero]
      simp only [← mul_assoc]
      rw [trace_mul_comm _ P, trace_mul_comm _ P]
      simp only [← mul_assoc, p.1]
      rw [mul_assoc, trace_mul_comm, ← mul_assoc]) (permutationTags x))
  simp only [mul_one] at t
  have := constantLift (ψ := fun t => (liftToGenericFiber P ((exp (t • ad D.L ℝ (φ *ᵥ x))).map ofReal)).det) fun u _ => ⟨_, t, fun v =>
    (congrArg (fun M => (liftToGenericFiber P M).det) (d.2.1 v u)).trans (det_restrict_mul p.1 (s u))⟩
  exact ⟨by simpa only [one_smul] using s 1, by simpa [liftToGenericFiber, p.1] using this⟩
theorem lift (m : g' ∈ FrameworkConditions H) : ∃ g, Lift H D φ z a b g g' :=
  induction_on_exp_ad2 (P := fun g' => ∃ g, Lift H D φ z a b g g') ⟨_, by simpa only [ad_zero, NormedSpace.exp_zero] using h.lift_exp_ad2 cn bs exists_fourth_roots 0⟩
    (fun _ x ⟨_, l⟩ => ⟨_, h.mul l (h.lift_exp_ad2 cn bs exists_fourth_roots x)⟩) m
theorem blockMinGram (hy : y ∈ H.X) : blockMinGram D (φ *ᵥ y + z) ^ b = blockMinGram H y ^ a := by
  obtain ⟨v, -, rfl, -⟩ := exists_nonzero_coeff base_point_mem_domain hy
  have l := h.lift_exp_ad2 cn bs exists_fourth_roots v
  have p := norm_sq_scaledPeriod_mul_gram l.hZero5.1 (h.mem _ base_point_mem_domain)
  have r := norm_sq_scaledPeriod_mul_gram l.hZero5.2 base_point_mem_domain
  rw [mulVec_affine_eq l.intertwines, EntrywiseAnalyticAt.blockMinGram.eq_1 D (φ *ᵥ H.y₀ + z), ← bs, point_map_basepoint_one cn base_point_mem_domain, bs, norm_one] at p
  rw [EntrywiseAnalyticAt.blockMinGram.eq_1 H H.y₀, point_map_basepoint_one cn base_point_mem_domain, norm_one] at r
  rw [eq_inv_of_mul_eq_one_right p, eq_inv_of_mul_eq_one_right r, inv_pow, inv_pow, pow_right_comm, ← norm_pow, l.j _ base_point_mem_domain,
    norm_pow, pow_right_comm]
end IsEquivariantEmbedding2
end PureShimura2.ModularFunctionBounds.logDisc
