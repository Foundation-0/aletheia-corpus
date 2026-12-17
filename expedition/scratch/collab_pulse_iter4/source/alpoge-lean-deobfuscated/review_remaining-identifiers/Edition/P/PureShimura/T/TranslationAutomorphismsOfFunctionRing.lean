/- Reading edition
Builds algebra automorphisms of the function ring from admissible real matrices acting by
slash translation, proves they intertwine coordinate derivations, and assembles the core
statements from chart hypotheses.
-/

import P.PureShimura.A.AnalyticFunctionFieldDerivations
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace PureShimura2.matrixSubring2.ModelTranslations
open Matrix Filter Topology Complex ChartDerivations2
open scaleFactor5 (LocalAlgebraicChart isChartAnalyticAt weightedPullback)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open EntrywiseAnalyticAt.P (mem_polynomialGrowth_of_eqOn)
variable {D : Datum2} (K : LocalAlgebraicChart D) (h : PointCountHypotheses) {g : SquareMatrix D.n ℝ} {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ}

theorem isAutomorphismMatrix_ofReal (a : hasFamilySizeWithAdvice D g) : N.isAutomorphismMatrix D (g.map ofReal) := ⟨ofRealHom.map_det g ▸ a.1.1.map ofRealHom, fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_sum, L.ad_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ofRealHom.mapMatrix (a.1.2 (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [mulVec_smul, L.ad_smul, L.ad_smul, mul_smul_comm, smul_mul_assoc, show (Pi.single i 1 : Vec2 D.n ℂ) = permutationTags (Pi.single i 1) from
    funext fun k => by by_cases c : k = i <;> simp [permutationTags, c], ← L.complexify_mulVec2, L.ad_complexify, L.ad_complexify]
  exact congrArg _ this⟩
section
include K h
theorem slash_eval_eq (a : hasFamilySizeWithAdvice D g) (f : Vec2 D.n ℝ → ℂ) (hy : y ∈ D.X) : weightedPullback D (g.map ofReal) 0 f y = f (g *ᵥ y) := by
  rw [weightedPullback, pow_zero, div_one, (h.hcLe2 D K _ (isAutomorphismMatrix_ofReal a) y hy _ (((h.cn D).2.1 g a).2 y hy)).1]
theorem hcLe2 (a : hasFamilySizeWithAdvice D g) (m : f ∈ D.polynomialGrowthFunctions) (hy : y ∈ D.X) : isChartAnalyticAt D (weightedPullback D (g.map ofReal) 0 f) y ∧
    ∀ x, K.directionalDerivative11 0 x (weightedPullback D (g.map ofReal) 0 f) y = weightedPullback D (g.map ofReal) 0 (K.directionalDerivative11 0 (g.map ofReal *ᵥ x) f) y :=
  (h.hcLe2 D K _ (isAutomorphismMatrix_ofReal a) y hy _ (((h.cn D).2.1 g a).2 y hy)).2.2.2 0 f (holomorphic h m (a.2 y hy))
theorem slash_mem_growth (a : hasFamilySizeWithAdvice D g) (m : f ∈ D.polynomialGrowthFunctions) : weightedPullback D (g.map ofReal) 0 f ∈ D.polynomialGrowthFunctions := by
  obtain ⟨C, k, b⟩ := m.2
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(h.it D _).1.2 fun y hy => (hcLe2 K h a m hy).1, |C| * (1 + A) ^ k, k, fun y hy => ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [slash_eval_eq K h a f hy, mul_assoc, ← mul_pow]
  exact (b _ (a.2 _ hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k)
    (by positivity) (abs_nonneg C))
theorem slash_lift_eval (a : hasFamilySizeWithAdvice D g) (F : R D) (p : D.X) : weightedPullback D (g.map ofReal) 0 (lift F) p.1 = F.1 ⟨_, a.2 _ p.2⟩ :=
  (slash_eval_eq K h a _ p.2).trans (lift_apply2 F ⟨_, a.2 _ p.2⟩)
end
def pullbackAlgHom2 (a : hasFamilySizeWithAdvice D g) : R D →ₐ[ℂ] R D where
  toFun F := ⟨fun p => F.1 ⟨_, a.2 _ p.2⟩, (mem_iff6 D).2 ⟨_, slash_mem_growth K h a (lift_mem F), funext (slash_lift_eval K h a F)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def pullbackAlgEquiv (a : hasFamilySizeWithAdvice D g) : R D ≃ₐ[ℂ] R D := .ofAlgHom (pullbackAlgHom2 K h a) (pullbackAlgHom2 K h ((h.cn D).2.1 g a).1)
  (AlgHom.ext fun F => ext_of_eval fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [nonsing_inv_mul _ a.1.1, one_mulVec]))))
  (AlgHom.ext fun F => ext_of_eval fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [mul_nonsing_inv _ a.1.1, one_mulVec]))))
theorem derivation_translate_comm (a : hasFamilySizeWithAdvice D g) (x : Vec2 D.n ℂ) (F : R D) : coordinateDerivation3 K h x (pullbackAlgEquiv K h a F) = pullbackAlgEquiv K h a (coordinateDerivation3 K h (g.map ofReal *ᵥ x) F) :=
  ext_of_eval fun p => (partial_apply_eq_fderiv h x _ (slash_mem_growth K h a (lift_mem F)) (slash_lift_eval K h a F) p).trans ((eq_fderiv (slash_mem_growth K h a (lift_mem F)) x p.2).symm.trans
    (((hcLe2 K h a (lift_mem F) p.2).2 x).trans (slash_eval_eq K h a _ p.2)))
include h in
theorem chartCoord_B_mulVec (w : Fin K.N → ℂ) (y : Vec2 D.n ℝ) : W K (K.B *ᵥ w) y = w := congrArg Prod.snd (((h.valuation_criterion_of_bound D K).2.1 (1, K.cd y)).2 w)
def transportedCoords {A : Type} [CommRing A] [Algebra ℂ A] (x : Vec2 D.n ℂ) (v : Fin K.N → A) : Fin K.N → A :=
  K.A.map (algebraMap ℂ A) *ᵥ ((1 - ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) +
    algebraMap ℂ A 2⁻¹ • ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) ^ 2) *ᵥ (algebraMap ℂ A ∘ x))
theorem algHom_shiftedX {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : Vec2 D.n ℂ) (v : Fin K.N → A) (q) :
    φ (transportedCoords K x v q) = transportedCoords K x (φ ∘ v) q := by
  simp only [transportedCoords, ad, mulVec, dotProduct, pow_two, mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_apply, one_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, map_add, map_sub, AlgHom.commutes, map_intCast,
    apply_ite φ, map_one, map_zero]
variable [IsDomain (R D)]
theorem derivation_basis_eval (x : Vec2 D.n ℂ) (q : Fin K.N) (p : D.X) : (coordinateDerivation3 K h x (basisElement K q)).1 p = W K x p.1 q := by
  have e : hTLeL K (fun y => K.cd y q) =ᶠ[𝓝 (K.cd p.1)] fun u => u q :=
    mem_of_superset (K.op.1.mem_nhds (chart_mem_domain p.2)) fun u hu => congrFun (K.bij.1 u hu).2 q
  exact (partial_apply_eq_fderiv h x _ (chart_coord_mem_functions K q) (fun _ => rfl) p).trans (by rw [e.fderiv_eq, (hasFDerivAt_apply q _).fderiv]; rfl)
theorem eq_of_agree_on_ring {u v : M D → M D} (π : M D →+* M D) (hu : ∀ a b, u (a * b) = π a * u b + π b * u a)
    (hWitness : ∀ a b, v (a * b) = π a * v b + π b * v a) (e : ∀ F, u (ι F) = v (ι F)) (a : M D) : u a = v a := by
  obtain ⟨F, G, n, w⟩ := exists_fraction_repr4 a
  have p := hu a (ι G)
  have q := hWitness a (ι G)
  rw [w] at p q
  rw [e, e, q] at p
  exact mul_left_cancel₀ ((map_ne_zero π).2 (iota_ne_zero n)) (add_left_cancel p).symm
theorem pull (a : hasFamilySizeWithAdvice D g) : ∃ π : M D ≃ₐ[ℂ] M D, ∀ b, (∀ x, derivationMap K h x (π b) = π (derivationMap K h (g.map ofReal *ᵥ x) b)) ∧
    ∀ y ∈ D.X, (π b ∈ CoordPolynomial D y ↔ b ∈ CoordPolynomial D (g *ᵥ y)) ∧ (π b ∈ CoordPolynomial D y → val y (π b) = val (g *ᵥ y) b) := by
  obtain ⟨π, e⟩ : ∃ π : M D ≃ₐ[ℂ] M D, ∀ F, π (ι F) = ι (pullbackAlgEquiv K h a F) :=
    ⟨IsFractionRing.algEquivOfAlgEquiv (pullbackAlgEquiv K h a), IsFractionRing.algEquivOfAlgEquiv_algebraMap _⟩
  refine ⟨π, fun b => ⟨fun x => eq_of_agree_on_ring (u := fun b => derivationMap K h x (π b)) (v := fun b => π (derivationMap K h _ b)) (π : M D →+* M D)
    (fun a b => by rw [map_mul, Derivation.leibniz]; rfl) (fun a b => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun F => by rw [e, coordDerivation_iota, coordDerivation_iota, e, derivation_translate_comm]) b, fun y hy => ?_⟩⟩
  have r : ∀ F G, DegreeCompatible y (π b) (pullbackAlgEquiv K h a F) (pullbackAlgEquiv K h a G) ↔ DegreeCompatible (g *ᵥ y) b F G := fun F G =>
    ⟨fun ⟨_, n, w⟩ => ⟨a.2 y hy, n, π.injective (by rw [map_mul, e, e, w])⟩, fun ⟨_, n, w⟩ => ⟨hy, n, by rw [← e, ← e, ← map_mul, w]⟩⟩
  have r' : π b ∈ CoordPolynomial D y → ∃ F G, DegreeCompatible (g *ᵥ y) b F G := fun m => by
    obtain ⟨F, G, w⟩ := m hy
    obtain ⟨F, rfl⟩ := (pullbackAlgEquiv K h a).surjective F
    obtain ⟨G, rfl⟩ := (pullbackAlgEquiv K h a).surjective G
    exact ⟨F, G, (r F G).1 w⟩
  exact ⟨⟨fun m _ => r' m, fun m => let ⟨F, G, w⟩ := m (a.2 y hy); mem_localRing2 ((r F G).2 w)⟩,
    fun m => let ⟨F, G, w⟩ := r' m; (val_eq_div ((r F G).2 w)).trans (val_eq_div w).symm⟩
include K h in
theorem exists_ratio_of_level_invariant (N k : ℕ) (hPos13 : 0 < N) (hThreeDvd3 : 3 ∣ N) (hK6 : 0 < k) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) (a : M D) (m : a ∈ CoordPolynomial D y)
    (i : ∀ γ ∈ D.level2 N, ∀ x ∈ D.X, a ∈ CoordPolynomial D x → a ∈ CoordPolynomial D (act2 γ x) → val (act2 γ x) a = val x a) : ∃ j f g, D.IsAutomorphicForm N (k * j) f ∧
      D.IsAutomorphicForm N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ CoordPolynomial D x → val x a * g x = f x := by
  obtain ⟨F, G, r⟩ := m hy
  have hRAux := ne_zero_of_eval_ne_zero3 r.2.1
  have inv : ∀ (γ : D.level2 N) x (hx : x ∈ D.X), lift F (act2 γ.1 x) * G.1 ⟨x, hx⟩ = F.1 ⟨x, hx⟩ * lift G (act2 γ.1 x) := fun γ x hx => by
    have c := (h.cn D).2.2.1 γ.1 (((L.canonical_heights_holds3 D N).1 _).1 γ.2).1
    have := mul_right_cancel₀ (mul_ne_zero hRAux ((map_ne_zero_iff _ (pullbackAlgEquiv K h c).injective).2 hRAux)) (a := pullbackAlgEquiv K h c F * G)
      (c := F * pullbackAlgEquiv K h c G) (ext_of_eval fun p => by
        show F.1 ⟨_, c.2 _ p.2⟩ * G.1 p * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩) = F.1 p * G.1 ⟨_, c.2 _ p.2⟩ * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩)
        by_cases z : G.1 p * G.1 ⟨_, c.2 _ p.2⟩ = 0
        · rw [z, mul_zero, mul_zero]
        have r₁ : DegreeCompatible p.1 a F G := ⟨p.2, left_ne_zero_of_mul z, r.2.2⟩
        have r₂ : DegreeCompatible (act2 γ.1 p.1) a F G := ⟨c.2 _ p.2, right_ne_zero_of_mul z, r.2.2⟩
        exact congrArg (· * _) ((div_eq_div_iff r₂.2.1 r₁.2.1).1 ((val_eq_div r₂).symm.trans
          ((i γ.1 γ.2 _ p.2 (mem_localRing2 r₁) (mem_localRing2 r₂)).trans (val_eq_div r₁)))))
    rw [lift_apply2 F ⟨act2 γ.1 x, c.2 _ hx⟩, lift_apply2 G ⟨act2 γ.1 x, c.2 _ hx⟩]
    exact congrArg (·.1 ⟨x, hx⟩) this
  obtain ⟨u, U, hU, -, hOrderAux⟩ := h.hOrderAux D N hPos13 hThreeDvd3 y hy
  obtain ⟨E, e, -⟩ := hOrderAux _ (lift_mem F)
  obtain ⟨E', e', t, -⟩ := hOrderAux _ (lift_mem G)
  obtain ⟨j, ⟨p, -, s⟩, ⟨p', -, s'⟩, n⟩ := ((tendsto_id.const_mul_atTop' hK6).eventually (e.and (e'.and
    ((t.tendsto_at (mem_of_mem_nhdsWithin hy hU)).eventually_ne ((lift_apply2 G ⟨y, hy⟩).trans_ne r.2.1))))).exists
  refine ⟨j, _, _, p, p', left_ne_zero_of_mul n, fun x hx m => ?_⟩
  have c : mk _ p.1 * G = F * mk _ p'.1 := ext_of_eval fun q => ((s q.1 q.2).mul_right (G.1 q)).unique ((congrArg (HasSum · _)
    (funext fun γ => (div_mul_eq_mul_div _ _ _).trans ((congrArg (· / _) (inv γ q.1 q.2)).trans (mul_div_assoc _ _ _)))).mpr
      ((s' q.1 q.2).mul_left (F.1 q)))
  obtain ⟨F', G', r'⟩ := m hx
  have := congrArg (evalAt5 D ⟨x, hx⟩) (cross_mul_eq r'.2.2 (F' := mk _ p.1) (G' := mk _ p'.1) (mul_right_cancel₀ (iota_ne_zero hRAux) (by
    rw [mul_right_comm, r.2.2, ← map_mul, ← map_mul, c])))
  rw [val_eq_div r', div_mul_eq_mul_div, div_eq_iff r'.2.1]
  exact this
theorem fderiv_val_pt {a : M D} {F G : R D} (r : DegreeCompatible y a F G) (w : Fin K.N → ℂ) :
    fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (derivationMap K h (K.B *ᵥ w) a) := by
  have hLiftF := differentiableAt_pullback (K := K) (lift_mem F) r.1
  have hLiftG := differentiableAt_pullback (K := K) (lift_mem G) r.1
  have e : ∀ F : R D, hTLeL K (lift F) (K.cd y) = F.1 ⟨y, r.1⟩ := fun F => (pullback_chart_eq r.1).trans (lift_apply2 F ⟨y, r.1⟩)
  have n := (e G).trans_ne r.2.1
  have : (fun u => val (K.pt u) a) =ᶠ[𝓝 (K.cd y)] hTLeL K (lift F) * (·⁻¹) ∘ hTLeL K (lift G) := by
    filter_upwards [hLiftG.continuousAt.eventually_ne n, K.op.1.mem_nhds (chart_mem_domain r.1)] with u z hu
    have l := fun F : R D => lift_apply2 F ⟨_, (K.bij.1 u hu).1⟩
    exact (val_eq_div ⟨(K.bij.1 u hu).1, (l G).symm.trans_ne z, r.2.2⟩).trans (congrArg₂ (· / ·) (l F).symm (l G).symm)
  rw [this.fderiv_eq, (hLiftF.hasFDerivAt.mul ((hasDerivAt_inv n).comp_hasFDerivAt _ hLiftG.hasFDerivAt)).fderiv, val_eq_div (represents_derivation h _ r)]
  simp only [map_sub, map_mul, evalAt_apply3, coordDerivation_apply, chartCoord_B_mulVec K h, ← e F, ← e G, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring
theorem selectCoordinateBlock (x : Vec2 D.n ℂ) (a : M D) : derivationMap K h x a = ∑ q, derivationMap K h x (ι (basisElement K q)) * derivationMap K h (K.Bᵀ q) a :=
  eq_of_agree_on_ring (u := derivationMap K h x) (v := fun a => ∑ q, derivationMap K h x (ι (basisElement K q)) * derivationMap K h (K.Bᵀ q) a) (.id _)
    (fun a b => by rw [Derivation.leibniz]; rfl) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) (fun F => by
    simp only [coordDerivation_iota, ← map_mul, ← map_sum]
    refine congrArg _ (ext_of_eval fun p => ?_)
    rw [← evalAt_apply3 p (∑ _, _), map_sum, coordDerivation_apply, pi_eq_sum_univ' (W K x p.1), map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, evalAt_apply3, evalAt_apply3, derivation_basis_eval, coordDerivation_apply, show K.Bᵀ q = K.B *ᵥ Pi.single q 1 from (mulVec_single_one _ q).symm, chartCoord_B_mulVec K h,
      map_smul, smul_eq_mul]) a
theorem periodVariable (x : Vec2 D.n ℂ) (q : Fin K.N) : derivationMap K h x (ι (basisElement K q)) = transportedCoords K x (fun q => ι (basisElement K q)) q := by
  rw [coordDerivation_iota, show coordinateDerivation3 K h x (basisElement K q) = transportedCoords K x (basisElement K) q from ext_of_eval fun p => (derivation_basis_eval K h x q p).trans (Eq.trans (by
    rw [W, Datum2.e2, L.ad_neg, neg_sq, ← sub_eq_add_neg]; rfl) (algHom_shiftedX K (evalAt5 D p) x (basisElement K) q).symm)]
  exact algHom_shiftedX K (IsScalarTower.toAlgHom ℂ (R D) (M D)) x (basisElement K) q
omit [IsDomain (R D)]
theorem core_statements_holds (it : scaleFactor5.ChartAnalyticityLaws) (valuation_criterion_of_bound : scaleFactor5.valuationModelCriterion) (hcLe2 : scaleFactor5.torsionLevelFromThreeBounds) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hOrderAux : EntrywiseAnalyticAt.HasPermutationExpansion) : matrixSubring2.ChartDerivations2 := fun D K =>
  have h : PointCountHypotheses := ⟨it, valuation_criterion_of_bound, hcLe2, cn, hOrderAux⟩
  have : IsDomain (R D) := ChartDerivations2.hermitianDomain2 h
  ⟨{ M := M D, O := CoordPolynomial D, val := val, ξ := derivationMap K h, v := fun q => ι (basisElement K q), monoElt := coordDerivation_commutator h, ch := selectCoordinateBlock K h
     periodVariable := fun x => funext fun q => (periodVariable K h x q).trans (by rw [transportedCoords, map_inv₀, map_ofNat])
     hom := fun y hy => ⟨⟨ε hy, fun _ => rfl⟩, chartCoord_regular_val hy, exists_regular_multiplier hy, fun a m => let ⟨_, _, r⟩ := m hy
       ⟨inv_mem_localRing r, fun x => mem_localRing2 (represents_derivation h x r), (eventually_val_eq_div K r).mono fun _ ⟨_, e, _⟩ => mem_localRing2 e, val_chart_analytic h K r, eq_zero_of_eventually_val h K r, fderiv_val_pt K h r⟩⟩
     pull := fun _ => pull K h, denominator_mul_inv_height_pow_le := fun f a g b => exists_quotient_element f g a b, exists_ratio_of_level_invariant := exists_ratio_of_level_invariant K h }⟩
end PureShimura2.matrixSubring2.ModelTranslations
