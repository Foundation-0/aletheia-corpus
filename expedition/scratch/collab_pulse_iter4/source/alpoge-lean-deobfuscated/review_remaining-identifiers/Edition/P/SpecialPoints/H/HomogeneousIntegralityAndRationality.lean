/- Reading edition
Derives a degree cutoff for homogeneous equations and uses integrality and uniqueness of
projection fibers to represent forms as quotients of homogeneous polynomials.
-/

import P.SpecialPoints.T.TorsionValueReductionStatements
import P.SpecialPoints.E.EffectiveIntegralClosureTheorem
import P.PureShimura.W.WeightedConeChartsAndRationality
import P.PureShimura.P.ProjectiveHeightBoundsForModularForms
import P.PureShimura.W.WronskianCuspSmallnessAndRegularity
import P.PureShimura.G.GenericPointsAndIntegralityCriteria
import P.PureShimura.C.CongruenceIndexAndProjectiveAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
open PureShimura2 PureShimura2.Datum2 MvPolynomial Matrix PureShimura2.W.Closure4 PureShimura2.ModelValuationsAndHeights.A PureShimura2.ModelValuationsAndHeights.K PureShimura2.SubdataAndModularForms.FieldPredicate2 PureShimura2.EntrywiseAnalyticAt.P Filter Topology
open W (Int IsNondegenerate2 domainComplexDimension)
open SubdataAndModularForms.U (exists_common_denominator_of_finite cone_rename_of_unit_weights)
theorem hIL : HomogeneousEquationDegreeCutoff := by
  intro e Δ A κ _ Y z V hVInput hd ⟨M, ind⟩ x hx j P hP v
  classical
  have : IsDomain (CoordinateRing5 Y 1 z) := cone_ring_isDomain hVInput (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨a, nn⟩ := K.IsPlaneNorm.exists_linear_proj_coeffs (Y := Y) (z := z) hd
  refine vanishes_iff_zero_on_closure.1 ((cone_hom_eq_zero_iff_of_weightedHom hP).2 v) x (by_contra fun n => ?_)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (nn.eval2 (blockProjectionMatrix a x ∘ some)).toFinset.image fun v => LinearMap.ker (dotProductBilin ℂ ℂ (v - x))) fun m => by
      obtain ⟨v, v1, v2⟩ := Finset.mem_image.1 m
      exact n (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => v2.ge (Submodule.mem_top (x := w))) ▸ ((Set.Finite.mem_toFinset _).1 v1).1))
  obtain ⟨-, n, n1, H, hHCondition, hHConclusion⟩ := squareZeroMap hd _ ((algebraicIndependent_iff2 (Y := Y) (u := z) (g := L fun p => M p.1 p.2) (linearForm_isHomogeneous_one3 _)).2 (by
    simp only [eval_linearForm2]; exact ind)) 1 (L (replaceNoneCoord a b)) (fun o => by rw [weights_one_eq_one]; exact linearForm_isHomogeneous_one3 _ o) nn
  have hH := aeval_linearForm_isHomogeneous (replaceNoneCoord a b) (show H.IsHomogeneous n by simpa only [weights_one_eq_one, mul_one, IsHomogeneous] using hHCondition.hom)
  obtain ⟨w, hWCondition, hWEstimate⟩ := up (L (replaceNoneCoord a b)) (fun T t s => nn T t fun j => s (some j)) (blockProjectionMatrix (replaceNoneCoord a b) x) fun F hF => by
    obtain ⟨G, rfl⟩ := (hHConclusion F).1 hF
    rw [map_mul, ← eval_aeval_linearForm, hx n n1 _ hH ((cone_hom_eq_zero_iff_of_weightedHom hH).1 ((hHConclusion H).2 dvd_rfl)), zero_mul]
  simp only [eval_linearForm2] at hWEstimate
  refine hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
    ⟨hWCondition, funext fun j => hWEstimate (some j)⟩))) (show (w - x) ⬝ᵥ b = 0 from ?_))
  rw [dotProduct_comm, dotProduct_sub]
  exact sub_eq_zero.2 (hWEstimate none)

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {z : A → κ → ℂ} {f : A → ℂ}
theorem rational_coord_of_unique_fibers {u : A → Option κ → ℂ} [IsDomain (CoordinateRing5 Y (optionWeights k) u)] (all : ∀ T, approxClosure T → (∀ i, toCoordinateRing4 Y (optionWeights k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, toCoordinateRing4 Y (optionWeights k) u (rename some R) ≠ 0 → ∃ x ∈ natSmulCancels Y (optionWeights k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ transport2 Y (optionWeights k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, toCoordinateRing4 Y (optionWeights k) u (rename some Q) ≠ 0 ∧
        toCoordinateRing4 Y (optionWeights k) u (X none) * toCoordinateRing4 Y (optionWeights k) u (rename some Q) = toCoordinateRing4 Y (optionWeights k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = toCoordinateRing4 Y (optionWeights k) u := ⟨_, rfl⟩
  have unitaryLieAlgebra : Function.Surjective Φ.toRingHom := hΦ ▸ cone_hom_surjective
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ natSmulCancels Y (optionWeights k) u, eval x P = 0 := fun P => hΦ ▸ cayley_eq_iff
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (CoordinateRing5 Y (optionWeights k) u) := ⟨isIntegral_of_generates_closure _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (CoordinateRing5 Y (optionWeights k) u) := .of_surjective Φ unitaryLieAlgebra
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (CoordinateRing5 Y (optionWeights k) u)
  haveI : Module.Finite S (CoordinateRing5 Y (optionWeights k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, hrZeroCond, H⟩ := exists_common_denominator_of_finite S (CoordinateRing5 Y (optionWeights k) u)
  obtain ⟨x, x1, hEvalNeZero, hXConclusion⟩ := pt R (by rw [← hΦ]; exact fun z => hrZeroCond (Subtype.ext z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CoordinateRing5 Y (optionWeights k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective unitaryLieAlgebra
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne hEvalNeZero) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have e3 : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := hXConclusion (fun o => ψ' (Φ (X o))) (fun P z => by rw [← e3, (pi P).2 z, map_zero])
      (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (unitaryLieAlgebra.forall.2 fun P => (e3 P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩
theorem denominator_mul_inv_height_pow_le {u : A → Option κ → ℂ} [IsDomain (CoordinateRing5 Y (optionWeights k) u)] (all : ∀ T, approxClosure T → (∀ i, toCoordinateRing4 Y (optionWeights k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, toCoordinateRing4 Y (optionWeights k) u (rename some R) ≠ 0 → ∃ x ∈ natSmulCancels Y (optionWeights k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ transport2 Y (optionWeights k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := rational_coord_of_unique_fibers all pt
  have hAux := cone_rename_of_unit_weights (Y := Y) (w := optionWeights k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, toCoordinateRing_eq_zero_iff, map_sub, map_mul, sub_eq_zero, hAux, hAux] at e
  rw [Ne, toCoordinateRing_eq_zero_iff, hAux] at q0
  obtain ⟨i, -, y, hy⟩ := exists_top_coeff_of_cone_ne_zero Y 1 (u · ∘ some) Q q0
  rw [cone_coeff2] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, aeval_homogeneous Y (optionWeights k) u (j := k) (isWeightedHomogeneous_X ℂ (optionWeights k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, cone_coeff2, cone_coeff2] at this
omit [Fintype κ] in
theorem exists_nonzero_multiple_in_subalgebra {σ 𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial σ ℂ →ₐ[ℂ] 𝔄) (unitaryLieAlgebra : Function.Surjective Φ) (ι : κ → σ)
    (al : ∀ T, approxClosure T → (∀ i, Φ (X (ι i)) ∈ T) → ∀ x, x ∈ T) {χ} (c : Φ χ ≠ 0) : ∃ h q, Φ (rename ι h) ≠ 0 ∧ Φ (rename ι h - χ * q) = 0 := by
  obtain ⟨⟨_, h, rfl⟩, h0, q, hq⟩ := (isIntegral_of_generates_closure _ al (Φ.comp (rename ι)).range (fun i => ⟨⟨_, X i, rfl⟩, congrArg Φ (rename_X _ i)⟩)
    (Φ χ)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero c)
  obtain ⟨q, rfl⟩ := unitaryLieAlgebra q
  exact ⟨h, q, fun e => h0 (Subtype.ext e), by rw [map_sub, map_mul]; exact sub_eq_zero.2 hq⟩
theorem integral_of_linear_coordinates {τ : Type} [Fintype τ] {M : Matrix τ κ ℂ} (h : Int Y Set.univ k f fun y => M *ᵥ z y) : Int Y Set.univ k f z := by
  obtain ⟨P, p1, p2, hStep16⟩ := h
  refine ⟨P.map (aeval (L fun p => M p.1 p.2)).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map]
    exact aeval_linearForm_isHomogeneous _ (p2 m).1
  · rw [Polynomial.eval₂_map]
    exact (congrArg (P.eval₂ · _) (RingHom.ext (eval_aeval_linearForm _ _))).trans (hStep16 y m)
theorem norm_bound_of_integral (h : Int Y Set.univ k f z) (n : ∀ y ∈ Y, z y ≠ 0) : ∃ C : ℝ, ∀ y ∈ Y, ‖f y‖ ≤ C * ‖z y‖ ^ k := by
  obtain ⟨P, p1, p2, hStep16⟩ := h
  obtain ⟨C, c⟩ := ModelValuationsAndHeights.V.boundedStepPoints P p1 0
  obtain ⟨ε, e0, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 c
  refine ⟨C / ε ^ k, fun y m => ?_⟩
  have z0 := norm_pos_iff.2 (n y m)
  have l : ‖((ε / ‖z y‖ : ℝ) : ℂ)‖ = ε / ‖z y‖ := Complex.norm_of_nonneg (div_pos e0 z0).le
  have := c (x := ((ε / ‖z y‖ : ℝ) : ℂ) • z y) (by rw [mem_closedBall_zero_iff, norm_smul, l, div_mul_cancel₀ _ z0.ne']) _
    ((W.liftData7.hScale9 (RingHom.id ℂ) (fun m => (p2 m).1) _ (f y) (z y)).trans (mul_eq_zero_of_right _ (hStep16 y m)))
  rwa [norm_mul, norm_pow, l, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos z0 k), ← le_div_iff₀' (pow_pos e0 k),
    ← div_mul_eq_mul_div] at this
omit [Fintype κ] in
theorem integral_of_monic_relation {n : ℕ} {p : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (p i).IsHomogeneous ((n - i) * k))
    (e : ∀ y ∈ Y, f y ^ n + ∑ i, eval (z y) (p i) * f y ^ (i : ℕ) = 0) : Int Y Set.univ k f z := by
  refine ModularFunctionBounds.GradedRelations.hint (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt p)) fun y m l _ => ?_
  rw [← mul_zero ((l ^ k) ^ n), ← e y m, mul_add, Finset.mul_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [eval_smul_of_isHomogeneous11 (h i), mul_comm _ k, pow_mul, ← pow_sub_mul_pow (l ^ k) i.2.le]
  ring
end

variable {D : Datum2} {M w r j d δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {f g : Vec2 D.n ℝ → ℂ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ}
variable (D M w z) in
structure SeparatingHomogeneousCoordinates : Prop where
  m0 : 0 < M
  base_ad_cube_mul_vec : 3 ∣ M
  w0 : 0 < w
  coordForm : ∀ i, D.IsAutomorphicForm M w (z · i)
  ne : ∀ y ∈ D.X, z y ≠ 0
  rowSchedule : ∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, Siegel2.NonzeroScalarProportional (z x) (z x') → ∃ γ ∈ D.level2 M, x' = act2 γ x
theorem SeparatingHomogeneousCoordinates.ev (S : SeparatingHomogeneousCoordinates D M w z) {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous j) : D.IsAutomorphicForm M (w * j) fun y => eval (z y) P := by
  exact homogeneous_eval_weighted (wt := 1) (by simpa using S.coordForm) h
theorem SeparatingHomogeneousCoordinates.hyPolar (S : SeparatingHomogeneousCoordinates D M w z) (hf : D.IsAutomorphicForm M (w * j) f) : ModelValuationsAndHeights.K.depth4 M w z (optionWeights j) (fun y o => o.elim (f y) (z y)) some := by
  exact ⟨fun o => by cases o; exacts [hf, by simpa using S.coordForm _], fun _ => rfl, fun _ _ => rfl⟩
variable (c : complementDigitSum D β cd)
include c
theorem le_of_le_on_nonvanishing_locus {a b : Vec2 D.n ℝ → ℝ} (ha : ContinuousOn a D.X) (hb : ContinuousOn b D.X) (hg : D.IsHolomorphicAtIdentity g) (hStepAux5 : ∃ y ∈ D.X, g y ≠ 0)
    (h : ∀ y ∈ D.X, g y ≠ 0 → a y ≤ b y) : ∀ y ∈ D.X, a y ≤ b y := by
  intro y m
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := hStepAux5
  have o := c.op.mem_nhds (c.inv y m).1
  have t : ∀ a : Vec2 D.n ℝ → ℝ, ContinuousOn a D.X → Tendsto (fun v => a (ModelValuationsAndHeights.point2 D β v)) (𝓝 (cd y)) (𝓝 (a y)) := fun a ha =>
    ((ha.comp c.cp fun v q => (c.mem v q).1).continuousAt o).tendsto.mono_right (congrArg (fun x => 𝓝 (a x)) (c.inv y m).2).le
  refine le_of_tendsto_of_tendsto_of_frequently (t a ha) (t b hb) fun n => scaled_C_zero_add_beta_le_C_zero_aux ?_
  rw [← (c.inv x x1).2]
  refine (c.hAnalytic2 hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.intCast_mulVec_eq.isPreconnected (c.inv y m).1 ?_ (c.inv x x1).1
  filter_upwards [n, o] with v a q
  exact by_contra fun e => a (h _ (c.mem v q).1 e)
theorem SeparatingHomogeneousCoordinates.exists_quotient_of_integral (S : SeparatingHomogeneousCoordinates D M w z) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hEntrywiseAnalytic : EntrywiseAnalyticAt.automorphicFormsClosure) (hDivMul5 : ModularFunctionBounds.HolomorphicDivision2) {R 𝒟 : MvPolynomial (Fin r) ℂ} (hR : R.IsHomogeneous (δ + d))
    (hDenomDef : 𝒟.IsHomogeneous δ) (d0 : ∃ y ∈ D.X, eval (z y) 𝒟 ≠ 0)
    (h : Int {y ∈ D.X | eval (z y) 𝒟 ≠ 0} Set.univ d (fun y => eval (z y) R / eval (z y) 𝒟) z) :
    ∃ φ, D.IsAutomorphicForm M (w * d) φ ∧ ∀ y ∈ D.X, eval (z y) R = φ y * eval (z y) 𝒟 := by
  obtain ⟨C, hC⟩ := norm_bound_of_integral h fun y m => S.ne y m.1
  have a := S.ev hR
  have b := S.ev hDenomDef
  have hContinuousNormPow : ContinuousOn (fun y => C * ‖z y‖ ^ d) D.X :=
    continuousOn_const.mul ((continuousOn_pi.2 fun i => c.continuous_level_four_map (S.coordForm i).1.1).norm.pow d)
  obtain ⟨q, hQCondition, hQRelation⟩ := hDivMul5 _ _ _ _ c.op c.intCast_mulVec_eq.isPreconnected (c.holomorphic.1 a.1.1) (c.holomorphic.1 b.1.1)
    (d0.elim fun y m => ⟨_, (c.inv y m.1).1, by rw [(c.inv y m.1).2]; exact m.2⟩) fun v m => ⟨_, by
      filter_upwards [((hContinuousNormPow.comp c.cp fun v q => (c.mem v q).1).continuousAt (c.op.mem_nhds m)).eventually_lt continuousAt_const
        (lt_add_one _), c.op.mem_nhds m] with x l o
      exact (le_of_le_on_nonvanishing_locus c (c.continuous_level_four_map a.1.1).norm (hContinuousNormPow.mul (c.continuous_level_four_map b.1.1).norm) b.1.1 d0 (fun y m n => (div_le_iff₀ (norm_pos_iff.2 n)).1
        ((norm_div _ _).ge.trans (hC y ⟨m, n⟩))) _ (c.mem x o).1).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))⟩
  have e : ∀ y ∈ D.X, eval (z y) R = q (cd y) * eval (z y) 𝒟 := fun y m => by simpa only [(c.inv y m).2] using hQRelation _ (c.inv y m).1
  have ho : D.IsHolomorphicAtIdentity fun y => q (cd y) := c.holomorphic.2 (hQCondition.congr fun v m => by rw [(c.mem v m).2])
  have hQCompMem : (fun y => q (cd y)) ∈ D.polynomialGrowthFunctions := by
    choose K k hk using fun i => (S.coordForm i).1.2
    refine ⟨ho, |C| * (∑ i, |K i|) ^ d, (∑ i, k i) * d, fun y m => (le_of_le_on_nonvanishing_locus c (c.continuous_level_four_map ho).norm hContinuousNormPow b.1.1 d0 (fun y m n => by
      simpa only [e y m, mul_div_cancel_right₀ _ n] using hC y ⟨m, n⟩) y m).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hk i y m).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))) d) (by positivity) (abs_nonneg _)
  refine ⟨_, ⟨hQCompMem, fun γ m y x => ?_⟩, e⟩
  have hMembershipConsequence := SubdataAndModularForms.IsFreeSeparatingTheta.isAut_unipotent_real ((ModularFunctionBounds.GradedRelations.grading_rep S.m0 S.base_ad_cube_mul_vec).1 m)
  refine (div_eq_iff (pow_ne_zero _ (finite_coord_valuations_below_one cn hMembershipConsequence x).1)).1 (sub_eq_zero.1 ((c.eq_zero_of_eventually_zero_convex ((relMatrix D).sub_mem (((hEntrywiseAnalytic D).2.2 γ (w * d) _ hMembershipConsequence).1 hQCompMem) hQCompMem).1
    b.1.1 fun y x => ?_).resolve_right (fun n => d0.elim fun y m => m.2 (n y m.1)) y x)) |>.trans (mul_comm _ _)
  have hUnitAtX := (finite_coord_valuations_below_one cn hMembershipConsequence x).1
  have e1 := e _ (arithmeticAction_mem_of_terms hMembershipConsequence x)
  rw [show eval _ R = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ _ * eval _ R from a.2 γ m y x, show eval _ 𝒟 = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ _ * eval _ 𝒟 from
    b.2 γ m y x, e y x, mul_add, pow_add, mul_assoc, mul_left_comm (q _)] at e1
  simp only [Pi.sub_apply, EntrywiseAnalyticAt.certificateBoxes]
  field_simp
  linear_combination -(mul_left_cancel₀ (pow_ne_zero _ hUnitAtX) e1)
omit c in
theorem all_mem_of_integral_coordinates {r' k : ℕ} {u : _ → Option (Fin r) → ℂ} {θ : _ → Fin r' → ℂ} (hyPolar : ModelValuationsAndHeights.K.depth4 M w z (optionWeights j) u some) (w0 : 0 < w)
    (it : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f z) (hCoordSpec12 : ∀ i, D.IsAutomorphicForm M k (θ · i)) (T) (t : approxClosure T)
    (s : ∀ i, toCoordinateRing4 D.X (Sum.elim (fun o => w * optionWeights j o) fun _ => k) (fun y => Sum.elim (u y) (θ y)) (X (.inl (some i))) ∈ T) (x) : x ∈ T := by
  have hXWeightedHomogeneous := isWeightedHomogeneous_X ℂ (Sum.elim (fun o : Option (Fin r) => w * optionWeights j o) fun _ : Fin r' => k)
  have x1 := fun i => hXWeightedHomogeneous (.inl (some i))
  simp only [Sum.elim_inl, hyPolar.one, mul_one] at x1
  refine gen T (fun o => ?_) x
  cases o with
  | inl o =>
    refine mem_of_integral_homogeneous (a := w) (k := optionWeights j o) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := hXWeightedHomogeneous (.inl o)
      rwa [Sum.elim_inl] at this
    · simp only [eval_X, Sum.elim_inl, hyPolar.eq]
      exact it _ _ (hyPolar.coordForm o)
  | inr i =>
    refine mem_of_pow_mem4 t w0 ?_
    rw [← map_pow (toCoordinateRing4 D.X _ _)]
    refine mem_of_integral_homogeneous (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := (hXWeightedHomogeneous (.inr i)).pow w
      rwa [Sum.elim_inr, smul_eq_mul] at this
    · simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, hyPolar.eq]
      exact it _ _ (homogeneous_pow3 (hCoordSpec12 i) w)
theorem SeparatingHomogeneousCoordinates.exists_principal_open_in_image2 (S : SeparatingHomogeneousCoordinates D M w z) (hThetaBase : ThetaBaseExistence) (it : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (hyPolar : ModelValuationsAndHeights.K.depth4 M w z (optionWeights j) u some) : ∃ h i, (∃ x ∈ natSmulCancels D.X (optionWeights j) u, eval (x ∘ some) h ≠ 0) ∧ ∀ x ∈ transport2 D.X (optionWeights j) u,
      eval (x ∘ some) h ≠ 0 → x ∈ natSmulCancels D.X (optionWeights j) u ∧ x (some i) ≠ 0 := by
  obtain ⟨r', θ, 𝒯, b⟩ := hThetaBase D M S.m0 S.base_ad_cube_mul_vec
  obtain ⟨k, hKPos, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hKPos.ne'
  have hCoordSpec12 : ∀ i, D.IsAutomorphicForm M (k + 1) (θ · i) := fun i => by simpa using (hk 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  have := c.hermitianDomain2 (k := 1) (wt := Sum.elim (fun o => w * optionWeights j o) fun _ => k + 1) (u := fun y => Sum.elim (u y) (θ y)) fun o => by
    rw [one_mul]
    cases o
    exacts [hyPolar.coordForm _, hCoordSpec12 _]
  have al := all_mem_of_integral_coordinates hyPolar S.w0 it hCoordSpec12
  obtain ⟨T, t1, t2⟩ := b.model.ratIndicator _ base_point_mem_domain
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (b.model.ne _ base_point_mem_domain)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 (S.ne _ base_point_mem_domain)
  obtain ⟨h, q, h0, hq⟩ := exists_nonzero_multiple_in_subalgebra (toCoordinateRing4 D.X (Sum.elim (fun o => w * optionWeights j o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) cone_hom_surjective
    (fun i => .inl (some i)) al (χ := X (.inl (some i₁)) * (X (.inr i₀) * ∏ i ∈ T, X (.inr i))) fun e => by
      have := cayley_eq_iff.1 e _ ⟨_, base_point_mem_domain, 1, rfl⟩
      simp only [map_mul, map_prod, eval_X, one_pow, one_mul, Sum.elim_inl, Sum.elim_inr, hyPolar.eq] at this
      exact mul_ne_zero hi₁ (mul_ne_zero hi₀ t2) this
  rw [cayley_eq_iff] at hq
  refine ⟨h, i₁, by_contra fun n => h0 (cayley_eq_iff.2 ?_), fun x a e => ?_⟩
  · rintro _ ⟨y, m, l, rfl⟩
    rw [eval_rename]
    refine by_contra fun e => n ⟨_, ⟨y, m, l ^ w, rfl⟩, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, pow_mul l w] at e ⊢
    exact e
  have := up (Y := D.X) (w := Sum.elim (fun o => w * optionWeights j o) fun _ : Fin r' => k + 1) (u := fun y => Sum.elim (u y) (θ y))
    fun o : Option (Fin r) => (X (Sum.inl o) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ)
  obtain ⟨v, v1, v2⟩ := this (fun T t s => al T t fun i => s (some i)) x fun F hF => a F (by
    rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l S.w0
    have := cayley_eq_iff.1 hF _ ⟨y, hy, l, rfl⟩
    rw [eval_aeval13] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this)
  simp only [eval_X] at v2
  obtain rfl : v ∘ .inl = x := funext v2
  have e2 := v1 _ hq
  rw [map_sub, sub_eq_zero, eval_rename, show (v ∘ fun i => Sum.inl (some i)) = (v ∘ .inl) ∘ some from rfl] at e2
  have e3 := e2.symm.trans_ne e
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at e3
  exact ⟨inl_mem_of_theta_nonvanishing hyPolar b.model (fun j f a => (hk j f).1 a) v1 e3.1.1 (Function.ne_iff.2 ⟨i₀, e3.1.2.1⟩) ⟨T, t1, e3.1.2.2⟩, e3.1.1⟩
theorem SeparatingHomogeneousCoordinates.extra_coord_homogeneous_quotient (S : SeparatingHomogeneousCoordinates D M w z) (hDistLe6 : ThetaBaseExistence) (it : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (hyPolar : ModelValuationsAndHeights.K.depth4 M w z (optionWeights j) u some) : ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧
      (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧ ∀ y ∈ D.X, u y none * eval (z y) Q = eval (z y) P := by
  simp only [show ∀ y, z y = u y ∘ some from fun y => funext fun i => (hyPolar.eq y i).symm]
  obtain ⟨h, i₁, ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, hh⟩ := S.exists_principal_open_in_image2 c hDistLe6 it hyPolar
  have := c.hermitianDomain2 hyPolar.coordForm
  refine denominator_mul_inv_height_pow_le (fun T t s => gen T fun o => mem_of_integral_homogeneous (a := 1) (k := optionWeights j o) (g := fun i => X (some i))
    (fun i => isWeightedHomogeneous_X ℂ (optionWeights j) (some i)) (by rw [one_mul]; exact isWeightedHomogeneous_X ℂ (optionWeights j) o)
    (by simpa only [eval_X, hyPolar.eq] using it _ _ (hyPolar.coordForm o)) t s) fun R hrZeroCond => ?_
  obtain ⟨_, ⟨y, m, l, rfl⟩, e1⟩ : ∃ x ∈ natSmulCancels D.X (optionWeights j) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! n
    rw [← cayley_eq_iff, map_mul] at n
    exact mul_ne_zero hrZeroCond (fun e => scaled_C_zero_add_beta_le_C_zero_aux (by rw [← eval_rename]; exact cayley_eq_iff.1 e x x1)) n
  rw [map_mul, mul_ne_zero_iff] at e1
  refine ⟨_, ⟨y, m, l, rfl⟩, e1.1, fun x' a e => ?_⟩
  obtain ⟨⟨y', m', l', rfl⟩, n1⟩ := hh x' a (by rw [e, ← eval_rename]; exact e1.2)
  have hPointwiseEq := congrFun e
  simp only [Function.comp, hyPolar.one, hyPolar.eq, pow_one] at hPointwiseEq n1
  have hFactorsNeZero := mul_ne_zero_iff.1 ((hPointwiseEq i₁).symm.trans_ne n1)
  have hDenomNeZero := left_ne_zero_of_mul n1
  obtain ⟨γ, a1, rfl⟩ := S.sep y m y' m' ⟨l / l', div_ne_zero hFactorsNeZero.1 hDenomNeZero,
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hPointwiseEq, mul_div_cancel_left₀ _ hDenomNeZero]⟩
  have hCoordEq := hPointwiseEq i₁
  rw [show z _ i₁ = _ * z y i₁ from (S.coordForm i₁).2 γ a1 y m, ← mul_assoc, mul_left_inj' hFactorsNeZero.2] at hCoordEq
  exact funext fun o => by rw [show u _ o = _ * u y o from (hyPolar.coordForm o).2 γ a1 y m, ← hCoordEq, mul_pow, pow_mul, mul_assoc]
theorem SeparatingHomogeneousCoordinates.form_homogeneous_quotient (S : SeparatingHomogeneousCoordinates D M w z) (hDistLe6 : ThetaBaseExistence) (it : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f z) (hf : D.IsAutomorphicForm M (w * j) f) :
    ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y * eval (z y) Q = eval (z y) P := by
  simpa only [Option.elim_none] using S.extra_coord_homogeneous_quotient c hDistLe6 it (S.hyPolar hf)

end PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
