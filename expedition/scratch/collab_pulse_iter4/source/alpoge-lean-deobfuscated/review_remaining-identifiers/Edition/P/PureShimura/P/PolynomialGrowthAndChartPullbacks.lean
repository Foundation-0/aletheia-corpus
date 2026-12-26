/- Reading edition
Defines polynomial growth bounds for functions and matrix families, shows closure under
sums, products and determinants, and transfers growth and holomorphy between domain points
and shifted coordinate charts.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
import P.PureShimura.D.DifferentialBasisChangeAndAlgebraicity
import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.A.AnalyticMatricesAndEigenprojections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.J
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.heightSubmodule.P
open PureShimura2.W (directionalDeriv domainComplexDimension Int)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled)
open PureShimura2.N.ComplexStructureProjections (analyticAtSubalgebra)
open MvPolynomial (eval aeval)

section
variable {X : Type} {ν : X → ℝ} {a b n : ℕ} {φ ψ : X → ℂ} {A B : X → SquareMatrix n ℂ}
def HasPolyGrowth (ν : X → ℝ) (a : ℕ) (φ : X → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + |ν x|) ^ a
theorem HasPolyGrowth.const (z : ℂ) : HasPolyGrowth ν a fun _ => z :=
  ⟨‖z‖, norm_nonneg z, fun _ => le_mul_of_one_le_right (norm_nonneg z) (one_le_pow₀ (by simp))⟩
theorem HasPolyGrowth.add : HasPolyGrowth ν a φ → HasPolyGrowth ν a ψ → HasPolyGrowth ν a fun x => φ x + ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C + C', add_nonneg p p', fun x => (norm_add_le_of_le (h x) (h' x)).trans_eq (add_mul _ _ _).symm⟩
theorem HasPolyGrowth.mul : HasPolyGrowth ν a φ → HasPolyGrowth ν b ψ → HasPolyGrowth ν (a + b) fun x => φ x * ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C * C', mul_nonneg p p', fun x => (norm_mul_le_of_le (h x) (h' x)).trans_eq (by ring)⟩
theorem HasPolyGrowth.sum2 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, HasPolyGrowth ν a (f i)) (s : Finset ι) : HasPolyGrowth ν a fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f _ (fun _ _ => HasPolyGrowth.add) (HasPolyGrowth.const 0) fun i _ => h i
theorem HasPolyGrowth.abelianProd {ι : Type} {f : ι → X → ℂ} (h : ∀ i, HasPolyGrowth ν a (f i)) (s : Finset ι) : HasPolyGrowth ν (s.card * a) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasPolyGrowth.const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, mul_comm (f i _)]
                        exact ih.mul (h i)
def EntrywiseGrowth (ν : X → ℝ) (a : ℕ) (A : X → SquareMatrix n ℂ) : Prop := ∀ i j, HasPolyGrowth ν a fun x => A x i j
theorem EntrywiseGrowth.const (M : SquareMatrix n ℂ) : EntrywiseGrowth ν a fun _ => M := fun _ _ => HasPolyGrowth.const _
theorem EntrywiseGrowth.add (h : EntrywiseGrowth ν a A) (k : EntrywiseGrowth ν a B) : EntrywiseGrowth ν a fun x => A x + B x := fun i j => (h i j).add (k i j)
theorem EntrywiseGrowth.mul (h : EntrywiseGrowth ν a A) (k : EntrywiseGrowth ν b B) : EntrywiseGrowth ν (a + b) fun x => A x * B x :=
  fun i j => HasPolyGrowth.sum2 (fun l => (h i l).mul (k l j)) _
theorem EntrywiseGrowth.smul (h : EntrywiseGrowth ν a A) (b : ℕ) (z : ℂ) : EntrywiseGrowth ν (b + a) fun x => z • A x := fun i j => (HasPolyGrowth.const z).mul (h i j)
theorem EntrywiseGrowth.det (h : EntrywiseGrowth ν a A) : HasPolyGrowth ν (0 + n * a) fun x => (A x).det := by
  simp only [det_apply']
  exact HasPolyGrowth.sum2 (fun σ => (HasPolyGrowth.const _).mul (by simpa using HasPolyGrowth.abelianProd (fun i => h (σ i) i) Finset.univ)) _
variable {D : Datum2} {v : X → Vec2 D.n ℂ} (h : ∀ i, HasPolyGrowth ν a fun x => v x i)
include h
theorem EntrywiseGrowth.ad : EntrywiseGrowth ν a fun x => ad D.L ℂ (v x) := fun p q => by
  simp only [PureShimura2.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact HasPolyGrowth.sum2 (fun i => (h i).mul (HasPolyGrowth.const (a := 0) _)) _
theorem EntrywiseGrowth.e2 : EntrywiseGrowth ν (a + a) fun x => D.e2 (v x) := by
  have := ((EntrywiseGrowth.const 1).add ((EntrywiseGrowth.ad h).smul a 1)).add (zero_add (a + a) ▸ ((EntrywiseGrowth.ad h).mul (EntrywiseGrowth.ad h)).smul 0 2⁻¹)
  simp only [one_smul, ← sq] at this
  exact this
end

def AdaptedProfileScheme : Prop := ∀ (D : Datum2) (a : D.NilpotentConeData), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, IsAut2 D.L D.y₀ γ → act2 γ y ∈ a.set →
  ‖act2 γ y‖ ≤ C * (1 + ‖y‖)
theorem le_norm_of_mul_sq_eq {g g' : ℝ} {j : ℂ} (a : 0 < g) (b : g ≤ 1) (c : g' ≤ 1) (e : g' * ‖j‖ ^ 2 = g) : g ≤ ‖j‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖j‖]) (norm_nonneg j) |>.2
variable {D : Datum2} {M k : ℕ} {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ}
theorem exists_lower_bound_norm (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, 1 ≤ blockMinGram D y * (C * (1 + ‖y‖) ^ (D.n * 2)) := by
  have o : EntrywiseGrowth (fun y : Vec2 D.n ℝ => ‖y‖) 1 D.complexAdjoint := EntrywiseGrowth.ad fun i => ⟨1, zero_le_one, fun y => by
    simpa [permutationTags] using (norm_le_pi_norm y i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have a : EntrywiseGrowth (fun y : Vec2 D.n ℝ => ‖y‖) 2 D.bracket2 := by
    have := (((o.smul 1 I).add (o.mul o)).smul 0 2⁻¹).smul 0 (-1)
    simp only [neg_smul, one_smul, ← sq] at this
    exact this
  obtain ⟨C, p, h⟩ := ((((EntrywiseGrowth.const (a := 0) (D.bracket2 D.y₀)).mul a).mul (EntrywiseGrowth.const (a := 0) (D.bracket2 D.y₀))).add
    (EntrywiseGrowth.const (1 - D.bracket2 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero] at h
  exact ⟨C, p, fun y m => (blockMinGram_mul_det_lift_eq_one ch idealUnit m).ge.trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))⟩
theorem exists_polynomial_growth_bound2 (cn : ProjectiveThetaImageInvariance) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, ∀ x ∈ D.X, ‖D.idx5 (D.e2 Z) x‖ ≤ C * (1 + ‖Z‖) ^ (D.n * 2) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  have a : EntrywiseGrowth (fun q : Vec2 D.n ℂ × D.X => ‖q.1‖) (1 + 1) fun q => D.e2 q.1 := EntrywiseGrowth.e2 fun i => ⟨1, zero_le_one, fun q => by
    simpa using (norm_le_pi_norm q.1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have b : EntrywiseGrowth (fun q : Vec2 D.n ℂ × D.X => ‖q.1‖) (0 + 0) fun q => D.e2 (D.co D.y₀ q.2) := EntrywiseGrowth.e2 fun i => ⟨|C₀|, abs_nonneg _,
    fun q => (norm_le_pi_norm _ i).trans ((c0 _ q.2.2).2.2.2.2.trans (by simpa using le_abs_self C₀))⟩
  obtain ⟨C, p, h⟩ := (((((EntrywiseGrowth.const (a := 0) (D.bracket2 D.y₀)).mul a).mul b).mul (EntrywiseGrowth.const (a := 0) (D.bracket2 D.y₀))).add
    (EntrywiseGrowth.const (1 - D.bracket2 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero, Nat.reduceAdd] at h
  exact ⟨C, p, fun Z x m => h (Z, ⟨x, m⟩)⟩
theorem exists_poly_growth_bound2 (ch : N.BoundedFrobeniusPrime) (cn : ProjectiveThetaImageInvariance) (guardedPhi : SideFactorFamily) (p : 0 < M) (h : D.IsAutomorphicForm M k f) (a : D.NilpotentConeData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.set, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (D.n * 2 * k) := by
  obtain ⟨η, hEtaSpec, O, -, o', -, H⟩ := guardedPhi D M a a.K p a.hCompact2.1 a.hCompact2.2
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.hCompact2.1.image_of_continuousOn (((ch D).1 _ base_point_mem_domain).1.mono a.hCompact2.2))
    ).exists_bound_of_continuousOn (a1.continuousOn.mono (Set.prod_mono (FinitelyGeneratedOfDegree2.sub2 p hEtaSpec) o'))
  obtain ⟨B, hB⟩ := a.rowSchedule
  obtain ⟨C₂, p₂, g2⟩ := exists_polynomial_growth_bound2 (D := D) cn
  refine ⟨|C| * (C₂ * (2 * |B| + 2) ^ (D.n * 2)) ^ k, by positivity, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.coordVal fun j => I * t j‖ ≤ 2 * (|B| + ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    have hNormLe := (norm_le_pi_norm _ l).trans ((congrArg norm (add_sub_cancel_left y _).symm).trans_le
      (norm_sub_le_of_le (hB t t0 x hx _ tr) le_rfl))
    rw [show (a.coordVal fun j => I * t j) l = 2 * I * ((∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) l : ℝ) by
      simp only [Datum2.NilpotentConeData.coordVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_two]
    linarith [le_abs_self B]
  have n1 := (hC (_, D.co D.y₀ x) ⟨FinitelyGeneratedOfDegree2.exp_div_mem_closedBall_of_im_nonneg p z, x, hx, rfl⟩).trans (le_abs_self C)
  have hGBound := (g2 _ x (a.hCompact2.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.coordVal fun j => I * t j‖ ≤ (2 * |B| + 2) * (1 + ‖y‖) by nlinarith [abs_nonneg B, norm_nonneg y]) _) p₂)
  rw [← a2 x (a.hCompact2.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 hEtaSpec).trans_le (z j)) tr, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) hGBound k) (by positivity) (abs_nonneg C)).trans_eq ?_
  generalize 2 * |B| + 2 = u, 1 + ‖y‖ = v
  ring
theorem tagCoordMap (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (cn : ProjectiveThetaImageInvariance) (guardedPhi : SideFactorFamily) (intCast_mulVec_eq : FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (hyPolar : AdaptedProfileScheme) (p : 0 < M) (d : 3 ∣ M) (h : D.IsAutomorphicForm M k f) :
    ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (4 * D.n * k) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₁, p₁, g1⟩ := exists_lower_bound_norm (D := D) ch idealUnit
  obtain ⟨𝒞, f1, f2, -⟩ := intCast_mulVec_eq D M p d
  choose C C0 hC using exists_poly_growth_bound2 ch cn guardedPhi p h
  choose S hS using hyPolar D
  obtain ⟨C', hC'⟩ := (f1.image fun a => C a * (1 + S a) ^ (D.n * 2 * k)).bddAbove
  refine ⟨C' * C₁ ^ k, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i
  have b : ‖f (act2 γ y)‖ ≤ C' * (1 + ‖y‖) ^ (D.n * 2 * k) := (hC a _ q).trans (le_trans (by
    beta_reduce
    rw [mul_assoc (C a), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hS a y m γ g q, one_le_one_add_norm3 y]) _) (C0 a))
      (mul_le_mul_of_nonneg_right (hC' ⟨a, ha, rfl⟩) (by positivity)))
  have hChainLe := (g1 y m).trans (mul_le_mul_of_nonneg_right (le_norm_of_mul_sq_eq (c0 y m).1 (c0 y m).2.1 (c0 _ (arithmeticAction_mem_of_terms g m)).2.1 (finite_coord_valuations_below_one cn g m).2.2)
    (by positivity))
  rw [h.2 γ i y m, norm_mul, norm_pow, ← domainActionMatrix] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hChainLe (n := k))).trans ?_
  rw [mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

variable (c : ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility)
theorem derivation_mulVec_eq_fderiv2 (h : D.IsHolomorphicAtIdentity f) (hy : y ∈ D.X) (w : Fin c.N → ℂ) : directionalDeriv D (c.B *ᵥ w) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) w := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (((holomorphic_iff_chart c).1 h).differentiableAt (c.op.1.mem_nhds m)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • w) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
variable (y) in
def logDeriv2 : Set (Fin c.N → ℂ) := (c.cd y + ·) ⁻¹' c.Ω
variable (y) in
def ignoreExtra (f : Vec2 D.n ℝ → ℂ) (z : Fin c.N → ℂ) : ℂ := f (c.pt (c.cd y + z))
variable (y) in
def shiftedCoordEval (G : (Fin c.N → ℂ) → ℂ) (x : Vec2 D.n ℝ) : ℂ := G (c.cd x - c.cd y)
theorem shifted_domain_open_convex_bounded (hy : y ∈ D.X) : IsOpen (logDeriv2 y c) ∧ Convex ℝ (logDeriv2 y c) ∧ Bornology.IsBounded (logDeriv2 y c) ∧ 0 ∈ logDeriv2 y c :=
  ⟨c.op.1.preimage (by fun_prop), c.op.2.1.translate_preimage_right _,
    (isometry_add_left _).antilipschitz.isBounded_preimage c.op.2.2.1, show c.cd y + 0 ∈ c.Ω by rw [add_zero]; exact (c.bij.2 y hy).1⟩
theorem mem_shifted_domain_and_eval {x : Vec2 D.n ℝ} (hx : x ∈ D.X) : c.cd x - c.cd y ∈ logDeriv2 y c ∧ ignoreExtra y c f (c.cd x - c.cd y) = f x := by
  rw [logDeriv2, ignoreExtra, Set.mem_preimage, add_sub_cancel, (c.bij.2 x hx).2.1]; exact ⟨(c.bij.2 x hx).1, rfl⟩
theorem pullback_pushforward_eq {G : (Fin c.N → ℂ) → ℂ} {z} (h : z ∈ logDeriv2 y c) : ignoreExtra y c (shiftedCoordEval y c G) z = G z := by
  rw [ignoreExtra, shiftedCoordEval, (c.bij.1 _ h).2, add_sub_cancel_left]
theorem finite_dim (f : Vec2 D.n ℝ → ℂ) : fderiv ℂ (ignoreExtra y c f) 0 = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) :=
  (fderiv_comp_add_left (f := fun v => f (c.pt v)) (c.cd y)).trans (by rw [add_zero])
theorem differentiableOn_pullback (h : D.IsHolomorphicAtIdentity f) : DifferentiableOn ℂ (ignoreExtra y c f) (logDeriv2 y c) := ((holomorphic_iff_chart c).1 h).comp (by fun_prop) fun _ h => h
theorem holomorphic_pushforward {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (logDeriv2 y c)) : D.IsHolomorphicAtIdentity (shiftedCoordEval y c G) := (holomorphic_iff_chart c).2
  ((h.comp (f := (· - c.cd y)) (by fun_prop) fun v m => show c.cd y + (v - c.cd y) ∈ c.Ω by rwa [add_sub_cancel]).congr
    fun v m => by rw [shiftedCoordEval, (c.bij.1 v m).2]; rfl)
theorem analyticAt_of_differentiableOn (normExponent : FunctionalTranscendence.DefiningMatrixHeightBound) (hy : y ∈ D.X) {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (logDeriv2 y c)) : AnalyticAt ℂ G 0 := by
  obtain ⟨-, -, -, -, m⟩ := normExponent D c
  exact (((m _).1 (holomorphic_pushforward c h) _ (shifted_domain_open_convex_bounded c hy).2.2.2).comp (f := (c.cd y + ·)) (analyticAt_const.add analyticAt_id)).congr
    (((shifted_domain_open_convex_bounded c hy).1.eventually_mem (shifted_domain_open_convex_bounded c hy).2.2.2).mono fun _ => pullback_pushforward_eq c)
include hc ce
theorem growth_relation_of_poly_bound (hy : y ∈ D.X) (h : D.IsHolomorphicAtIdentity f) {C : ℝ} {a : ℕ} (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖x‖) ^ a) : HasHolomorphicBoundaryBound (logDeriv2 y c) a (ignoreExtra y c f) := by
  obtain ⟨C₁, C0, h1⟩ := FunctionalTranscendence.BoundedDomainChart.up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, hRPos, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  obtain ⟨S, hS⟩ := (shifted_domain_open_convex_bounded c hy).2.2.1.isCompact_closure.exists_bound_of_continuousOn (continuous_infDist_pt (logDeriv2 y c)ᶜ).continuousOn
  refine ⟨differentiableOn_pullback c h, |C| * (S + C₁ * (R + S)) ^ a, fun z m => ?_⟩
  have s1 := (le_abs_self _).trans (hS z (subset_closure m))
  have s0 : 0 ≤ infDist z (logDeriv2 y c)ᶜ := infDist_nonneg
  have s2 := ball_infDist_subset_compl (x := z) (s := (logDeriv2 y c)ᶜ)
  generalize infDist z (logDeriv2 y c)ᶜ = r at *
  refine (mul_le_mul_of_nonneg_right ((b _ (c.bij.1 _ m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add s1 ?_) a) (abs_nonneg C)
  rcases s0.eq_or_lt with rfl | p
  · rw [mul_zero]; positivity
  have q : 0 < R + S := by linarith
  have := h1 _ (FunctionalTranscendence.BoundedDomainChart.logDeriv2 c hc ce m).1 (r / (R + S)) (by positivity) ((div_le_one q).2 (by linarith)) (by
    rw [← map_smul, ← mulVec_smul, add_smul, one_smul, add_assoc]
    refine (FunctionalTranscendence.BoundedDomainChart.logDeriv2 c hc ce (not_not.1 (s2 ?_))).1
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ q]
    exact mul_lt_mul_of_pos_left ((hR _ m).trans_lt (by linarith)) p)
  rwa [(FunctionalTranscendence.BoundedDomainChart.logDeriv2 c hc ce m).2, ← div_le_iff₀ q, mul_comm, ← div_mul_eq_mul_div]
omit hc ce in
theorem poly_bound_of_growth_relation (hy : y ∈ D.X) (gatherAt : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω) {G} {a : ℕ}
    (h : HasHolomorphicBoundaryBound (logDeriv2 y c) a G) : ∃ C : ℝ, ∀ x ∈ D.X, ‖shiftedCoordEval y c G x‖ ≤ C * (1 + ‖x‖) ^ a := by
  obtain ⟨g, C, hC⟩ := h
  rcases (logDeriv2 y c)ᶜ.eq_empty_or_nonempty with e | e
  · obtain ⟨S, hS⟩ := (isCompact_of_isClosed_isBounded (isOpen_compl_iff.1 (e ▸ isOpen_empty))
      (shifted_domain_open_convex_bounded c hy).2.2.1).exists_bound_of_continuousOn g.continuousOn
    exact ⟨|S|, fun x m => ((hS _ (mem_shifted_domain_and_eval c (f := 0) m).1).trans (le_abs_self S)).trans
      (le_mul_of_one_le_right (abs_nonneg S) (one_le_pow₀ (one_le_one_add_norm3 x)))⟩
  obtain ⟨δ, δ0, -, hδ⟩ := gatherAt
  refine ⟨C / δ ^ a, fun x m => ?_⟩
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((le_infDist e (r := δ / (1 + ‖x‖))).2 fun u q => not_lt.1
    fun l => q (hδ _ (c.bij.2 x m).1 (by
      rwa [(c.bij.2 x m).2.1, mem_ball', dist_eq_norm, ← sub_sub, ← dist_eq_norm]))) a) (norm_nonneg _)).trans
        (hC _ (mem_shifted_domain_and_eval c (f := 0) m).1)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

end PureShimura2.SubdataAndModularForms.J
