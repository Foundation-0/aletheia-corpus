/- Reading edition
Transfers bounded fibers, growth bounds and separating equations along injective linear
maps and surjections, and assembles these with level bounds into the second branch
reduction.
-/

import P.SpecialSubvarieties.T.ThetaDataAxiomsAndReductions
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.R.RationalSubspaceRealSpans
import P.MixedShimura.C.CoordinateDependenceAndPolynomialCounts
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.MixedShimura.P.ProjectiveClosedSetTransfer
import P.MixedShimura.P.PolydiscCauchyFormulaAndAnalyticity

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp.LinearPullbackTransfer
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial Filter Topology Set MixedShimura2.ProjectiveTransfer
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (coordForm)
open MixedShimura2 (co siegelBlockMatrices PreservesUpper)
open GrowthBounds (CoordDual E IsCutOutByHomogeneousEquations Le)
open PureShimuraBounds2.B (StepFiber)
open ZilberPink3.A (levelStepCount)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A A' κ κ' : Type} [Fintype κ] [Fintype κ'] {Y S W : Set A} {W' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {δ ω k : ℕ}
  (L : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ))
omit [Fintype κ'] in
theorem pull {P : MvPolynomial κ' ℂ} (h : CoordDual univ δ P) : ∃ P', CoordDual univ δ P' ∧ ∀ x, eval x P' = eval (L x) P := by
  classical
  obtain ⟨⟨k, a, b⟩, -⟩ := h
  refine ⟨eval₂Hom C (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) P, ⟨⟨k, a, one_mul k ▸ b.eval₂ _ _ (isHomogeneous_C κ) fun _ =>
    .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, fun x => RingHom.congr_fun (f := (eval x).comp _)
      (ringHom_ext (fun _ => by simp) fun i => ?_) P⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]
omit [Fintype κ] in
theorem cutOut_of_separating (s : W ⊆ Y) (h : ∀ p ∈ Y, p ∉ W → ∃ P, CoordDual univ δ P ∧ eval (θ p) P ≠ 0 ∧ ∀ q ∈ W, eval (θ q) P = 0) : IsCutOutByHomogeneousEquations Y θ univ δ W :=
  ⟨{P | CoordDual univ δ P ∧ ∀ q ∈ W, eval (θ q) P = 0}, fun _ => And.left, Subset.antisymm (fun p m => ⟨s m, fun _ u => u.2 p m⟩)
    fun p m => by_contra fun n => let ⟨P, a, b, c⟩ := h p m.1 n; b (m.2 P ⟨a, c⟩)⟩
theorem eval_eq_zero_iff_of_orthogonal2 {P : MvPolynomial κ ℂ} (h : CoordDual univ δ P) {x y} (p : NonzeroScalarProportional x y) : eval y P = 0 ↔ eval x P = 0 :=
  let ⟨⟨k, _, a⟩, b⟩ := h; eq_zero_iff_of_proportional (θ := id) (f := fun x => eval x P) ⟨k, P, a, b, rfl⟩ p
theorem fiber_bound_of_optimal {𝒯} (fx : GrowthBounds.IsTrivialOn) (normExponent : Siegel2.F.ImportedModel Y θ 𝒯) (hS : Siegel2.F.Subvariety2 Y (coordForm θ) S) (hω : Fintype.card κ + 2 ≤ ω)
    (hd : ZilberPink3.CoordinateRelationDegreeBound θ (Siegel2.F.dim Y (coordForm θ) S) ω S) (l : W ⊆ S) (on : ∀ p ∈ S, ∃ z ∈ W, NonzeroScalarProportional (θ z) (θ p)) :
    StepFiber W θ ((ω ^ levelStepCount (Fintype.card κ) + 1) ^ levelStepCount (Fintype.card κ)) := fun U F P hF hP => by
  have sY := closed_subset_ambient hS.1
  have n0 := (fx.hNSucc _ _ _ (fx.hFieldInput _ _ _ _ _ normExponent).1).1
  have cl : ∀ Z, Siegel2.F.Closed2 S (coordForm θ) Z ↔ Siegel2.F.Closed2 Y (coordForm θ) Z ∧ Z ⊆ S := fun Z => ⟨fun h => ⟨closed_of_separating_functions ((closed_subset_ambient h).trans sY) fun p m n =>
    (em (p ∈ S)).elim (fun s => exists_separator_of_closed h s n) fun s => (exists_separator_of_closed hS.1 m s).imp fun _ z => ⟨z.1, fun q u => z.2.1 q (closed_subset_ambient h u), z.2.2⟩,
      closed_subset_ambient h⟩, fun h => closed_of_separating_functions h.2 fun p m n => exists_separator_of_closed h.1 (sY m) n⟩
  have hRestrictIff : ∀ Z ⊆ S, Siegel2.F.Subvariety2 S (coordForm θ) Z ↔ Siegel2.F.Subvariety2 Y (coordForm θ) Z := fun Z s => ⟨fun h => ⟨((cl Z).1 h.1).1, h.2.1,
    fun A B a b u => (h.2.2 (A ∩ S) (B ∩ S) ((cl _).2 ⟨n0 _ _ a hS.1, inter_subset_right⟩) ((cl _).2 ⟨n0 _ _ b hS.1, inter_subset_right⟩)
      fun p m => (u m).imp (⟨·, s m⟩) (⟨·, s m⟩)).imp (·.trans inter_subset_left) (·.trans inter_subset_left)⟩,
    fun h => ⟨(cl Z).2 ⟨h.1, s⟩, h.2.1, fun A B a b => h.2.2 A B ((cl A).1 a).1 ((cl B).1 b).1⟩⟩
  have hModelOnS : Siegel2.F.ImportedModel S θ 𝒯 := ⟨fun p m => normExponent.ne p (sY m), fun p m => normExponent.ratIndicator p (sY m), fun x x0 c h => by
    obtain ⟨p, m, q⟩ := normExponent.image x x0 c fun k P a b => h k P a fun τ t => b τ (sY t)
    refine ⟨p, by_contra fun n => ?_, q⟩
    obtain ⟨_, ⟨k, P, a, e, rfl⟩, b, d⟩ := exists_separator_of_closed hS.1 m n
    exact d ((eval_eq_zero_iff_of_orthogonal2 ⟨⟨k, le_rfl, a⟩, e⟩ q).1 (h k P a b))⟩
  rw [← show Siegel2.F.dim S (coordForm θ) S = Siegel2.F.dim Y (coordForm θ) S from congrArg sSup (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => and_congr_left (hRestrictIff _))] at hd
  have n1 := fx.hNSucc _ _ _ (fx.hFieldInput _ _ _ _ _ hModelOnS).1
  have hK6 : ω ≤ ω ^ levelStepCount (Fintype.card κ) := Nat.le_self_pow ((by positivity : 0 < _).trans_le (ZilberPink3.A.thirty_two_sq_le_step_count _)).ne' ω
  have hPreimageBound : IsCutOutByHomogeneousEquations S θ univ (ω ^ levelStepCount (Fintype.card κ) + 1) {p ∈ S | θ p ∈ U} := cutOut_of_separating (sep_subset _ _) fun p m n => by
    obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem fun u => n ⟨m, u⟩
    obtain ⟨Q, c, d⟩ := pull (LinearMap.pi fun _ : Unit => f) ⟨⟨1, Nat.le_add_left _ _, isHomogeneous_X ℂ ()⟩, fun _ => trivial⟩
    exact ⟨Q, c, ((d _).trans (eval_X _)).trans_ne a, fun q u => ((d _).trans (eval_X _)).trans (b u.2)⟩
  have cc : Siegel2.F.Closed2 S (coordForm θ) {p ∈ S | θ p ∈ U} := closed_of_separating_functions (sep_subset _ _) fun p m n => by
    obtain ⟨𝒢, a, e⟩ := hPreimageBound
    obtain ⟨Q, b, d⟩ : ∃ Q ∈ 𝒢, eval (θ p) Q ≠ 0 := by_contra fun z => n (e.ge ⟨m, fun Q b => by_contra fun d => z ⟨Q, b, d⟩⟩)
    obtain ⟨⟨k, -, u⟩, v⟩ := a Q b
    exact ⟨_, ⟨k, Q, u, v, rfl⟩, fun q t => (e.le t).2 Q b, d⟩
  have hPointProp := fun {p} m => inter_linear_conditions hModelOnS.ne (p := p) m
  have i : ∀ {x Z}, Siegel2.F.Closed2 S (coordForm θ) Z → x ∈ Z → {q ∈ S | NonzeroScalarProportional (θ x) (θ q)} ⊆ Z := fun c u q v => (mem_closed_of_proportional c (closed_subset_ambient c u) v.1 v.2).2 u
  refine ((ncard_coe_finset P).symm.trans_le (ncard_le_ncard_of_injOn (fun x => {q ∈ S | NonzeroScalarProportional (θ x) (θ q)}) (fun x u => ?_)
    (fun x u y v e => (hP x u).2.2 y v (e.ge ⟨l (hP y v).1, proportional_refl _⟩).2) (n1.2.1 _ cc).1)).trans
      (ZilberPink3.A.maximal_components_count_le fx hModelOnS (ZilberPink3.A.effective_bound_of_degree fx hModelOnS ((hRestrictIff S subset_rfl).2 hS) hω hd) le_rfl (hω.trans (hK6.trans (Nat.le_succ _))) hPreimageBound).1
  have m := l (hP x u).1
  have m0 : x ∈ {q ∈ S | NonzeroScalarProportional (θ x) (θ q)} := ⟨m, proportional_refl _⟩
  refine ⟨⟨⟨hPointProp m, ⟨x, m0⟩, fun A B a b t => (t m0).imp (i a) (i b)⟩, i cc ⟨m, (hP x u).2.1⟩⟩, fun Z z t => ?_⟩
  obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := (n1.2.2.1 ((fun y => {q ∈ S | NonzeroScalarProportional (θ y) (θ q)}) '' (F ∩ W)) ((F.finite_toSet.inter_of_left _).image _)
    (forall_mem_image.2 fun y v => hPointProp (l v.2))).2 Z z.1 fun p b => by
      obtain ⟨q, c, d⟩ := on p (z.2 b).1
      obtain ⟨y, theta_mem_projective_cone, y2, hDimSplit⟩ := hF q c ((mem_closed_of_proportional cc (l c) (z.2 b).1 d).1 (z.2 b)).2
      exact ⟨_, ⟨y, ⟨theta_mem_projective_cone, y2⟩, rfl⟩, i (hPointProp (l y2)) ⟨l c, hDimSplit⟩ ⟨(z.2 b).1, d⟩⟩
  exact w.trans (i (hPointProp m) ((mem_closed_of_proportional (hPointProp m) (l v.2) m (w (t m0)).2).1 m0))
variable {L} (i : Function.Injective L) {φ : A' → A} (m : ∀ z ∈ W', φ z ∈ W ∧ θ' z = L (θ (φ z)))
include i
omit [Fintype κ] [Fintype κ'] in
theorem proj_equiv_map_iff {x y} : NonzeroScalarProportional (L x) (L y) ↔ NonzeroScalarProportional x y := exists_congr fun s => and_congr_right fun _ => by rw [← map_smul, i.eq_iff]
include m
theorem heights_bounded_comp {u : A → ℂ} (h : IsHomogeneousOfDegree W θ k u) : IsHomogeneousOfDegree W' θ' k fun z => u (φ z) := by
  obtain ⟨π, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨h, C, c⟩ := h
  refine ⟨fun x a y b s t => h _ (m x a).1 _ (m y b).1 s (i (by rw [map_smul, ← (m x a).2, ← (m y b).2, t])),
    |C| * ‖π.toContinuousLinearMap‖ ^ k, fun x a => (c _ (m x a).1).trans ?_⟩
  rw [mul_assoc, ← mul_pow, (m x a).2]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (LinearMap.congr_fun e _)).symm.trans_le
    (π.toContinuousLinearMap.le_opNorm _)) k) (by positivity) (abs_nonneg C)
omit [Fintype κ] [Fintype κ'] in
theorem fiber_bound_of_surj (on : ∀ x ∈ W, ∃ z ∈ W', φ z = x) (h : StepFiber W θ δ) : StepFiber W' θ' δ := fun U F P hF hP => by
  classical
  have p : ∀ x ∈ P, ∀ y ∈ P, NonzeroScalarProportional (θ (φ x)) (θ (φ y)) → x = y := fun x u y v t => (hP x u).2.2 y v (by
    rwa [(m x (hP x u).1).2, (m y (hP y v).1).2, proj_equiv_map_iff i])
  rw [← Finset.card_image_of_injOn (f := φ) fun x u y v e => p x u y v (e ▸ proportional_refl _)]
  refine h (U.comap L) (F.image φ) _ (fun x u v => ?_) (Finset.forall_mem_image.2 fun x u => ⟨(m x (hP x u).1).1,
    Submodule.mem_comap.2 ((m x (hP x u).1).2 ▸ (hP x u).2.1), Finset.forall_mem_image.2 fun y v t => congrArg φ (p x u y v t)⟩)
  obtain ⟨z, w, rfl⟩ := on x u
  obtain ⟨y, theta_mem_projective_cone, y2, hDimSplit⟩ := hF z w ((m z w).2.symm ▸ Submodule.mem_comap.1 v)
  exact ⟨_, Finset.mem_image_of_mem _ theta_mem_projective_cone, (m y y2).1, by rwa [(m y y2).2, (m z w).2, proj_equiv_map_iff i] at hDimSplit⟩
end

def point2 : Datum2 := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 0, Subsingleton.elim _ _,
  (Subsingleton.elim 1 _).subst (motive := PosDef) PosDef.one⟩
theorem exists_separating_coordDual (hThetaData3 : ThetaBaseExistence) (main_reduction : ExpansionContextExists) (l1 : SpecialSubvarietyAxioms) (theta_base_compat : RationalPeriodMapAtLevel) (sep : TorsionReductionRigidity) {g r M Δ k : ℕ} (lv : ZilberPink3.logT 7 g M) {𝔥} {T : CoordinateFamily (g + r)}
    (ad : MixedShimura2.IsAdmissibleExtension 𝔥 T) {u : CoordinateFamily (g + r) → ℂ} (fb : StepFiber (MixedShimura2.lieLocus 𝔥 T) (co M) Δ) (hK6 : 0 < k)
    (hAnalytic2 : ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → CoordinateFamily (g + r)) v, (∀ i j, AnalyticAt ℂ (fun v => Φ v i j) v) →
      (∀ᶠ v in 𝓝 v, Φ v ∈ MixedShimura2.lieLocus 𝔥 T) → AnalyticAt ℂ (fun v => u (Φ v)) v) (hb : IsHomogeneousOfDegree (MixedShimura2.lieLocus 𝔥 T) (co M) k u) {p} (m : p ∈ MixedShimura2.lieLocus 𝔥 T)
    (u0 : u p ≠ 0) : ∃ P, CoordDual univ (Δ * k) P ∧ eval (co M p) P ≠ 0 ∧ ∀ z ∈ MixedShimura2.lieLocus 𝔥 T, u z = 0 → eval (co M z) P = 0 := by
  obtain ⟨B, hB⟩ := main_reduction g point2
  have : Subsingleton (Vec2 B.D.n ℝ) := by rw [hB]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have hLevelBound := lv.dvd_of_le three_pos (GrowthBounds.le_E_of_le 7 (by omega))
  obtain ⟨_, θ, _, bs⟩ := hThetaData3 B.D M lv.1 hLevelBound
  obtain ⟨⟨-, -, ⟨_, _, hModelAux⟩, -⟩, ⟨_, normExponent⟩, -, al⟩ := theta_base_compat g M lv r B _ θ _ bs
  have hBasePointMem : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  obtain ⟨j, hCoordNe⟩ := Function.ne_iff.1 (bs.model.ne _ hBasePointMem)
  have hImageMem : ∀ z : B.P r, z.1 ∈ siegelBlockMatrices g r → B.flipFirstBlock z ∈ B.E.X := fun z h => ((l1 g r B).1 ⊥ (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero)
    z ⟨h, Subsingleton.elim B.D.y₀ z.2 ▸ hBasePointMem⟩).1.2.1
  have hBasePairProp := (((l1 g r B).2 (𝔥, ⊤) (T, B.D.y₀)).1 ⟨ad, hImageMem _ ad.1, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩).1
  have w : ∀ z ∈ MixedShimura2.lieLocus 𝔥 T, (z, B.D.y₀) ∈ pairedLocus (B := B) (𝔥, ⊤) (T, B.D.y₀) := fun z h => ⟨h, hImageMem _ h.1, L.mem_realSpan_top⟩
  let L : (PreservesUpper g r M → ℂ) →ₗ[ℂ] _ := LinearMap.pi fun i : PreservesUpper g r M × _ => θ B.D.y₀ i.2 • LinearMap.proj (φ := fun _ => ℂ) i.1
  have i : Function.Injective L := fun x y e => funext fun c => mul_left_cancel₀ hCoordNe (congrFun e (c, j))
  have e : ∀ z : B.P r, stateAt (co M) θ z = L (co M z.1) := fun z => funext fun c =>
    (mul_comm _ _).trans (congrArg (θ · c.2 * _) (Subsingleton.elim _ _))
  have t : ∀ z ∈ pairedLocus (B := B) (𝔥, ⊤) (T, B.D.y₀), _ := fun z h => And.intro h.1 (e z)
  obtain ⟨P, a, b, c⟩ := sep g r M B _ θ _ _ _ _ _ _ Δ k (fun z => u z.1) lv.1 hLevelBound hModelAux bs normExponent hBasePairProp (al _ _ hBasePairProp).1
    (fiber_bound_of_surj i t (fun z h => ⟨_, w z h, rfl⟩) fb) hK6 (fun ι _ Φ v a b => hAnalytic2 ι (fun v => (Φ v).1) v
      (fun i j => analyticAt_pi_iff.1 a (.inl (i, j))) (b.mono fun _ => And.left)) (heights_bounded_comp i t hb) _ (w p m) u0
  obtain ⟨Q, q, d⟩ := pull L a
  exact ⟨Q, q, (d _).trans_ne (e (p, _) ▸ b), fun z h v => (d _).trans (e (z, _) ▸ c _ (w z h) v)⟩

theorem le_iter_level_step {j Z n : ℕ} (h : n ≤ Z) : Le (j + 5) Z (levelStepCount n) :=
  (Le.pow .discriminant_estimates_le_bound ((Le.add (.pairSub h) .discriminant_estimates_le_bound).mul (Le.add (.pairSub h) .discriminant_estimates_le_bound))).mul (Le.pow (Le.add (.pairSub h) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound)
theorem second_branch_reduction_holds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (fx : GrowthBounds.IsTrivialOn) (main_reduction : ExpansionContextExists) (l1 : SpecialSubvarietyAxioms) (theta_base_compat : RationalPeriodMapAtLevel)
    (lm : ∀ g M, ZilberPink3.logT 7 g M → MixedShimura2.periodMatrix3.RationalPeriodMap g M ∧ MixedShimura2.periodMatrix3.wronskianDet2 g M) (dg : ZilberPink3.SpecialCountAndDegreeBounds) (periodBasisMatrix : HermitianTransfer.AnalyticFrameCoordinates) : SecondBranchReduction := by
  intro fst sec sr down sep hh F graphSubgroup n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R hFormula cs hExtra q0 ratMatrixToRealHom bal lv Γ lb mp δ V ⟨𝒱, v1, v2⟩
  have hLevelSeven := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  replace lm := (lm _ M hLevelSeven).1
  have hLevelProp := lv.le_bound
  have hFormulaAux := hFormula.2.1
  obtain ⟨N, hN⟩ : ∃ N, N = δ + R + M := ⟨_, rfl⟩
  have bN : GrowthBounds.ScaleAtLeast65536 N := lv.large_level.mono (by omega)
  have hEMLeEN : E 95 M ≤ E 95 N := GrowthBounds.E_mono 95 (by omega)
  obtain ⟨a₁, a1, fs⟩ := fst g M r _ (lv.mono le_rfl le_self_add) ⟨hEMLeEN, GrowthBounds.le_E_of_le 95 (by omega)⟩
  obtain ⟨a₂, a2, j, hJBound, 𝒥, sc, hSectionProp⟩ := sec n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R hFormula cs hExtra q0 ratMatrixToRealHom bal lv
  obtain ⟨𝔥, ad, sz, hw⟩ := hh n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R hFormula cs hExtra q0 ratMatrixToRealHom bal lv
  obtain ⟨𝒟, ε, hDataBound, d⟩ := MixedShimura2.periodMatrix3.exists_bounded_reindexed_data a.l a.b (r := r + 0) lm (bN.E 95) ⟨hEMLeEN, GrowthBounds.le_E_of_le 95 (by omega)⟩
  have hDimBound : ZilberPink3.CoordinateRelationDegreeBound _ (Siegel2.F.dim _ (Siegel2.F.formsOver 𝒟.θ univ) _) _ _ := (dg _ M hLevelSeven _ _ 𝒟 _ hDataBound _).2 _
    ⟨𝔥, _, ad, LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; rw [(Submodule.mem_bot ℚ).1 h]; simp), rfl⟩ ⟨𝔥, _, ad, sz, rfl⟩
  have hCardBound := ((Fintype.card_congr ε).symm.trans (Fintype.card_fin _)).trans_le hDataBound.2.1
  rw [MixedShimura2.periodMatrix3.homogeneous_forms_eq_of_reindex ε d, GrowthBounds.E_comp, GrowthBounds.E_comp] at hDimBound
  rw [GrowthBounds.E_comp] at a1 fs hCardBound
  have hSumTowerBound : E 1 (R + M) ≤ E (1 + 95) N := GrowthBounds.up (GrowthBounds.E_mono 1 (by omega))
  have hRTowerBound : E 3 R ≤ E (1 + 95) N := GrowthBounds.up (GrowthBounds.E_mono 3 (by omega))
  have hCardAddTwoLe : Fintype.card (PreservesUpper (g + g') (r + 0) M) + 2 ≤ E (126 + 1) N := GrowthBounds.le_E_succ_of_Le bN (Le.add (.pairSub (GrowthBounds.up hCardBound)) .discriminant_estimates_le_bound)
  replace hDimBound := ZilberPink3.A.CoordinateRelationDegreeBound.mono (MixedShimura2.periodMatrix3.coordinate_dependence_of_reindex ε d hDimBound) (GrowthBounds.le_E_succ_of_Le (k := 126) bN (Le.pow (Le.add (.pairSub
    (GrowthBounds.up (GrowthBounds.E_mono 2 (show R ≤ N by omega)))) .discriminant_estimates_le_bound) (.pairSub (GrowthBounds.up le_rfl))))
  obtain ⟨⟨_, normExponent⟩, -⟩ := a.b.hDefMatrix _ (r + 0) M _ _ lm.good
  have hGoodAux := a.b.hMLeB2 _ (r + 0) M _ _ lm.good
  have hAdAux := (lm.auxInput4 _ _ _ ad).1
  have hSchemeSubset : MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀) ⊆ Siegel2.orbitSet (MixedShimura2.degree_closure_realization _ _ M) (MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀)) := fun z h =>
    (hGoodAux.sep z h.1 z h.1 (proportional_refl _)).imp fun _ u => ⟨u.1, z, h, u.2⟩
  have on : ∀ p ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization _ _ M) (MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀)), ∃ z ∈ MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀), NonzeroScalarProportional (co M z) (co M p) :=
    fun p ⟨γ, u, z, h, t⟩ => ⟨z, h, t ▸ ((hGoodAux.mem γ).1 u).2 z h.1⟩
  have fb := fiber_bound_of_optimal fx normExponent hAdAux hCardAddTwoLe hDimBound hSchemeSubset on
  obtain ⟨𝒢, g1, g2⟩ := ZilberPink3.A.hShiftPartition fx normExponent hAdAux hCardAddTwoLe hDimBound
  have hIndexBound := fun j => le_iter_level_step (j := j) (Nat.le_of_add_right_le hCardAddTwoLe)
  have hPowerBound := fun j => Le.pow (Le.pairSub (le_refl (E (126 + 1) N))) (hIndexBound j)
  have hSigmaMem : ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  obtain ⟨π₁, π₂, p1, p2⟩ := (a.b.hB1 g' 0).2 g r M
  let L := LinearMap.funLeft ℂ ℂ fun k => (π₁ k, (π₂ k).2)
  have i : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ fun k =>
    let ⟨t, u, v⟩ := p2 k.1 (none, k.2) (.inr rfl); ⟨t, show (π₁ t, (π₂ t).2) = k by rw [u, v]⟩
  have eL : ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, co M (signMatrix e τ μ) = L (stateAt (co M) (fun y => Siegel2.thetaConstantAtLevel M (τ y)) (e.σ μ)) := fun μ u => funext fun k => by
    have s := hSectionProp _ (hSigmaMem μ u).2
    refine (p1 _ (hSigmaMem μ u).1 _ ⟨s.1, s⟩ k).trans (congrArg (_ * ·) (Eq.trans ?_ (((a.b.hB1 g' 0).1 _ ⟨s.1, s⟩).2.2.2 M (π₂ k)).2))
    rcases π₂ k with ⟨_ | o, _⟩
    exacts [rfl, o.1.1.elim0]
  refine ZilberPink3.A.degree_bound_mono (cutOut_of_separating (δ := E (127 + 1) N) (fun _ => And.left) fun p hPMem hPCond => ?_) (iterate_bound_step (m := 0) graphSubgroup bN hN.le)
  have hSignMatrixMem : ∀ μ ∈ V, signMatrix e τ μ ∈ MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀) := fun μ u => hw.ge ⟨μ, (v2.le u).1, rfl⟩
  have hPolyBoundLift : ∀ {w} {P : MvPolynomial (PreservesUpper (g + g') (r + 0) M) ℂ}, CoordDual univ w P → Le 99 (E 127 N) w → CoordDual univ (E (127 + 1) N) P :=
    fun u l => ⟨u.1.imp fun _ z => ⟨z.1.trans (GrowthBounds.le_E_succ_of_Le bN l), z.2⟩, u.2⟩
  by_cases pS : p ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization _ _ M) (MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀)); swap
  · obtain ⟨P, u, v⟩ : ∃ P ∈ 𝒢, eval (co M p) P ≠ 0 := by_contra fun z => pS (g2.ge ⟨hPMem, fun P u => by_contra fun v => z ⟨P, u, v⟩⟩)
    exact ⟨P, hPolyBoundLift (g1 P u) (hPowerBound _), v, fun _ ⟨_, μ, s, t⟩ => (eval_eq_zero_iff_of_orthogonal2 (g1 P u) t).2 ((g2.le (hSchemeSubset (hSignMatrixMem μ s))).2 P u)⟩
  obtain ⟨_, h, t⟩ := on p pS
  obtain ⟨μ₁, u₁, rfl⟩ := hw.le h
  obtain ⟨f, f1, f2⟩ : ∃ f ∈ 𝒱, f μ₁ ≠ 0 := by_contra fun z => hPCond ⟨hPMem, μ₁, v2.ge ⟨u₁, fun f u => by_contra fun v => z ⟨f, u, v⟩⟩, t⟩
  have hReduction := sr n D μ₀ h₀ g r B 𝔲 e R hFormula
  obtain ⟨k, u, hK6, hKBound, hAnalytic2, hb, u0, hDownAux⟩ := down n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ _ _ _ _ 𝒥 (bN.E _) a1 (a2.trans hSumTowerBound) (hJBound.trans hSumTowerBound)
    ⟨hReduction.1.trans hRTowerBound, hReduction.2.1.trans hRTowerBound, fun _ _ _ => (hReduction.2.2.1 _ _ _).imp (·.trans hRTowerBound) (·.trans hRTowerBound), fun t v A z w i =>
      (hReduction.2.2.2 t v A z w i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hRTowerBound) z)⟩ fs
    ⟨sc.holomorphic, sc.law, sc.low, fun y v => (sc.cusp_of_orders_11223 y v).imp fun _ z => ⟨z.1.trans hSumTowerBound, z.2⟩⟩
    (fun γ v => ⟨lb.1.1 γ v, let ⟨β, b, δ, δ', b', t, z⟩ := lb.2 γ v; ⟨β, b, δ, ⟨δ', b', t⟩, z⟩⟩)
    (fun μ v μ' v' z => (mp.sep μ v μ' v').1 (by rwa [eL μ v, eL μ' v', proj_equiv_map_iff i])) δ f (v1 f1) μ₁ u₁ f2
  choose! ψ hImageMem23 hCoordEq22 using fun z (h : z ∈ MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀)) => hw.le h
  have tr : ∀ z ∈ MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀), _ := fun z h => And.intro (mem_image_of_mem e.σ (hImageMem23 z h)) ((congrArg (co M) (hCoordEq22 z h)).symm.trans
    (eL _ (hImageMem23 z h)))
  have hUInvariant : ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, u (e.σ (ψ (signMatrix e τ μ))) = u (e.σ μ) := fun μ v =>
    have w := tr _ (hw.ge ⟨μ, v, rfl⟩)
    (hb.1 _ ⟨μ, v, rfl⟩ _ w.1 1 ((i (w.2.symm.trans (eL μ v))).trans (one_smul _ _).symm)).trans (by rw [one_pow, one_mul])
  obtain ⟨_, T, d₀, _, -, hTAux, -, hT⟩ := x.height_condition_of_subgroup_vanishing B.D
  obtain ⟨auxPoint, _, _, c1, -, -, c2⟩ := periodBasisMatrix _ _ _ _ _ c B.D.mem
  have eT := fun y v => (hT y v).2.2.2.2.2 _ (c2 _ _ (hExtra y v)).1
  obtain ⟨P, hPDecay, hPBinary, hPTheta⟩ := exists_separating_coordDual x.base main_reduction l1 theta_base_compat sep hLevelSeven ad fb hK6 (fun ι _ Φ v hPhiAnalytic ev => by
    let sh := MixedShimura2.blockIndexEquiv g r g' 0
    have e1 : ∀ z ∈ MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀), ∀ s t, z (sh s) (sh t) = fromBlocks (e.σ (ψ z)).1 0 0 (τ (e.σ (ψ z)).2) s t := fun z h s t => by
      conv_lhs => rw [← hCoordEq22 z h]
      exact congrArg₂ _ (sh.symm_apply_apply s) (sh.symm_apply_apply t)
    have e2 : ∀ z ∈ MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀), (of fun s t => z (sh (.inr s)) (sh (.inr t))) = τ (e.σ (ψ z)).2 := fun z h =>
      Matrix.ext fun s t => e1 z h (.inr s) (.inr t)
    have hChartProp := fun z h => (hSigmaMem _ (hImageMem23 z h)).2
    have hBlockAnalytic : AnalyticAt ℂ (fun v => auxPoint (of fun s t => Φ v (sh (.inr s)) (sh (.inr t)))) v := by
      obtain ⟨O, hOnO, hOpenO, hVMemO⟩ := eventually_nhds_iff.1 (ev.and (AnalyticAt.pi fun s => AnalyticAt.pi fun t =>
        hPhiAnalytic (sh (.inr s)) (sh (.inr t))).eventually_analyticAt)
      exact AnalyticAt.pi fun s => AnalyticAt.pi fun t => MixedShimura2.AnalyticUniformization.Q.analyticOnNhd_of_differentiableOn3 _ O hOpenO ((c1 s t).comp (fun w y =>
        (hOnO w y).2.differentiableAt.differentiableWithinAt) fun w y => (e2 _ (hOnO w y).1).symm.subst (motive := (· ∈ Siegel2.domain2 c.logHeight2))
          (hExtra _ (hChartProp _ (hOnO w y).1)).1) v hVMemO
    refine hAnalytic2 ι (fun v => e.σ (ψ (Φ v))) v (analyticAt_pi_iff.2 (Sum.rec (fun s => (hPhiAnalytic (sh (.inl s.1)) (sh (.inl s.2))).congr
      (ev.mono fun w y => e1 _ y (.inl s.1) (.inl s.2))) (analyticAt_pi_iff.1 ((((hTAux _).2 ?_).comp hBlockAnalytic).congr
        (g := fun v => B.D.co B.D.y₀ (e.σ (ψ (Φ v))).2) (ev.mono fun w y =>
          (congrArg (fun z => T (auxPoint z)) (e2 _ y)).trans (eT _ (hChartProp _ y)).1))))) (ev.mono fun w y => (tr _ y).1)
    exact (eT _ (hChartProp _ ev.self_of_nhds)).2.elim fun _ z => ((congrArg (fun z => d₀ (auxPoint z)) (e2 _ ev.self_of_nhds)).trans z.2.2).trans_ne z.1)
    (heights_bounded_comp i tr hb) h ((hUInvariant _ u₁).trans_ne u0)
  have hKLeTower : k ≤ E 127 N := hKBound.trans (GrowthBounds.up ((GrowthBounds.E_mono 1 (GrowthBounds.le_E_succ_of_Le (k := 1 + 95) bN (Le.add (.pairSub (GrowthBounds.le_E_of_le _ (by omega)))
    (.pairSub le_rfl)))).trans_eq (GrowthBounds.E_comp _ _ _)))
  exact ⟨P, hPolyBoundLift hPDecay ((Le.pow (Le.add (hPowerBound _) .discriminant_estimates_le_bound) (hIndexBound _)).mul (.pairSub hKLeTower)), mt (eval_eq_zero_iff_of_orthogonal2 hPDecay t).1 hPBinary, fun _ ⟨_, μ, s, t⟩ =>
    (eval_eq_zero_iff_of_orthogonal2 hPDecay t).2 (hPTheta _ (hSignMatrixMem μ s) ((hUInvariant μ (v2.le s).1).trans (hDownAux μ (v2.le s).1 ((v2.le s).2 f f1))))⟩
end ShimuraComponentBounds.IsProductDecomp.LinearPullbackTransfer
