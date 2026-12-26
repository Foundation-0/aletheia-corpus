/- Reading edition
Constructs bounded homogeneous representatives from analytic chart hypotheses and
transfers projective models and their reduction data between basepoints in a common
domain.
-/

import P.SpecialPoints.P.ProjectiveModelReductionCriteria
import P.SpecialPoints.H.HermitianDomainBasepointInvariance
import P.SpecialPoints.C.ConeMembershipAndChartReduction
import P.SpecialPoints.H.HomogeneousMapInverseTransfer
import P.SpecialPoints.A.AnalyticLiftContinuationOnDisc
import P.SpecialPoints.A.AlgebraicPointsOnConstructibleSets
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction.CongruenceCountingBounds
open PureShimura2 MvPolynomial Closure3 Closure3.right2 ThetaEval U.CoordPolynomial PureShimuraBounds2.K
open Siegel2 (NonzeroScalarProportional)

theorem bounded_representative_of_chart_data {D : Datum2} {κ μ : Type} [Fintype κ] [Fintype μ] {θ : Vec2 D.n ℝ → κ → ℂ} (c : FunctionalTranscendence.ThetaCoordinateChange D) (hAnalytic2 : AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω)
    (li : hasLocalProjectiveInverse c.Ω fun v => θ (c.pt v)) (directionalDerivative11 : hasAnalyticFiberTransitions c.Ω fun v => θ (c.pt v)) {k R : ℕ} {a₀ : μ → MvPolynomial κ ℂ} (hK6 : 0 < k)
    (h : ∀ m, (a₀ m).IsHomogeneous k) (hPairing11 : IsAdmissible14 D.X θ fun y => evalFamily4 a₀ (θ y)) (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R)
    (l : k ≤ R) (y : coeffBound2 R (· ∈ natSmulCancels D.X θ)) (y' : coeffBound2 R (· ∈ natSmulCancels D.X fun y => evalFamily4 a₀ (θ y))) : ∃ a : μ → MvPolynomial κ ℂ,
      (∀ m, (a m).IsHomogeneous k ∧ productCoeff (A 90 R) (a m)) ∧ ∀ y ∈ D.X, NonzeroScalarProportional (evalFamily4 a₀ (θ y)) (evalFamily4 a (θ y)) := by
  classical
  have hThetaCompatibility : IsAdmissible14 c.Ω (fun v => θ (c.pt v)) fun v => evalFamily4 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, hStep16⟩ := hPairing11 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => hStep16 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := Transport3.homogeneous_map_inverse_transfer _ κ μ c.Ω _ k a₀ c.op.1 hAnalytic2 li hK6 h hThetaCompatibility
  rw [cone_eq_chart_cone c θ] at y
  rw [cone_eq_chart_cone c fun y => evalFamily4 a₀ (θ y)] at y'
  have z : 0 ∉ natSmulCancels c.Ω fun v => evalFamily4 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (hThetaCompatibility v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small ThetaConstants.polynomial_fiber_bounds ThetaConstants.growthBound_scale b n n' l y y' z g₀ fun γ d g x m =>
    exists_hasDerivAt_smul_self_at_zero AnalyticLiftContinuation.hGlb AnalyticLiftContinuation.preserves_pairing_of_additivity c.op.1 c.op.2.2.1 hAnalytic2.differentiableOn directionalDerivative11 hK6 z d g (L _ (g 0 (Metric.mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((cone_eq_chart_cone c θ).le (mem_cone_of_mem θ m))⟩
theorem consequence_of_common_and_shared {B κ ι : Type} [Fintype κ] [Fintype ι] {X : Set B} {η : B → κ → ℂ} {Z : B → ι → ℂ} {R : ℕ} (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R)
    (n' : Fintype.card ι ≤ R) (h : coeffBound2 R (scaledThetaPairs X η Z)) : coeffBound2 (A 1 R) (· ∈ natSmulCancels X η) := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : levelPowerOperator (hFrame7 b) R 0 := ⟨le_rfl⟩
  have h1 := IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) h
  have h2 := (IsBoundedDefinable.ex (T := complexEquality) (S := fun _ x z => scaledThetaPairs X η Z (x, z)) (h := h1)).isFormula_congr (S' := fun _ x => x ∈ natSmulCancels X η) fun _ x =>
    ⟨fun ⟨y, m, s, s0, e⟩ => ⟨(1 : ℂ) • Z y, y, m, s, 1, s0, one_ne_zero, Prod.ext e rfl⟩,
      fun ⟨_, y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩
  exact predicate_bound_ack_six b (h := h2)
section
variable {n r M R R' : ℕ} {L : LieLattice2 n} {J J' : Fin n → ℝ} {θ : Fin r → Frame2 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem projective_model_iff_theta_model : ProjectiveModel2 L J θ Λ R ζ ↔ ThetaModelOnDomain L (hermitianDomain2 L J) (complexDimension2 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (is_form_iff_on_domain L).1 (c i), fun j f hf => e j f ((is_form_iff_on_domain L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (is_form_iff_on_domain L).2 (e i), fun j f hf => g j f ((is_form_iff_on_domain L).1 hf)⟩, p, q, s, t⟩⟩
theorem congruence_model_iff_imported_model : ProjectiveModel2 L J θ (level2 L J M) R ζ ↔ ImportedModel L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem projective_model_mono (h : ProjectiveModel2 L J θ Λ R ζ) (l : R ≤ R') : ProjectiveModel2 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, SizeAtMost2 R P → SizeAtMost2 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem exists_projective_model_change_basepoint (m : J ∈ hermitianDomain2 L J') (h : ProjectiveModel2 L J θ Λ R ζ) : ∃ θ', ProjectiveModel2 L J' θ' Λ R ζ ∧ cone2 L J' θ' = cone2 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', ThetaModelOnDomain L (hermitianDomain2 L J') (complexDimension2 L J') (fun _ => Λ) θ' 0 R ζ ∧
      scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') θ' = scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) θ := by
    rw [← hermitian_domain_eq_of_mem L m, ← complex_dimension_eq_of_mem L m]
    exact ⟨θ, projective_model_iff_theta_model.1 h, rfl⟩
  exact ⟨θ', projective_model_iff_theta_model.2 p, q⟩
end
theorem stepIndex {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ) (a := q.out) (b := q'.out)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩
theorem modularAction {n r : ℕ} {L : LieLattice2 n} {J J' : Fin n → ℝ} (m : J' ∈ hermitianDomain2 L J) (Θ : Fin r → Frame2 L J → ℂ) : ∃ thetas : Fin r → Frame2 L J' → ℂ,
    (∀ Λ R ζ, ProjectiveModel2 L J' thetas Λ R ζ ↔ ProjectiveModel2 L J Θ Λ R ζ) ∧ ∀ Λ M R, ExplicitAbc L J' thetas Λ M R → ExplicitAbc L J Θ Λ M R := by
  obtain ⟨thetas, p, q⟩ : ∃ thetas, scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') thetas = scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) Θ ∧ ∀ Λ R ζ,
      ThetaModelOnDomain L (hermitianDomain2 L J') (complexDimension2 L J') (fun _ => Λ) thetas 0 R ζ ↔ ThetaModelOnDomain L (hermitianDomain2 L J) (complexDimension2 L J) (fun _ => Λ) Θ 0 R ζ := by
    rw [hermitian_domain_eq_of_mem L m, complex_dimension_eq_of_mem L m]
    exact ⟨Θ, rfl, fun _ _ _ => .rfl⟩
  replace p : cone2 L J' thetas = cone2 L J Θ := p
  have k := fun Λ R ζ => projective_model_iff_theta_model.trans ((q Λ R ζ).trans projective_model_iff_theta_model.symm)
  refine ⟨thetas, k, fun Λ M R ⟨r, θ, ξ, 𝒬, a, b, c, d⟩ => ?_⟩
  obtain ⟨θ', c1, c2⟩ := exists_projective_model_change_basepoint m (congruence_model_iff_imported_model.2 b)
  rw [congruence_subgroup_eq_of_domain_eq (hermitian_domain_eq_of_mem L m)] at c1
  exact ⟨r, θ', ξ, 𝒬, (k ..).1 a, congruence_model_iff_imported_model.1 c1, c, fun y u => by rw [← p, c2]; exact d y ((hermitian_domain_eq_of_mem L m).ge u)⟩

end PureShimuraBounds2.ProjectiveModelReduction.CongruenceCountingBounds
