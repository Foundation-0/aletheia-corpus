/- Reading edition
Transfers imported models between basepoints and combines homogeneous evaluation,
algebraic coefficient bounds, and coordinate descent to construct a bounded theta
coordinate change.
-/

import P.SpecialPoints.T.ThetaCoordinateTransferCriteria
import P.PureShimura.F.FramedFormsAndHolomorphicFunctions
import P.SpecialPoints.A.AlgebraicPolynomialEquationDescent
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.H.HermitianDomainBasepointInvariance

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.Closure3.Coordinates3
open PureShimura2 MvPolynomial K U.CoordPolynomial

theorem imported_model_basepoint_transfer : importedModelBasepointTransfer := fun n L J _ J' m M R r θ ζ a => by
  have h := hermitian_domain_eq_of_mem L m
  have h2 := complex_dimension_eq_of_mem L m
  obtain ⟨θ', p, q⟩ : ∃ θ', ThetaModelOnDomain L (hermitianDomain2 L J') (complexDimension2 L J') (level2 L J') θ' M R ζ ∧
      scaledThetaImage L (hermitianDomain2 L J') (complexDimension2 L J') θ' = scaledThetaImage L (hermitianDomain2 L J) (complexDimension2 L J) θ := by
    rw [h, h2, congruence_subgroup_eq_of_domain_eq h]
    exact ⟨θ, (model_iff_model_on_domain L).1 a, rfl⟩
  refine ⟨θ', (model_iff_model_on_domain L).2 p, fun c k b => ?_⟩
  unfold UniformCoordinateBounds FewOptimal2 CutOutOverField2 at b ⊢
  rwa [show cone2 L J' θ' = cone2 L J θ from q, h, congruence_subgroup_eq_of_domain_eq h, closed_eq_of_domain_eq h h2, optimal_eq_of_domain_eq h h2, component_eq_of_domain_eq h h2,
    special_set_eq_of_domain_eq h, complexity_eq_of_domain_eq h] at b

theorem homogeneous_coefficients_eval {D : Datum2} {M w j : ℕ} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, D.IsAutomorphicForm M w (θ · i)) {P : MvPolynomial κ ℂ}
    (p : P.IsHomogeneous j) : D.IsAutomorphicForm M (w * j) fun y => eval (θ y) P := ⟨HasLocalProductExpansion.eval_poly_mem_holomorphic_growth (fun i => (h i).1) P, fun γ g y u => by
  have e : θ (act2 γ y) = D.idx5 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ w • θ y := funext fun i => (h i).2 γ g y u
  simp only [e, MixedShimura2.toFiltration_smul2 p, pow_mul]⟩
theorem projective_inverse_mul_pow {B κ μ : Type} {Y : Set B} {θ : B → κ → ℂ} {Θ : B → μ → ℂ} {p : B → μ × μ → ℂ} {l : ℕ} (h : IsAdmissible14 Y θ Θ)
    (e : ∀ y ∈ Y, ∀ m, p y m = Θ y m.1 * Θ y m.2 ^ l) : IsAdmissible14 Y θ p := fun x u => by
  obtain ⟨o, t, d, P, a, b, c⟩ := h x u
  obtain ⟨j, o⟩ := Function.ne_iff.1 o
  have k : ∀ y ∈ Y, ∀ i, eval (p y) (rename (·, j) (P i)) = (Θ y j ^ l) ^ d * eval (Θ y) (P i) := fun y v i => by
    rw [eval_rename, ← MixedShimura2.toFiltration_smul2 (a i)]
    exact congrArg (eval · _) (funext fun s => (e y v _).trans (mul_comm _ _))
  refine ⟨Function.ne_iff.2 ⟨(j, j), (e x u _).trans_ne (mul_ne_zero o (pow_ne_zero _ o))⟩, t, d, fun i => rename (·, j) (P i),
    fun i => (a i).rename_isHomogeneous, (k x u t).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) b), fun y v =>
      ⟨fun i => ?_, fun n => (c y v).2 (right_ne_zero_of_mul ((k y v t).symm.trans_ne n))⟩⟩
  rw [k y v, k y v, mul_left_comm, (c y v).1 i, mul_left_comm]
variable {R r l : ℕ} {ζ : ℂ}
theorem complex_coeff_bound_of_integer_size {σ : Type} {P : MvPolynomial σ ℤ} (B : ScaleAtLeast65536 R) (h : SizeAtMost2 R P) : productCoeff R (map (algebraMap ℤ ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ _)).trans h.1, fun m => coeff_map (algebraMap ℤ ℂ) P m ▸ AlgebraicHeight.of_int_cast_abs_le (h.2 m) (le_trans (by omega) B)⟩
theorem bounded_root_of_integer_equation (B : ScaleAtLeast65536 R) {P : MvPolynomial Unit ℤ} (o : P ≠ 0) (h : SizeAtMost2 R P) (e : aeval (fun _ => ζ) P = 0) : flagWeightsSatisfy (A 2 R) ζ := by
  have := Place2.eval_poly (s := hFrame7 B) (complex_coeff_bound_of_integer_size B h) (Unit × ℂ) (fun a _ => a.2) _
  refine everyAtom.coordinate_height_transfer.1 Unit ℂ _ (Setup6.hundred_le_lam (j := 1) B) (le_ack_six_of_scale_bound B _) (le_ack_six_of_scale_bound B _) () ζ (·.elim)
    (dependent_of_nontrivial_root (K.P.mono this.h (double_ack_level_le_ack_six B _ (by decide))) ((eval_map _ _ _).trans e) (not_forall.1 fun k => o ?_)) ()
  exact map_injective (algebraMap ℤ ℂ) Int.cast_injective ((MvPolynomial.funext fun x => (k (x ())).trans (map_zero _).symm).trans (map_zero _).symm)
theorem complex_invariant_of_bounded_image (B : ScaleAtLeast65536 R) (c : r ≤ R) (c' : l ≤ R) (z : flagWeightsSatisfy R ζ) {𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ)} (h : ∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost2 R P) :
    coeffBound2 (A 1 R) fun u : Fin r × Fin r → ℂ => ∃ (v : Option (Fin r) → ℂ) (s : ℂ), v none = ζ ∧
      ((∀ P : 𝓔, eval v (map (algebraMap ℤ ℂ) P.1) = 0) ∧ ∃ P : 𝓧, eval v (map (algebraMap ℤ ℂ) P.1) ≠ 0) ∧
        s ≠ 0 ∧ ∀ m, u m = s * (v (some m.1) * v (some m.2) ^ l) := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨c⟩
  have : levelPowerOperator (hFrame7 B) l 0 := ⟨c'⟩
  have : K.smallCols ℂ (hFrame7 B) ζ 1 := .of_dist_le2 z
  have := fun P : 𝓔 => Place2.eval_poly (s := hFrame7 B) (complex_coeff_bound_of_integer_size B (h P.1 (.inl P.2)))
  have := fun P : 𝓧 => Place2.eval_poly (s := hFrame7 B) (complex_coeff_bound_of_integer_size B (h P.1 (.inr P.2)))
  exact predicate_bound_ack_six B

theorem inv2 (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (nu : HasLocalProductExpansion.NumericalBounds) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) : InvariantsSeparateCartanOrbits := by
  rintro D M k₀ n θ r θ' R ζ M0 - ⟨⟨𝒯, b, one⟩, hPos, hCoordForm, -, full⟩ B hKey hPeriodModel
  classical
  have le : D.level2 M ≤ D.level2 1 := fun _ u => HasLocalProductExpansion.mem_level_one_of_isAut lv (HasLocalProductExpansion.isAut_unipotent_real lv u)
  obtain ⟨d, d0, hFrameRelation, up, hDescent⟩ := HasLocalProductExpansion.termModel.hAuxHeight lv fr ho le
  obtain ⟨k, hKCondition, hExponentAux3, f1, f2⟩ := hPeriodModel.form
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 hPos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hKCondition
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : Vec2 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have hThetaCoord : ∀ i, D.IsAutomorphicForm M (k + 1) (Θ · i) := fun i => ⟨(hOrderAux D _ le).1 ⟨_, p1 i⟩, (p1 i).2.1⟩
  have hThetaScale : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → Θ y = d F ^ (k + 1) • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have hScalePowNeZero := fun y F h => pow_ne_zero (k + 1) (d0 y F h)
  have cn : ∀ W ⊆ D.X, cone2 D.L D.y₀ θ' W = natSmulCancels W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (hScalePowNeZero y F h), by rw [hThetaScale y F h, smul_smul, div_mul_cancel₀ _ (hScalePowNeZero y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (hFrameRelation y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (hScalePowNeZero y F h), by rw [e, hThetaScale y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ cone2 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose a a1 a2 using fun m : Fin r × Fin r => full (k + 1) _ (mul_comm (k + 1) (l + 1) ▸
    homogeneous_coefficients_eval hThetaCoord (add_comm 1 l ▸ (isHomogeneous_X ℂ m.1).mul (isHomogeneous_X_pow m.2 l)))
  have a3 : ∀ y ∈ D.X, ∀ m, evalFamily4 a (θ y) m = Θ y m.1 * Θ y m.2 ^ l := fun y u m => (a2 m y u).symm.trans (by simp)
  have hLocalModel : IsAdmissible14 D.X θ Θ := fun x u => by
    obtain ⟨T, v, o⟩ := b.model.ratIndicator x u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T v)
    rw [Finset.prod_singleton] at o
    have : ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + 2 * (l + 1)) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
        ∀ y ∈ D.X, θ y t * (θ y i * θ y t ^ (2 * k)) * eval (Θ y) Q = eval (Θ y) P := fun i => by
      have g := homogeneous_coefficients_eval hCoordForm ((isHomogeneous_X ℂ t).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow t (2 * k))))
      rw [show (l + 1) * (1 + (1 + 2 * k)) = (k + 1) * (2 * (l + 1)) by ring] at g
      obtain ⟨f, hBoundedDefinable, hFLift⟩ := hDescent _ _ g.1.1 g.2 (HasLocalProductExpansion.termModel.cusp_of_orders_11223 lv ch nu M0 b v (HasLocalProductExpansion.eval_poly_mem_holomorphic_growth b.holomorphic (X i * X t ^ (2 * k))).2 g.2 fun y => by simp)
      obtain ⟨e, P, Q, s1, s2, hRepresent, hEstimate⟩ := f2 _ f hBoundedDefinable _ (mem x u)
      refine ⟨e, P, Q, s1, s2, hRepresent, fun y w => (hFrameRelation y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [hThetaScale y F h, MixedShimura2.toFiltration_smul2 s1, MixedShimura2.toFiltration_smul2 s2, ← hEstimate y F h, hFLift y F h, pow_add _ e, pow_mul _ (k + 1)]
      simp only [map_mul, map_pow, eval_X]
      field_simp
    choose e P Q s1 s2 hRepresent hEstimate using this
    have q : ∀ y ∈ D.X, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) =
        θ y t * (θ y i * θ y t ^ (2 * k)) * ∏ j, eval (Θ y) (Q j) := fun y w i => by
      rw [map_mul, map_prod, ← hEstimate i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
    refine ⟨fun z => hPeriodModel.ne (z ▸ mem x u), t, ∑ j, e j + 2 * (l + 1), fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
      (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o (mul_ne_zero o (pow_ne_zero _ o))) (Finset.prod_ne_zero_iff.2 fun j _ => hRepresent j)),
      fun y w => ⟨fun i => ?_, fun z => left_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
    · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
      exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
    · rw [q y w, q y w]; ring
  refine ⟨Θ, k + 1, a, hExponentAux3, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨hKCondition, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, hLocalModel⟩, projective_inverse_mul_pow hLocalModel a3, ?_⟩
  obtain ⟨P₀, z0, hPolynomialBound, hPolynomialRelation⟩ := hPeriodModel.alg
  obtain ⟨𝓔, 𝓧, hPeriodEqn, hCoordEqn⟩ := hPeriodModel.eqn
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.predicate_bound_mono (complex_invariant_of_bounded_image (l := l) (Setup6.hundred_le_lam (j := 2) B) (Setup6.standardProductBasis hPeriodModel.card) (Setup6.standardProductBasis (by omega)) (bounded_root_of_integer_equation B z0 hPolynomialBound hPolynomialRelation) fun P h =>
    ⟨Setup6.standardProductBasis (hPeriodEqn P h).1, fun m => ((hPeriodEqn P h).2 m).trans (Nat.cast_le.2 (Setup6.standardProductBasis le_rfl))⟩) (Setup6.A_comp_eq_add.trans_le (Setup6.ack_iterate_mono_index (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, hCoordEqn.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (hCoordEqn.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (evalFamily4 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end PureShimuraBounds2.Closure3.Coordinates3
