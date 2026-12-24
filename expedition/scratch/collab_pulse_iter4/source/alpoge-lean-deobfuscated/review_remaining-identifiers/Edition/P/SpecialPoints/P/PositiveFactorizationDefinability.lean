/- Reading edition
Studies automorphisms factoring as products of positive commuting pairs, proves
definability bounds for such factorizations and commuting idempotents, and shows nearby
matrices factor the original one.
-/

import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.R.RealStructureAndFrameworkMembership
import P.PureShimura.S.SymplecticEmbeddingOfRationalMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet.Proof4
open PureShimura2 Matrix NormedSpace Filter Topology PureShimura2.L PureShimura2.ModularFunctionBounds PureShimura2.ModularFunctionBounds.SubmoduleModel PureShimura2.ModularFunctionBounds.ProjectionRank PureShimura2.SubdataAndModularForms.A PureShimuraBounds2.K
open W (realSquareMatrix FrameworkConditions)
open SubdataAndModularForms (hPolar GaussianFiltrationData)
variable {D : Datum2} {m n : ℕ} {Q g g' u : SquareMatrix D.n ℝ} {y : Vec2 D.n ℝ}

def IsPlaneNorm (Q g g' : SquareMatrix n ℝ) : Prop := ∀ (μ : ℝ) (w : Vec2 n ℝ), gᵀ * Q = Q * g' ∧ g * g' = g' * g ∧ ((g + g') *ᵥ w = μ • w → ¬ w = 0 → 0 < μ)
theorem hProd5 (h : y ∈ D.X) (a : N.isAutomorphismMatrix D g) (k : IsPlaneNorm (D.twistedKillingForm y) g g') : g ∈ FrameworkConditions D := by
  obtain ⟨n1, d⟩ := WellFormed.eigen_star_and_extendedDegree (WellFormed.posDef_of_form (mem_periods_of_mem_domain h)) (c := WellFormed.hcLe2 g) (c' := WellFormed.hcLe2 g') (by
    rw [WellFormed.conjTranspose_complexify2, ← map_mul, ← map_mul]; exact congrArg _ (k 0 0).1) (by rw [← map_mul, (k 0 0).2.1, map_mul])
  have re : ∀ a ∈ WellFormed.consistentBlockSum (WellFormed.hcLe2 g), 0 < a.re := fun a ⟨v, v0, e⟩ => by
    have e' : WellFormed.hcLe2 (g + g') *ᵥ v = ((2 * a.re : ℝ) : ℂ) • v := by rw [map_add, add_mulVec, e, n1 a v e, ← add_smul, ← Complex.add_conj]; rfl
    refine pos_of_mul_pos_right (a := 2) (by_contra fun c => v0 (funext fun i => Complex.ext
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).re).2.2 (funext fun j => ?_)) c)) i)
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).im).2.2 (funext fun j => ?_)) c)) i))) zero_le_two
    · simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e' j)
    · simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e' j)
  have z : ∀ a ∈ WellFormed.consistentBlockSum (WellFormed.hcLe2 g), a ≠ 0 := fun a h e => (re a h).ne' (congrArg _ e)
  have ar := fun a h => abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (re a h)))
  obtain ⟨Z, a1, a2⟩ := WellFormed.exists_fixed_exp_ad_eigenvalue (mem_periods_of_mem_domain h) (WellFormed.preservesLie_complexify a.2) d (ψ := Complex.log) (fun a ha b hb => (Complex.log_mul_eq_add_log_iff (z a ha) (z b hb)).2
    ⟨by linarith [(ar a ha).1, (ar b hb).1], by linarith [(ar a ha).2, (ar b hb).2]⟩) (g := 1) (fun x => by simp) (mul_one _) fun a h =>
    ⟨star a, Complex.log_conj a (by linarith [(ar a h).2, Real.pi_pos]), fun v e => by
      rw [map_one, one_mulVec, ← star_smul, ← e, WellFormed.star_mulVec2, WellFormed.map_conj_complexify]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨Z, rfl⟩ := WellFormed.real_ceiling_bound a1
  exact WellFormed.complexify_injective (d.ext fun a ha v e => by rw [WellFormed.complexify_exp_ad, a2 a v e, Complex.exp_log (z a ha), e] : WellFormed.hcLe2 g = WellFormed.hcLe2 (exp (ad D.L ℝ Z))) ▸ exp_ad_mem_component Z
theorem norm_charpoly_root_le {S g g' : SquareMatrix n ℝ} (p : S.PosDef) {μ : ℝ} {w} (a : ¬ w = 0 → 0 < w ⬝ᵥ S *ᵥ g *ᵥ w ∧ 0 < w ⬝ᵥ S *ᵥ g' *ᵥ w) (e : (g + g') *ᵥ w = μ • w)
    (z : ¬ w = 0) : 0 < μ := by
  have := add_pos (a z).1 (a z).2
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact pos_of_mul_pos_left this (p.dotProduct_mulVec_pos z).le
theorem swapLabel {S : SquareMatrix n ℝ} (p : S.PosDef) (v w : Vec2 n ℝ) : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, show Sᵀ = S from p.1]
theorem positive_normal_mem_framework : PositiveNormalMemFramework := fun D y g g' h a b c k => hProd5 h a fun _ w => ⟨b, c, norm_charpoly_root_le (PrimeFiltrationFamily.twisted_killing_posDef h) fun z => ⟨k w z, by
  rw [mulVec_mulVec, ← b, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, swapLabel (PrimeFiltrationFamily.twisted_killing_posDef h)]; exact k w z⟩⟩
variable (D Q u) in
def unitProduct2 : Prop := ∃ a b b' : SquareMatrix D.n ℝ, N.isAutomorphismMatrix D a ∧ N.isAutomorphismMatrix D b ∧ IsPlaneNorm Q a a ∧ IsPlaneNorm Q b b' ∧ u = a * b
theorem of_pos_def_symmetrization (h : y ∈ D.X) (m : u ∈ FrameworkConditions D) (k : (D.twistedKillingForm y * u + (D.twistedKillingForm y * u)ᵀ).PosDef) : unitProduct2 D (D.twistedKillingForm y) u := by
  have p := PrimeFiltrationFamily.twisted_killing_posDef h
  have k' : ∀ w, ¬ w = 0 → 0 < w ⬝ᵥ D.twistedKillingForm y *ᵥ u *ᵥ w := fun w z => by
    have := k.dotProduct_mulVec_pos z
    rw [star_trivial, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm w (_ ᵥ* _), ← dotProduct_mulVec, ← mulVec_mulVec] at this
    linarith
  obtain ⟨v, hVSpec, e, -⟩ := exists_nonzero_coeff h ((isAut_of_mem_component m).2 y h)
  have q : (D.twistedKillingForm y * exp (ad D.L ℝ v)).PosDef := by
    have := (weightAt.ex (mem_periods_of_mem_domain h) (Y := -v) ((mulVec_neg _ _).trans (congrArg _ hVSpec))).2.2.1
    rwa [ad_neg, neg_neg] at this
  have hExp := exp_ad_mem_component (D := D) v
  generalize exp (ad D.L ℝ v) = a at e q hExp
  obtain ⟨b, hBMem, rfl⟩ : ∃ b ∈ FrameworkConditions D, u = a * b := ⟨_, mul_mem_component (inv_mem_component hExp) m, by rw [← mul_assoc, (exists_bounded_inner_inverse hExp).1, one_mul]⟩
  have f := EntrywiseAnalyticAt.P.twisted_killing_transpose_conj (isAut_of_mem_component hBMem).1 y
  rw [mulVec_injective_of_isUnit (.of_mul_eq_one _ (exists_bounded_inner_inverse hExp).1) ((mulVec_mulVec y a b).trans e)] at f
  refine ⟨a, b, b⁻¹, (isAut_of_mem_component hExp).1, (isAut_of_mem_component hBMem).1, fun _ w => ⟨(congrArg (aᵀ * ·) p.1.symm).trans ((transpose_mul _ a).symm.trans q.1), rfl,
    norm_charpoly_root_le p fun z => and_self_iff.2 (mulVec_mulVec w _ a ▸ q.dotProduct_mulVec_pos z)⟩, fun _ w => ⟨(congrArg (bᵀ * ·) f).trans (by
      rw [← mul_assoc, ← transpose_mul, (exists_bounded_inner_inverse hBMem).2, transpose_one, one_mul]), (exists_bounded_inner_inverse hBMem).1.trans (exists_bounded_inner_inverse hBMem).2.symm, norm_charpoly_root_le q fun z => ⟨?_, ?_⟩⟩, rfl⟩
  · simpa only [← mulVec_mulVec] using k' w z
  have := k' (b⁻¹ *ᵥ w) fun c => z (by rw [← one_mulVec w, ← (exists_bounded_inner_inverse hBMem).1, ← mulVec_mulVec, c, mulVec_zero])
  rwa [mulVec_mulVec w, mul_assoc, (exists_bounded_inner_inverse hBMem).1, mul_one, mulVec_mulVec, swapLabel q] at this
theorem eventually_eq_mul_mul_of_near (A : SquareMatrix m ℝ) : ∀ᶠ B in 𝓝 A, ∃ P Q, A = P * B * Q := by
  obtain ⟨r, e⟩ := (toLin' A).rangeRestrict.exists_rightInverse_of_surjective (toLin' A).range_rangeRestrict
  obtain ⟨b, rfl⟩ := r.exists_extend
  obtain ⟨b, rfl⟩ := toLin'.surjective b
  have i : A * (b * A) = A := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨_, v, rfl⟩)
  refine (((show Continuous fun B : SquareMatrix m ℝ => 1 + b * (B - A) by fun_prop).matrix_det.tendsto' A 1 (by simp)).eventually_ne one_ne_zero).mono
    fun B h => ⟨A * (1 + b * (B - A))⁻¹ * b, b * A, ?_⟩
  rw [mul_assoc, mul_assoc, show b * (B * (b * A)) = (1 + b * (B - A)) * (b * A) by
    rw [add_mul, one_mul, mul_assoc, sub_mul, i, mul_sub, add_sub_cancel], mul_assoc, nonsing_inv_mul_cancel_left _ _ h.isUnit, i]
section
variable (r : Fin n → SquareMatrix m ℝ) (ψ a : SquareMatrix m ℝ) (t : SquareMatrix n ℝ)
def residualTerm2 (Y : SquareMatrix m ℝ) : Prop := ∀ x : Vec2 n ℝ, Y * a = a * Y ∧ (t *ᵥ x = x → Y * ∑ k, x k • r k = (∑ k, x k • r k) * Y)
def IsCentralIdempotent (E : SquareMatrix m ℝ) : Prop := ∀ Y : SquareMatrix m ℝ, E * E = E ∧ residualTerm2 r a t E ∧ (residualTerm2 r a t Y → E * Y = Y * E)
def HasCompatibleGaloisLift (h : SquareMatrix n ℝ) (A : SquareMatrix m ℝ) : Prop := ∀ x : Vec2 n ℝ, Aᵀ * ψ * A = ψ ∧ A * a = a * A ∧ A * ∑ k, x k • r k = (∑ k, (h *ᵥ x) k • r k) * A
end
variable (D Q) in
def HasLocalConjugatorFactorization (r : Fin D.n → SquareMatrix m ℝ) (ψ a : SquareMatrix m ℝ) (t : Fin 2 → SquareMatrix D.n ℝ) (c : ℝ) : Prop := ∀ l : Fin 2 → SquareMatrix D.n ℝ,
  (∀ i, N.isAutomorphismMatrix D (l i) ∧ l i * l i = 1 ∧ ∀ w : Vec2 D.n ℝ, c * ((l i - t i) *ᵥ w) ⬝ᵥ Q *ᵥ (l i - t i) *ᵥ w ≤ w ⬝ᵥ Q *ᵥ w) →
    ∃ (u : Fin 2 → SquareMatrix D.n ℝ) (U : Fin 2 → SquareMatrix m ℝ) (V : SquareMatrix m ℝ), (∀ i, unitProduct2 D Q (u i) ∧ HasCompatibleGaloisLift r ψ a (u i) (U i) ∧ l i * u i = u i * t i) ∧
      V * U 1 = 1 ∧ ∀ N E : SquareMatrix m ℝ, IsCentralIdempotent r a (t 0) N → IsCentralIdempotent r a (t 1) E → ∃ P P' : SquareMatrix m ℝ, E * N = P * (E * V * U 0 * N) * P'
section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : K.Sc) [CompatibleData realOrder s] [K.BoxRow s D.L 0] [levelPowerOperator s m 0] (Q) (r : Fin D.n → SquareMatrix m ℝ) (ψ a : SquareMatrix m ℝ) [smallCols ℝ s Q 20] [smallCols ℝ s r 0] [smallCols ℝ s ψ 0] [smallCols ℝ s a 0]
theorem hMem9 : IsBoundedDefinable realOrder s (fun _ u => unitProduct2 D Q u) 90 := by
  have : IsBoundedDefinable realOrder s (fun _ (p : SquareMatrix D.n ℝ × SquareMatrix D.n ℝ) => IsPlaneNorm Q p.1 p.2) 40 := by unfold IsPlaneNorm; exact IsBoundedDefinable.up inferInstance (by decide)
  have := this.comp₂
  unfold unitProduct2; exact IsBoundedDefinable.up inferInstance (by decide)
theorem hBSize (t : SquareMatrix D.n ℝ) [smallCols ℝ s t 0] : IsBoundedDefinable realOrder s (fun _ E => IsCentralIdempotent r a t E) 90 := by
  have : IsBoundedDefinable realOrder s (fun _ Y => residualTerm2 r a t Y) 40 := by unfold residualTerm2; exact IsBoundedDefinable.up inferInstance (by decide)
  have := this.comp
  unfold IsCentralIdempotent; exact IsBoundedDefinable.up inferInstance (by decide)
theorem hCofWeight (t : Fin 2 → SquareMatrix D.n ℝ) [smallCols ℝ s t 0] : IsBoundedDefinable realOrder s (fun _ c => HasLocalConjugatorFactorization D Q r ψ a t c) 200 := by
  have : IsBoundedDefinable realOrder s (fun _ (p : SquareMatrix D.n ℝ × SquareMatrix m ℝ) => HasCompatibleGaloisLift r ψ a p.1 p.2) 40 := by unfold HasCompatibleGaloisLift; exact IsBoundedDefinable.up inferInstance (by decide)
  have := this.comp₂
  have := (hMem9 Q s).comp
  have := fun i => (hBSize s r a (t i)).comp
  unfold HasLocalConjugatorFactorization; exact IsBoundedDefinable.up inferInstance (by decide)
end
variable {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z A : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ} (d : GaussianFiltrationData ρ ψ a y z t e)
theorem real_matrix_condition_iff {t Y} : residualTerm2 (fun i => realSquareMatrix (ρ i)) (realSquareMatrix a) (realSquareMatrix t) Y ↔ transport2 ρ a Y t := ⟨fun h => ⟨(h 0).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
include d
theorem hZero5 (i) : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realSquareMatrix (t i)) :=
  ⟨⟨isUnit_det_of_right_inverse (encoding_of_combined_input d.pair.1 i), realMatrix_mul_ad_eq_ad_mul (d.pair.1.inv i).1.2.2⟩, (d.pair.1.inv i).1.2.2.2⟩
theorem central_idempotent_conj_of_lift {i} (h : g ∈ FrameworkConditions D) (k : g * realSquareMatrix (t i) = realSquareMatrix (t i) * g) (u : Lift ρ ψ a g A) :
    IsCentralIdempotent (fun i => realSquareMatrix (ρ i)) (realSquareMatrix a) (realSquareMatrix (t i)) (A * realSquareMatrix (e i) * A⁻¹) := fun Y => by
  have q := d.pair.1
  refine ⟨conj_proj_idempotent q u i, real_matrix_condition_iff.2 ((show transport2 ρ a (realSquareMatrix (e i)) (t i) from ⟨hFactorEq2 q i, fun x f => ((ScalarDescent.fixed_iff_commute_idempotent (R := ℝ) q i x).1 f).symm⟩).powAct u (lift_inv2 q h u)
    (exists_bounded_inner_inverse h).1 (inv_mul_eq_of_mul_eq (exists_bounded_inner_inverse h).2 k)), fun z => ?_⟩
  replace z := (real_matrix_condition_iff.1 z).powAct (lift_inv2 q h u) u (exists_bounded_inner_inverse h).2 k
  have : realSquareMatrix (e i) * _ = _ * realSquareMatrix (e i) := mem_of_rational_intertwiners (W := (Subalgebra.centralizer ℝ {realSquareMatrix (e i)}).toSubmodule)
    (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
      rintro _ rfl
      exact Commute.map (d.lieCenter i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm ratMatrixToRealHom) (x := A⁻¹ * Y * A) (by
      rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
      exacts [z.1, show _ * realSquareMatrix _ = realSquareMatrix _ * _ from realSquareMatrix_sum_smul (ρ := ρ) x ▸ z.2 _ ((realMatrix_mulVec_cast _ x).trans (congrArg countable_algebraicClosure_rat f))]) _ rfl
  simpa only [mul_assoc, (inv_mul_and_det q u).2.1, mul_one, ← mul_assoc A A⁻¹, one_mul] using congrArg (A * · * A⁻¹) this
theorem eventually_low_gap_top : ∀ᶠ c in atTop, HasLocalConjugatorFactorization D (D.twistedKillingForm y) (fun i => realSquareMatrix (ρ i)) (realSquareMatrix ψ) (realSquareMatrix a) (fun i => realSquareMatrix (t i)) c := by
  have q := d.pair.1
  have hy := d.cut.chartData2.2.2.2
  have p := PrimeFiltrationFamily.twisted_killing_posDef hy
  have hClosedSet := fun i => finite_of_commuting_idempotents (S := {E | IsCentralIdempotent (fun i => realSquareMatrix (ρ i)) (realSquareMatrix a) (realSquareMatrix (t i)) E}) (fun _ h => (h 0).1) fun _ h y k => (h y).2.2 (k 0).2.1
  have c := (rhoLinear ρ).continuous_of_finiteDimensional
  obtain ⟨openSet, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (hClosedSet 0)).2 fun N _ => (eventually_all_finite (hClosedSet 1)).2 fun E _ =>
    ((show Continuous fun x : Vec2 D.n ℝ × Vec2 D.n ℝ => E * exp (-rhoLinear ρ x.2) * exp (rhoLinear ρ x.1) * N from ((continuous_const.mul
      (continuous_matrix_exp.comp (c.comp continuous_snd).neg)).mul (continuous_matrix_exp.comp (c.comp continuous_fst))).mul continuous_const).tendsto'
        (0, 0) (E * N) (by simp)).eventually (eventually_eq_mul_mul_of_near _))
  choose η hBaseCase7 hη using fun i => exists_quadratic_ball_subset p (conj_near_involution (hZero5 d i) (encoding_of_combined_input q i) ((controlled_approx_of_same_point (inter_mem h₀ h₁)).and
    (((show Continuous fun u : SquareMatrix D.n ℝ => D.twistedKillingForm y * u + (D.twistedKillingForm y * u)ᵀ by fun_prop).tendsto' 1 _ (by
      rw [mul_one, show (D.twistedKillingForm y)ᵀ = _ from p.1])).eventually (HasPermutationExpansion.eventually_posDef_of_symm (p.add p)))))
  refine (eventually_all.2 fun i => eventually_ge_atTop (η i)⁻¹).mono fun c k l h => ?_
  choose u o e using fun i => hη i _ (fun w => (inv_mul_le_iff₀ (hBaseCase7 i)).1 ((mul_le_mul_of_nonneg_right (k i) (GaloisTransferData.domainPairMatrix_nonneg hy _)).trans
    ((h i).2.2 w))) (h i).1 (h i).2.1
  choose x o' e' using fun i => (o i).2.1 (isAut_of_mem_component (o i).1).1
  exact ⟨u, fun i => exp (rhoCombination ρ (x i)), exp (-rhoCombination ρ (x 1)), fun i => ⟨of_pos_def_symmetrization hy (o i).1 ((o i).2.2 (by
    rw [transpose_add, transpose_transpose, add_comm])), fun w => have := e' i ▸ lift_exp_ad q (x i); ⟨this.1, this.2.1, this.2.2 w⟩, e i⟩,
    mul_eq_one_comm.1 (exp_mul_exp_neg _), fun N E a b => hO (Set.mk_mem_prod (o' 0).1 (o' 1).2) N a E b⟩

omit d in
theorem etaOfScale {F : ℕ → ℕ} (inducedMap : MonotoneWithAckermannLowerBound F) : LocalImmersionStatement F := fun D m ρ ψ a y z t e R b sl hBound ay al d => by
  have : K.BoxRow (hFrame7 b) D.L 0 := ⟨⟨sl.1, fun i j k => show _ ≤ (R : ℤ) by simpa [ad, Pi.single_apply] using sl.2 i j k⟩⟩
  have : levelPowerOperator (hFrame7 b) m 0 := ⟨hBound⟩
  have : smallCols ℝ (hFrame7 b) y 0 := ⟨ay⟩
  have : smallCols ℝ (hFrame7 b) (D.twistedKillingForm y) 20 := ⟨degreeBlock (hFrame7 b) 20⟩
  have : smallCols ℝ (hFrame7 b) (fun i => realSquareMatrix (ρ i)) 0 := ⟨fun j => al (.inl j)⟩
  have : smallCols ℝ (hFrame7 b) (realSquareMatrix ψ) 0 := ⟨fun j => al (.inr (.inl j))⟩
  have : smallCols ℝ (hFrame7 b) (realSquareMatrix a) 0 := ⟨fun j => al (.inr (.inr (.inl j)))⟩
  have : smallCols ℝ (hFrame7 b) (fun i => realSquareMatrix (t i)) 0 := ⟨fun j => al (.inr (.inr (.inr (.inl j))))⟩
  have hFreq := (everyAtom.upperRay (PureShimuraBounds2.A 1 R) (b.trans (lt_ack_right 6 R).le)).1 _ (predicate_bound_ack_six b (h := hCofWeight _ (hFrame7 b) _ _ _ _)) (eventually_low_gap_top d).frequently (F R) (Nat.cast_le.2
    ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by omega : 2 ≤ 9) R).trans (inducedMap.le R)))
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  refine ⟨p, mp, p0, pp, fun g A h => ?_⟩
  obtain ⟨u, U, V, k, hConj, r₄⟩ := hFreq (fun i => g i * realSquareMatrix (t i) * (g i)⁻¹) fun i => by
    have m := (h i).1
    have s : g i * realSquareMatrix (t i) * (g i)⁻¹ * (g i * realSquareMatrix (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (exists_bounded_inner_inverse m).2, one_mul, mul_assoc, ← mul_assoc (realSquareMatrix _), encoding_of_combined_input q, one_mul, (exists_bounded_inner_inverse m).1]
    exact ⟨⟨isUnit_det_of_right_inverse s, harm.mul (harm.mul (isAut_of_mem_component m).1.2 (hZero5 d i).1.2) (isAut_of_mem_component (inv_mem_component m)).1.2⟩, s, (h i).2.2⟩
  have mu : ∀ i, u i ∈ FrameworkConditions D := fun i => let ⟨_, _, _, a, b, c, f, e⟩ := (k i).1
    e ▸ mul_mem_component (hProd5 d.cut.chartData2.2.2.2 a c) (hProd5 d.cut.chartData2.2.2.2 b f)
  have hLift : ∀ i, Lift ρ ψ a (u i) (U i) := fun i => ⟨((k i).2.1 0).1, ((k i).2.1 0).2.1, fun x => ((k i).2.1 x).2.2⟩
  obtain ⟨c, C, w⟩ : ∃ (c : Fin 2 → _) (C : Fin 2 → _), ∀ i, c i ∈ FrameworkConditions D ∧ c i * realSquareMatrix (t i) = realSquareMatrix (t i) * c i ∧ Lift ρ ψ a (c i) (C i) ∧ A i = U i * C i :=
    ⟨_, _, fun i => ⟨mul_mem_component (inv_mem_component (mu i)) (h i).1, by
      rw [← mul_assoc, ← inv_mul_eq_of_mul_eq (exists_bounded_inner_inverse (mu i)).2 (k i).2.2.symm, mul_assoc, mul_assoc, mul_assoc, (exists_bounded_inner_inverse (h i).1).2, mul_one],
      mul24 (lift_inv2 q (mu i) (hLift i)) (h i).2.1, by rw [← mul_assoc, (inv_mul_and_det q (hLift i)).2.1, one_mul]⟩⟩
  choose hMem8 k v e₁ using w
  have r₁ := reduction_step2 (E := fun i => realSquareMatrix (e i)) (fun i => (inv_mul_and_det q (v i)).1) (commute_of_mem_adjoin (v 0).2.1 mp)
  have r₂ := reduction_step2 (E := fun i => C i * realSquareMatrix (e i) * (C i)⁻¹) (fun i => (inv_mul_and_det q (hLift i)).1) (commute_of_mem_adjoin (hLift 0).2.1 mp)
  have r₃ := gen c C fun i => ⟨hMem8 i, k i, .of_mul_eq_one _ (inv_mul_and_det q (v i)).2.1, (v i).2.1, fun j => by
    rw [← productMultiplicity_single, (v i).2.2, mulVec_single_one]; rfl⟩
  have c₀ := central_idempotent_conj_of_lift d (hMem8 0) (k 0) (v 0)
  obtain ⟨P, P', r₅⟩ := r₄ (C 0 * realSquareMatrix (e 0) * (C 0)⁻¹ * p) _ (fun Y => by
    generalize C 0 * realSquareMatrix (e 0) * (C 0)⁻¹ = E at c₀
    have z := real_matrix_condition_iff.1 (c₀ 0).2.1
    exact ⟨by rw [mul_assoc, ← mul_assoc p, ← commute_of_mem_adjoin z.1 mp, mul_assoc _ p, pp, ← mul_assoc, (c₀ 0).1], real_matrix_condition_iff.2 ⟨z.1.mul_left (commute_of_mem_adjoin rfl mp).symm,
      fun x f => (z.2 x f).mul_left (commute_of_mem_adjoin (commute_productMultiplicity_a q x) mp).symm⟩, fun k => Commute.mul_left ((c₀ Y).2.2 k) (commute_of_mem_adjoin (k 0).1 mp).symm⟩)
    (central_idempotent_conj_of_lift d (hMem8 1) (k 1) (v 1))
  have r₆ := (congrArg rank r₅).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  simp only [e₁, Matrix.mul_inv_rev, ← inv_eq_left_inv hConj, mul_assoc] at r₁ r₂ r₃ r₆ ⊢
  omega

end PureShimuraBounds2.TorusRealizesGoodSet.Proof4
