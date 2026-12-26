/- Reading edition
Defines grading elements for the adjoint action and graded projections, proves there are
only countably many such projections, and gives bounded height lemmas for rational
solutions of linear systems.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.PureShimura.N.NilpotentOrbitConeAssembly
import P.SpecialPoints.E.EigenvectorStabilityAndConicReduction
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
open PureShimura2 PureShimura2.L PureShimura2.N.NilpotentOrbitDegeneration Matrix K
open Siegel2 (intMatrixToReal2)
variable {D : Datum2} {R : ℕ} (s : isBoundedDatum D R) {w : Vec2 D.n ℝ} {G : SquareMatrix D.n ℤ}
def SubFamily (R : ℕ) (G : SquareMatrix D.n ℤ) (U : Submodule ℝ (Vec2 D.n ℝ)) : Prop := (∀ i j, |G i j| ≤ R) ∧ ∀ x, x ∈ U ↔ ∃ v, intMatrixToReal2 G *ᵥ v = x
def IsGradingElement2 (Q : SquareMatrix D.n ℝ) (J : Set (Fin D.n)) (w : Vec2 D.n ℝ) : Prop := (∀ i ∈ J, (Q *ᵥ w) i = 0) ∧
  (∀ z, (∀ i ∈ J, (Q *ᵥ z) i = 0) → ∀ v, ad D.L ℝ w *ᵥ v = (2 : ℝ) • v → ad D.L ℝ w *ᵥ ad D.L ℝ z *ᵥ v = (2 : ℝ) • ad D.L ℝ z *ᵥ v) ∧
  ∀ v a b c e, a = ad D.L ℝ w *ᵥ v - (2 : ℝ) • v → b = ad D.L ℝ w *ᵥ a + a → c = ad D.L ℝ w *ᵥ b - b →
    e = ad D.L ℝ w *ᵥ c + (2 : ℝ) • c → ad D.L ℝ w *ᵥ e = 0
def IsWeightTwoOrthogonalProjection (Q : SquareMatrix D.n ℝ) (J : Set (Fin D.n)) (π : SquareMatrix D.n ℝ) : Prop := ∃ w, IsGradingElement2 Q J w ∧ πᵀ = π ∧
  (∀ x, ad D.L ℝ w *ᵥ π *ᵥ x = (2 : ℝ) • π *ᵥ x) ∧ ∀ x, ad D.L ℝ w *ᵥ x = (2 : ℝ) • x → π *ᵥ x = x
theorem grading_projections_countable (Q : SquareMatrix D.n ℝ) (J) : {π | IsWeightTwoOrthogonalProjection Q J π}.Countable := by
  choose! w h using fun π (h : IsWeightTwoOrthogonalProjection Q J π) => h
  let T := fun π => LinearMap.toContinuousLinearMap (ad D.L ℝ (w π)).mulVecLin
  have k : ∀ π π', IsWeightTwoOrthogonalProjection Q J π → IsWeightTwoOrthogonalProjection Q J π' → ‖T π - T π'‖ < 1 → π * π' = π' := fun π π' a b d => mulVec_injective (funext fun x =>
    (mulVec_mulVec _ _ _).symm.trans ((h π a).2.2.2 _ (eigenvector_preserved_of_close d ((h π' b).1.2.1 _ (h π a).1.1) ((h π' b).2.2.1 x) ((h π a).1.2.2 _))))
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun π => Metric.ball (T π) 2⁻¹) (fun π a π' b n =>
    Metric.ball_disjoint_ball (le_of_not_gt fun d => n ?_)) (fun _ _ => Metric.isOpen_ball) fun _ _ => Metric.nonempty_ball.2 (by norm_num)
  rw [show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, dist_eq_norm] at d
  have := congrArg transpose (k π π' a b d)
  rwa [transpose_mul, (h π a).2.1, (h π' b).2.1, k π' π b a (norm_sub_rev (T π) _ ▸ d)] at this
theorem embed2 {q : ℚ} (h : flagWeightsSatisfy R (q : ℝ)) : flagWeightsSatisfy R q := P.bound_of_injective_map (Rat.castHom ℝ) h
theorem rat_const_bound_of_index_le (s : Sc) (n : ℕ) {q : ℚ} {j : ℕ} [polyQbar ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by decide) : flagWeightsSatisfy (s.affineLineGrading n) q := K.degreeBlock (K := ℚ) (b := q) s n l ()
theorem exists_bounded_rational_solution {σ τ : Type} [Fintype σ] (B : ScaleAtLeast65536 R) (c : Fintype.card (Option σ) ≤ R) {M : τ → σ → ℚ} {g : τ → ℚ} (m : ∀ t s, flagWeightsSatisfy R (M t s))
    (h : ∀ t, flagWeightsSatisfy R (g t)) {z : σ → ℚ} (e : ∀ t, M t ⬝ᵥ z + g t = 0) : ∃ z', (∀ t, M t ⬝ᵥ z' + g t = 0) ∧ ∀ s, flagWeightsSatisfy (A 1 R) (z' s) := by
  have k : ∀ t (x : Option σ → ℚ), (fun o => ((o.elim (g t) (M t) : ℚ) : ℂ)) ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔
      g t * x none + M t ⬝ᵥ (fun i => x (some i)) = 0 := fun t x => by
    simp only [dotProduct, Fintype.sum_option, Option.elim]
    norm_cast
  obtain ⟨x, ⟨a, b⟩, d⟩ := (everyAtom.bounded_integral_kernel (Option σ) R (Set.range fun t o => ((o.elim (g t) (M t) : ℚ) : ℂ)) B c (by
    rintro _ ⟨t, rfl⟩ ⟨_ | o, _⟩
    exacts [P.height_bound_map (Rat.castHom ℂ) (h t), P.height_bound_map (Rat.castHom ℂ) (m t o)])).2 (.X none)
    ((MvPolynomial.totalDegree_X _).trans_le (le_trans (by decide) B))
    ⟨fun o => o.elim 1 z, Set.forall_mem_range.2 fun t => (k t _).2 (by simpa [add_comm] using e t), by simp⟩
  replace d : x none ≠ 0 := by simpa using d
  have i := fun o => Rat.coe_int_num_of_den_eq_one (b o).1
  have j : ∀ o, |(x o).num| ≤ A 1 R := fun o => by exact_mod_cast (i o).symm ▸ (b o).2
  refine ⟨(x none)⁻¹ • fun i => x (some i), fun t => ?_, fun s => AuxiliaryGaloisFields.bounded_root_of_linear_relation (Setup6.constantLift B (by decide)) (Rat.num_ne_zero.2 d) (j none)
    (j (some s)) (by rw [i, i]; exact mul_inv_cancel_left₀ d _)⟩
  rw [dotProduct_smul, eq_neg_of_add_eq_zero_right ((k t x).1 (a _ ⟨t, rfl⟩)), smul_eq_mul]
  field_simp
  ring

open Complex Filter Topology
variable {m : ℕ} {y : Vec2 D.n ℝ}
def HasStableConeRepresentation (G : Fin m → SquareMatrix D.n ℤ) (p : ℝ × Vec2 D.n ℝ) : Prop := ∃ (x : Vec2 D.n ℝ) (s : Fin m → Vec2 D.n ℝ) (t : Fin m → ℝ),
  (x ∈ D.X ∧ ‖x‖ ≤ p.1) ∧ (∀ j, 0 ≤ t j ∧ ∀ i, |s j i| ≤ p.1) ∧ D.IsAdjointDomainShift (I • permutationTags (∑ j, t j • intMatrixToReal2 (G j) *ᵥ s j)) x p.2 ∧
    ∀ (τ : Fin m × Fin D.n × Bool → ℝ) (v : Fin m × Fin D.n × Bool → Vec2 D.n ℝ), (∀ k, 0 ≤ τ k ∧ ∀ i, |p.1 * (v k i - s k.1 i)| ≤ 1) →
      TaggedIndex D p.1 (∑ k, τ k • intMatrixToReal2 (G k.1) *ᵥ v k)
def LayeredIndex (R : ℕ) (G : Fin m → SquareMatrix D.n ℤ) : Prop := m ≤ D.n ∧ ∃ w, WeightControlled D w ∧ (∃ G₀, SubFamily R G₀ (N.A.ev w 2)) ∧ ∀ j, ∃ U ≤ N.A.ev w 2, SubFamily R (G j) U
variable (D) in
def productCoeff (R : ℕ) (p : ℝ × Vec2 D.n ℝ) : Prop := ∃ (m : ℕ) (G : Fin m → SquareMatrix D.n ℤ), LayeredIndex R G ∧ HasStableConeRepresentation G p
theorem HasStableConeRepresentation.up {G : Fin m → SquareMatrix D.n ℤ} {ρ ρ' : ℝ} (h : HasStableConeRepresentation G (ρ, y)) (l : ρ ≤ ρ') : HasStableConeRepresentation G (ρ', y) :=
  let ⟨x, s, t, a, b, c, d⟩ := h
  ⟨x, s, t, ⟨a.1, a.2.trans l⟩, fun j => ⟨(b j).1, fun i => ((b j).2 i).trans l⟩, c, fun τ v k x m => (d τ v (fun j => ⟨(k j).1, fun i =>
    le_trans (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le_abs_of_nonneg ((norm_nonneg _).trans a.2) l) (abs_nonneg _))
      ((k j).2 i)⟩) x m).imp fun _ q => ⟨q.1, q.2.trans l⟩⟩
end PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
