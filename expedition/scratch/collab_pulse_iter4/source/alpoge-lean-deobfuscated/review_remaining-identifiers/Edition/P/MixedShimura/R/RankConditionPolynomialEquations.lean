/- Reading edition
Bounds total degrees of matrix products and of polynomials composed with polynomials. It
then constructs low-degree polynomial equations that cut out rank bounds on spans of
matrices, together with tangent-direction consequences at the extremal rank.
-/

import P.MixedShimura.R.RankLocusDeterminantEquations
import P.MixedShimura.R.RankEquationsForProjectedSpans
import P.MixedShimura.P.PolynomialDegreeAndAlgebraicDescriptions

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SymmetricOrbitExtensions
open Matrix Complex Siegel2 Filter Topology Metric MvPolynomial MixedShimura2.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem totalDegree_bind_le2 {σ τ : Type} {f : σ → MvPolynomial τ ℂ} {P : MvPolynomial σ ℂ} {a b : ℕ} (hP : P.totalDegree ≤ a)
    (hf : ∀ i, (f i).totalDegree ≤ b) : (bind₁ f P).totalDegree ≤ a * b := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((le_totalDegree hm).trans hP)
theorem totalDegree_matMul_le {σ l m n : Type} [Fintype m] {A : Matrix l m (MvPolynomial σ ℂ)} {B : Matrix m n (MvPolynomial σ ℂ)} {a b : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ a) (h' : ∀ i j, (B i j).totalDegree ≤ b) (i : l) (j : n) :
    ((A * B) i j).totalDegree ≤ a + b :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add (h i k) (h' k j))
theorem IsPolynomialOfDegreeLE.indexWeight {σ : Type} {a : ℕ} {P : MvPolynomial σ ℂ} (h : IsPolynomialOfDegreeLE a fun x => eval x P) : P.totalDegree ≤ a :=
  let ⟨_, q, e⟩ := h
  MvPolynomial.funext e ▸ q

open MixedShimura2.stabilizerMonoid in
theorem exists_rank_polynomials (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ) : ∃ (L : Type) (P : L → MvPolynomial (ι × κ) ℂ),
    (∀ l, (P l).totalDegree ≤ μ + 1) ∧
    ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x)) := by
  refine ⟨(Fin (μ + 1) → ι → ℂ) × ((κ → ℂ) →ₗ[ℂ] Fin (μ + 1) → ℂ), fun p => (linearFormMatrix p.1 p.2).det, fun p => IsPolynomialOfDegreeLE.indexWeight ?_,
    fun x => ⟨⟨fun h => by_contra fun c => ?_, fun h p => det_eval_eq_zero p.1 p.2 x h⟩, fun e y h a ha => by_contra fun c => ?_⟩⟩
  · simp only [det_apply', map_sum, map_mul, map_prod, map_intCast]
    exact IsPolynomialOfDegreeLE.sum2 fun s => ((IsPolynomialOfDegreeLE.const (a := 0) _).mul (IsPolynomialOfDegreeLE.prod_mul2 (a := 1) fun i => ⟨linearFormMatrix p.1 p.2 (s i) i,
      totalDegree_finsetSum_le fun e _ => (isHomogeneous_C_mul_X _ _).totalDegree_le, fun _ => rfl⟩)).mono (by omega)
  · obtain ⟨A, hA⟩ := exists_indep_combinations_of_rank_ge x (not_le.1 c)
    obtain ⟨L, hL⟩ := exists_dual_of_linearIndependent2 hA
    have : eval (fun e => x e.1 e.2) (linearFormMatrix A L).det = 0 := h (A, L)
    rw [RingHom.map_det, show (eval fun e => x e.1 e.2).mapMatrix (linearFormMatrix A L) = 1 from Matrix.ext fun k l =>
      (eval_linearFormMatrix A L x k l).trans (by rw [hL, one_apply, Pi.single_apply]; simp only [eq_comm]), det_one] at this
    exact one_ne_zero this
  · obtain ⟨A, hA⟩ := exists_indep_combinations_of_rank_ge x e.ge
    obtain ⟨L, hL⟩ := exists_dual_of_linearIndependent2 (hA.finCons fun m => c (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) m))
    have e1 : ∀ l, eval (fun e => x e.1 e.2) (linearFormMatrix (Fin.cons a A) L 0 l) = 0 := fun l => by
      rw [eval_linearFormMatrix, Fin.cons_zero, ha, map_zero]; rfl
    have e2 : ∀ l, directionalDerivative4 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (linearFormMatrix (Fin.cons a A) L 0 l) = if l = 0 then 1 else 0 :=
      fun l => (coordWeight_linear_eq_eval _ _ _).trans ((eval_linearFormMatrix (Fin.cons a A) L y 0 l).trans
        ((congrFun (hL 0) l).trans (Pi.single_apply _ _ _)))
    have hEvalSubmatrixEqOne : (eval fun e => x e.1 e.2).mapMatrix ((linearFormMatrix (Fin.cons a A) L).submatrix Fin.succ Fin.succ) = 1 :=
      Matrix.ext fun k l => (eval_linearFormMatrix (Fin.cons a A) L x k.succ l.succ).trans ((congrFun (hL k.succ) l.succ).trans (by
        rw [one_apply, Pi.single_apply]; simp only [Fin.succ_inj, eq_comm]))
    have : directionalDerivative4 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (linearFormMatrix (Fin.cons a A) L).det = 0 := h (Fin.cons a A, L)
    simp only [det_succ_row_zero, map_sum, directionalDerivative_mul, map_mul, e1, e2, mul_zero, zero_mul,
      add_zero, zero_add, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_zero,
      RingHom.map_det, hEvalSubmatrixEqOne] at this
    simp at this

theorem exists_rank_equations_with_tangent (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type)
    (R : L → MvPolynomial ((K × SymplecticIndex n × SymplecticIndex n) ⊕ EuclideanPlane n) ℂ), (∀ l, (R l).totalDegree ≤ (μ + μ' + 1) * 3) ∧ ∀ d T,
    ((∀ l, eval (Sum.elim d (pairEntry T)) (R l) = 0) ↔ exists_lift_embedding (chartData2 d) T ≤ μ ∧ periodGraphPairRank (chartData2 d) T ≤ μ') ∧ (exists_lift_embedding (chartData2 d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (pairEntry (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ chartData2 d, periodGraphQuotient T * Y * periodGraphInclusion T = 0 →
        (periodGraphQuotient Δ - periodGraphQuotient 0) * Y * periodGraphInclusion T + periodGraphQuotient T * Y * (periodGraphInclusion Δ - periodGraphInclusion 0) ∈
          Submodule.span ℂ ((fun A : MatrixFamily n ℂ => periodGraphQuotient T * A * periodGraphInclusion T) '' chartData2 d)) := by
  obtain ⟨n₀, P₀, d₀, h₀⟩ := exists_rank_polynomials K (EuclideanPlane n) μ
  obtain ⟨n₁, P₁, d₁, h₁⟩ := exists_rank_polynomials K (Fin n × SymplecticIndex n ⊕ SymplecticIndex n × Fin n) μ'
  obtain ⟨L', R', H', ⟨hLSpec, hRSpec, hHSpec⟩, e⟩ : ∃ (L' : Matrix (Fin n) (SymplecticIndex n) _) (R' : Matrix (SymplecticIndex n) (Fin n) _) (H' : K → MatrixFamily n _),
      ((∀ i j, totalDegree (L' i j) ≤ 1) ∧ (∀ i j, totalDegree (R' i j) ≤ 1) ∧ ∀ k i j, totalDegree (H' k i j) ≤ 1) ∧ ∀ d T,
      L'.map (eval (Sum.elim d (pairEntry T))) = periodGraphQuotient T ∧ R'.map (eval (Sum.elim d (pairEntry T))) = periodGraphInclusion T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (pairEntry T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), ⟨by
        rintro i (j | j) <;> simp [one_apply, apply_ite totalDegree], by
        rintro (i | i) j <;> simp [one_apply, apply_ite totalDegree], fun _ _ _ => (totalDegree_X _).le⟩, fun d T => ⟨by
        ext i (j | j) <;> simp [periodGraphQuotient, pairEntry, one_apply, apply_ite (eval _)], by
        ext (i | i) j <;> simp [periodGraphInclusion, pairEntry, one_apply, apply_ite (eval _)], fun k => by ext; simp⟩⟩
  let coordMap : CoordinateFamily n →ₗ[ℂ] EuclideanPlane n → ℂ := ⟨⟨pairEntry, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ₁ : Matrix (Fin n) (SymplecticIndex n) ℂ × Matrix (SymplecticIndex n) (Fin n) ℂ →ₗ[ℂ] Fin n × SymplecticIndex n ⊕ SymplecticIndex n × Fin n → ℂ :=
    ⟨⟨fun A => Sum.elim (fun e => A.1 e.1 e.2) fun e => A.2 e.1 e.2, fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩,
      fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have i0 : Function.Injective coordMap := fun _ _ h => Matrix.ext fun i j => congrFun h (i, j)
  have e0 : ∀ d T l, eval (Sum.elim d (pairEntry T)) (bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) =
      eval (fun p => coordMap (periodGraphQuotient T * (Matrix.of fun i j => d (p.1, i, j)) * periodGraphInclusion T) p.2) (P₀ l) := fun d T l => by
    rw [eval_bind]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    rfl
  refine ⟨_, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), Sum.rec
      (fun l => (totalDegree_bind_le2 (d₀ l) fun p => totalDegree_matMul_le (totalDegree_matMul_le hLSpec (hHSpec _)) hRSpec _ _).trans (by omega))
      (fun l => (totalDegree_bind_le2 (b := 1 + 1) (d₁ l) fun ⟨_, q⟩ => by
        cases q
        exacts [totalDegree_matMul_le hLSpec (hHSpec _) _ _, totalDegree_matMul_le (hHSpec _) hRSpec _ _]).trans (by omega)), fun d T => ?_⟩
  obtain ⟨r1, r2⟩ := span_image_and_finrank_of_injective (f := fun A : MatrixFamily n ℂ => periodGraphQuotient T * A * periodGraphInclusion T) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ coordMap i0
    fun k => Matrix.of fun i j => d (k, i, j)
  obtain ⟨-, hPsiComm⟩ := span_image_and_finrank_of_injective (f := fun A : MatrixFamily n ℂ => (periodGraphQuotient T * A, A * periodGraphInclusion T)) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ ψ₁
    (fun _ _ h => Prod.ext (Matrix.ext fun i j => congrFun h (.inl (i, j))) (Matrix.ext fun i j => congrFun h (.inr (i, j))))
    fun k => Matrix.of fun i j => d (k, i, j)
  rw [exists_lift_embedding, periodGraphPairRank, chartData2, r2, hPsiComm, ← (h₀ _).1, ← (h₁ _).1, Sum.forall]
  refine ⟨and_congr (forall_congr' fun l => Eq.congr_left (e0 d T l)) (forall_congr' fun l => Eq.congr_left ?_),
    fun h Δ h' Y hY h0 => ?_⟩
  · rw [Sum.elim_inr, eval_bind]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    exact congrArg (eval · _) (funext fun ⟨_, q⟩ => by cases q <;> rfl)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hY
  have hLeftAffine : ∀ t : ℂ, periodGraphQuotient (T + t • Δ) = periodGraphQuotient T + t • (periodGraphQuotient Δ - periodGraphQuotient 0) := fun t => by ext i (j | j) <;> simp [periodGraphQuotient, add_comm]
  have hRightAffine : ∀ t : ℂ, periodGraphInclusion (T + t • Δ) = periodGraphInclusion T + t • (periodGraphInclusion Δ - periodGraphInclusion 0) := fun t => by ext (i | i) j <;> simp [periodGraphInclusion]
  replace h' := fun l => h' (.inl l)
  simp only [Sum.elim_inl, e0, hLeftAffine, hRightAffine] at h'
  generalize periodGraphQuotient Δ - periodGraphQuotient 0 = A, periodGraphInclusion Δ - periodGraphInclusion 0 = B, periodGraphQuotient T = A₀, periodGraphInclusion T = B₀ at *
  have directionalDerivative4 : ∀ (H : MatrixFamily n ℂ) p, HasDerivAt (fun t : ℂ => coordMap ((A₀ + t • A) * H * (B₀ + t • B)) p)
      (coordMap (A * H * B₀ + A₀ * H * B) p) 0 := fun H p => by
    convert (((hasDerivAt_id' (0 : ℂ)).mul_const (coordMap (A * H * B₀ + A₀ * H * B) p)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_id' (0 : ℂ))).mul_const (coordMap (A * H * B) p))).const_add (coordMap (A₀ * H * B₀) p) using 1
    · funext t
      simp [Matrix.add_mul, Matrix.mul_add]
      ring
    · simp
  obtain ⟨_, a1, a2⟩ := r1.ge ((h₀ _).2 h (fun k => coordMap (A * (Matrix.of fun i j => d (k, i, j)) * B₀ +
    A₀ * (Matrix.of fun i j => d (k, i, j)) * B)) (fun l => by
      simpa only [zero_smul, add_zero] using (has_deriv_at_mv_polynomial_eval_zero (fun p : K × EuclideanPlane n => directionalDerivative4 _ p.2) (P₀ l)).deriv.symm.trans (h' l)) a (by
        simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_zero]
          using congrArg coordMap h0))
  refine (congrArg (· ∈ _) (i0 (a2.trans ?_))).mp a1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_add, smul_add,
    Finset.sum_add_distrib]

end MixedShimura2.SymmetricOrbitExtensions
