/- Reading edition
Bounds valuations using transcendence basis heights, establishes derivative and
denominator identities, and constructs scaled frames satisfying local integrality
conditions.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.L.LogJacobianValuationDescent
import P.UniformPoints.D.DeterminantValuationEstimates
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ScaledLocalCharts.C
open Set UniformBounds2 Filter
open BoundContext (Over)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open DerivationHeights.Val (Top valuation_pos)
open UniformPoints2.TranscendenceHeights.W (div_mem_iff_valuation_le_of_ne_zero scaled_det_valuation_le)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ]

theorem eventually_valuation_le_height_pow_of_mem (z : σ → K) {a : K} (m : a ∈ Algebra.adjoin k (range z)) : ∀ᶠ c : ℕ in atTop, ∀ O, Over k O → O.valuation a ≤ ht z O ^ c := by
  induction m using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact (eventually_ne_atTop 0).mono fun c n O _ => (valuation_le_inv_height z O i).trans (le_self_pow₀ (one_le_height7 z O) n)
  | algebraMap r => exact .of_forall fun c O o => ((O.valuation_le_one_iff _).2 (o r)).trans (one_le_pow₀ (one_le_height7 z O))
  | add x y _ _ p q => exact (p.and q).mono fun c h O o => O.valuation.map_add_le (h.1 O o) (h.2 O o)
  | mul x y _ _ p q =>
    obtain ⟨c, h⟩ := (p.and q).exists
    exact (eventually_ge_atTop (c + c)).mono fun c' l O o => by
      rw [map_mul]
      exact (mul_le_mul' (h.1 O o) (h.2 O o)).trans ((pow_add _ _ _).ge.trans (pow_le_pow_right₀ (one_le_height7 z O) l))

theorem eventually_exists_scaled_height_bound {z : σ → K} (b : IsTranscendenceBasis k z) (τ : K) : ∀ᶠ c : ℕ in atTop, ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![τ] O ≤ ht z O ^ c := by
  obtain ⟨p, p0, e⟩ := b.isAlgebraic.isAlgebraic τ
  filter_upwards [(eventually_all_finset (Finset.range (p.natDegree + 1))).2 fun i _ => eventually_valuation_le_height_pow_of_mem z (p.coeff i).2] with c h
  refine ⟨p.leadingCoeff, fun q => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext q), fun O o => ?_⟩
  rcases le_total (O.valuation τ) 1 with l | l
  · exact (mul_le_of_le_one_right' (ht_le_of_forall_valuation_le le_rfl (by simpa using l))).trans (h _ (Finset.self_mem_range_succ _) O o)
  refine (mul_le_mul' le_rfl (ht_le_of_forall_valuation_le l (by simp))).trans (le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le l) p.natDegree))
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at e
  rw [mul_right_comm, ← map_pow, ← map_mul, ← O.valuation.map_neg, ← map_mul]
  refine (congrArg (fun x => O.valuation (x * τ)) e).ge.trans ?_
  rw [Finset.sum_mul]
  refine O.valuation.map_sum_le fun i n => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i (Finset.mem_range.2 ((Finset.mem_range.1 n).trans (Nat.lt_succ_self _))) O o) (pow_le_pow_right₀ l (Finset.mem_range.1 n))

theorem exists_pow_mul_and_div_mem {O : ValuationSubring K} {l : K} (t : Top O l) {h : σ → K} (n : ∀ i, h i ≠ 0) : ∃ B : ℕ, ∀ i, l ^ B * h i ∈ O ∧ l ^ B / h i ∈ O := by
  have : ∀ y ≠ (0 : K), ∀ᶠ B : ℕ in atTop, l ^ B / y ∈ O := fun y hyNe => (t.2.2 y hyNe).elim fun m q => (eventually_ge_atTop m).mono fun B a =>
    (div_mem_iff_valuation_le_of_ne_zero hyNe).2 ((map_pow _ _ _).trans_le ((pow_le_pow_of_le_one zero_le t.2.1.le a).trans q))
  exact (eventually_all.2 fun i => ((this _ (inv_ne_zero (n i))).mono fun B a => by rwa [div_inv_eq_mul] at a).and (this _ (n i))).exists

theorem derivation_mem_adjoin_of_generators2 (δ : Derivation k K K) {O : ValuationSubring K} (o : Over k O) {S : Set K} (h : ∀ a ∈ S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S) :
    ∀ a ∈ Algebra.adjoin k S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨o r, (δ.map_algebraMap r).symm ▸ zero_mem _⟩
  | add x y _ _ p q => exact ⟨add_mem p.1 q.1, map_add δ x y ▸ add_mem p.2 q.2⟩
  | mul x y a b p q => exact ⟨mul_mem p.1 q.1, δ.leibniz x y ▸ add_mem (mul_mem a q.2) (mul_mem b p.2)⟩

theorem mul_derivation_inv_eq (δ : Derivation k K K) (h x : K) : h * δ x⁻¹ = -(h * δ x) * x⁻¹ ^ 2 ∧ h * δ x⁻¹ = -(h * δ x / x) * x⁻¹ ^ 1 := by
  rw [δ.leibniz_inv, smul_eq_mul]
  exact ⟨by ring, by ring⟩

theorem div_mem_of_scaled_valuation_le_pow {O : ValuationSubring K} {g π X : K} {m : ℕ} (p : π ≠ 0) (h : O.valuation (g * π ^ (m - m ⌈/⌉ 0) / X) ≤ O.valuation π ^ m) : g / X ∈ O := by
  rw [ceilDiv_zero, Nat.sub_zero, mul_div_right_comm, map_mul, map_pow, mul_le_iff_le_one_left (pow_pos (valuation_pos p) m)] at h
  exact (O.valuation_le_one_iff _).1 h

theorem flat {O : ValuationSubring K} {g J P : K} {m : ℕ} (j : J ≠ 0) (q : P ∈ O) (h : O.valuation g ≤ 1 * O.valuation J ^ m) : g / (J / P) ^ m ∈ O := by
  rw [div_pow, div_div_eq_mul_div, mul_div_right_comm]
  exact mul_mem ((div_mem_iff_valuation_le_of_ne_zero (pow_ne_zero m j)).2 (by rwa [map_pow, ← one_mul (_ ^ m)])) (pow_mem q m)

theorem div_pow_mem_of_valuation_le {O : ValuationSubring K} {a f Θ X : K} {m : ℕ} (hfNe36 : f ≠ 0) (l : O.valuation a ≤ O.valuation f) (h : f * Θ ^ m / X ^ m ∈ O) : a / (X / Θ) ^ m ∈ O := by
  have := mul_mem ((div_mem_iff_valuation_le_of_ne_zero hfNe36).2 l) h
  rwa [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hfNe36, ← div_div_eq_mul_div, ← div_pow] at this

theorem inv_mem_iff_one_le_valuation {O : ValuationSubring K} {f : K} (hfNe36 : f ≠ 0) : f⁻¹ ∈ O ↔ 1 ≤ O.valuation f := by rw [← one_div, div_mem_iff_valuation_le_of_ne_zero hfNe36, map_one]

variable [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
theorem ne_zero_of_logJacobian_ne_zero3 {u : σ → K} (h : map_log_jacobian_det D u ≠ 0) (j : σ) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

variable [CharZero k] (fg : FinitelyGeneratedExtension k K) (homogeneousData : TranscendenceBasisWithDualDerivations z D)
include homogeneousData
theorem exists_transcendence_basis_and_generator : ∃ (y : Fin (Fintype.card σ) → K) (θ : K), IsTranscendenceBasis k y ∧ IntermediateField.adjoin k (insert θ (range y)) = ⊤ := by
  have := homogeneousData.fin
  have := homogeneousData.sector_and_auxiliary_inputs
  obtain ⟨θ, h⟩ := Field.exists_primitive_element (IntermediateField.adjoin k (range z)) K
  refine ⟨z ∘ (Fintype.equivFin σ).symm, θ, (isTranscendenceBasis_equiv _).2 homogeneousData.tb, ?_⟩
  rw [(Equiv.surjective _).range_comp, ← union_singleton, ← IntermediateField.adjoin_adjoin_left, h, IntermediateField.restrictScalars_top]
include fg
theorem exists_uniformizer_jacobian_quotient_bound (hLocalJacobianData : localJacobianBoundProperties) (hDualDerivations : DualDerivationsAndJacobianChange) (d2 : adaptedBasisProperties) {h w : σ → K} {D' : σ → Derivation k K K} (f' : TranscendenceBasisWithDualDerivations h D') {O : ValuationSubring K} {i : σ} (d : IsValuationAdaptedBasis k O w i)
    (size2 : ∀ a c, O.valuation (h a * D' a c) ≤ O.valuation c) : ∃ π, IsValuationUniformizer O π ∧ ∀ m g, HasLogJacobianValuationBound D O m g 1 → O.valuation (g / (map_log_jacobian_det D h / ∏ a, h a) ^ m) ≤ O.valuation π ^ m := by
  obtain ⟨hDim, -, ⟨π, un⟩, up, -⟩ := d2 k K fg σ O w i d
  refine ⟨π, un, fun m g a => ?_⟩
  obtain ⟨hTbNeZero, ch⟩ := (hDualDerivations k K fg σ h f'.tb).2 z D homogeneousData
  rw [(hLocalJacobianData k K fg σ z D homogeneousData O hDim).2.1 _ i m g 1 (up π un) (by rwa [Function.update_self]), one_mul, ch D' f'] at a
  have r := scaled_det_valuation_le O (Matrix.of fun a b => D' a (Function.update w i π b)) h _ i (d2 k K fg σ O _ i (up π un)).2.1 fun a b => size2 a _
  rw [Function.update_self] at r
  rw [div_eq_mul_inv, ← inv_pow, map_mul, map_pow]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [← mul_pow, ← map_mul, inv_div, mul_right_comm, mul_div_cancel₀ _ hTbNeZero]
  exact pow_le_pow_left' r m

theorem exists_scaled_jacobian_chart_of_strict_bound (local_approximation_data_construction : LocalJacobianFactorization) {O O₁ : ValuationSubring K} (o : Over k O) (le : O ≤ O₁) (htPos2 : ∀ b ≠ 0, O₁.valuation b < 1 → Top O b) {m : ℕ} (m0 : 0 < m) {g : K} (hStepAux5 : g ≠ 0)
    (reg : IsDiscreteValuationRingOver k O₁ → HasLogJacobianValuationBound D O₁ m g 1) {h : σ → K} (hTbNeZero : map_log_jacobian_det D h ≠ 0) (l : O₁.valuation (g / (map_log_jacobian_det D h / ∏ a, h a) ^ m) < 1) :
    ∃ (ε : K) (h : σ → K), map_log_jacobian_det D h ≠ 0 ∧ Top O ε ∧ g / (ε * (map_log_jacobian_det D h / ∏ a, h a)) ^ m ∈ O := by
  have nz : ∀ {h : σ → K}, map_log_jacobian_det D h ≠ 0 → map_log_jacobian_det D h / ∏ a, h a ≠ 0 := fun j => div_ne_zero j (Finset.prod_ne_zero_iff.2 fun a _ => ne_zero_of_logJacobian_ne_zero3 j a)
  by_cases q : ∃ π, IsValuationUniformizer O₁ π
  swap
  · obtain ⟨a, a0, a1, a2⟩ := ValuationDescent2.LogJacobianValuations.has_dense_range_of_ne_zero O₁ (fun π p0 p1 => by_contra fun n => q ⟨π, p0, p1, fun a b => not_lt.1 fun c => n ⟨a, b, c⟩⟩) (m + 1)
      (div_ne_zero hStepAux5 (pow_ne_zero _ (nz hTbNeZero))) l
    refine ⟨a, h, hTbNeZero, htPos2 a a0 a1, (O.valuation_le_one_iff _).1 (htPos2 _ (div_ne_zero hStepAux5 (pow_ne_zero _ (mul_ne_zero a0 (nz hTbNeZero)))) (lt_of_le_of_lt ?_ a1)).2.1.le⟩
    rwa [mul_pow, mul_comm, ← div_div, map_div₀, map_pow, div_le_iff₀ (pow_pos (valuation_pos a0) m), ← pow_succ']
  obtain ⟨π, p0, p1, p2⟩ := q
  have o₁ : Over k O₁ := fun c => le (o c)
  obtain ⟨u, hu, b⟩ := reg ⟨ValuationDescent2.LogJacobianValuations.isDiscreteValuationRing_of_uniformizer O₁ (π := ⟨π, (O₁.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e)) ((O₁.valuation_lt_one_iff _).2 p1) fun x x0 => by
    have x0 : (x : K) ≠ 0 := fun e => x0 (Subtype.ext e)
    obtain ⟨M, c⟩ := (htPos2 π p0 p1).2.2 x x0
    exact ValuationDescent2.LogJacobianValuations.scale2 O₁ p0 p2 M x x.2 ((map_pow _ _ _).ge.trans ((div_mem_iff_valuation_le_of_ne_zero x0).1 (le ((div_mem_iff_valuation_le_of_ne_zero x0).2 ((map_pow _ _ _).trans_le c))))), o₁⟩
  obtain ⟨n, e, h, δ, c, he, hTbNeZero, s⟩ := local_approximation_data_construction k K fg σ z D homogeneousData O₁ o₁ π p0 u hu
  have e1 : ∀ j, O₁.valuation (e j) ≤ 1 := fun j => (O₁.valuation_le_one_iff _).2 (he j)
  have hProdNe : ∏ j, e j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => c.ne.2 j
  have hProdValLt : O₁.valuation (∏ j, e j) < 1 := by
    rw [map_prod]
    refine (Finset.prod_le_one fun j _ => e1 j).lt_of_ne fun q => p1.ne ?_
    rw [c.mon.1, map_prod]
    exact Finset.prod_eq_one fun j a => by rw [map_zpow₀, (Finset.prod_eq_one_iff_of_le_one fun j _ => e1 j).1 q j a, one_zpow]
  rw [size2, mul_div_assoc, div_mem_iff_valuation_le_of_ne_zero (mul_ne_zero hProdNe (nz hTbNeZero))] at s
  have x0 := pow_ne_zero m (mul_ne_zero hProdNe (nz hTbNeZero))
  have x1 := (O₁.valuation_le_one_iff _).2 ((div_mem_iff_valuation_le_of_ne_zero x0).2 (b.trans (by rw [one_mul, map_pow]; exact pow_le_pow_left' s m)))
  rcases O.mem_or_inv_mem (g / ((∏ j, e j) * (map_log_jacobian_det D h / ∏ a, h a)) ^ m) with t | t
  · exact ⟨_, h, hTbNeZero, htPos2 _ hProdNe hProdValLt, t⟩
  refine ⟨_, h, hTbNeZero, htPos2 _ (mul_ne_zero hProdNe (div_ne_zero hStepAux5 x0)) (by rw [map_mul]; exact (mul_le_of_le_one_right' x1).trans_lt hProdValLt), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  rw [mul_right_comm, mul_pow, ← div_div, pow_succ (_ / _), div_mul_cancel_right₀ (div_ne_zero hStepAux5 x0), ← inv_pow]
  exact pow_mem t m
end UniformPoints2.ScaledLocalCharts.C
