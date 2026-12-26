/- Reading edition
Develops closure properties for functions given by bounded-degree polynomials. It uses
them to cut out rank conditions and Lie span membership by equations of controlled degree,
and shows that discs with countably many values are constant.
-/

import P.MixedShimura.H.HolomorphicDiscsInSpecialLoci

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SymmetricOrbitExtensions
open Matrix Complex Siegel2 Filter Topology Metric MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {σ : Type} {a b : ℕ} {F F' : (σ → ℂ) → ℂ}
def IsPolynomialOfDegreeLE (a : ℕ) (F : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ a ∧ ∀ x, eval x P = F x
theorem IsPolynomialOfDegreeLE.const (c : ℂ) : IsPolynomialOfDegreeLE a fun _ : σ → ℂ => c := ⟨C c, by simp, fun _ => eval_C _⟩
theorem IsPolynomialOfDegreeLE.coord3 (i : σ) : IsPolynomialOfDegreeLE 1 fun x => x i := ⟨X i, (totalDegree_X _).le, fun _ => eval_X _⟩
theorem IsPolynomialOfDegreeLE.mono (h : IsPolynomialOfDegreeLE a F) (e : a ≤ b) : IsPolynomialOfDegreeLE b F := h.imp fun _ c => ⟨c.1.trans e, c.2⟩
theorem IsPolynomialOfDegreeLE.mul (h : IsPolynomialOfDegreeLE a F) (h' : IsPolynomialOfDegreeLE b F') : IsPolynomialOfDegreeLE (a + b) fun x => F x * F' x :=
  let ⟨P, p, e⟩ := h
  let ⟨Q, q, e'⟩ := h'
  ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add p q), fun x => by rw [map_mul, e, e']⟩
theorem IsPolynomialOfDegreeLE.sum2 {ι : Type} [Fintype ι] {H : ι → (σ → ℂ) → ℂ} (h : ∀ i, IsPolynomialOfDegreeLE a (H i)) : IsPolynomialOfDegreeLE a fun x => ∑ i, H i x := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun x => by simp only [map_sum, e]⟩
theorem IsPolynomialOfDegreeLE.prod_mul2 {m : ℕ} {H : Fin m → (σ → ℂ) → ℂ} (h : ∀ i, IsPolynomialOfDegreeLE a (H i)) : IsPolynomialOfDegreeLE (m * a) fun x => ∏ i, H i x := by
  choose P p e using h
  exact ⟨∏ i, P i, (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => p i).trans (by simp)),
    fun x => by simp only [map_prod, e]⟩
theorem IsPolynomialOfDegreeLE.linearMap_comp {m n : Type} [Fintype m] [Fintype n] {A : (σ → ℂ) → Matrix m n ℂ} (h : ∀ i j, IsPolynomialOfDegreeLE a fun x => A x i j)
    (φ : Matrix m n ℂ →ₗ[ℂ] ℂ) : IsPolynomialOfDegreeLE a fun x => φ (A x) := by
  classical
  have := IsPolynomialOfDegreeLE.sum2 fun i => IsPolynomialOfDegreeLE.sum2 fun j => (h i j).mul (IsPolynomialOfDegreeLE.const (a := 0) (φ (single i j 1)))
  convert this using 2 with x
  conv_lhs => rw [matrix_eq_sum_single (A x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem exists_rank_bound_equations {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : (σ → ℂ) → V → W) (hf : ∀ x, IsLinearMap ℂ (f x)) (h : ∀ A (φ : W →ₗ[ℂ] ℂ), IsPolynomialOfDegreeLE a fun x => φ (f x A))
    (U : Submodule ℂ V) (μ : ℕ) : ∃ 𝒬 : Set (MvPolynomial σ ℂ), (∀ P ∈ 𝒬, P.totalDegree ≤ (μ + 1) * a) ∧
      ∀ x, (∀ P ∈ 𝒬, eval x P = 0) ↔ Module.finrank ℂ (Submodule.span ℂ (f x '' U)) ≤ μ := by
  have : ∀ p : (Fin (μ + 1) → U) × (W →ₗ[ℂ] Fin (μ + 1) → ℂ),
      IsPolynomialOfDegreeLE ((μ + 1) * a) fun x => (Matrix.of fun i => p.2 (f x (p.1 i))).det := fun p => by
    simp only [det_apply']
    exact IsPolynomialOfDegreeLE.sum2 fun s => ((IsPolynomialOfDegreeLE.const (a := 0) _).mul (IsPolynomialOfDegreeLE.prod_mul2 fun i => h _ (LinearMap.proj i ∘ₗ p.2))).mono (by omega)
  choose P p e using this
  refine ⟨Set.range P, Set.forall_mem_range.2 p, fun x => ?_⟩
  simp only [Set.forall_mem_range, e]
  refine ⟨fun z => by_contra fun c => ?_, fun c p => by_contra fun n => ?_⟩
  · obtain ⟨v, hLinIndep⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 c))
    choose A a1 a2 using fun k => (Submodule.span_eq (U.map ((hf x).mk' _))).le (v k).2
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ fun k => (v k : W)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hLinIndep.map' _ (Submodule.ker_subtype _)).fintypeLinearCombination_injective)
    have := z (fun k => ⟨A k, a1 k⟩, L)
    rw [show (Matrix.of fun i => L (f x (A i))) = 1 from Matrix.ext fun i j => by
      have : L (v i) = Pi.single i 1 := by simpa using LinearMap.congr_fun hL (Pi.single i 1)
      rw [of_apply, show f x (A i) = v i from a2 i, this, one_apply, Pi.single_apply]
      simp only [eq_comm], det_one] at this
    exact one_ne_zero this
  · have := (LinearIndependent.of_comp (v := fun k => (⟨f x (p.1 k), Submodule.subset_span ⟨_, (p.1 k).2, rfl⟩⟩ :
      Submodule.span ℂ (f x '' U))) (p.2 ∘ₗ Submodule.subtype _)
      (linearIndependent_rows_of_det_ne_zero n)).fintype_card_le_finrank.trans c
    simp at this
end

def DefiningMatrices (ι : Type) (δ : ℕ) (U : Submodule ℂ (MatrixFamily (g + r) ℂ)) : Prop := ∃ 𝒬 : Set (MvPolynomial (ι ⊕ EuclideanPlane (g + r)) ℂ),
  (∀ P ∈ 𝒬, P.totalDegree ≤ δ) ∧ ∀ d, ∀ T ∈ siegelBlockMatrices g r, (∀ P ∈ 𝒬, eval (Sum.elim d (pairEntry T)) P = 0) ↔ inducedMap T ∈ U

theorem lieSpan_cutOut_degree_bound (l : auxiliaryForms) (ι : Type) {𝔥 : Lie (g + r)} {y : CoordinateFamily (g + r)} (a : IsAdmissibleExtension 𝔥 y) :
    DefiningMatrices ι ((4 * ((g + r) * (g + r)) + 1) * 2) (degreeBlock 𝔥) := by
  let p : (ι ⊕ EuclideanPlane (g + r) → ℂ) → CoordinateFamily (g + r) := fun x => Matrix.of fun i j => x (.inr (i, j))
  have hQuotForms : ∀ i j, IsPolynomialOfDegreeLE 1 fun x => periodGraphQuotient (p x) i j := by
    rintro i (j | j)
    · exact IsPolynomialOfDegreeLE.const ((1 : CoordinateFamily (g + r)) i j)
    · simpa [periodGraphQuotient, p] using (IsPolynomialOfDegreeLE.const (a := 0) (-1)).mul (IsPolynomialOfDegreeLE.coord3 (Sum.inr (i, j) : ι ⊕ EuclideanPlane (g + r)))
  have hInclForms : ∀ i j, IsPolynomialOfDegreeLE 1 fun x => periodGraphInclusion (p x) i j := by
    rintro (i | i) j
    · exact IsPolynomialOfDegreeLE.coord3 (Sum.inr (i, j) : ι ⊕ EuclideanPlane (g + r))
    · exact IsPolynomialOfDegreeLE.const ((1 : CoordinateFamily (g + r)) i j)
  have m1 : ∀ (A : MatrixFamily (g + r) ℂ) i j, IsPolynomialOfDegreeLE 1 fun x => (periodGraphQuotient (p x) * A) i j := fun A i j =>
    IsPolynomialOfDegreeLE.sum2 fun k => (hQuotForms i k).mul (IsPolynomialOfDegreeLE.const (a := 0) _)
  have hMulForms : ∀ (A : MatrixFamily (g + r) ℂ) i j, IsPolynomialOfDegreeLE 1 fun x => (A * periodGraphInclusion (p x)) i j := fun A i j =>
    IsPolynomialOfDegreeLE.sum2 fun k => (IsPolynomialOfDegreeLE.const (a := 0) _).mul (hInclForms k j)
  obtain ⟨𝒬, hDegSpec, hQSpec⟩ := exists_rank_bound_equations (a := 2) (fun x (A : MatrixFamily (g + r) ℂ) => periodGraphQuotient (p x) * A * periodGraphInclusion (p x))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩)
    (fun A => IsPolynomialOfDegreeLE.linearMap_comp fun i j => IsPolynomialOfDegreeLE.sum2 fun k => (m1 A i k).mul (hInclForms k j)) (degreeBlock 𝔥) (exists_lift_embedding (degreeBlock 𝔥) y)
  obtain ⟨delta6, hPairFirst, hPairSecond⟩ := exists_rank_bound_equations (a := 1) (fun x (A : MatrixFamily (g + r) ℂ) => (periodGraphQuotient (p x) * A, A * periodGraphInclusion (p x)))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩) (fun A φ => by
      obtain ⟨P, hPDeg, hPSpec⟩ := IsPolynomialOfDegreeLE.linearMap_comp (m1 A) (φ ∘ₗ LinearMap.inl _ _ _)
      obtain ⟨Q, hQDeg, hQSpec2⟩ := IsPolynomialOfDegreeLE.linearMap_comp (hMulForms A) (φ ∘ₗ LinearMap.inr _ _ _)
      exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hPDeg hQDeg), fun x => by
        rw [map_add, hPSpec, hQSpec2]; simp [← map_add]⟩) (degreeBlock 𝔥) (periodGraphPairRank (degreeBlock 𝔥) y)
  have hFinrankLe : exists_lift_embedding (degreeBlock 𝔥) y ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : periodGraphPairRank (degreeBlock 𝔥) y ≤ 4 * ((g + r) * (g + r)) :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  refine ⟨𝒬 ∪ delta6, fun P h => h.elim (fun h => (hDegSpec P h).trans (by omega)) fun h => (hPairFirst P h).trans (by omega), fun d T hT => ?_⟩
  simp only [Set.mem_union, or_imp, forall_and, hQSpec, hPairSecond]
  exact (((l.rankBound g r).1 𝔥 y a).1 T hT).symm.trans ⟨fun h => h.2.2, fun h => ⟨hT, a.2.1, h⟩⟩

theorem const_of_countable_values {n : ℕ} {T : ℂ → CoordinateFamily n} (h : IsHolomorphicAtIdentity (partitionEntropy T)) {𝒞 : Set (CoordinateFamily n)} (c : 𝒞.Countable) (h1 : ∀ᶠ t in 𝓝 0, T t ∈ 𝒞) :
    ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht => Matrix.ext fun i j => by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds 0 one_pos))
  refine (N.analytic_on_nhd_coord h (i, j)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Metric.eventually_nhds_iff_ball.2 ⟨ε, e0, fun u hu => ?_⟩) ht
  exact (c.image fun A => A i j).isTotallyDisconnected _ (Set.image_subset_iff.2 fun t ht => ⟨_, (he t ht).1, rfl⟩)
    ((convex_ball _ _).isPreconnected.image _ ((h (i, j)).continuousOn.mono fun t ht => (he t ht).2))
    ⟨u, hu, rfl⟩ ⟨0, mem_ball_self e0, rfl⟩

end MixedShimura2.SymmetricOrbitExtensions
