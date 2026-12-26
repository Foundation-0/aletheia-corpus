/- Reading edition
Develops the transcendence degree of coordinate ratios over a subfield, its invariance
under scaling, separable relations giving algebraicity, a dual-basis criterion for linear
independence, and corner matrices lying in tangent images.
-/

import P.MixedShimura.U.UltralimitRealizationOfModelPoints
import P.MixedShimura.E.ExponentialMonomialAndEmbeddingLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem projTrdeg_eq_of_proportional {κ : Type} (K : Subfield ℂ) {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : growthRate K y = growthRate K x := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [growthRate, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem trdeg_ratios_le_projTrdeg (hR : hLambdaR) {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ} {c₀ : κ} (h : x c₀ ≠ 0) :
    transcendenceDegreeOver K (fun k => x k / x c₀) ≤ growthRate K x :=
  have x0 : x ≠ 0 := fun e => h (congrFun e c₀)
  csSup_le' fun n hn => ((hR κ κ K x x x0 x0).1 c₀ h n).2 hn
theorem trdeg_le_of_generated_by (hR : hLambdaR) {κ : Type} [Fintype κ] {K : Subfield ℂ} {x : κ → ℂ} {n : ℕ} {t : Fin n → ℂ}
    (h : ∀ E : Subfield ℂ, K ≤ E → (∀ i, t i ∈ E) → ∀ k, x k ∈ E) : transcendenceDegreeOver K x ≤ n := by
  have hVecNeZero : (fun o : Option (Fin n) => o.elim 1 t) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have x0 : (fun o : Option κ => o.elim 1 x) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have m := h (kerFixedField K fun o : Option (Fin n) => o.elim 1 t) le_sup_left fun i => by
    simpa using coordinate_ratio_mem K (fun o : Option (Fin n) => o.elim 1 t) none (some i)
  have h1 := ratio_rank_le_of_dependence hR (K := K) hVecNeZero x0 fun o o' => isAlgebraic_of_mem2
    (div_mem (by cases o'; exacts [one_mem _, m _]) (by cases o; exacts [one_mem _, m _]))
  refine csSup_le' fun e ⟨j, hj⟩ => ?_
  have h2 := ((hR _ _ K _ _ x0 x0).1 none one_ne_zero e).2 ⟨fun i => some (j i), by simp only [Option.elim, div_one]; exact hj⟩
  by_contra hn
  obtain ⟨j, hj⟩ := ((hR _ _ K _ _ hVecNeZero hVecNeZero).1 none one_ne_zero (n + 1)).1 (by omega)
  have hJInj : Function.Injective j := fun a b e => hj.injective (by simp only [e])
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨hJInj, by simp⟩).2 none
  exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
theorem ratioField_le_of_ratios_mem {κ : Type} {K E : Subfield ℂ} {x : κ → ℂ} (h : K ≤ E) (hx : ∀ c₀ c, x c / x c₀ ∈ E) : kerFixedField K x ≤ E :=
  sup_le h (Subfield.closure_le.2 (by rintro _ ⟨a, b, rfl⟩; exact hx a b))
theorem theta_ratio_mem_of_coord_ratios_mem {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {E : Subfield ℂ} {T : CoordinateFamily (g + r)} {c₀ : PreservesUpper g r M}
    (h0 : co M T c₀ ≠ 0) (h : ∀ k, co M T k / co M T c₀ ∈ E) (i i' : Fin D.n) : D.θ T i' / D.θ T i ∈ E := by
  have e : co M T = fun k => co M T k / co M T c₀ * co M T c₀ := funext fun k => (div_mul_cancel₀ _ h0).symm
  have e2 : ∀ β : PreservesUpper g r M →₀ ℕ, monomialEval2 (fun _ => co M T c₀) β = co M T c₀ ^ β.degree := fun β =>
    Finset.prod_pow_eq_pow_sum _ _ _
  change monomialEval2 _ _ / monomialEval2 _ _ ∈ E
  rw [e, monomial_eval_mul, monomial_eval_mul, e2, e2, (D.hom i' i).1, mul_div_mul_right _ _ (pow_ne_zero _ h0)]
  exact div_mem (prod_mem fun k _ => pow_mem (h k) _) (prod_mem fun k _ => pow_mem (h k) _)
theorem exists_separable_relation_of_closure_mem (hIndexJ : DerivationFromBoundedRelations) {κ : Type} [Fintype κ] {K : Subfield ℂ} {x : κ → ℂ} {y : ℂ}
    (h : ∀ E : Subfield ℂ, IsAlgClosed E → K ≤ E → (∀ k, x k ∈ E) → y ∈ E) : ∃ Q : MvPolynomial (Option κ) ℂ,
      Over K Q ∧ eval (fun o => o.elim y x) Q = 0 ∧ eval (fun o => o.elim y x) (pderiv none Q) ≠ 0 := by
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨D, d1, d2⟩ := hIndexJ.1 (Option κ) K (fun o => o.elim y x) (fun o => o.elim 1 0) fun P a b => by
    simp [Fintype.sum_option, hn P a b]
  obtain ⟨E, e1, e2, -⟩ := hIndexJ.2 1 fun _ => D
  have := (e1 y).1 (h E e2 (fun t ht => (e1 t).2 fun _ => d1 t ht) fun k => (e1 _).2 fun _ => d2 (some k)) 0
  exact one_ne_zero ((d2 none).symm.trans this)
theorem isAlgebraic_of_separable_relation (hIndexJ : DerivationFromBoundedRelations) {κ : Type} [Fintype κ] {K : Subfield ℂ} {x : κ → ℂ} {y : ℂ} (hx : ∀ k, x k ∈ K)
    {Q : MvPolynomial (Option κ) ℂ} (o : Over K Q) (h0 : eval (fun o => o.elim y x) Q = 0)
    (h1 : eval (fun o => o.elim y x) (pderiv none Q) ≠ 0) : IsAlgebraic K y := by
  by_contra hn
  obtain ⟨D, d1, d2⟩ := hIndexJ.1 Unit K (fun _ => y) (fun _ => 1) fun P a b => by
    obtain ⟨P, rfl⟩ := over_iff_exists_map.1 a
    have : P = 0 := algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2 hn : AlgebraicIndependent K
      fun _ : Unit => y) P (by rw [eval_map] at b; exact b)
    simp [this]
  obtain ⟨E, e1, -, hBoundE, -⟩ := hIndexJ.2 1 fun _ => D
  have := hBoundE _ Q (fun o => o.elim y x) (fun m => (e1 _).2 fun _ => d1 _ (o m)) 0
  rw [h0, map_zero, Fintype.sum_option] at this
  simp only [Option.elim, d2 (), d1 _ (hx _), mul_zero, Finset.sum_const_zero, add_zero, mul_one] at this
  exact h1 this.symm
theorem linearIndependent_iff_exists_dual {R J κ : Type} [Field R] [Fintype J] [DecidableEq J] [Fintype κ] {x : J → κ → R} :
    LinearIndependent R x ↔ ∃ lam : J → κ → R, ∀ j j', ∑ k, lam j k * x j' k = if j = j' then 1 else 0 := by
  classical
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (Fintype.linearCombination R x).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun a e => funext (Fintype.linearIndependent_iff.1 h a e))
    refine ⟨fun j k => f (fun i => if k = i then 1 else 0) j, fun j j' => ?_⟩
    have := congrFun (LinearMap.congr_fun hf (Pi.single j' 1)) j
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply] at this
    rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply, Pi.single_apply] at this
    simpa [mul_comm] using this
  · rintro ⟨lam, h⟩
    refine Fintype.linearIndependent_iff.2 fun a e j => ?_
    have : ∑ k, lam j k * (∑ i, a i • x i) k = a j := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm _ (a _), ← Finset.mul_sum, h]
      simp
    rw [← this, e]; simp
theorem exists_rational_basis_complex_indep (𝔲 : Sub r) : ∃ S : Fin (Module.finrank ℚ 𝔲) → ReducedFourVertexData r ℚ, (∀ i, S i ∈ 𝔲) ∧
    (∀ Y ∈ 𝔲, ∃ c : Fin _ → ℂ, local_rules (realMatrix Y) = ∑ i, c i • local_rules (realMatrix (S i))) ∧
    ∀ a : Fin _ → ℂ, ∑ i, a i • local_rules (realMatrix (S i)) = 0 → ∀ i, a i = 0 := by
  let b := Module.finBasis ℚ 𝔲
  refine ⟨fun i => b i, fun i => (b i).2, fun Y hY => ⟨fun i => b.repr ⟨Y, hY⟩ i, ?_⟩, fun a e => ?_⟩
  · have := congrArg Subtype.val (b.sum_repr ⟨Y, hY⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at this
    ext i j
    have e := congrFun (congrFun this i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
    simp only [local_rules, realMatrix, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ofReal_ratCast]
    exact_mod_cast e.symm
  · have li : LinearIndependent ℚ fun i (p : Fin r × Fin r) => (b i).1 p.1 p.2 :=
      Fintype.linearIndependent_iff.2 fun c h => Fintype.linearIndependent_iff.1 b.linearIndependent c (by
        ext i j
        simpa [Matrix.sum_apply] using congrFun h (i, j))
    obtain ⟨lam, h⟩ := linearIndependent_iff_exists_dual.1 li
    refine Fintype.linearIndependent_iff.1 (linearIndependent_iff_exists_dual (x := fun i (p : Fin r × Fin r) => (((b i).1 p.1 p.2 : ℚ) : ℂ)).2
      ⟨fun j k => lam j k, fun j j' => ?_⟩) a (funext fun p => ?_)
    · have := congrArg (Rat.cast : ℚ → ℂ) (h j j')
      push_cast at this
      rw [this]; split_ifs <;> simp
    · simpa [local_rules, realMatrix, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem corner_mem_tangentImage {𝔲 : Sub r} {S : ReducedFourVertexData r ℚ} (h : S ∈ 𝔲) (T : CoordinateFamily (g + r)) : idempotent_combination_mul g (local_rules (realMatrix S)) ∈ lieTangentSubspace (modular_uniform_below_budget g 𝔲) T := by
  refine Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan ⟨S, h, rfl⟩, ?_⟩
  have : toC (fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 : MatrixFamily (g + r) ℚ) =
      fromBlocks 0 (idempotent_combination_mul g (local_rules (realMatrix S))) 0 0 := by
    ext (i | i) (j | j) <;> try simp [toC]
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_combination_mul, local_rules, realMatrix]
  simp only [this, periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
instance (G : ℕ) : Countable (SubFamily G) :=
  have : Countable (MatrixFamily G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Subtype.countable
end MixedShimura2
