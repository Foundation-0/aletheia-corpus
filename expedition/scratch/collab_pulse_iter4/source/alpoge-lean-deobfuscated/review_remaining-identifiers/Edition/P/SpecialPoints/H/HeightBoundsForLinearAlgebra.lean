/- Reading edition
Defines entrywise height bounds for vectors and matrices and derives bounded solutions for
linear systems, eigenvalue height bounds, and coordinate bounds for isolated points of
countable polynomial zero sets.
-/

import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.SpecialPoints.C.ComplexFiberWitnessAssembly
import P.SpecialPoints.C.ComplexEquivalenceExtensionInstance
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.H.HeightTransferBetweenRealAndComplex
import P.SpecialPoints.B.BoundedRationalRelationsAmongAlgebraics

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.baseKernel
open Matrix Finset MvPolynomial PureShimuraBounds2.AlgebraicHeight
open PureShimuraBounds2.K (hcLe3 levelPowerOperator smallCols predicate_bound_at_level)
variable {F : ℕ → ℕ} {R R' k : ℕ} {σ τ : Type} {E : IntermediateField ℚ ℂ}
def IsIrreducibleClosed (R : ℕ) {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, flagWeightsSatisfy R (x i)
def Condition (R : ℕ) {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, flagWeightsSatisfy R (M i j)
theorem b2 (b : ScaleAtLeast65536 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem succ_le_tensor_pow (h : k ≤ R) : k + 1 ≤ scale2 R := by nlinarith [square_le_bound R]
theorem IsIrreducibleClosed.mono {x : σ → ℂ} (l : R ≤ R') (h : IsIrreducibleClosed R x) : IsIrreducibleClosed R' x := fun i => alg_bound_mono (h i) l
theorem has_bounded_coords_iff [Fintype σ] {x : σ → ℂ} : hasBoundedCoords ℂ R x ↔ IsIrreducibleClosed R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
theorem height_bound_single_one {K : Type} [CommRing K] [DecidableEq σ] (b : ScaleAtLeast65536 R) (i : σ) : IsIrreducibleClosed R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]
  split_ifs
  exacts [Int.cast_one (R := K) ▸ of_int_cast_abs_le (Int.ofNat_le.2 (b2 b (k := 1))) (b2 b), bounded_zero3 (b2 b)]
theorem hasBoundedCoords_of_countable {β : Type} [FiniteCoords ℂ β] {S : β → Prop} (b : ScaleAtLeast65536 R) (c : lexKey ℂ β ≤ R) (d : coeffBound2 R S) (h : {x | S x}.Countable) {x : β} (s : S x) :
    hasBoundedCoords ℂ (A 3 R) x :=
  PureShimuraBounds2.K.EqualityExpansion.coordinate_height_transfer.1 Unit β (A 2 R) (b.trans (le_ack_iterate2 2 R)) (Nat.zero_le _) (c.trans (le_ack_iterate2 2 R)) () x (·.elim)
    ((PureShimuraBounds2.FieldClosureComparison.complex_fiber_witnesses Unit β R b (Nat.zero_le _) c (fun _ p => S p.2) (fun _ _ _ _ e => d _ _ _ _ (eqv_snd e)) () () x s).2 h).1
variable [Fintype σ]
theorem coord_count_le_of_card_le (c : Fintype.card σ ≤ R) : lexKey ℂ (σ → ℂ) ≤ R := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le c
theorem coords_height_of_countable_zero_set (b : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R) {𝓔 : Set (MvPolynomial σ ℂ)} {x : σ → ℂ} (p : ∀ P ∈ 𝓔, productCoeff R P)
    (h : {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable) (s : ∀ P ∈ 𝓔, eval x P = 0) : IsIrreducibleClosed (A 3 R) x :=
  has_bounded_coords_iff.1 (hasBoundedCoords_of_countable (S := fun y => ∀ P ∈ 𝓔, eval y P = 0) b (coord_count_le_of_card_le c) (fun _ y _ y' e u P m => by
    have k : ∀ y : σ → ℂ, ev (K := ℂ) y (rename (fun i => (i, ())) P) = eval y P := fun y =>
      eval_rename (fun i => (i, ())) (fun p : σ × Unit => y p.1) P
    have z : ∀ y : σ → ℂ, ev (K := ℂ) y (C 0) = 0 := fun y => eval_C 0
    have := e _ _ (boundedPoly_rename (f := fun i => (i, ())) (fun _ _ => congrArg Prod.fst) (p P m)) (boundedPoly_C (bounded_zero3 (b2 b)))
    rw [k, k, z, z] at this
    exact this.1 (u P m)) h s)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem norm_charpoly_root_le [DecidableEq σ] (b : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R) {M : Matrix σ σ ℂ} {l : ℂ} {x : σ → ℂ} (m : Condition R M) (x0 : x ≠ 0) (e : M *ᵥ x = l • x) :
    flagWeightsSatisfy (A 43 R) l := by
  have := PureShimuraBounds2.K.equivalenceExtension.hcLe3 PureShimuraBounds2.FieldClosureComparison.complex_equivalence_extension b
  have : levelPowerOperator (hcLe3 b) (Fintype.card σ) 0 := ⟨c⟩
  have : smallCols ℂ (hcLe3 b) M 0 := ⟨fun y => m y.1 y.2.1⟩
  have d : coeffBound2 (A 40 R) fun l : ℂ => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x := predicate_bound_at_level (hcLe3 b) 40
  exact A_comp_eq_add 3 40 R ▸ hasBoundedCoords_of_countable (β := ℂ) (S := fun l => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x) (b.trans (le_ack_iterate2 40 R)) ((b2 b (k := 1)).trans (le_ack_iterate2 40 R)) d ((Module.End.finite_hasEigenvalue M.mulVecLin).countable.mono
    fun l ⟨x, a, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, a⟩) ⟨x, x0, e⟩ ()
theorem exists_bounded_solution_support_subset (g : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (m : Condition R M) (v : IsIrreducibleClosed R b) (e : ∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E)
    {x : σ → ℂ} (h : M *ᵥ x = b) : ∃ y, M *ᵥ y = b ∧ IsIrreducibleClosed (A 4 R) y ∧ (∀ j, y j ∈ E) ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨y, ⟨hyEq7, y2⟩, hMinimal⟩ := (InvImage.wf Function.support (wellFounded_lt (α := Set σ))).has_min
    {y : σ → ℂ | M *ᵥ y = b ∧ ∀ j, x j = 0 → y j = 0} ⟨x, h, fun _ => id⟩
  have u : ∀ z, M *ᵥ z = b → (∀ j, y j = 0 → z j = 0) → z = y := fun z p q => funext fun i => by_contra fun n => by
    have w : ∀ j, y j = 0 → (y - (y i / (z i - y i)) • (z - y)) j = 0 := fun j a => by simp [a, q j a]
    refine hMinimal _ ⟨by rw [mulVec_sub, mulVec_smul, mulVec_sub, p, hyEq7, sub_self, smul_zero, sub_zero], fun j a => w j (y2 j a)⟩
      ⟨fun j a z => a (w j z), fun s => s (fun a => n ((q i a).trans a.symm) : y i ≠ 0) ?_⟩
    simp [div_mul_cancel₀ _ (sub_ne_zero.2 n)]
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' ℂ)
  have k : ∀ a ∈ E, ∀ z, (φ (a * z) : ℂ) = a * φ z := fun a m z => congrArg Subtype.val (φ.map_smul ⟨a, m⟩ z)
  refine ⟨y, hyEq7, coords_height_of_countable_zero_set (g.trans (le_ack_iterate2 1 R)) (c.trans (le_ack_iterate2 1 R)) (𝓔 := Set.range (fun i => ∑ o : Option σ, o.elim (C (-1) * C (b i)) fun j => C (M i j) * X j) ∪
    X '' {j | y j = 0}) ?_ ((Set.countable_singleton y).mono fun z a => u z (funext fun i => ?_) fun j p => ?_) ?_, fun j => ?_, y2⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
    · refine permutation_expansion_mono (poly_bound_sum_monomials (R := scale2^[8] R) ?_ fun o _ => ?_) (iterate_le_A_one_of_large g (k := 12))
      · rw [card_univ, Fintype.card_option]
        exact (succ_le_tensor_pow c).trans (iterated_scale_mono (k := 1) (by omega) R)
      · cases o
        · exact boundedPoly_mul c (boundedPoly_C (by simpa using of_int_cast_abs_le (K := ℂ) (c := -1) (by simpa using b2 g (k := 1)) (b2 g))) (boundedPoly_C (v i)) (b2 g)
        · exact boundedPoly_mul c (boundedPoly_C (m i _)) (poly_bound_X (b2 g) _) (b2 g)
    · exact poly_bound_X ((b2 g).trans (le_ack_iterate2 1 R)) j
  · exact Eq.symm (by simpa [neg_add_eq_zero, mulVec, dotProduct] using a _ (.inl ⟨i, rfl⟩))
  · simpa using a _ (.inr ⟨j, p, rfl⟩)
  · rintro _ (⟨i, rfl⟩ | ⟨j, p, rfl⟩)
    · simp [← hyEq7, mulVec, dotProduct]
    · simpa using p
  · rw [← u (fun j => φ (y j)) (funext fun i => ?_) fun j a => by simp [a]]
    · exact (φ _).2
    have := k _ (e i).1 1
    rw [mul_one, f, OneMemClass.coe_one, mul_one] at this
    rw [← this, ← hyEq7]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finset_sum, k _ ((e i).2 _)]
theorem bounded_kernel_span_and_solutions (h : ∀ R, A 9 R ≤ F R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (g : ScaleAtLeast65536 R) (c : Fintype.card σ ≤ R) (m : Condition R M) (v : IsIrreducibleClosed R b) :
    ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ IsIrreducibleClosed (F R) y ∧ ∀ j, y j ∈ E}) ∧
      ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ IsIrreducibleClosed (F R) y ∧ ∀ j, y j ∈ E) ∧
    ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ IsIrreducibleClosed (F R) y := by
  classical
  have l : A 4 R ≤ F R := (monotone_A (by omega) R).trans (h R)
  refine ⟨fun e => ⟨fun x => ?_, fun x a => (exists_bounded_solution_support_subset g c m v e a).imp fun y p => ⟨p.1, p.2.1.mono l, p.2.2.1⟩⟩, fun x a => ?_⟩
  · refine (InvImage.wf (fun x : σ → ℂ => Function.support x) (wellFounded_lt (α := Set σ))).induction (C := fun x => M *ᵥ x = 0 → x ∈ _) x
      fun x ih a => ?_
    rcases eq_or_ne x 0 with rfl | n
    · exact zero_mem _
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨y, hyEq7, y2, hYProp, hYSpec⟩ := exists_bounded_solution_support_subset (E := E) (M := of fun o : Option τ => o.elim (Pi.single i 1) M) (b := Pi.single none 1) (x := (x i)⁻¹ • x) g c
      (fun o => o.rec (height_bound_single_one g i) m) (height_bound_single_one g _) (fun o => ⟨by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _],
        o.rec (fun j => by change (Pi.single i 1 : σ → ℂ) j ∈ E; rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) fun k => (e k).2⟩)
      (funext fun o => o.rec ((single_one_dotProduct i _).trans (inv_mul_cancel₀ n)) fun k =>
        (congrFun (mulVec_smul M _ x) k).trans (by simp [a]))
    have hMulVecZero : M *ᵥ y = 0 := funext fun k => (congrFun hyEq7 (some k)).trans (by simp)
    have yi : y i = 1 := (single_one_dotProduct i y).symm.trans (congrFun hyEq7 none)
    rw [← sub_add_cancel x (x i • y)]
    exact add_mem (ih _ ⟨fun j p z => p (by simp [z, hYSpec j (by simp [z])]), fun s => s n (by simp [yi])⟩ (by
      rw [mulVec_sub, mulVec_smul, a, hMulVecZero, smul_zero, sub_zero])) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hMulVecZero, y2.mono l, hYProp⟩))
  · have g1 := g.trans (scale_le_level_bound R)
    obtain ⟨z, ⟨hTraceBounds, hTopGram⟩, hRatioBound⟩ := (PureShimuraBounds2.K.AuxiliaryGaloisFields.bounded_integral_kernel_holds PureShimuraBounds2.K.EqualityExpansion.algebraic_height_properties (Option σ) (scale2 R) (Set.range fun i o => o.elim (b i) (M i)) g1 (Fintype.card_option.trans_le (succ_le_tensor_pow c)) (by
        rintro _ ⟨i, rfl⟩; exact has_bounded_coords_iff.2 fun o => alg_bound_mono (o.rec (v i) (m i)) (scale_le_level_bound R))).2 (X none) (by simpa using b2 g1)
      ⟨fun o => o.elim (-1) x, by rintro _ ⟨i, rfl⟩; simp [dotProduct, ← a, mulVec], by simp⟩
    rw [eval_X] at hRatioBound
    have g2 := g1.trans (le_ack_iterate2 1 _)
    have s : ∀ o (ε : ℤ), |ε| = 1 → flagWeightsSatisfy (A 1 (scale2 R)) (ε * z o) := fun o ε e => by
      rw [← Rat.coe_int_num_of_den_eq_one (hTopGram o).1, ← Int.cast_mul]
      refine of_int_cast_abs_le ?_ (b2 g2)
      have := (hTopGram o).2
      rw [← Rat.coe_int_num_of_den_eq_one (hTopGram o).1] at this
      rw [abs_mul, e, one_mul]
      exact_mod_cast this
    refine ⟨fun j => (-1 : ℤ) * z (some j) * ((1 : ℤ) * z none)⁻¹, funext fun i => ?_, fun j => alg_bound_mono (bounded_mul6 (s _ _ rfl) (bounded_inv (s _ _ rfl)) (b2 g2))
      ((iterate_le_A_one_of_large g2).trans (le_trans ((ack_mono_right 6).iterate 2 (iterate_le_A_one_of_large g (k := 1))) ((monotone_A (k := 3) (by omega) R).trans (h R))))⟩
    have := hTraceBounds _ ⟨i, rfl⟩
    simp only [dotProduct, Fintype.sum_option, Option.elim, add_eq_zero_iff_eq_neg] at this
    simp only [mulVec, dotProduct]
    push_cast
    simp only [← mul_assoc, ← sum_mul, one_mul, mul_neg, mul_one, neg_mul, sum_neg_distrib]
    rw [← neg_mul, ← this, mul_inv_cancel_right₀ hRatioBound]
end PureShimuraBounds2.LatticeExpressionJoinBound.baseKernel
