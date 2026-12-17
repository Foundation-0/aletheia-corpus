/- Reading edition
Proves a uniform polynomial statement about pairs of opposite flag pairings over ℚ,
derived from reduction theory bounds and integral kernel basis bounds, at an explicit
congruence level.
-/

import P.PureShimura.F.FixedVectorBoundedBasis
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.S.SmallFixedPointApproximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2)
open N.A (cartanInnerProduct cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm)
open scoped N.NilpotentOrbitDegeneration
theorem opposite_flag_pair_uniform_bound (w : ReductionTheoryBounds) (z : IntegralKernelBasisBounds) : uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ (B : ℕ) (α : Fin 2 → SquareMatrix D.n ℚ) x, 0 < B → (∀ i, D.EquivariantBasisChanges D (α i) ∧ hasBoundedDenominator B (α i) ∧
    reindexRat (α i) x = x) → IsReduced2 D B x → ∃ v a : Fin D.n → Vec2 D.n ℤ, (∀ j, (∀ i, realSquareMatrix (α i) *ᵥ frameZeroSet (v j) = frameZeroSet (v j) ∧
      realSquareMatrix (α i) *ᵥ frameZeroSet (a j) = frameZeroSet (a j)) ∧ hPolar D x (frameZeroSet (a j)) ≤ (X + B + 2) ^ c) ∧ ∀ u, (∀ i, realSquareMatrix (α i) *ᵥ u = u) →
        (∀ j, ad D.L ℝ u *ᵥ frameZeroSet (a j) = 0) ∧ ((∀ j, ad D.L ℝ (frameZeroSet (v j)) *ᵥ u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => frameZeroSet (a j))) := fun n => by
  obtain ⟨c, w⟩ := uniform_spread_gain_representative w n
  obtain ⟨c1, hC1Spec⟩ := bounded_form_witness_power_exponent z n 4
  obtain ⟨c2, hC2Spec⟩ := bounded_form_witness_power_exponent z n (4 + c1)
  refine ⟨c * c2, fun D X l s d B α x hOneLeB h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have hOneLeBReal : (1 : ℝ) ≤ B := Nat.one_le_cast.2 hOneLeB
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  rw [pow_mul]
  generalize (X + B + 2 : ℝ) ^ c = T at S tb ⊢
  have t := S.2.1
  have C := height_bound_of_offdiag S.1
  choose q q0 cartanForm_map_one down2 using fun i => (h i).2.1
  let A : Fin 2 → Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ := fun i => (q i : ℝ) • ((realSquareMatrix (α i)).mulVecLin - LinearMap.id)
  have fx : ∀ i u, A i u = 0 ↔ realSquareMatrix (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (realSquareMatrix (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  have sz : ∀ i j, A i (coordinateVector2 P j) ∈ integralLattice3 D.n ∧ cartanInnerProduct (killingBilin D) (twistTerm D x) (A i (coordinateVector2 P j)) (A i (coordinateVector2 P j)) ≤ T ^ (4 + 1) := fun i j => by
    show (q i : ℝ) • (realSquareMatrix (α i) *ᵥ coordinateVector2 P j - coordinateVector2 P j) ∈ _ ∧ cartanInnerProduct (killingBilin D) (twistTerm D x) ((q i : ℝ) • (realSquareMatrix (α i) *ᵥ coordinateVector2 P j - coordinateVector2 P j)) ((q i : ℝ) • _) ≤ _
    have := hodge_form_aut_invariant (rational_aut_has_family_property (h i).1).1 x (coordinateVector2 P j) (coordinateVector2 P j)
    have a := add_bound t (S.one2 j) (S.one2 j)
    rw [show realSquareMatrix (α i) *ᵥ x = x from (h i).2.2] at this
    exact ⟨smul_sub (q i : ℝ) _ (coordinateVector2 P j) ▸ sub_mem (cleared_rat_matrix_mulVec_mem (down2 i) (basis_mem_lattice j)) (int_smul_mem_lattice ⟨q i, rfl⟩ (basis_mem_lattice j)), (cartanForm_smul _ _).trans_le
      ((mul_le_pow_add5 t (sq_le_pow_double t (q i).cast_nonneg ((Nat.cast_le.2 (cartanForm_map_one i)).trans tb)) ((C.norm_sub_le3 _ _).trans
        (by linarith [add_bound t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega)))⟩
  obtain ⟨v, v1, v2, -⟩ := hC1Spec D x P T _ A l S sz
  obtain ⟨a, a1, a2, -⟩ := hC2Spec D x P T _ (Sum.elim A fun j => N.A.ad (v j)) l S (Sum.forall.2
    ⟨fun i j => ⟨(sz i j).1, (sz i j).2.trans (pow_le_pow_of_le6 t (by omega))⟩, fun j i => ⟨bracket_mem_lattice (v1 j).1 (basis_mem_lattice i),
      (C.weightedProductSum _ _).trans ((mul_le_pow_add5 t (v1 j).2.1 (S.one2 i) (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega)))⟩⟩)
  choose v' hWitness using fun j => (v1 j).1
  choose a' ha using fun j => (a1 j).1
  obtain rfl : (fun j => frameZeroSet (v' j)) = v := funext hWitness
  obtain rfl : (fun j => frameZeroSet (a' j)) = a := funext ha
  refine ⟨v', a', fun j => ⟨fun i => ⟨(fx _ _).1 ((v1 j).2.2 i), (fx _ _).1 ((a1 j).2.2 (.inl i))⟩, (domainPairMatrix_eq_quadForm _ _).trans_le (a1 j).2.1⟩,
    fun u f => ⟨fun j => ?_, fun p => a2 u (Sum.forall.2 ⟨fun i => (fx i u).2 (f i), p⟩)⟩⟩
  rw [ad_mul_vec_antisymm, neg_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (frameZeroSet (a' j))).mulVecLin)).2 ?_ (v2 u fun i => (fx i u).2 (f i))
  rintro _ ⟨i, rfl⟩
  exact (ad_mul_vec_antisymm _ _).trans (neg_eq_zero.2 ((a1 j).2.2 (.inr i)))
end PureShimura2.SubdataAndModularForms.U
