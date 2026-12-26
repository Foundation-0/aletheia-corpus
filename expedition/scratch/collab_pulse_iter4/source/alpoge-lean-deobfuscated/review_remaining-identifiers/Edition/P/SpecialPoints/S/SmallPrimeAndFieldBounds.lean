/- Reading edition
Produces a small odd prime with a required property for each datum, bounds roots of
specified polynomials, and builds a common number field bound from growth domination.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.S.SpecialFieldAndForwardStep
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.G.GaloisConjugatesOfEigenvalues

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
open PureShimura2 PureShimura2.L Matrix AlgebraicHeight IntermediateField Module
open PureShimura2.Top.U hiding Condition
open PureShimura2.W (reindexRat isIrreducibleDatum)
variable {F G : Sc} {R n m : ℕ} {D H : Datum2}

theorem exists_small_odd_prime : uniformPrimeForSubspacePoints := fun _ _ U ⟨_, f, _, ⟨_, _, p, _⟩, r, l, hr, hL, hRelation⟩ =>
  have := Fact.mk hr
  ⟨r, l, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, BinaryField.hundred_le_lam (BinaryField.structureConsts_of_mem hy) f p r hRelation⟩⟩
open MvPolynomial in
theorem comp_zero2 (g : MonotoneWithAckermannLowerBound F) (un : jetRowReconstruction F) (b : ScaleAtLeast65536 R) {T : ℕ} (l : m + 1 ≤ R) (t : T ≤ R) {z : ℂ} (h : z ∈ Top.RealRootApproximation.LogarithmicSupports m T) : flagWeightsSatisfy (F (F R)) z := by
  obtain ⟨c, h⟩ := Set.mem_iUnion.1 h
  have u : ∀ k, Fintype.card Unit ≤ scale2^[k] R := fun k => (b2 (k := 1) b).trans (ground_le_iterated_scale k R)
  have v : ∀ k, 2 ≤ scale2^[k] R := fun k => (b2 b).trans (ground_le_iterated_scale k R)
  have i : ∀ {a : ℤ}, a.natAbs ≤ R → productCoeff R (C (a : ℂ) : MvPolynomial Unit ℂ) := fun p =>
    boundedPoly_C (of_int_cast_abs_le (by rw [Int.abs_eq_natAbs]; exact_mod_cast p) (b2 b))
  have p := poly_bound_sum_monomials (s := Finset.univ) (((Finset.card_fin _).trans_le l).trans (ground_le_iterated_scale 20 R)) fun (x : Fin (m + 1)) _ =>
    boundedPoly_mul (u 12) (permutation_expansion_mono (i (a := (c x : ℕ)) ((c x).2.le.trans t)) (ground_le_iterated_scale 12 R)) (boundedPoly_prod (s := Finset.univ.erase x) (u 4)
      (Finset.card_erase_le.trans (((Finset.card_fin _).trans_le l).trans (ground_le_iterated_scale 4 R))) fun j _ =>
        poly_bound_sum_monomials (s := Finset.univ) (f := ![X (), C ((-(j : ℕ) : ℤ) : ℂ)]) (v 0) fun a _ => by
          fin_cases a
          exacts [poly_bound_X (b2 b) (), i (by have := j.2; omega)]) (v 12)
  generalize e : (∑ x : Fin (m + 1), _ : MvPolynomial Unit ℂ) = P at p
  replace e : ∀ y, eval y P = Polynomial.aeval (y ()) (Top.RealRootApproximation.G fun i => c i) := fun y => by simp [← e, Top.RealRootApproximation.aeval_interpolation, sub_eq_add_neg]
  exact (un _ Unit (exists_model_with_given_periods g b) (b2 (k := 1) (exists_model_with_given_periods g b))).1 {P} (fun _ => z) (fun _ q => q ▸ permutation_expansion_mono p (tensor_pow_iterate_le_growth g b (k := 24)))
    ((((Top.RealRootApproximation.G fun i => c i).rootSet_finite ℂ).countable.preimage_of_injOn (f := fun y : Unit → ℂ => y ())
      fun _ _ _ _ t => _root_.funext fun _ => t).mono
      fun y q => show y () ∈ _ from (Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.1 h).1).2 ((e y).symm.trans (q P rfl))) (fun _ q => q ▸ (e _).trans (Polynomial.mem_rootSet.1 h).2) ()
theorem hundred_le_lam (h : DominatesIterates F G) (un : jetRowReconstruction F) : boundedCommonFieldExtension G := fun R s n b l c => by
  have k : s.sup (fun E => finrank ℚ E) ≤ A 1 R := Finset.sup_le fun E m => by
    have e : adjoin ℚ {z ∈ E | flagWeightsSatisfy R z} = E := le_antisymm (adjoin_le_iff.2 fun _ a => a.1) (c E m).2
    obtain ⟨-, -, _, -, -, -, -, q⟩ := K.everyAtom.kerFixedField R {z ∈ E | flagWeightsSatisfy R z} b fun _ a => a.2
    rw [e] at q
    have := (c E m).1.1
    exact (@q {}).1
  obtain ⟨r, p, r1, r2⟩ := Nat.exists_prime_lt_and_le_two_mul (n * n + n * s.sup (fun E => finrank ℚ E) + 4) (by omega)
  have hNSqLe : n * n ≤ A 2 R := Setup6.segmentProfile b (Setup6.standardProductBasis l) (Setup6.standardProductBasis l)
  replace r2 : r ≤ A 5 R := r2.trans (Setup6.segmentProfile b (Setup6.constantLift b (by decide)) (Setup6.ad b (Setup6.ad b hNSqLe (Setup6.segmentProfile b (Setup6.standardProductBasis l) k)) (Setup6.constantLift b (by decide))))
  replace hNSqLe := Setup6.ad b hNSqLe (Setup6.constantLift b (by decide : 1 ≤ _))
  obtain ⟨E, e, a1, a2, a3, hESpec⟩ := Top.RealRootApproximation.exists_special_field_containing s n (fun E m => (c E m).1) r1.le p
  refine ⟨r, (Setup6.up r2).trans (h.ack_le_iterate R), E, p, a1, a2, e.le.trans (adjoin_le_iff.2 fun z q => ?_), a3, hESpec⟩
  have hZMemE : z ∈ E := e.ge (subset_adjoin _ _ q)
  rcases q with (q | q) | q
  · exact subset_adjoin _ _ ⟨hZMemE, alg_bound_mono (comp_zero2 h.1 un (exists_model_with_given_periods h.1 b) (hNSqLe.trans (ack_le_ground h.1 R)) ((Setup6.scale2 b r2 (Setup6.up hNSqLe)).trans (ack_le_ground h.1 R)) q) (h.iterate_le_dominating_scale R 3)⟩
  · refine subset_adjoin _ _ ⟨hZMemE, alg_bound_mono (R := 4 * r) ⟨Polynomial.X ^ (4 * r) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1,
      Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, by simpa using (Polynomial.mem_rootSet.1 q).2⟩
      ((Setup6.up (Setup6.segmentProfile b (Setup6.constantLift b (by decide)) r2)).trans (h.ack_le_iterate R))⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · obtain ⟨E', q⟩ := Set.mem_iUnion.1 q
    exact adjoin.mono ℚ {z ∈ E'.1 | flagWeightsSatisfy R z} {z ∈ E | flagWeightsSatisfy (G R) z} (fun _ a => ⟨(hESpec _ E'.2).1 a.1, alg_bound_mono a.2 (h.iterate_le_dominating_scale R 0)⟩) ((c _ E'.2).2 q)

end PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
