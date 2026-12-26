/- Reading edition
Derives bounded polynomial relations for dependent coordinates, proves invariance under
embeddings and descends polynomial representations and valuation-integral solutions to
smaller coefficient fields.
-/

import P.SpecialPoints.P.PolynomialDescentAndMinimalPrimeSelection
import P.SpecialPoints.A.AlgebraicRelationHeightBounds
import P.SpecialPoints.V.ValuationOrderComparisonForComplexRings

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.K.R
open MvPolynomial Matrix Function AlgebraicHeight P
variable {R n : ℕ} {β σ τ : Type} [FiniteCoords ℂ β] [Fintype σ] [Fintype τ]
instance {b : ScaleAtLeast65536 R} : CompatibleData valuationOrder (hcLe3 b) := ValuationBound2.valuation_equivalence_extension.hcLe3 b
theorem coordinate_polynomial_dependence {a : σ → ℂ} {c : β} (h : firstRadius ℂ n a c) (x) : HasLocalFactorNetwork n a (FiniteCoords.e (K := ℂ) c x) := by
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  rw [productCoeff_map_algebraMap_iff] at s
  obtain ⟨p, d, q, e⟩ := opt Q
  have e : ∀ t, p.eval₂ (aeval a : _ →ₐ[AlgNumbers] ℂ) t = ev (a, t) (map (algebraMap AlgNumbers ℂ) Q) := fun t => (e ℂ a t).trans
    ((congrArg (eval₂ _ · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans (eval_map ..).symm)
  exact ⟨p, d.trans s.1, fun l => ⟨(q l).1.trans s.1, fun m => ((q l).2 m).elim fun m' r => r ▸ s.2 m'⟩, (e _).trans z, fun r => o (by
    rw [← e, Polynomial.eval₂_eq_eval_map]; exact (congrArg _ r).trans Polynomial.eval_zero)⟩
section
variable {B C : Type} [CommRing B] [Algebra AlgNumbers B] [CommRing C] [Algebra AlgNumbers C] {a : σ → B} {c : B}
omit [Fintype σ]
theorem polynomial_dependence_mono (h : HasLocalFactorNetwork n a c) (l : n ≤ R) : HasLocalFactorNetwork R a c := h.imp fun _ q => ⟨q.1.trans l, fun i => permutation_expansion_mono (q.2.1 i) l, q.2.2⟩
theorem polynomial_dependence_map_iff {ψ : B →ₐ[AlgNumbers] C} (i : Injective ψ) : HasLocalFactorNetwork n (ψ ∘ a) (ψ c) ↔ HasLocalFactorNetwork n a c := exists_congr fun p => by
  rw [(eval_and_map_comp_alg_hom ψ a p).1, (eval_and_map_comp_alg_hom ψ a p).2, map_eq_zero_iff ψ i, Polynomial.map_ne_zero_iff i]
end
variable (b : ScaleAtLeast65536 R) (s : Fintype.card σ ≤ R)
include b s
theorem mem_ideal_span_of_aeval_eq_zero (defectIdeal : LatticeIndexBound) (t : Fintype.card τ ≤ R) {S : (σ → ℂ) → Prop} (h : coeffBound2 R S) {a} (m : S a)
    (l : ∀ w, S w → ∀ P : MvPolynomial σ AlgNumbers, aeval a P = 0 → aeval w P = 0) {c : τ → ℂ} (u : ∀ x, HasLocalFactorNetwork R a (c x)) (P : MvPolynomial (σ ⊕ τ) AlgNumbers)
    (z : aeval (Sum.elim a c) P = 0) : P ∈ Ideal.span {Q | productCoeff (A 21 R) Q ∧ aeval (Sum.elim a c) Q = 0} := by
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨s⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨t⟩
  choose p d q e o using u
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) h).comp
  have := fun x => (Place2.of_dist_le2 (s := hcLe3 b) (poly_eval2_bounded b s (d x) (q x))).comp₂ (g := fun (w : σ → ℂ) (t : ℂ) => (p x).eval₂ (aeval w : _ →ₐ[AlgNumbers] ℂ) t)
  have D : coeffBound2 (A 12 R) fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w.2 ∘ .inl) : _ →ₐ[AlgNumbers] ℂ) (w.2 (.inr x)) = 0 :=
    predicate_bound_at_level (hcLe3 b) 12
  obtain ⟨J, g, le, k⟩ := exists_minimal_prime_over_point (Z := {w | S (w ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[AlgNumbers] ℂ) (w (.inr x)) = 0}) (c := c)
    ⟨m, e⟩ (fun w y => l _ y.1) (fun w y => y.2) o
  have := (((defectIdeal Unit (σ ⊕ τ) _ _ () (containsSpecialLinear_A b 12) (le_affineLineGrading_of_le (hcLe3 b) _ 12) (le_affineLineGrading_of_le (hcLe3 b) _ 12) D).2 J (.inr g)).2 nofun).le (k P z)
  refine mem_span_of_map_mem_span (L := ℂ) (Ideal.span_mono ?_ this)
  rintro f ⟨v, y⟩
  obtain ⟨Q, y', rfl⟩ := lift y
  exact ⟨Q, ⟨permutation_expansion_mono y' (LevelVector 9 12 R).le, (aeval_map_algebraMap ℂ _ Q).symm.trans (le _ v)⟩, rfl⟩
theorem rep {S : (σ → ℂ) × ℂ → Prop} (h : coeffBound2 R S) {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (e : ∀ w, S w → w.2 = eval w.1 P) :
    ∃ Q : MvPolynomial σ AlgNumbers, productCoeff (A 19 R) Q ∧ Q.support ⊆ P.support ∧ ∀ w, S w → w.2 = aeval w.1 Q := by
  classical
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨s⟩
  have c : levelPowerOperator (hcLe3 b) (Fintype.card P.support) 2 := ⟨(support_card_and_exponent_bounds d).1.trans (le_affineLineGrading_of_le (hcLe3 b) _ 2)⟩
  have := fun m x => (⟨(support_card_and_exponent_bounds d).2 m x⟩ : levelPowerOperator (hcLe3 b) _ 0)
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) h).comp
  obtain ⟨κ, u, v⟩ := (exists_boundedCoords_of_complexInvariant (containsSpecialLinear_A b 2) (funCoordCount c.le) (j := 12) (c := fun m => P.coeff m.1)
    (S := fun κ : P.support → ℂ => ∀ w, S w → w.2 = ∑ m, κ m * ∏ x, w.1 x ^ m.1 x) (predicate_bound_mono (predicate_bound_at_level (hcLe3 b) 14) (LevelVector 12 2 R).ge) fun w y => by
      rw [e w y, eval_eq', ← Finset.sum_coe_sort]).1
  have g : ∀ m, (∑ x : P.support, monomial x.1 (κ x)).coeff m = if o : m ∈ P.support then κ ⟨m, o⟩ else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with o
    · rw [Fintype.sum_eq_single (⟨m, o⟩ : P.support) fun x y => if_neg (mt Subtype.ext y), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg fun y : x.1 = m => o (y ▸ x.2)
  have g' : (∑ x : P.support, monomial x.1 (κ x)).support ⊆ P.support := fun m y => by_contra fun o => mem_support_iff.1 y ((g m).trans (dif_neg o))
  obtain ⟨Q, y, z⟩ := lift (n := A 19 R) ⟨le_A_of_le _ ((totalDegree_le_of_support_subset g').trans d), fun m => by
    rw [g]; split_ifs with o; exacts [alg_bound_mono (v (⟨m, o⟩, ())) (LevelVector 17 2 R).le, bounded_zero3 (eq_zero_of_zsmul_eq_zero (containsSpecialLinear_A b 19))]⟩
  refine ⟨Q, y, support_map_of_injective Q (algebraMap AlgNumbers ℂ).injective ▸ z ▸ g', fun w o => ?_⟩
  rw [u w o, ← aeval_map_algebraMap ℂ, z]
  simp [aeval_monomial, Finsupp.prod_fintype]
theorem exists_integral_lift2 (fl : valuationIntegralMatrixLifting) {μ : Type} (t : Fintype.card τ ≤ R) {M : Matrix μ τ (MvPolynomial σ AlgNumbers)} (h : ∀ i j, productCoeff R (M i j)) :
    Ab (A 3 R) fun _ V => ∀ L : IntermediateField ℚ ℂ, (∀ z, flagWeightsSatisfy R z → z ∈ L) → ∀ x, (∀ i a, (((M *ᵥ x) i).coeff a).1 ∈ V ∧
      (((M *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L := fun p hp l V v L c x u => by
  have e : M.map (map (algebraMap AlgNumbers ℂ)) *ᵥ (map (algebraMap AlgNumbers ℂ) ∘ x) = fun i => map (algebraMap AlgNumbers ℂ) ((M *ᵥ x) i) :=
    funext fun i => (RingHom.map_mulVec ..).symm
  obtain ⟨y, f, g⟩ := fl σ μ τ R (M.map (map (algebraMap AlgNumbers ℂ))) b s t (fun i j => productCoeff_map_algebraMap_iff.2 (h i j)) p hp l V v _ fun i a => by rw [e, coeff_map]; exact (u i a).1
  exact exists_solution_in_valuationSubring V (L.toSubfield.comap (algebraMap AlgNumbers ℂ)) (fun i j a => c _ (height_bound_map _ ((h i j).2 a))) (fun i a => (u i a).2) g (f.trans e)

end PureShimuraBounds2.K.R
