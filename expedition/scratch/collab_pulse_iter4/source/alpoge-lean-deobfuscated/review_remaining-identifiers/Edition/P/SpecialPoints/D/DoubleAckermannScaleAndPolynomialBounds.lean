/- Reading edition
Bounds the first 9999 levels of a double Ackermann scale and uses finite monomial
expansions to control polynomial evaluation, rational values and zero loci.
-/

import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.K
open MvPolynomial AlgebraicHeight P
variable {R d i j k l : ℕ} {s : Sc} {K α σ : Type} [Field K] [FiniteCoords K α]
theorem nine_mul_le_ack_five (x : ℕ) : 9 * x ≤ ack 5 x := by
  have := @Nat.lt_two_pow_self x
  refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans (ack_succ_right_le_ack_succ_left 4 x))
  rw [ack_three, add_assoc, add_assoc, pow_add]; omega
def hFrame7 (b : ScaleAtLeast65536 R) : Sc := ⟨(ack 5)^[2], R, (ack_mono_right 5).iterate 2,
  fun x b => ((ackScale 1 b).le x b).trans (ack_mono_right 5 (lt_ack_right 5 x).le), b⟩
instance {b : ScaleAtLeast65536 R} : levelPowerOperator (hFrame7 b) R 0 := ⟨le_rfl⟩
theorem double_ack_level_le_ack_six (b : ScaleAtLeast65536 R) (j : ℕ) (h : j ≤ 9999 := by omega) : (hFrame7 b).affineLineGrading j ≤ A 1 R := by
  have e : ∀ r c, ack 6 (r + c) = (ack 5)^[c] (ack 6 r) := fun r c => by
    induction c with
    | zero => rfl
    | succ c t => rw [Function.iterate_succ_apply', ← t, ← add_assoc, ack_succ_succ]
  have : 65536 ≤ R := b
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 * j := ⟨R - 2 * j, by omega⟩
  exact ((congrFun (Function.iterate_mul _ 2 j) _).ge.trans ((ack_mono_right 5).iterate _
    ((show r + 2 * j ≤ 9 * r by omega).trans ((nine_mul_le_ack_five r).trans (ack_le_ack (by omega) le_rfl))))).trans_eq (e r _).symm
theorem extension_of_relation_core [CharZero K] {T : thetaChar K} (ρ : ∀ w, FieldClosureComparison.UniformPowerComparison (T.r w)) (c : ∀ w w', FieldClosureComparison.Core (T.r w) (T.r w')) (b : ScaleAtLeast65536 R) : CompatibleData T (hFrame7 b) :=
  ⟨fun _ β _ _ R o p q _ _ _ _ h => have : 65536 ≤ R := o
    FieldClosureComparison.exists_extension_of_eqv ρ c (by omega) p q (eqv_of_le h ((FieldClosureComparison.ack_succ_add_eq_iterate 4 _ R).trans (ack_mono_right 5
      ((show R + (7 * lexKey K β + 14) ≤ 9 * R by omega).trans (nine_mul_le_ack_five R)))))⟩
instance {b : ScaleAtLeast65536 R} : CompatibleData complexEquality (hFrame7 b) := extension_of_relation_core (T := complexEquality) (fun _ => FieldClosureComparison.comparison_unique2) (fun _ _ => FieldClosureComparison.equality_core_holds) b
instance {b : ScaleAtLeast65536 R} : CompatibleData realOrder (hFrame7 b) := extension_of_relation_core (T := realOrder) (fun _ => everyAtom.real_order_comparison) (fun _ _ => SameCoset.fieldClosureComparison_core_real_le) b
instance {b : ScaleAtLeast65536 R} : CompatibleData valuationOrder (hFrame7 b) := extension_of_relation_core (T := valuationOrder) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => ValuationBound2.progression2 (v := w.1.valuation))
  (fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => ValuationBound2.fieldClosureComparison_core_valuation_le (ValuationBound2.unipotentCriterion_holds w.2) (ValuationBound2.unipotentCriterion_holds w'.2)) b
theorem le_ack_six_of_scale_bound (b : ScaleAtLeast65536 R) (n : ℕ) [h : levelPowerOperator (hFrame7 b) n j] (l : j ≤ 9999 := by first | decide | omega) : n ≤ A 1 R := h.le.trans (double_ack_level_le_ack_six b j l)
theorem predicate_bound_ack_six (b : ScaleAtLeast65536 R) {T : thetaChar K} {S : T.W → α → Prop} [h : IsBoundedDefinable T (hFrame7 b) S j] (l : j ≤ 9999 := by first | decide | omega) :
    isTypeInvariant T (A 1 R) S := predicate_bound_mono h.h (double_ack_level_le_ack_six b j l)
theorem dependent_of_nontrivial_root {φ : α × K → K} (h : ArithmeticCompatibleForms K R φ) {a : α} {z : K} (e : φ (a, z) = 0) (n : ∃ t, φ (a, t) ≠ 0) : firstRadius K R a z := fun _ =>
  (h ()).imp fun _ p => ⟨p.1, (p.2 _).symm.trans e, n.imp fun _ u v => u ((p.2 _).trans v)⟩

variable [Fintype σ] [DecidableEq σ]
abbrev polynomialGrowthLiftSubring (σ : Type) (d : ℕ) := σ → Fin (d + 1)
def normExponent (m : polynomialGrowthLiftSubring σ d) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i
theorem bounded_exponent_injective2 : Function.Injective (normExponent : polynomialGrowthLiftSubring σ d → _) := fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
def normalize_permutation_endpoints (c : polynomialGrowthLiftSubring σ d → K) : MvPolynomial σ K := ∑ m, monomial (normExponent m) (c m)
theorem eval_polynomial_of_coeffs (x : σ → K) (c : polynomialGrowthLiftSubring σ d → K) : eval x (normalize_permutation_endpoints c) = ∑ m, c m * ∏ i, x i ^ (m i).1 := by
  simp [normalize_permutation_endpoints, normExponent, eval_monomial, Finsupp.prod_fintype]
theorem coeff_polynomial_of_coeffs (c : polynomialGrowthLiftSubring σ d → K) (m) : (normalize_permutation_endpoints c).coeff (normExponent m) = c m := by simp [normalize_permutation_endpoints, coeff_sum, coeff_monomial, bounded_exponent_injective2.eq_iff]
theorem coeff_zero_outside_exponent_range (c : polynomialGrowthLiftSubring σ d → K) {μ} (h : μ ∉ Set.range (normExponent : polynomialGrowthLiftSubring σ d → _)) : (normalize_permutation_endpoints c).coeff μ = 0 :=
  (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans (if_neg fun e => h ⟨m, e⟩))
theorem polynomial_of_coeffs_eq_self2 {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : normalize_permutation_endpoints (fun m : polynomialGrowthLiftSubring σ d => P.coeff (normExponent m)) = P := MvPolynomial.ext _ _ fun μ => by
  by_cases q : μ ∈ Set.range (normExponent : polynomialGrowthLiftSubring σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact coeff_polynomial_of_coeffs _ m
  · exact (coeff_zero_outside_exponent_range _ q).trans (by_contra fun n => q ⟨fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2
      (Ne.symm n))).trans ((degreeOf_le_totalDegree P i).trans h))⟩, Finsupp.ext fun _ => rfl⟩)
theorem total_degree_polynomial_of_coeffs_le (c : polynomialGrowthLiftSubring σ d → K) : (normalize_permutation_endpoints c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun m _ =>
  (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (m i).2))
theorem polynomial_bound_of_coeff_bounds {c : polynomialGrowthLiftSubring σ d → K} (h : ∀ m, flagWeightsSatisfy R (c m)) (l : Fintype.card σ * d ≤ R) : productCoeff R (normalize_permutation_endpoints c) := ⟨(total_degree_polynomial_of_coeffs_le c).trans l, fun μ => by
  by_cases q : μ ∈ Set.range (normExponent : polynomialGrowthLiftSubring σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact (coeff_polynomial_of_coeffs c m).symm ▸ h m
  · exact (coeff_zero_outside_exponent_range c q).symm ▸ bounded_zero3 (one_le_of_bounded (h 0))⟩
instance Place2.normalize_permutation_endpoints {f : α → σ → K} {g : α → polynomialGrowthLiftSubring σ d → K} [h : polyQbar K s f i] [h' : polyQbar K s g j] [levelPowerOperator s (Fintype.card σ) k] [levelPowerOperator s d l] :
    Place2 K s (fun a => eval (f a) (normalize_permutation_endpoints (g a))) (max (max i j) (max k l) + 9) := by
  have := h.p; have := h'.p
  have : levelPowerOperator s (lexKey K α) i := ⟨h.p.c⟩
  exact Place2.isFormula_congr ⟨le_affineLineGrading_of_le s _ _, bracket2 s _⟩ fun a => eval_polynomial_of_coeffs _ _
theorem Place2.eval_poly {P : MvPolynomial σ K} (p : productCoeff R P) [levelPowerOperator s R j] [levelPowerOperator s (Fintype.card σ) k] (α : Type) [FiniteCoords K α] (f : α → σ → K) (i : ℕ)
    [h : polyQbar K s f i] : Place2 K s (fun a => eval (f a) P) (max i (max j k) + 9) := by
  have : levelPowerOperator s (lexKey K α) i := ⟨h.p.c⟩
  have : smallCols K s (fun m : polynomialGrowthLiftSubring σ R => P.coeff (normExponent m)) j := ⟨fun m => alg_bound_mono (p.2 _) (le_affineLineGrading_of_le s _ _)⟩
  have := Place2.normalize_permutation_endpoints (s := s) (f := f) (g := fun (_ : α) (m : polynomialGrowthLiftSubring σ R) => P.coeff (normExponent m)) (j := max i j) (h' := ⟨Place2.const⟩)
  exact this.up.isFormula_congr fun a => by rw [polynomial_of_coeffs_eq_self2 p.1]
theorem bounded_dependence_of_quotient (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ K} (p : productCoeff R P) (q : productCoeff R Q) {x : σ → K} {z : K}
    (u : eval x Q ≠ 0) (e : z * eval x Q = eval x P) : firstRadius K (A 1 R) x z := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card σ) 0 := ⟨n⟩
  have := Place2.eval_poly (s := hFrame7 b) p
  have := Place2.eval_poly (s := hFrame7 b) q
  exact dependent_of_nontrivial_root (φ := fun a : (σ → K) × K => a.2 * eval a.1 Q - eval a.1 P) (mono (bracket2 (hFrame7 b) 30) (double_ack_level_le_ack_six b 30)) (sub_eq_zero.2 e)
    ⟨z + 1, by rwa [← e, add_mul, one_mul, add_sub_cancel_left]⟩
theorem zero_locus_bound_of_bounded_generators (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) {q : Ideal (MvPolynomial σ ℂ)} (h : q = Ideal.span {f ∈ q | productCoeff R f}) :
    coeffBound2 (A 1 R) fun x : σ → ℂ => x ∈ zeroLocus ℂ q := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card σ) 0 := ⟨n⟩
  intro _ x _ y e m
  rw [h, zeroLocus_span]
  intro f t
  obtain ⟨P, p, u⟩ := mono (Place2.eval_poly (s := hFrame7 b) t.2 _ id _).h (double_ack_level_le_ack_six b _ (by decide)) ()
  have := (e P 0 p (C_0 (σ := σ × Unit) (R := ℂ) ▸ boundedPoly_C (bounded_zero3 (one_le_of_bounded (p.2 0))))).1 (((u x).symm.trans (m f t.1)).trans (map_zero _).symm)
  exact (u y).trans (this.trans (map_zero _))
end PureShimuraBounds2.K
