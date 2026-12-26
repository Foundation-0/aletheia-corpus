/- Reading edition
Bounds normalized theta charts and transformed coordinate ratios, then uses valuation
conditions to detect membership in a higher principal congruence subgroup.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.Z.ThetaRatiosAndUnitValues
open PureShimura2 PureShimura2.Z PureShimura2.H PureShimuraBounds2.K
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2)
section
variable {b r r' r'' : ℕ} (B : ScaleAtLeast65536 b) (h : r ≤ b) (h' : r' ≤ b) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : coeffBound2 b G)
include B h h' g
theorem dist2 (c : Fin r') : coeffBound2 (A 1 b) fun u : Fin r' → ℂ => ∃ v, G (v, u) ∧ u c = 1 := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨h⟩
  have : levelPowerOperator (hFrame7 B) r' 0 := ⟨h'⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g).comp
  exact predicate_bound_ack_six B
theorem two_pow_d_le_D (h'' : r'' ≤ b) {G' : (Fin r → ℂ) × (Fin r'' → ℂ) → Prop} (g' : coeffBound2 b G') (i j : Fin r'') :
    coeffBound2 (A 1 b) fun p : (Fin r' → ℂ) × ℂ => ∃ v w, G (v, p.1) ∧ G' (v, w) ∧ (w j = 0 → p.2 = 0) ∧ (¬ w j = 0 → p.2 * w j = w i) := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨h⟩
  have : levelPowerOperator (hFrame7 B) r' 0 := ⟨h'⟩
  have : levelPowerOperator (hFrame7 B) r'' 0 := ⟨h''⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g').comp
  exact predicate_bound_ack_six B
theorem type_invariant_no_congruent_unit_witness {G' : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (g' : coeffBound2 b G') (c₀ : Fin r) (c : Fin r') (T : Finset (Fin r')) :
    isTypeInvariant valuationOrder (A 1 b) fun O (_ : Unit) => ¬ ∃ u v w, G (v, u) ∧ G' (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧ u c = 1 ∧ (∀ i, u i ∈ O.1) ∧
      ¬ O.1.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O.1 ∧ O.1.valuation (w i - v i) < 1 := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨h⟩
  have : levelPowerOperator (hFrame7 B) r' 0 := ⟨h'⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g).intCast_mulVec_eq.comp
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g').intCast_mulVec_eq.comp
  exact predicate_bound_ack_six B
end
variable {κ : Type} {x y z : κ → ℂ} {D : Datum2} {C : D.ThetaFamilyData} {b M a : ℕ} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ}
theorem point2 : NonzeroScalarProportional x z → NonzeroScalarProportional y z → NonzeroScalarProportional x y := fun ⟨s, p, e⟩ ⟨t, q, e'⟩ =>
  ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero q) p, by rw [mul_smul, ← e, e', inv_smul_smul₀ q]⟩
theorem prob (x : κ → ℂ) : NonzeroScalarProportional x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem posDef_succ_smul_sub_of_form_le (h : NonzeroScalarProportional x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, p, rfl⟩ := h; exact mul_div_mul_left _ _ p
theorem dominanceTransferBound {c : κ} (n : x c ≠ 0) : NonzeroScalarProportional x fun i => x i / x c := ⟨_, inv_ne_zero n, funext fun _ => div_eq_inv_mul _ _⟩
theorem weight_polynomial_matrix_bound (h : NonzeroScalarProportional x y) {c : κ} (e : y c = 1) : x c ≠ 0 ∧ (fun i => x i / x c) = y :=
  ⟨let ⟨_, _, q⟩ := h; right_ne_zero_of_mul_eq_one ((congrFun q c).symm.trans e), funext fun i => by rw [← posDef_succ_smul_sub_of_form_le h, e, div_one]⟩
theorem modular_action_one (y : Vec2 D.n ℝ) : modularAction D 1 y = y := by simp [modularAction]
theorem modular_action_cast_eq_arithmetic (γ : IntGL D.n) (y : Vec2 D.n ℝ) : modularAction D (castMap2 γ) y = act2 γ y := congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) y
variable (l : AdmissibleLevelData C b M 𝒜)
include l
theorem exists_singleton_norm_lower_bound : 3 ∣ M := l.lv.1.2.1.elim fun _ h => (dvd_mul_right _ _).trans h.1
theorem theta_correspondence_coeff_bound_three_one : coeffBound2 b (IsThetaCorrespondencePair C M 3 1) := l.lv.2 ▸ l.logDetDefect.1 0
theorem up {v u} (h : IsThetaCorrespondencePair C M 3 1 (v, u)) {p} (m : p ∈ D.X) (e : NonzeroScalarProportional (C.θ M p) v) : NonzeroScalarProportional (C.θ 3 p) u := by
  obtain ⟨q, n, s, t⟩ := h
  rw [modular_action_one] at t
  exact point2 (((C.base 3 three_pos dvd_rfl).1.sep _ m _ n).2 ((((C.base M l.lv.1.1 (exists_singleton_norm_lower_bound l)).1.sep _ m _ n).1 (point2 e s)).imp fun _ =>
    And.imp_left fun k => LinearGroup.roundedWeight_le_scaled (exists_singleton_norm_lower_bound l) k)) (point2 (prob _) t)
theorem mem_roots_map_of_eval_eq_zero (B : ScaleAtLeast65536 b) {M' α} (s : C.r M' ≤ b) (g : coeffBound2 b (IsThetaCorrespondencePair C M M' α)) {p} (m : p ∈ D.X) {c} (n : C.θ 3 p c ≠ 0) (i j) :
    firstRadius ℂ (A 7 b) (embed2 (C.θ 3) c p) (embed2 (C.θ M') j (modularAction D α p) i) := by
  have := l.sz.1
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  refine isAlgebraicOverCoords_mono4 ((everyAtom.complex_fiber_witnesses (Fin (C.r 3) → ℂ) ℂ _ (linear_log_le_sq B (le_ack_iterate2 1 b)) (le_trans (by simp [lexKey, FiniteCoords.ι]; omega) (le_ack_iterate2 1 b)) (P.eq_zero_of_zsmul_eq_zero (linear_log_le_sq B (le_ack_iterate2 1 b)) (k := 1))
    _ (two_pow_d_le_D B (by omega) (by omega) (theta_correspondence_coeff_bound_three_one l) s g i j) () _ _ ⟨_, _, ⟨p, m, prob _, (modular_action_one p).symm ▸ dominanceTransferBound n⟩, ⟨p, m, prob _, prob _⟩, fun z => by simp [embed2, z],
      div_mul_cancel₀ _⟩).2 ((Set.countable_range fun γ => embed2 (C.θ M') j (modularAction D α (act2 γ p)) i).mono ?_)).1 ((A_apply_A 2 1 b).trans_le (A_mono_left (by omega) b))
  rintro t ⟨v, w, k, ⟨q, o, e, e'⟩, z, z'⟩
  obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ m _ o).1 (point2 (dominanceTransferBound n) (up l k o e))
  refine ⟨γ, (posDef_succ_smul_sub_of_form_le e' i j).symm.trans ?_⟩
  by_cases y : w j = 0
  · exact (div_eq_zero_iff.2 (.inr y)).trans (z y).symm
  · exact (div_eq_iff y).2 (z' y).symm
omit l
theorem normalized_theta_chart_bounds : BoundedPointsAndRepresentations := fun D C b M a 𝒜 B l c => by
  have := l.sz.1
  refine ⟨is_type_invariant_mono ?_ (A_mono_left (j := 1) (by omega) b), fun p m n c₀ => Sum.forall.2 ⟨fun i => ?_, fun j => mem_roots_map_of_eval_eq_zero l B (by omega) (l.logDetDefect.1 j.1) m n _ _⟩⟩
  · convert dist2 B (by omega) (by omega) (theta_correspondence_coeff_bound_three_one l) c using 3 with u
    exact ⟨fun ⟨p, m, n, e⟩ => e ▸ ⟨_, ⟨p, m, prob _, (modular_action_one p).symm ▸ dominanceTransferBound n⟩, div_self n⟩, fun ⟨_, ⟨p, m, _, t⟩, e⟩ => ⟨p, m, weight_polynomial_matrix_bound (modular_action_one p ▸ t) e⟩⟩
  · have := mem_roots_map_of_eval_eq_zero l B (by omega) (l.logDetDefect.2 1 (one_mem _)) m n i c₀
    rwa [modular_action_cast_eq_arithmetic, PrimeFiltrationFamily.arithmeticAction_one_apply] at this
theorem sum_product_of_injective_placement (N n : ℕ) (p0 : 0 < N) : ∃ p : ℕ, p.Prime ∧ n < p ∧ ∃ O : ValuationSubring ℂ, O.valuation p < 1 ∧ O.valuation N = 1 := by
  obtain ⟨p, k, q⟩ := Nat.exists_infinite_primes (N + n + 1)
  obtain ⟨O, hOProp, hONonunits⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, t, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 q).not_unit (.of_mul_eq_one t (Int.cast_injective (α := ℂ) (by simpa using congrArg Subtype.val e)))
  have v : O.valuation p < 1 := O.mem_nonunits_iff.1 (hONonunits ⟨p, Ideal.mem_span_singleton_self _, map_natCast _ p⟩)
  refine ⟨p, q, by omega, O, v, ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_of_not_lt fun t => ?_⟩
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime p0.ne' (by omega) q)
  have i := fun (u : ℤ) (x : ℂ) (h : O.valuation x < 1) => (map_mul O.valuation (u : ℂ) x).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (intCast_mem O u)) zero_le h)
  exact (O.valuation.map_add_lt (i u _ v) (i w _ t)).ne (by rw [show (u * p + w * N : ℂ) = 1 by exact_mod_cast e, map_one])
theorem theta_ratio_bound_of_congruence (fr : thetaRigidity) : ValuativeCongruenceLevel := fun D C b M a 𝒜 B l p q k O o x m γ t c₀ nb n n' z => by_contra fun f => by
  have := l.sz.1
  obtain ⟨N, p0, fr⟩ := fr D C M l.lv.1.1 (exists_singleton_norm_lower_bound l)
  obtain ⟨j, hJNe⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨c, -, hCMax⟩ := Finset.univ.exists_max_image (fun i => O.valuation (C.θ 3 x i)) ⟨j, Finset.mem_univ j⟩
  have c0 : C.θ 3 x c ≠ 0 := fun e => hJNe (by simpa [e] using hCMax j (Finset.mem_univ j))
  have c1 : ∀ i, C.θ 3 x i / C.θ 3 x c ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (hCMax i (Finset.mem_univ i)) zero_le
  refine nb ⟨c, c1, c0, fun T s => by_contra fun u => everyAtom.equivariant_exponent_bounds _ (fun O _ => ¬ ∃ u v w, IsThetaCorrespondencePair C M 3 1 (v, u) ∧ IsThetaCorrespondencePair C M M (castMap2 γ) (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧
    u c = 1 ∧ (∀ i, u i ∈ O) ∧ ¬ O.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O ∧ O.valuation (w i - v i) < 1) (linear_log_le_sq B (le_ack_iterate2 1 b)) (type_invariant_no_congruent_unit_witness B (by omega) (by omega) (theta_correspondence_coeff_bound_three_one l) (l.logDetDefect.2 γ t) c₀ c T)
    (fun n => ?_) p q ((A_mono_left (by omega) b).trans_lt k) O o ⟨_, _, _, ⟨x, m, dominanceTransferBound n, (modular_action_one x).symm ▸ dominanceTransferBound c0⟩, ⟨x, m, dominanceTransferBound n, (modular_action_cast_eq_arithmetic γ x).symm ▸ dominanceTransferBound n'⟩,
      div_self n, div_self n', div_self c0, c1, u, z⟩⟩
  obtain ⟨p, q, k, O, o, o'⟩ := sum_product_of_injective_placement N n p0
  refine ⟨p, q, k, O, o, fun ⟨u, v, w, g', ⟨x, m, e, e'⟩, v1, hW, u1, hLeMul, hMonodromy, z⟩ => ?_⟩
  rw [modular_action_cast_eq_arithmetic] at e'
  have g := up l g' m e
  obtain ⟨n, rfl⟩ := weight_polynomial_matrix_bound e v1
  obtain ⟨n', rfl⟩ := weight_polynomial_matrix_bound e' hW
  refine f (fr x m γ t O c₀ o' (fun ⟨d, d1, d2, d3⟩ => hMonodromy (lt_of_le_of_lt ?_ (d3 T s))) n n' z)
  simp only [map_prod, ← posDef_succ_smul_sub_of_form_le g, map_div₀]
  have d0 : u d ≠ 0 := let ⟨_, s, e⟩ := g; (congrFun e d).trans_ne (mul_ne_zero s d2)
  exact Finset.prod_le_prod' fun i _ => (le_div_iff₀ (O.valuation.pos_iff.2 d0)).2 (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hLeMul d)))
end PureShimuraBounds2.Z.ThetaRatiosAndUnitValues
