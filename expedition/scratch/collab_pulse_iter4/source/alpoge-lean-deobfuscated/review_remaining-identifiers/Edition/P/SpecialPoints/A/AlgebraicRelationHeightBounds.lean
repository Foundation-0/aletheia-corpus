/- Reading edition
Uses iterated Ackermann levels to show algebraic dependence over coordinates is monotone,
definable and transitive, with polynomial evaluation bounds and countable-fiber arguments
giving explicit height levels.
-/

import P.SpecialPoints.C.ComplexEquivalenceExtensionInstance
import P.SpecialPoints.C.ComplexFiberWitnessAssembly
import P.SpecialPoints.H.HeightTransferBetweenRealAndComplex
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.K.R
open MvPolynomial Matrix Function AlgebraicHeight P
abbrev AlgNumbers := algebraicClosure ℚ ℂ
variable {R n i j k : ℕ} {α β γ σ τ : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [FiniteCoords ℂ γ]
instance {b : ScaleAtLeast65536 R} : CompatibleData complexEquality (hcLe3 b) := FieldClosureComparison.complex_equivalence_extension.hcLe3 b
theorem LevelVector (i j R : ℕ) : A i (A j R) = A (j + i) R := add_comm i j ▸ (iterate_add_apply _ i j R).symm
theorem le_A_of_le (j : ℕ) (h : n ≤ R) : n ≤ A j R := h.trans (id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R)
theorem ackIter_mono (h : i ≤ j := by omega) : A i R ≤ A j R := monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
instance levelPowerIterate {b : ScaleAtLeast65536 R} [h : levelPowerOperator (hcLe3 b) n j] : levelPowerOperator (hcLe3 b) (A k n) (j + k) := ⟨((ack_mono_right 6).iterate k h.le).trans_eq (LevelVector k j R)⟩
theorem funCoordCount [Fintype σ] (h : Fintype.card σ ≤ n) : lexKey ℂ (σ → ℂ) ≤ n := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le h
instance : Countable AlgNumbers := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem mem_algebraicNumbers_of_flagWeights {z : ℂ} (h : flagWeightsSatisfy n z) : z ∈ AlgNumbers :=
  let ⟨P, a, _, _, e⟩ := h; mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, a, e⟩)
theorem productCoeff_map_algebraMap_iff {Q : MvPolynomial σ AlgNumbers} : productCoeff n (map (algebraMap AlgNumbers ℂ) Q) ↔ productCoeff n Q :=
  and_congr (by rw [totalDegree, support_map_of_injective _ (algebraMap AlgNumbers ℂ).injective]; rfl)
    (forall_congr' fun m => by rw [coeff_map]; exact ⟨bound_of_injective_map _, height_bound_map _⟩)
theorem lift {P : MvPolynomial σ ℂ} (h : productCoeff n P) : ∃ Q : MvPolynomial σ AlgNumbers, productCoeff n Q ∧ map (algebraMap AlgNumbers ℂ) Q = P := by
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap AlgNumbers ℂ).2 fun x (m : x ∈ P.coeffs) =>
    let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicNumbers_of_flagWeights (h.2 ν)⟩, e.symm⟩
  exact ⟨Q, productCoeff_map_algebraMap_iff.1 h, rfl⟩
theorem productCoeff_rename {K : Type} [CommRing K] {P : MvPolynomial σ K} {f : σ → τ} (e : Injective f) (h : productCoeff n P) : productCoeff n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ bounded_zero3 (one_le_of_bounded (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m z
      exact coeff_rename_mapDomain f e P u ▸ h.2 u⟩
theorem algebraic_over_mono {a : α} {c : β} (h : firstRadius ℂ n a c) (l : n ≤ R) : firstRadius ℂ R a c := fun x => (h x).imp fun _ q => ⟨permutation_expansion_mono q.1 l, q.2⟩
theorem countable_algebraic_over (a : α) : {c : β | firstRadius ℂ n a c}.Countable := by
  have u : ∀ P : MvPolynomial (FiniteCoords.ι ℂ (α × ℂ)) ℂ, ∃ p : Polynomial ℂ, ∀ t, p.eval t = ev (a, t) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, fun t => Polynomial.eval_C.trans (eval_C c).symm⟩
    | add p q x y => exact x.elim fun x e => y.elim fun y e' => ⟨x + y, fun t => by rw [Polynomial.eval_add, e, e']; exact (map_add _ _ _).symm⟩
    | mul_X p l x => exact x.elim fun x e => ⟨x * Sum.elim (fun l => .C (FiniteCoords.e a l)) (fun _ => .X) l, fun t => by
        rw [Polynomial.eval_mul, e, ev, ev, map_mul, eval_X]
        exact congrArg _ (l.rec (fun _ => Polynomial.eval_C) fun _ => Polynomial.eval_X)⟩
  choose p e using u
  have : Countable (MvPolynomial (FiniteCoords.ι ℂ (α × ℂ)) AlgNumbers) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine ((Set.countable_univ_pi fun _ => Set.countable_iUnion fun Q => ((p (map (algebraMap AlgNumbers ℂ) Q)).rootSet_finite ℂ).countable).preimage
    (FiniteCoords.e (K := ℂ) (α := β)).injective).mono fun c h => Set.mem_univ_pi.2 fun x => ?_
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  exact Set.mem_iUnion.2 ⟨Q, Polynomial.mem_rootSet.2 ⟨fun q => o (by rw [← e, q, Polynomial.eval_zero]), (Polynomial.eval₂_id.trans (e _ _)).trans z⟩⟩
def HasLocalFactorNetwork (n : ℕ) {B : Type} [CommRing B] [Algebra AlgNumbers B] (a : σ → B) (c : B) : Prop := ∃ p : Polynomial (MvPolynomial σ AlgNumbers), p.natDegree ≤ n ∧
  (∀ i, productCoeff n (p.coeff i)) ∧ p.eval₂ (aeval a : _ →ₐ[AlgNumbers] B) c = 0 ∧ p.map (aeval a : _ →ₐ[AlgNumbers] B).toRingHom ≠ 0
variable [Fintype σ] [Fintype τ]
theorem poly_eval_bounded {P : MvPolynomial σ AlgNumbers} (h : productCoeff n P) : ArithmeticCompatibleForms ℂ n fun w : σ → ℂ => aeval w P := fun _ =>
  ⟨rename (·, ()) (map (algebraMap AlgNumbers ℂ) P), productCoeff_rename (fun _ _ => congrArg Prod.fst) (productCoeff_map_algebraMap_iff.2 h), fun w =>
    by rw [ev, eval_rename, eval_map]; rfl⟩
variable (b : ScaleAtLeast65536 R)
include b
theorem containsSpecialLinear_A (j : ℕ) : ScaleAtLeast65536 (A j R) := le_A_of_le j b
theorem poly_eval2_bounded (s : Fintype.card σ ≤ R) {p : Polynomial (MvPolynomial σ AlgNumbers)} (d : p.natDegree ≤ R) (h : ∀ i, productCoeff R (p.coeff i)) :
    ArithmeticCompatibleForms ℂ (A 6 R) fun w : (σ → ℂ) × ℂ => p.eval₂ (aeval w.1 : _ →ₐ[AlgNumbers] ℂ) w.2 := by
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨s⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨d⟩
  have := fun l => (Place2.of_dist_le2 (s := hcLe3 b) (poly_eval_bounded (h l))).comp
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range, RingHom.coe_coe]
  exact bracket2 (hcLe3 b) 6
variable (p : lexKey ℂ α ≤ R) (q : lexKey ℂ β ≤ R)
include p q
theorem algebraic_relation_definable : coeffBound2 (A 9 R) fun x : α × β => firstRadius ℂ R x.1 x.2 := by
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨p⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨q⟩
  have := fun P : {P : MvPolynomial (FiniteCoords.ι ℂ (α × ℂ)) ℂ // productCoeff R P} => (Place2.of_dist_le2 (s := hcLe3 b) (show ArithmeticCompatibleForms ℂ R fun x : α × ℂ => ev x P.1 from fun _ => ⟨_, P.2, fun _ => rfl⟩)).comp₂
    (g := fun (a : α) (t : ℂ) => ev (a, t) P.1)
  have := fun l => (Place2.of_dist_le2 (s := hcLe3 b) (co (identity_bound (K := ℂ) (α := β) (eq_zero_of_zsmul_eq_zero b)) l)).comp
  have : coeffBound2 (A 9 R) fun x : α × β => ∀ l, ∃ P : {P : MvPolynomial (FiniteCoords.ι ℂ (α × ℂ)) ℂ // productCoeff R P}, ev (x.1, FiniteCoords.e (K := ℂ) x.2 l) P.1 = 0 ∧ ∃ t : ℂ, ¬ ev (x.1, t) P.1 = 0 :=
    predicate_bound_at_level (hcLe3 b) 9
  simpa only [Subtype.exists, exists_prop, firstRadius, ne_eq] using this
theorem output {S : α × β → Prop} (h : coeffBound2 (A j R) S) {a c} (m : S (a, c)) : (∃ c', S (a, c') ∧ firstRadius ℂ (A (j + 2) R) a c') ∧
    ({c' | S (a, c')}.Countable → firstRadius ℂ (A (j + 2) R) a c ∧ {c' | S (a, c')}.ncard ≤ A (j + 2) R) :=
  LevelVector 2 j R ▸ FieldClosureComparison.complex_fiber_witnesses α β _ (containsSpecialLinear_A b j) (le_A_of_le j p) (le_A_of_le j q) _ h () a c m
theorem hasBoundedCoords_of_isAlgebraicOverCoords {a : α} {c : β} (h : hasBoundedCoords ℂ (A j R) a) (r : firstRadius ℂ (A j R) a c) : hasBoundedCoords ℂ (A (j + 1) R) c :=
  LevelVector 1 j R ▸ EqualityExpansion.coordinate_height_transfer.1 α β _ (containsSpecialLinear_A b j) (le_A_of_le j p) (le_A_of_le j q) a c h r
omit p in
theorem exists_boundedCoords_of_complexInvariant {S : β → Prop} (h : coeffBound2 (A j R) S) {c} (m : S c) : (∃ c', S c' ∧ hasBoundedCoords ℂ (A (j + 5) R) c') ∧
    ({c' | S c'}.Countable → hasBoundedCoords ℂ (A (j + 5) R) c) := by
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨q⟩
  have u : lexKey ℂ Unit ≤ R := le_affineLineGrading_of_le (hcLe3 b) _ 0
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) h).comp
  have := output b u q (j := j + 2) (S := fun x : Unit × β => S x.2) (predicate_bound_at_level (hcLe3 b) _) (a := ()) m
  exact ⟨this.1.imp fun _ r => ⟨r.1, hasBoundedCoords_of_isAlgebraicOverCoords b u q nofun r.2⟩, fun r => hasBoundedCoords_of_isAlgebraicOverCoords b u q nofun (this.2 r).1⟩
variable (r : lexKey ℂ γ ≤ R) {a : α} {c : β} {d : γ}
include r
theorem algebraic_trans_of_countable_fibers {S : (α × β) × γ → Prop} (h : coeffBound2 (A 12 R) S) (u : firstRadius ℂ R a c) (m : S ((a, c), d)) (f : ∀ c', {d' | S ((a, c'), d')}.Countable) :
    firstRadius ℂ (A 18 R) a d := by
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨p⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨q⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨r⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) h).comp _ (fun x : (α × γ) × β => ((x.1.1, x.2), x.1.2)) _ (h' := .mk' (h := .mk'))
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) (algebraic_relation_definable b p q)).comp₂ (S := fun _ (a : α) (c : β) => firstRadius ℂ R a c)
  exact ((output b p r (j := 16) (S := fun x => ∃ c' : β, firstRadius ℂ R x.1 c' ∧ S ((x.1, c'), x.2)) (predicate_bound_at_level (hcLe3 b) 16) ⟨c, u, m⟩).2
    (((countable_algebraic_over a).biUnion fun c' _ => f c').mono fun _ ⟨c', x, y⟩ => Set.mem_biUnion x y)).1
theorem bounded_dependence_transitive (u : firstRadius ℂ R a c) (v : firstRadius ℂ R (a, c) d) : firstRadius ℂ (A 18 R) a d :=
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨p⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨q⟩
  algebraic_trans_of_countable_fibers b p q r (predicate_bound_mono (algebraic_relation_definable (containsSpecialLinear_A b 1) (le_affineLineGrading_of_le (hcLe3 b) _ 1) (le_A_of_le 1 r)) ((LevelVector 9 1 R).trans_le ackIter_mono)) u (algebraic_over_mono v (le_A_of_le 1 le_rfl)) fun _ => countable_algebraic_over _
theorem isAlgebraicOverCoords_apply {f : α × β → γ} (h : ArithmeticCompatibleForms ℂ (A 8 R) f) (u : firstRadius ℂ R a c) : firstRadius ℂ (A 18 R) a (f (a, c)) := by
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨p⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨q⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨r⟩
  have := (Place2.of_dist_le2 (s := hcLe3 b) h).comp
  exact algebraic_trans_of_countable_fibers b p q r (S := fun x => x.2 = f x.1) (predicate_bound_at_level (hcLe3 b) 12) u rfl fun c => Set.countable_singleton (f (a, c))
omit p q r
variable (s : Fintype.card σ ≤ R)
include s
theorem algebraic_of_local_factor_network {a : σ → ℂ} {c : ℂ} (h : HasLocalFactorNetwork R a c) : firstRadius ℂ (A 11 R) a c := by
  obtain ⟨p, d, q, e, o⟩ := h
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨s⟩
  have := Place2.of_dist_le2 (s := hcLe3 b) (poly_eval2_bounded b s d q)
  exact ((output b (funCoordCount s) (le_affineLineGrading_of_le (hcLe3 b) _ 0) (j := 9) (S := fun w => p.eval₂ (aeval w.1 : _ →ₐ[AlgNumbers] ℂ) w.2 = 0) (predicate_bound_at_level (hcLe3 b) _) e).2
    ((Polynomial.finite_setOf_isRoot o).countable.mono fun t z => (Polynomial.eval₂_eq_eval_map _).symm.trans z)).1

end PureShimuraBounds2.K.R
