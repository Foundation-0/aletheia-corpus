/- Reading edition
Constructs universal polynomials for linear changes of Witt variables, proves their
evaluation identities and bounds their support using weighted degrees and slot degrees.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Vojta.P.ProductBoundForGrowthIterates
import P.Arithmetic.W.WittDirectionalAndRescalingReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

namespace LinearChangeOfVariables

section ModPrime2
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def agreeThrough {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y

private theorem agree_through_iff_coeff_eq {R : Type} [CommRing R] {x y : WittVector p R} :
    agreeThrough m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]

private theorem agreeThrough.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : agreeThrough m x y)
    (h' : agreeThrough m y z) : agreeThrough m x z := Eq.trans h h'

private theorem agreeThrough.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : agreeThrough m x x')
    (h' : agreeThrough m y y') : agreeThrough m (x + y) (x' + y') := by
  unfold agreeThrough at *
  rw [map_add, map_add, h, h']

private theorem agreeThrough.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : agreeThrough m x x')
    (h' : agreeThrough m y y') : agreeThrough m (x * y) (x' * y') := by
  unfold agreeThrough at *
  rw [map_mul, map_mul, h, h']

private theorem agreeThrough.sum2 {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, agreeThrough m (f a) (g a)) : agreeThrough m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold agreeThrough at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a

omit [Fact p.Prime] in
private theorem dite_lt_succ_of_le {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]

omit [Fact p.Prime] in
private theorem witt_variables_coeff4 {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (wittVariables p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := CoordIndex fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [wittVariables, WittVector.coeff_mk]

private theorem eval_variable_agrees_through {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : CoordinateFamily p ι T) (l : ι) :
    agreeThrough m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (wittVariables p _ R l)) (η l) := by
  rw [agree_through_iff_coeff_eq]
  intro j hj
  rw [WittVector.map_coeff, witt_variables_coeff4, dite_lt_succ_of_le hj]
  exact aeval_X _ _

private theorem eval_eq_of_agree_through {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : CoordinateFamily p ι A} (h : ∀ l, agreeThrough m (z l) (z' l)) (Q : CoordPolynomial R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact agree_through_iff_coeff_eq.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)

private theorem alg_hom_eval {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : CoordinateFamily p ι A) (Q : CoordPolynomial K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl

omit [Fact p.Prime] in
private theorem eval_coeff_eq_support_sum {ι μ S : Type} [CommRing S]
    (η : CoordinateFamily p ι (CoordPolynomial S fun _ : μ => m + 1)) (P : CoordPolynomial S fun _ : ι => m + 1)
    (I : WittMultiIndex fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]

end ModPrime2

section JetIndex
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]

private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (CoordPolynomial S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * wittVariables p (fun _ : μ => m + 1) S k

variable (K : Type) [Field K] (κ μ) in
private def change (I' : WittMultiIndex fun _ : κ => m + 1) (I : WittMultiIndex fun _ : μ => m + 1) :
    WittCoordinatePolynomial K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => wittVariables p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I

variable {p m}

private theorem eval_change_eq_row_coeff {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : WittMultiIndex fun _ : κ => m + 1) (I : WittMultiIndex fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => wittVariables p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := alg_hom_eval (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => wittVariables p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : CoordPolynomial S fun _ : μ => m + 1 => P.coeff I) (eval_eq_of_agree_through (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine agreeThrough.sum2 _ fun k => agreeThrough.mul ?_ ?_
  · rw [agree_through_iff_coeff_eq]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [witt_variables_coeff4, dite_lt_succ_of_le hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [agree_through_iff_coeff_eq]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [witt_variables_coeff4, witt_variables_coeff4, dite_lt_succ_of_le hj, dite_lt_succ_of_le hj]
    exact map_X (e : (CoordPolynomial K fun _ : κ × μ => m + 1) →+* S) _

private theorem affine_eval_matrix_mul {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : CoordinateFamily p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : WittCoordinatePolynomial K (m + 1) ι) :
    segmentPoint p m x (ν * a) Q = ev S _ (row p m a) (segmentPoint p m x ν Q) := by
  rw [segmentPoint, segmentPoint, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), alg_hom_eval]
  symm
  apply eval_eq_of_agree_through
  intro l
  simp only [map_add, map_sum, map_mul]
  refine agreeThrough.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (agreeThrough.add ?_ (agreeThrough.sum2 _ fun k => agreeThrough.mul ?_ ?_)) ?_
  · rw [agree_through_iff_coeff_eq]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [agree_through_iff_coeff_eq]; intro j _; simp [WittVector.map_coeff, ev]
  · exact eval_variable_agrees_through (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          wittVariables p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl

private theorem affine_eval_eq_row_eval_shift {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : CoordinateFamily p κ S) (a : Matrix κ μ (WittVector p S)) (Q : WittCoordinatePolynomial K (m + 1) κ) :
    segmentPoint p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [segmentPoint, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), alg_hom_eval]
  symm
  apply eval_eq_of_agree_through
  intro l
  simp only [Pi.add_apply, CoordinateFamily.map, map_add]
  refine agreeThrough.add ?_ ?_
  · rw [agree_through_iff_coeff_eq]; intro j _; simp [WittVector.map_coeff, ev]
  · exact eval_variable_agrees_through (row p m a) l

end JetIndex

section PadicAux
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def weightedSupport {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}

private theorem weighted_support_mono {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (weightedSupport (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h

private theorem one_mem_weighted_support {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ weightedSupport w 0 := by
  rw [weightedSupport, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp

private theorem weighted_support_mul_le {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    weightedSupport (K := K) w a * weightedSupport w c ≤ weightedSupport w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [weightedSupport, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, hWitness, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy hWitness)

private theorem variable_mem_weighted_support {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ weightedSupport w n := by
  rw [weightedSupport, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h

private def WeightedCoeffCondition {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (CoordIndex fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (CoordPolynomial S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private theorem weighted_coeff_bound_sum {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (CoordIndex fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (hAddRelation : ∀ a b, WeightedCoeffCondition (p := p) Φ ω γ a → WeightedCoeffCondition Φ ω γ b → WeightedCoeffCondition Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (CoordPolynomial S fun _ : μ => m + 1)} (h : ∀ k, WeightedCoeffCondition Φ ω γ (f k)) :
    WeightedCoeffCondition Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact hAddRelation _ _ (h k) ih

omit [Fact p.Prime] in
private theorem weight_add_slot_offsets {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : WittMultiIndex fun _ : ι => m + 1) :
    Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (slotDegree p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, slotDegree, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fact p.Prime] in
private theorem index_cast_eq_weight {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : WittMultiIndex fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : CoordIndex (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hWitness : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem twice_weight_eq_weight_twice {ι : Type} [Finite ι] (b : WittMultiIndex fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : CoordIndex (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end PadicAux

section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem change_support_weight_bound (hS : WittFiltrationCriterion) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : WittMultiIndex fun _ : κ => m + 1) (I : WittMultiIndex fun _ : μ => m + 1) {b : WittMultiIndex fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : CoordIndex (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, slotDegree p b (i, k) : ℕ) : ℤ) - slotDegree p I' i) +
        ∑ k, c k * (((∑ i, slotDegree p b (i, k) : ℕ) : ℤ) - slotDegree p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (CoordPolynomial K fun _ : κ × μ => m + 1) μ
    (weightedSupport fun v : CoordIndex (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : CoordIndex (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (weighted_support_mono _) (one_mem_weighted_support _) (weighted_support_mul_le _)
  dsimp only at h
  obtain ⟨hAddRelation, hmul, hBound⟩ := h
  have hη : ∀ i, WeightedCoeffCondition (p := p) (m := m)
      (weightedSupport (K := K) fun v : CoordIndex (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : CoordIndex (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => wittVariables p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine weighted_coeff_bound_sum (fun a b ha hb => (hAddRelation _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, witt_variables_coeff4, dite_lt_succ_of_le hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply variable_mem_weighted_support
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [witt_variables_coeff4, dite_lt_succ_of_le hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert one_mem_weighted_support (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := hBound κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := weight_add_slot_offsets (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := weight_add_slot_offsets (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have hSum := weight_add_slot_offsets (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have hFunEq : (fun v : CoordIndex (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 hSum
  rw [hFunEq] at hbw
  rw [e1, e2, hSum, ← index_cast_eq_weight hΓ, ← index_cast_eq_weight hΓ, ← twice_weight_eq_weight_twice] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (slotDegree p b (i, k) : ℤ))]
  linarith

end Main

end LinearChangeOfVariables

open LinearChangeOfVariables in
theorem linear_component : LinearChangeOfVariables := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := change_support_weight_bound hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : CoordIndex (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun hIdx => ?_, by omega⟩
    · have hp := change_support_weight_bound hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := change_support_weight_bound hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, slotDegree p b (i0, k) : ℕ) : ℤ) = slotDegree p I' i0 := by
        by_contra hNonzero
        rcases lt_or_gt_of_ne hNonzero with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := change_support_weight_bound hS hΓ 0 (fun k => if k = hIdx then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := change_support_weight_bound hS hΓ 0 (fun k => if k = hIdx then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, slotDegree p b (i, hIdx) : ℕ) : ℤ) = slotDegree p I hIdx := by
        by_contra hNonzero
        rcases lt_or_gt_of_ne hNonzero with h | h <;> nlinarith
      exact_mod_cast this
  · rw [affine_eval_matrix_mul, eval_coeff_eq_support_sum]
    exact Finset.sum_congr rfl fun I' _ => by rw [eval_change_eq_row_coeff]
  · rw [affine_eval_eq_row_eval_shift, eval_coeff_eq_support_sum]
    exact Finset.sum_congr rfl fun I' _ => by rw [eval_change_eq_row_coeff]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses

theorem cone_bound_of_auxiliary_estimates : UniversalColumnCoeffReduction → DirectionalSlotDegreeBound → TranslatedWittVanishing → TranslatedWittSubmoduleReduction →
    ColumnEvaluationFiltrationBound → HighDegreeCoeffAssembly := by
  intro hG hComponentAux hPeriodInput hStepMap hSE hSL hL hMapMem p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ hBMax hB hQ hDir hSpan hGood24 hidx hSlotDegreeEq
  obtain ⟨G, h1, h2, h3, h4⟩ := hG hL p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ hGood24 hidx
  rw [h1 ν]
  refine hSE hSL p m c d K S ι κ η ν w 𝔅 k G hSpan ?_ h4
  refine hStepMap hPeriodInput hMapMem p m B d K _ ι (coefficientSubmodule2 𝔅) G hBMax hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine hComponentAux p m B T K _ ι κ Q (CoordinateFamily.map C x) (universalWittMatrix p m S ι κ) a k I ha hDir hSlotDegreeEq e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (coefficientSubmodule2 𝔅).zero_mem)

end ArithmeticCore.FixedDegree2

end
