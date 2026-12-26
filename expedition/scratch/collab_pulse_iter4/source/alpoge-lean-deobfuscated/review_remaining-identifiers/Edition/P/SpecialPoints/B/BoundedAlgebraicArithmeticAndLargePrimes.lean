/- Reading edition
Shows that algebraic numbers of bounded degree and height are closed under arithmetic with
Ackermann-type growth bounds, and develops monotonicity and conjunction lemmas for
properties holding at all sufficiently large primes.
-/

import P.SpecialPoints.F.FrobeniusLiftAndConductorSpecs
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.P.PadicLiftRingsAndCongruence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2
open AlgebraicHeight Matrix
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ}
include g
theorem MonotoneWithAckermannLowerBound.le_apply_self (R : ℕ) : R ≤ F R := (Setup6.standardProductBasis le_rfl).trans (g.le R)
theorem MonotoneWithAckermannLowerBound.iter_le_of_le_nine {j : ℕ} (h : j ≤ 9 := by decide) : A j R ≤ F R := (Setup6.ack_iterate_mono_index h).trans (g.le R)
theorem MonotoneWithAckermannLowerBound.hMax2 (j : ℕ) (h : j ≤ 99 := by decide) : F^[j] R ≤ hxPolar F R := Function.monotone_iterate_of_id_le g.le_apply_self h R
theorem MonotoneWithAckermannLowerBound.selectCoordinateBlock (b : ScaleAtLeast65536 R) : 65536 ≤ R ∧ R ≤ F R ∧ F R ≤ F (F R) ∧ F (F R) ≤ F (F (F R)) ∧ F (F (F R)) ≤ F (F (F (F R))) ∧
    F (F (F (F R))) ≤ F (F (F (F (F R)))) ∧ F (F (F (F (F R)))) ≤ F (F (F (F (F (F R))))) ∧
    F (F (F (F (F (F R))))) ≤ F (F (F (F (F (F (F R)))))) ∧ F (F (F (F (F (F (F R)))))) ≤ F (F (F (F (F (F (F (F R))))))) ∧
    F (F (F (F (F (F (F (F R))))))) ≤ hxPolar F R :=
  ⟨b, g.le_apply_self _, g.le_apply_self _, g.le_apply_self _, g.le_apply_self _, g.le_apply_self _, g.le_apply_self _, g.le_apply_self _, g.le_apply_self _, g.hMax2 8⟩
variable (R) {a c : ℕ}
theorem MonotoneWithAckermannLowerBound.mul (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a * c ≤ F R := (Setup6.segmentProfile (j := 0) b x y).trans g.iter_le_of_le_nine
theorem MonotoneWithAckermannLowerBound.pow (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a ^ c ≤ F R := (Setup6.scale2 (j := 0) b x y).trans g.iter_le_of_le_nine
theorem MonotoneWithAckermannLowerBound.branchSelector (x : a ≤ R := by omega) (b : 65536 ≤ R := by omega) : a.factorial ≤ F R := (Setup6.toPoint2 (j := 0) b x).trans g.iter_le_of_le_nine
omit g
variable {R} {K : Type} [Field K] {x y : K} {n : Type} [Fintype n] [DecidableEq n]
theorem flagWeightsSatisfy.up (h : flagWeightsSatisfy R x) {R' : ℕ} (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : flagWeightsSatisfy R' x := alg_bound_mono h l
theorem M.mul_bounded (b : ScaleAtLeast65536 R) (h : flagWeightsSatisfy R x) (k : flagWeightsSatisfy R y) : flagWeightsSatisfy (A 1 R) (x * y) := alg_bound_mono (bounded_mul6 h k (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b)) (iterate_le_A_one_of_large b)
theorem M.hDecodeBound (b : ScaleAtLeast65536 R) (h : flagWeightsSatisfy R x) (k : flagWeightsSatisfy R y) : flagWeightsSatisfy (A 1 R) (x + y) := alg_bound_mono (bounded_add4 h k (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b)) (iterate_le_A_one_of_large b)
theorem M.int_of_abs_le_one (b : ScaleAtLeast65536 R) {c : ℤ} (h : |c| ≤ 1) : flagWeightsSatisfy R (c : K) := of_int_cast_abs_le (h.trans (by exact_mod_cast PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b)) (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b)
theorem M.det_bounded (b : ScaleAtLeast65536 R) (c : Fintype.card n ≤ R) {E : Matrix n n K} (h : ∀ i j, flagWeightsSatisfy R (E i j)) : flagWeightsSatisfy (A 3 R) E.det := by
  rw [det_apply']
  have hDescent := Setup6.hundred_le_lam (j := 1) b
  refine alg_bound_mono (bounded_sum4 (R := A 2 R) (by rw [Finset.card_univ, Fintype.card_perm]; exact Setup6.up (Setup6.toPoint2 (j := 0) b c)) fun σ _ => ?_)
    ((iterate_le_A_one_of_large (Setup6.hundred_le_lam b)).trans Setup6.A_comp_eq_add.le)
  exact Setup6.A_comp_eq_add (j := 1) (k := 1) ▸ M.mul_bounded hDescent (M.int_of_abs_le_one hDescent (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]))
    (alg_bound_mono (bounded_prod3 c fun i _ => h _ _) (iterate_le_A_one_of_large b))
include g
theorem MonotoneWithAckermannLowerBound.bounded_mul4 (h : flagWeightsSatisfy R x) (k : flagWeightsSatisfy R y) (b : 65536 ≤ R := by omega) : flagWeightsSatisfy (F R) (x * y) := alg_bound_mono (M.mul_bounded b h k) g.iter_le_of_le_nine
theorem MonotoneWithAckermannLowerBound.bounded_div (h : flagWeightsSatisfy R x) (k : flagWeightsSatisfy R y) (b : 65536 ≤ R := by omega) : flagWeightsSatisfy (F R) (x / y) := div_eq_mul_inv x y ▸ g.bounded_mul4 h (bounded_inv k)
theorem MonotoneWithAckermannLowerBound.bounded_sub3 (h : flagWeightsSatisfy R x) (k : flagWeightsSatisfy R y) (b : 65536 ≤ R := by omega) : flagWeightsSatisfy (F R) (x - y) := by
  have := M.hDecodeBound (Setup6.hundred_le_lam (j := 1) b) (alg_bound_mono h (Setup6.standardProductBasis le_rfl)) (M.mul_bounded b (M.int_of_abs_le_one (c := -1) b (by simp)) k)
  rw [Setup6.A_comp_eq_add] at this
  simpa [sub_eq_add_neg] using alg_bound_mono this g.iter_le_of_le_nine
theorem MonotoneWithAckermannLowerBound.bounded_det2 {E : Matrix n n K} (h : ∀ i j, flagWeightsSatisfy R (E i j)) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : flagWeightsSatisfy (F R) E.det :=
  alg_bound_mono (M.det_bounded b c h) g.iter_le_of_le_nine
theorem MonotoneWithAckermannLowerBound.bounded_matrix_mul {l m : Type} {E : Matrix l n K} {E' : Matrix n m K} (h : ∀ i j, flagWeightsSatisfy R (E i j)) (k : ∀ i j, flagWeightsSatisfy R (E' i j))
    (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : ∀ i j, flagWeightsSatisfy (F R) ((E * E') i j) := fun i j =>
  alg_bound_mono (bounded_sum4 (R := A 1 R) (Setup6.standardProductBasis c) fun _ _ => M.mul_bounded b (h _ _) (k _ _)) (((iterate_le_A_one_of_large (Setup6.hundred_le_lam b)).trans Setup6.A_comp_eq_add.le).trans g.iter_le_of_le_nine)
theorem MonotoneWithAckermannLowerBound.bounded_inverse_entries {E E' : Matrix n n K} (h : ∀ i j, flagWeightsSatisfy R (E i j)) (e : E' * E = 1) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) :
    ∀ i j, flagWeightsSatisfy (F R) (E' i j) := fun i j => by
  rw [← inv_eq_left_inv e, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine alg_bound_mono (M.mul_bounded (Setup6.hundred_le_lam b) (bounded_inv (M.det_bounded b c h)) (M.det_bounded b c fun s t => ?_)) (Setup6.A_comp_eq_add.le.trans g.iter_le_of_le_nine)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using M.int_of_abs_le_one (K := K) (c := 1) b (by simp), bounded_zero3 (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b), h s t]
end PureShimuraBounds2

namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 Matrix AlgebraicHeight
open normProduct (Place2 IsBoundedIsogeny queryKey ratMatrixToComplex translateWitt coprimeLevelSet inSomeLocalChart)
variable {F : ℕ → ℕ} {S : Scheme2} {a b R R' N : ℕ} {c : ℂ}
theorem rat_cast_complex {q : ℚ} (h : flagWeightsSatisfy R q) : flagWeightsSatisfy R (q : ℂ) := PureShimuraBounds2.K.P.height_bound_map (Rat.castHom ℂ) h
theorem int_cast {K : Type} [CommRing K] {q : ℤ} (h : flagWeightsSatisfy R q) : flagWeightsSatisfy R (q : K) := PureShimuraBounds2.K.P.height_bound_map (Int.castRingHom K) h
theorem is_algebraic_of_bounded (h : flagWeightsSatisfy R c) : IsAlgebraic ℚ c :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem mem_algebraic_numbers (h : flagWeightsSatisfy R c) : c ∈ AlgNumbers := mem_algebraicClosure_iff.2 (is_algebraic_of_bounded h)
theorem mem_boundedField (h : flagWeightsSatisfy R c) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : c ∈ boundedAlgField b := IntermediateField.subset_adjoin _ _ (alg_bound_mono h l)
theorem boundedField_mono (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : boundedAlgField a ≤ boundedAlgField b := IntermediateField.adjoin.mono _ _ _ fun _ h => alg_bound_mono h l
instance finiteDimensional_boundedField (b : ℕ) : FiniteDimensional ℚ (boundedAlgField b) :=
  have := (PureShimuraBounds2.K.AuxiliaryGaloisFields.finite_bounded_algebraic b).to_subtype; IntermediateField.finiteDimensional_adjoin fun _ h => (is_algebraic_of_bounded h).isIntegral
theorem fixes_boundedField_of_generators {σ : ℂ ≃+* ℂ} (h : ∀ z, flagWeightsSatisfy b z → σ z = z) : ∀ z ∈ boundedAlgField b, σ z = z := fun _ k =>
  (IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2 h k
theorem split_condition_antitone {V p} (h : IteratedContraction (boundedAlgField b) V p) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : IteratedContraction (boundedAlgField a) V p := fun z k => h z (boundedField_mono l k)
section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {ι : Sort _}
theorem large_primes_mono_imp (h : Ab a P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b Q :=
  fun p hp t V v => k p V hp v (h p hp (l.trans_lt t) V v)
theorem large_primes_mono (h : Ab a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b P := large_primes_mono_imp h (fun _ _ _ _ => id) l
theorem large_primes_of_forall (k : ∀ p V, P p V) : Ab b P := fun _ _ _ _ _ => k _ _
theorem large_primes_and_max (h : Ab a P) (k : Ab b Q) : Ab (max a b) fun p V => P p V ∧ Q p V :=
  fun p hp t V v => ⟨h p hp (max_lt_iff.1 t).1 V v, k p hp (max_lt_iff.1 t).2 V v⟩
theorem large_primes_forall_index {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, Ab b (P i)) : Ab b fun p V => ∀ i, P i p V :=
  fun p hp t V v i => h i p hp t V v
theorem eventually_of_large_primes (h : Ab b P) : ForAlmostAllPrimes P := ⟨_, b.factorial_pos, fun p hp n => h p hp (not_le.1 (mt hp.dvd_factorial.2 n))⟩
theorem valData_of_large_primes (h : Ab b P) : setB b fun p v => P p v.V := fun p hp t V v _ => h p hp t V v
theorem splitData_of_large_primes (h : Ab b P) : ExpansionTermIndex b fun p v => P p v.V := fun p hp t V v _ _ => h p hp t V v
theorem large_primes_gt (N : ℕ) : Ab N fun p _ => N < p := fun _ _ t _ _ => t
theorem large_primes_coprime (h : 0 < N) : Ab N fun p _ => N.Coprime p := fun _ hp t _ _ => (Nat.coprime_of_lt_prime h.ne' t hp).symm
theorem large_primes_not_dvd (h : 0 < N) : Ab N fun p _ => ¬ p ∣ N := fun _ _ t _ _ => Nat.not_dvd_of_pos_of_lt h t
theorem large_primes_mem_valuation (h : flagWeightsSatisfy b c) : Ab b fun _ V => c ∈ V := (PureShimuraBounds2.K.everyAtom.algebraic_height_properties b c h).2.2.2.2.2.1
theorem large_primes_valuation_eq_one (h : flagWeightsSatisfy b c) (z : c ≠ 0) : Ab b fun _ V => V.valuation c = 1 := large_primes_mono_imp (large_primes_and_max (large_primes_mem_valuation h) (large_primes_mem_valuation (bounded_inv h))) fun _ V _ _ k =>
  (AsympMonotone.T.valuation_eq_one_iff6 V k.1).2 fun l => ((AsympMonotone.T.valuation_lt_one_iff5 V).1 l).elim z fun n => n k.2
theorem large_primes_valid_act (g : MonotoneWithAckermannLowerBound F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    Ab (F R) fun p _ => N ∈ coprimeLevelSet n p := fun p _ t _ _ => ⟨h, fun l hl d => by
  have := Fact.mk hl
  have lR := (Nat.le_of_dvd h d).trans y
  refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hl.pos Nat.card_pos) (lt_of_le_of_lt ?_ t)
  have : Nat.card (GL (Fin n) (ZMod l)) ≤ (l ^ n) ^ n := (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    simp [Matrix])
  exact (Setup6.segmentProfile (j := 2) B (Setup6.standardProductBasis lR) (this.trans (Setup6.scale2 B (Setup6.scale2 (j := 0) B lR x) (Setup6.standardProductBasis x)))).trans g.iter_le_of_le_nine⟩
end
section
variable {P Q : ∀ p, Place2 p → Prop} {ι : Sort _}
theorem valData_mono_imp (h : setB a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : setB b Q :=
  fun p hp t V v w => k p _ hp (h p hp (l.trans_lt t) V v w)
theorem valData_mono (h : setB a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : setB b P := valData_mono_imp h (fun _ _ _ => id) l
theorem valData_and (h : setB a P) (k : setB b Q) : setB (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w => ⟨h p hp (max_lt_iff.1 t).1 V v w, k p hp (max_lt_iff.1 t).2 V v w⟩
theorem valData_forall {P : ι → ∀ p, Place2 p → Prop} (h : ∀ i, setB b (P i)) : setB b fun p v => ∀ i, P i p v := fun p hp t V v w i => h i p hp t V v w
theorem valData_to_split (h : setB b P) : ExpansionTermIndex b P := fun p hp t V v w _ => h p hp t V v w
theorem valData_to_split_alias (h : setB b P) : ExpansionTermIndex b P := valData_to_split h
theorem valData_apply (h : setB b P) {p} (hp : p.Prime) (v : Place2 p) (l : b < p := by omega) : P p v := h p hp l v.V v.lt v.lt
theorem splitData_mono_imp (h : ExpansionTermIndex a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : ExpansionTermIndex b Q :=
  valData_mono_imp h (fun p v hp x s => k p v hp (x (split_condition_antitone s l))) l
theorem splitData_mono (h : ExpansionTermIndex a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : ExpansionTermIndex b P := splitData_mono_imp h (fun _ _ _ => id) l
theorem splitData_mono_imp_gt (h : ExpansionTermIndex a P) (k : ∀ p v, p.Prime → b < p → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : ExpansionTermIndex b Q :=
  fun p hp t V v w s => k p _ hp t (splitData_mono h l p hp t V v w s)
theorem splitData_and (h : ExpansionTermIndex a P) (k : ExpansionTermIndex b Q) : ExpansionTermIndex (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w s => ⟨splitData_mono h (le_max_left a b) p hp t V v w s, splitData_mono k (le_max_right a b) p hp t V v w s⟩
theorem splitData_forall {P : ι → ∀ p, Place2 p → Prop} (h : ∀ i, ExpansionTermIndex b (P i)) : ExpansionTermIndex b fun p v => ∀ i, P i p v := fun p hp t V v w s i => h i p hp t V v w s
theorem splitData_hypothesis (b : ℕ) : ExpansionTermIndex b fun p v => IteratedContraction (boundedAlgField b) v.V p := fun _ _ _ _ _ _ s => s
theorem valData_gt (N : ℕ) : setB N fun p _ => N < p := valData_of_large_primes (large_primes_gt N)
theorem splitData_gt (N : ℕ) : ExpansionTermIndex N fun p _ => N < p := splitData_of_large_primes (large_primes_gt N)
theorem valData_ne_three : setB 3 fun p _ => p ≠ 3 := fun _ _ t _ _ _ => t.ne'
theorem valData_coprime (h : 0 < N) : setB N fun p _ => N.Coprime p := valData_of_large_primes (large_primes_coprime h)
theorem splitData_not_dvd (h : 0 < N) : ExpansionTermIndex N fun p _ => ¬ p ∣ N := splitData_of_large_primes (large_primes_not_dvd h)
theorem valData_mem (h : flagWeightsSatisfy b c) : setB b fun _ v => c ∈ v.V := valData_of_large_primes (large_primes_mem_valuation h)
theorem splitData_valuation_eq_one (h : flagWeightsSatisfy b c) (z : c ≠ 0) : ExpansionTermIndex b fun _ v => v.V.valuation c = 1 := splitData_of_large_primes (large_primes_valuation_eq_one h z)
theorem valData_matrix_integral {l m : Type} {E : Matrix l m ℂ} (h : ∀ i j, flagWeightsSatisfy b (E i j)) : setB b fun _ v => hwLe.natSmulCancels.MultiIndex2 v.V.toSubring E :=
  valData_forall fun i => valData_forall fun j => valData_mem (h i j)
theorem splitData_pow_valid_act (g : MonotoneWithAckermannLowerBound F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ExpansionTermIndex (F R) fun p _ => ∀ j, N ^ j ∈ coprimeLevelSet n p :=
  splitData_mono_imp (splitData_of_large_primes (large_primes_valid_act g R n h)) fun _ _ _ k j => ⟨pow_pos h j, fun l t d => k.2 l t (t.dvd_of_dvd_pow d)⟩
theorem UnramifiedAndSplitPrimeBound.ex (fieldInput2 : UnramifiedAndSplitPrimeBound F) (h : ExpansionTermIndex a P) (R : ℕ) (l : a ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ∃ (r : ℕ) (w : Place2 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ P r w :=
  let ⟨r, w, hr, x, y, s⟩ := (fieldInput2 R B).2; ⟨r, w, hr, x, y, splitData_mono h l r hr x w.V w.lt w.lt s⟩
theorem UnramifiedAndSplitPrimeBound.smul_up_eq_self (fieldInput2 : UnramifiedAndSplitPrimeBound F) (R : ℕ) (B : 65536 ≤ R := by omega) :
    setB (F R) fun p v => ∀ σ, BoundedGraphInput v.V 1 σ ∨ (IteratedContraction (boundedAlgField R) v.V p ∧ BoundedGraphInput v.V p σ) → ∀ a ∈ boundedAlgField R, σ a = a := valData_mono_imp (fieldInput2 R B).1 fun _ _ _ k => k.2
theorem UnramifiedAndSplitPrimeBound.expansionTermIndex_bound (fieldInput2 : UnramifiedAndSplitPrimeBound F) (R : ℕ) (B : 65536 ≤ R := by omega) : ExpansionTermIndex (max R (F R)) fun _ v => ∀ c ∈ boundedAlgField R, c ∈ v.V → c ∈ hwLe.natSmulCancels.IsRootOfBoundedPoly v :=
  splitData_mono_imp (splitData_and (splitData_hypothesis R) (valData_to_split (fieldInput2 R B).1)) fun p v hp k c h i =>
    let ⟨z, e⟩ := extendLie.ThetaModelValuation.exists_int_close_of_frobenius_fixed hp v.lt i (k.1 c h i)
    ⟨z, _, k.2.1 _ (sub_mem h (intCast_mem _ z)) e, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), add_sub_cancel]⟩
theorem UnramifiedAndSplitPrimeBound.mem_reduction_domain (fieldInput2 : UnramifiedAndSplitPrimeBound F) (h : flagWeightsSatisfy R c) (B : 65536 ≤ R := by omega) : ExpansionTermIndex (max R (F R)) fun _ v => c ∈ hwLe.natSmulCancels.IsRootOfBoundedPoly v :=
  splitData_mono_imp (splitData_and (fieldInput2.expansionTermIndex_bound R) (valData_to_split (valData_mem h))) fun _ _ _ k => k.1 c (mem_boundedField h) k.2
theorem valData_preserves_relation (al : GoodReductionAndHeckeBounds F S) {D : Datum2} {C : D.ThetaFamilyData} (e : C = S.C D) (s : isBoundedDatum D R) :
    setB (F R) fun _ v => ∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v C y → inSomeLocalChart v C (translateWitt α y) := e ▸ valData_mono_imp (al D D R s s) fun _ _ _ k => k.2.1
end

variable {D D' : Datum2} {T : AuxiliaryBounds} {m : T.termModel} {o : TorsionExponents T D} {C : D.ThetaFamilyData} {M r : ℕ} {y : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {x : T.X} {f : T.R}
theorem small_mono3 {n} {L : LieLattice2 n} (h : Small2 L R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Small2 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem coords_bounded_mono {K α : Type} [Field K] [FiniteCoords K α] {z : α} (h : hasBoundedCoords K R z) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : hasBoundedCoords K R' z := fun j => alg_bound_mono (h j) l
theorem matrix_bounded_mono {σ τ : Type} {α : Matrix σ τ ℚ} (h : ReducedFourVertexData R α) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : ReducedFourVertexData R' α := fun i j => alg_bound_mono (h i j) l
theorem isBoundedDatum_mono2 (h : isBoundedDatum D R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : isBoundedDatum D R' := ⟨h.1.trans l, small_mono3 h.2.1 l, coords_bounded_mono h.2.2 l⟩
theorem logT_mono (h : logT M R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : logT M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem logT_three2 (h : 65536 ≤ R := by omega) : logT 3 R := ⟨three_pos, dvd_rfl, by omega⟩
theorem rowSpans_mono {n} {U : RationalSubspace n} (h : LinearGroup.SpannedByBounded U R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : LinearGroup.SpannedByBounded U R' :=
  h.trans (Submodule.span_mono fun _ ⟨u, z, e, k⟩ => ⟨u, z, e, fun i => (k i).trans (Int.ofNat_le.2 l)⟩)
theorem AdmissibleData3.up (h : AdmissibleData3 D y 𝔱 R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AdmissibleData3 D y 𝔱 R' := ⟨isBoundedDatum_mono2 h.1 l, h.2.1, coords_bounded_mono h.2.2.1 l, rowSpans_mono h.2.2.2 l⟩
theorem upperThreshold.up {ρ : ModPFrobenius.firstRadius D 𝔱} (h : upperThreshold ρ R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : upperThreshold ρ R' :=
  ⟨h.1, rowSpans_mono h.2.1 l, fun i => coords_bounded_mono (h.2.2.1 i) l, matrix_bounded_mono h.2.2.2 l⟩
theorem upperThreshold.exists_model_with_given_periods {ρ : ModPFrobenius.firstRadius D 𝔱} (h : upperThreshold ρ R) (s : isBoundedDatum D R) : AdmissibleData3 D D.y₀ 𝔱 R := ⟨s, h.1.1, s.2.2, h.2.1⟩
theorem SubFamily.up (h : SubFamily m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : SubFamily m R' f := h.imp fun _ k => ⟨permutation_expansion_mono k.1 l, k.2⟩
theorem IsBoundedIntegral.up (h : IsBoundedIntegral m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : IsBoundedIntegral m R' f := h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).up l, k.2.2.2⟩
theorem FrobeniusNorm.up (h : FrobeniusNorm m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : FrobeniusNorm m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, PureShimuraBounds2.K.P.predicate_bound_mono h.2.2.2.2.2 l⟩
theorem HasBoundedModelData.up (h : HasBoundedModelData m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : HasBoundedModelData m R' := ⟨h.1.up l, fun I => (h.2 I).up l⟩
theorem HasBoundedAlgCoords.up (h : HasBoundedAlgCoords m R x) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : HasBoundedAlgCoords m R' x := coords_bounded_mono h l
theorem generators6.up {m' : T.termModel} {γ} (h : generators6 m R m' γ) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : generators6 m R' m' γ := fun j => (h j).up l
theorem BoxOutputIndex.up {T₀ : AuxiliaryBounds} {m₀ : T₀.termModel} {L} (h : BoxOutputIndex m R m₀ L) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : BoxOutputIndex m R' m₀ L := ⟨h.1.trans l, fun a i => (h.2 a i).up l⟩
theorem Support2.up {α} {C : D'.ThetaFamilyData} (h : Support2 R o α C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Support2 R' o α C M m :=
  ⟨⟨isBoundedDatum_mono2 h.sz.1 l, isBoundedDatum_mono2 h.sz.2.1 l, logT_mono h.sz.2.2.1 l, h.sz.2.2.2.1.up l, h.sz.2.2.2.2⟩, h.is,
    fun σ y y' u k => h.positivePowerValues_transport σ y y' u fun z t => k z (boundedField_mono l t)⟩
theorem Z.up (h : Z S R o C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Z S R' o C M m := ⟨h.toSupport2.up l, h.eq⟩
theorem Z.sd (h : Z S R o C M m) : isBoundedDatum D R := h.sz.1
theorem Z.affineLineGrading (h : Z S R o C M m) : logT M R := h.sz.2.2.1
theorem Z.hasBoundedModelData (h : Z S R o C M m) : HasBoundedModelData m R := h.sz.2.2.2.1
theorem Z.inner_frame_apply_eq_matrix_sum (h : Z S R o C M m) : Support2 R o 1 (S.C D) M m := h.eq ▸ h.toSupport2
theorem Z.to_combined_input (h : Z S R o C M m) : 0 < M ∧ 3 ∣ M ∧ Is o 1 C M m ∧ M ≤ R ∧ D.n ≤ R := ⟨h.affineLineGrading.1, h.affineLineGrading.2.1, h.is, h.affineLineGrading.2.2, h.sd.2.1.1⟩
theorem FrobeniusInertiaAndMatrixCongruenceAt.up (h : FrobeniusInertiaAndMatrixCongruenceAt R C y 𝔱) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : FrobeniusInertiaAndMatrixCongruenceAt R' C y 𝔱 := ⟨⟨valData_mono h.1.1 l, splitData_mono h.1.2 l⟩, splitData_mono h.2 l⟩
theorem PrimePowerOrbitLocalSpec.up (h : PrimePowerOrbitLocalSpec R y o m M r) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : PrimePowerOrbitLocalSpec R' y o m M r := splitData_mono h l
theorem HasBoundedAlgCoords.flagWeights_ev (h : HasBoundedAlgCoords m R x) (i : m.κ) : flagWeightsSatisfy R (T.ev x (m.z i)) := h (i, ())
theorem HasBoundedAlgCoords.of_dist_le2 (h : ∀ i, flagWeightsSatisfy R (T.ev x (m.z i))) : HasBoundedAlgCoords m R x := fun j => h j.1
theorem HasBoundedAlgCoords.embed2 (h : HasBoundedAlgCoords m R x) : m.CoordinatesIn AlgNumbers x := fun i => mem_algebraic_numbers (h.flagWeights_ev i)
theorem HasBoundedAlgCoords.hFirstCoord2 (h : HasBoundedAlgCoords m R x) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : m.CoordinatesIn (boundedAlgField b) x := fun i => mem_boundedField (h.flagWeights_ev i) l
theorem HasBoundedAlgCoords.point2 (h : HasBoundedAlgCoords m R x) : Ab R fun _ V => m.CoordinateFamily V x := by
  obtain ⟨c, hc, n⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1
  refine fun p hp t V v => ⟨fun i => large_primes_mem_valuation (h.flagWeights_ev i) p hp t V v, c, hc, ?_⟩
  simp only [termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [large_primes_valuation_eq_one (h.flagWeights_ev i) (n i q) p hp t V v, one_pow]
theorem ExistsThetaCoordModel.slotDegree (hDim10 : ExistsThetaCoordModel F S) (e : C = S.C D) (s : isBoundedDatum D R) (l : logT M R) : ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D) (m : T.termModel), Z S (F R) o C M m :=
  let ⟨T, o, m, z, _⟩ := hDim10 D M R s l; ⟨T, o, m, e ▸ z⟩
theorem SpecialPointGaloisTriviality.at (toPoint2 : SpecialPointGaloisTriviality F S) (e : C = S.C D) (s : isBoundedDatum D R) (l : logT M R) (cm : D.IsSpecialPoint y) (k : hasBoundedCoords ℝ R y) (σ : ℂ ≃+* ℂ)
    (h : ∀ a ∈ boundedAlgField (F R), σ a = a) : σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.GaloisCompatibleData σ y y u) ∧ ∀ u, C.GaloisCompatibleData σ y y u → sameValueAt M (u M) 1 :=
  e ▸ toPoint2 D y M R s l cm k σ h
theorem factorial_mul_den_eq_one {q : ℚ} (h : flagWeightsSatisfy R q) : ((R.factorial : ℚ) * q).den = 1 := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos ((PureShimuraBounds2.K.everyAtom.algebraic_height_properties R _ (rat_cast_complex h)).2.2.2.2.2.2 q rfl).1
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
theorem projHeight_factorial (g : MonotoneWithAckermannLowerBound F) {α d} (s : isBoundedDatum D R) (q : ReducedFourVertexData R α) (h : IsBoundedIsogeny D D d α) : IsBoundedIsogeny D D (F R).factorial α :=
  ⟨Nat.factorial_pos _, h.2.1, h.2.2.imp fun β k => ⟨k.1, k.2.1, k.2.2.1, fun i j => ⟨factorial_mul_den_eq_one (alg_bound_mono (q i j) (g.le_apply_self R)),
    factorial_mul_den_eq_one (g.bounded_inverse_entries q k.2.1 ((Fintype.card_fin _).trans_le s.2.1.1) s.1 j i)⟩⟩⟩

end PureShimuraBounds2.M
