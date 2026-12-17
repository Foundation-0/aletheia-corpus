/- Reading edition
Develops the subring ℤ + pV of a valuation ring, entrywise integrality of matrices and
vectors, rational height matrices with inverse and product laws, and congruence of
rational matrices modulo levels.
-/

import P.PureShimura.H.HeckeFrobeniusReductionSpecifications
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)

section
variable {P Q : ∀ p, Place2 p → Prop} {p : ℕ} {v : Place2 p} {a x : ℂ}
theorem splitData_mono_imp (h : FunctionalTranscendence P) (k : ∀ p v, p.Prime → P p v → Q p v) : FunctionalTranscendence Q :=
  let ⟨K, f, N, a, b⟩ := h; ⟨K, f, N, a, fun p c d V l l' s => k p _ c (b p c d V l l' s)⟩
theorem splitData_and (h : FunctionalTranscendence P) (k : FunctionalTranscendence Q) : FunctionalTranscendence fun p v => P p v ∧ Q p v :=
  let ⟨K, _, M, a, b⟩ := h; let ⟨K', _, N, c, d⟩ := k
  ⟨K ⊔ K', inferInstance, M * N, Nat.mul_pos a c, fun p i j V l l' s =>
    ⟨b p i (mt (·.mul_right N) j) V l l' fun x m => s x (le_sup_left (a := K) m),
      d p i (mt (·.mul_left M) j) V l l' fun x m => s x (le_sup_right (b := K') m)⟩⟩
theorem valData_to_split_alias (h : HasBoundedProjectiveCoords P) : FunctionalTranscendence P := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p c d V l l' _ => a.2 p c d V l l'⟩⟩
theorem splitData_gt (N : ℕ) : FunctionalTranscendence fun p _ => N < p :=
  valData_to_split_alias ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem splitData_hypothesis (K : TriBits) (f : FiniteDimensional ℚ K) : FunctionalTranscendence fun p v => IteratedContraction K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem splitData_forall {ι : Type} [Finite ι] {P : ι → ∀ p, Place2 p → Prop} (h : ∀ i, FunctionalTranscendence (P i)) : FunctionalTranscendence fun p v => ∀ i, P i p v := by
  have k : ∀ s : Finset ι, FunctionalTranscendence fun p v => ∀ i ∈ s, P i p v := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact splitData_mono_imp (splitData_gt 0) fun _ _ _ _ _ m => absurd m (Finset.notMem_empty _)
    | cons i s _ e => exact splitData_mono_imp (splitData_and (h i) e) fun _ _ _ a => (Finset.forall_mem_cons _ _).2 a
  have := Fintype.ofFinite ι
  exact splitData_mono_imp (k .univ) fun _ _ _ a i => a i (Finset.mem_univ i)
theorem valuation_aeval_le_one (h : x ∈ v.V) : v.V.valuation x ≤ 1 := (v.V.valuation_le_one_iff x).2 h
theorem mem_of_valuation_le_one2 (h : v.V.valuation x ≤ 1) : x ∈ v.V := (v.V.valuation_le_one_iff x).1 h
theorem scaleChain (h : x ∈ v.V) (k : v.V.valuation a < 1) : v.V.valuation (a * x) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' (valuation_aeval_le_one h)).trans_lt k
theorem dvd_of_valuation_lt_one (hp : p.Prime) {k : ℤ} (h : v.V.valuation k < 1) : (p : ℤ) ∣ k := by_contra fun n => by
  obtain ⟨s, t, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 n
  have := v.V.valuation.map_add_lt (scaleChain (intCast_mem _ s) v.lt) (scaleChain (intCast_mem _ t) h)
  rw [show (p : ℂ) * s + k * t = 1 by exact_mod_cast (by linear_combination e : (p : ℤ) * s + k * t = 1), map_one] at this
  exact lt_irrefl _ this
theorem valuation_int_eq_one_of_not_dvd3 (hp : p.Prime) {k : ℤ} (h : ¬ (p : ℤ) ∣ k) : v.V.valuation k = 1 :=
  (valuation_aeval_le_one (intCast_mem _ k)).eq_of_not_lt (mt (dvd_of_valuation_lt_one hp) h)
theorem eventually_mem_of_algebraic (h : IsAlgebraic ℚ a) : FunctionalTranscendence fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine valData_to_split_alias ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := valuation_aeval_le_one (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, valuation_int_eq_one_of_not_dvd3 a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact mem_of_valuation_le_one2 this
theorem eventually_valuation_eq_one_of_algebraic (h : IsAlgebraic ℚ a) (n : a ≠ 0) : FunctionalTranscendence fun _ v => v.V.valuation a = 1 :=
  splitData_mono_imp (splitData_and (eventually_mem_of_algebraic h) (eventually_mem_of_algebraic h.inv)) fun _ v _ k => (valuation_aeval_le_one k.1).eq_of_not_lt fun l => by
    have := scaleChain k.2 l
    rw [mul_inv_cancel₀ n, map_one] at this
    exact lt_irrefl _ this

def IsRootOfBoundedPoly (v : Place2 p) : Subring ℂ where
  carrier := {x | ∃ k : ℤ, ∃ y ∈ v.V, x = k + p * y}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k + k', y + y', add_mem m m', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨k, y, m, rfl⟩
    exact ⟨-k, -y, neg_mem m, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k * k', k * y' + y * (k' + p * y'), add_mem (mul_mem (intCast_mem _ k) m')
      (mul_mem m (add_mem (intCast_mem _ k') (mul_mem (natCast_mem _ p) m'))), by push_cast; ring⟩
theorem lift_ring_le_valuation_subring : IsRootOfBoundedPoly v ≤ v.V.toSubring := by
  rintro _ ⟨k, y, m, rfl⟩
  exact add_mem (intCast_mem v.V k) (mul_mem (natCast_mem v.V p) m)
theorem exists_p_mul_of_valuation_lt_one (hp : p.Prime) (h : x ∈ IsRootOfBoundedPoly v) (l : v.V.valuation x < 1) : ∃ y ∈ v.V, x = p * y := by
  obtain ⟨k, y, m, rfl⟩ := h
  obtain ⟨j, rfl⟩ := dvd_of_valuation_lt_one (v := v) (k := k) hp (by simpa using v.V.valuation.map_sub_lt l (scaleChain m v.lt))
  exact ⟨j + y, add_mem (intCast_mem _ j) m, by push_cast; ring⟩
theorem inv_mem_of_valuation_eq_one4 (hp : p.Prime) (h : x ∈ IsRootOfBoundedPoly v) (l : v.V.valuation x = 1) : x⁻¹ ∈ IsRootOfBoundedPoly v := by
  have n : x ≠ 0 := fun e => by simp [e] at l
  obtain ⟨k, y, m, e⟩ := h
  obtain ⟨s, t, b⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (show ¬ _ ∣ k by
    rintro ⟨j, rfl⟩
    refine (scaleChain (add_mem (intCast_mem _ j) m) v.lt).ne (Eq.trans (congrArg _ ?_) l)
    rw [e]; push_cast; ring)
  have b' : (s : ℂ) * p + t * k = 1 := by exact_mod_cast b
  refine ⟨t, x⁻¹ * (s - t * y), mul_mem (mem_of_valuation_le_one2 (by simp [l])) (sub_mem (intCast_mem _ s) (mul_mem (intCast_mem _ t) m)), ?_⟩
  field_simp
  linear_combination -b' - t * e
theorem residue_eq_zero_iff10 (a : v.V) : IsLocalRing.residue v.V a = 0 ↔ v.V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (v.V.valuation_lt_one_iff a)
theorem tailWittPolynomial (hp : p.Prime) : CharP (IsLocalRing.ResidueField v.V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue v.V) p).symm.trans ((residue_eq_zero_iff10 _).2 v.lt))
open Polynomial in
theorem sector_and_auxiliary_inputs (n : ℕ) : ∀ f : ℤ[X], f.natDegree = n → f ≠ 0 → aeval a f = 0 → ∃ g : ℤ[X], aeval a g = 0 ∧ aeval a g.derivative ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f d hAtZero3 z
  by_cases e : aeval a f.derivative = 0
  · have k : f.natDegree ≠ 0 := fun k => by
      rw [eq_C_of_natDegree_eq_zero k] at z hAtZero3
      exact hAtZero3 (by simpa using z)
    exact ih _ (d ▸ natDegree_derivative_lt k) _ rfl (mt derivative_eq_zero.1 k) e
  · exact ⟨f, z, e⟩
open Polynomial IntermediateField in
theorem mem_reduction_domain (h : IsAlgebraic ℚ a) : FunctionalTranscendence fun _ v => a ∈ IsRootOfBoundedPoly v := by
  obtain ⟨f, hAtZero3, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  obtain ⟨g, z, n⟩ := sector_and_auxiliary_inputs _ f rfl hAtZero3 z
  have al : IsAlgebraic ℚ (aeval a g.derivative) := mem_algebraicClosure_iff.1 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem (mem_algebraicClosure_iff.2 h) i) _)
  refine splitData_mono_imp (splitData_and (splitData_hypothesis ℚ⟮a⟯ (adjoin.finiteDimensional h.isIntegral)) (splitData_and (eventually_mem_of_algebraic h) (eventually_valuation_eq_one_of_algebraic al n))) fun p v hp ⟨s, m, u⟩ => ?_
  have := Fact.mk hp
  have := tailWittPolynomial (v := v) hp
  obtain ⟨k, e⟩ := (bot_le (a := (ZMod.castHom (dvd_refl p) _).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p
    (x := IsLocalRing.residue v.V ⟨a, m⟩)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff10]; exact s a (mem_adjoin_simple_self ℚ a) m))
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [map_intCast, ← map_intCast (IsLocalRing.residue v.V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff10] at e
  obtain ⟨κ, b⟩ := (g.map (algebraMap ℤ v.V)).binomExpansion ⟨a, m⟩ (k - ⟨a, m⟩)
  have b' := congrArg (v.V.subtype.toIntAlgHom) b
  simp only [derivative_map, eval_map_algebraMap, add_sub_cancel, map_add, map_mul, map_pow, ← aeval_algHom_apply, map_intCast, map_sub] at b'
  change _ = aeval a g + aeval a (derivative g) * (k - a) + κ * (k - a) ^ 2 at b'
  change v.V.valuation (k - a) < 1 at e
  rw [z, show aeval (k : ℂ) g = (eval k g : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval k g] at b'
  have w : v.V.valuation (aeval a (derivative g) + (k - a) * κ) = 1 :=
    (v.V.valuation.map_add_eq_of_lt_left (u ▸ scaleChain κ.2 e)).trans u
  obtain ⟨j, c⟩ := dvd_of_valuation_lt_one (v := v) (k := eval k g) hp (by
    refine Eq.trans_lt (congrArg _ ?_) (scaleChain (mem_of_valuation_le_one2 w.le) e)
    rw [b']; ring)
  have n' : aeval a (derivative g) + (k - a) * κ ≠ 0 := fun e => by simp [e] at w
  refine ⟨k, -(j * (aeval a (derivative g) + (k - a) * κ)⁻¹), neg_mem (mul_mem (intCast_mem _ j) (mem_of_valuation_le_one2 (by simp [w]))), ?_⟩
  rw [c] at b'
  push_cast at b'
  field_simp
  linear_combination b'
end

section
variable {A : Type} [CommRing A] {S : Subring A} {l m o : Type} {n : ℕ}
def MultiIndex2 (S : Subring A) (M : Matrix l m A) : Prop := ∀ i j, M i j ∈ S
def relationArity (S : Subring A) (x : l → A) : Prop := ∀ i, x i ∈ S
variable {M M' : Matrix l m A} {x : m → A}
theorem MultiIndex2.add (h : MultiIndex2 S M) (k : MultiIndex2 S M') : MultiIndex2 S (M + M') := fun i j => add_mem (h i j) (k i j)
theorem MultiIndex2.sub2 (h : MultiIndex2 S M) (k : MultiIndex2 S M') : MultiIndex2 S (M - M') := fun i j => sub_mem (h i j) (k i j)
theorem MultiIndex2.smul (h : MultiIndex2 S M) {t : A} (k : t ∈ S) : MultiIndex2 S (t • M) := fun i j => mul_mem k (h i j)
theorem MultiIndex2.le {S' : Subring A} (h : MultiIndex2 S M) (k : S ≤ S') : MultiIndex2 S' M := fun i j => k (h i j)
theorem MultiIndex2.ad {L : LieLattice2 n} {x : Fin n → A} (h : relationArity S x) : MultiIndex2 S (ad L A x) := fun i j => by
  rw [PureShimura2.ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
variable [Fintype m]
theorem MultiIndex2.mul {N : Matrix m o A} (h : MultiIndex2 S M) (k : MultiIndex2 S N) : MultiIndex2 S (M * N) := fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem MultiIndex2.mul_vec_eq_of_cm_fixed_torsion (h : MultiIndex2 S M) (k : relationArity S x) : relationArity S (M *ᵥ x) := fun i => sum_mem fun a _ => mul_mem (h i a) (k a)
variable [DecidableEq m] {M : Matrix m m A}
omit [Fintype m] in
theorem MultiIndex2.one2 : MultiIndex2 S (1 : Matrix m m A) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem MultiIndex2.det (h : MultiIndex2 S M) : M.det ∈ S := by
  rw [det_apply']; exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
theorem MultiIndex2.relationArity_of_mulVec (h : MultiIndex2 S M) {t : A} (k : t ∈ S) (e : t * M.det = 1) (b : relationArity S (M *ᵥ x)) : relationArity S x := fun i => by
  have : x = t • cramer M (M *ᵥ x) := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_smul, e, one_mulVec, one_smul]
  rw [this]
  refine mul_mem k (MultiIndex2.det fun a c => ?_)
  rw [updateCol_apply]; split_ifs; exacts [b a, h a c]
end

theorem exists_linear_reconstruction {ι Y : Type} [Fintype ι] (μ : Y → ι → ℚ) : ∃ (J : Type) (_ : Fintype J) (a : J → Y) (Λ : Matrix J ι ℚ),
    ∀ y, μ y = ∑ j, (Λ *ᵥ μ y) j • μ (a j) := by
  classical
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ (Set.range μ)
  have := i.finite
  have := Fintype.ofFinite b
  choose a ha using fun j : b => s j.2
  obtain ⟨g, k⟩ := (Fintype.linearCombination ℚ (Subtype.val : b → _)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c e => funext (Fintype.linearIndependent_iff.1 i c e))
  refine ⟨b, inferInstance, a, LinearMap.toMatrix' g, fun y => ?_⟩
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := (Subtype.val : b → _)) (x := μ y)).1 (by
    rw [Subtype.range_val, e]; exact Submodule.subset_span ⟨y, rfl⟩)
  rw [LinearMap.toMatrix'_mulVec, show g (μ y) = c from h ▸ LinearMap.congr_fun k c]
  simp only [ha, h]
theorem det_bilinear_expansion {n : ℕ} (T q Y r : SquareMatrix n ℂ) : ∃ c : (Fin n → Fin n × Fin n) → ℂ, ∀ B : SquareMatrix n ℂ,
    (T * B * q + Y * B * r).det = ∑ f, c f * ∏ i, B (f i).1 (f i).2 := by
  refine ⟨fun f => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i, (T (σ i) (f i).1 * q (f i).2 i + Y (σ i) (f i).1 * r (f i).2 i), fun B => ?_⟩
  have e : ∀ a b, (T * B * q + Y * B * r) a b = ∑ t : Fin n × Fin n, (T a t.1 * q t.2 b + Y a t.1 * r t.2 b) * B t.1 t.2 := fun a b => by
    simp only [Matrix.add_apply, mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [det_apply', e]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm
theorem count2 {F J : Type} [Field F] [Fintype J] (S : Finset F) {k d : ℕ} (Q : J → MvPolynomial (Fin k) F) (h : ∀ j, Q j ≠ 0)
    (b : ∀ j, (Q j).totalDegree ≤ d) (c : Fintype.card J * d < S.card) : ∃ Z : Finset (Option J × (Fin k → F)), Z.card < 2 * S.card ^ k ∧
      ∀ u, (∀ i, u i ∈ S) → (none, u) ∈ Z ∧ ∀ j, MvPolynomial.eval u (Q j) = 0 → (some j, u) ∈ Z := by
  classical
  have s0 : 0 < S.card := (Nat.zero_le _).trans_lt c
  let N := fun j => (Fintype.piFinset fun _ : Fin k => S).filter fun f => MvPolynomial.eval f (Q j) = 0
  have e : ∀ j, (N j).card * S.card ≤ d * S.card ^ k := fun j => by
    have := MvPolynomial.schwartz_zippel_totalDegree (h j) S
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ (b j))
  refine ⟨(Fintype.piFinset fun _ => S).image (none, ·) ∪ Finset.univ.biUnion fun j => (N j).image (some j, ·), ?_, fun u m =>
    ⟨by simp [m], fun j z => by simp [N, m, z]⟩⟩
  refine ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))).trans_lt ?_
  rw [Fintype.card_piFinset_const, two_mul, add_lt_add_iff_left]
  refine lt_of_mul_lt_mul_right (a := S.card) ?_ s0.le
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => e j).trans_lt ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm (_ ^ k)]
  exact mul_lt_mul_of_pos_right c (by positivity)

section
variable {D : Datum2} {p d d' M n : ℕ} {α β : SquareMatrix D.n ℚ} {v : Place2 p}
theorem intMatrixToRat_mul (A B : SquareMatrix n ℤ) : queryKey (A * B) = queryKey A * queryKey B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem castMatrix_one3 : queryKey (1 : SquareMatrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem intMatrixToRat_injective : Function.Injective (queryKey : SquareMatrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem rat_cast_int_matrix_mulVec (α β : SquareMatrix n ℚ) : ratMatrixToComplex (α * β) = ratMatrixToComplex α * ratMatrixToComplex β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem rat_cast_single_one : ratMatrixToComplex (1 : SquareMatrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem rational_action_mul (α β : SquareMatrix D.n ℚ) (y) : translateWitt (α * β) y = translateWitt α (translateWitt β y) := (congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec ..).symm
theorem rational_action_one (y) : translateWitt (1 : SquareMatrix D.n ℚ) y = y := (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)
theorem hom_mul (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨L.harm.mul h.1 h'.1, fun y a => Set.mem_of_eq_of_mem (rational_action_mul α β y) (h.2 _ (h'.2 y a))⟩
theorem hom_one : D.Hom D 1 := ⟨fun x => by simp, fun y a => Set.mem_of_eq_of_mem (rational_action_one y) a⟩
theorem mem_all_valuation_iff_integral {α : SquareMatrix n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, queryKey A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem absoluteHeight_iff : IsBoundedIsogeny D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, queryKey A = (d : ℚ) • α) ∧
    ∃ A, queryKey A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨mem_all_valuation_iff_integral.2 h4 i j, mem_all_valuation_iff_integral.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, mem_all_valuation_iff_integral.1 fun i j => (h4 i j).1, mem_all_valuation_iff_integral.1 fun i j => (h4 j i).2⟩
theorem admissible_mul_inv (h : IsBoundedIsogeny D D d α) : α * α⁻¹ = 1 := (absoluteHeight_iff.1 h).2.1
theorem admissible_inv_mul (h : IsBoundedIsogeny D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (admissible_mul_inv h)
theorem inv_inv_of_height (h : IsBoundedIsogeny D D d α) : α⁻¹⁻¹ = α := inv_eq_right_inv (admissible_inv_mul h)
theorem admissible_inv (h : IsBoundedIsogeny D D d α) : IsBoundedIsogeny D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := absoluteHeight_iff.1 h
  exact ⟨h0, h3, _, h2, h1, admissible_inv_mul h, fun i j => ⟨mem_all_valuation_iff_integral.2 h5 i j, mem_all_valuation_iff_integral.2 h4 j i⟩⟩
theorem isogeny_trans (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' β) : IsBoundedIsogeny D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := absoluteHeight_iff.1 h
  obtain ⟨hRegular, g1, g2, hComp, ⟨A', hCompA⟩, B', hSizeBound⟩ := absoluteHeight_iff.1 h'
  rw [absoluteHeight_iff, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 hRegular, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], hom_mul h2 g2, hom_mul hComp h3,
    ⟨A * A', by rw [intMatrixToRat_mul, h4, hCompA, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [intMatrixToRat_mul, h5, hSizeBound, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem admissible_one2 (h : 0 < d) : IsBoundedIsogeny D D d 1 := ⟨h, hom_one, 1, hom_one, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem ratMatrix_mul_inv_of_isogeny (h : IsBoundedIsogeny D D d α) : ratMatrixToComplex α * ratMatrixToComplex α⁻¹ = 1 := by rw [← rat_cast_int_matrix_mulVec, admissible_mul_inv h, rat_cast_single_one]
theorem inv_mul_cancel_of_height (h : IsBoundedIsogeny D D d α) : ratMatrixToComplex α⁻¹ * ratMatrixToComplex α = 1 := by rw [← rat_cast_int_matrix_mulVec, admissible_inv_mul h, rat_cast_single_one]
theorem translateWitt_eq_arithmeticAction (γ : IntGL D.n) (y : Vec2 D.n ℝ) : translateWitt (queryKey γ.1) y = act2 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem ad_map_ringHom {L : LieLattice2 n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec2 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
theorem isAut_of (h : IsBoundedIsogeny D D d α) {A B : SquareMatrix D.n ℤ} (e : queryKey A = α) (e' : queryKey B = α⁻¹) : ∃ γ, IsAut2 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 h
  have i : A * B = 1 := intMatrixToRat_injective (by rw [intMatrixToRat_mul, e, e', h1, castMatrix_one3])
  let γ : IntGL D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, act2 γ y = translateWitt α y := fun y => e ▸ (translateWitt_eq_arithmeticAction γ y).symm
  have z : ∀ x, queryKey (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) := ad_map_ringHom (Int.castRingHom ℚ)
  refine ⟨γ, ⟨fun x => intMatrixToRat_injective ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((rational_action_mul _ _ y).symm.trans (by rw [h1, rational_action_one]))⟩⟩, rfl⟩
  rw [intMatrixToRat_mul, intMatrixToRat_mul, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem homogeneous_rep_of_height (h : IsBoundedIsogeny D D d α) : L.harm D.L (ratMatrixToComplex α) := fun x => by
  have e : ∀ i, ratMatrixToComplex α * adLinear D.L ℂ (Pi.single i 1) = adLinear D.L ℂ (ratMatrixToComplex α *ᵥ Pi.single i 1) * ratMatrixToComplex α := fun i => by
    have := congrArg ratMatrixToComplex (h.2.1.1 (Pi.single i 1))
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (ad_map_ringHom (Rat.castHom ℂ) _).symm)).trans
      (this.trans (congrArg (· * ratMatrixToComplex α) ((ad_map_ringHom (Rat.castHom ℂ) _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    · simp
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem complexify_action_mulVec (α : SquareMatrix D.n ℚ) (y) : permutationTags (translateWitt α y) = ratMatrixToComplex α *ᵥ permutationTags y :=
  (complexify_mulVec2 _ y).trans (congrArg (· *ᵥ permutationTags y) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
theorem entries_mem_lift_of_coprime (hp : p.Prime) (c : d.Coprime p) (h : IsBoundedIsogeny D D d α) : MultiIndex2 (IsRootOfBoundedPoly v) (ratMatrixToComplex α) := fun i j => by
  obtain ⟨d0, -, -, -, ⟨A, e⟩, -⟩ := absoluteHeight_iff.1 h
  have k := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  have := mul_mem (inv_mem_of_valuation_eq_one4 hp (intCast_mem (IsRootOfBoundedPoly v) (d : ℤ)) (valuation_int_eq_one_of_not_dvd3 hp (mt Int.natCast_dvd_natCast.1
    (hp.coprime_iff_not_dvd.1 c.symm)))) (intCast_mem _ (A i j))
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at k
  rwa [k, Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d0.ne')] at this
theorem integral_of_monic_relation (hp : p.Prime) {α : SquareMatrix n ℚ} (h : MultiIndex2 v.V.toSubring (ratMatrixToComplex α)) (k : ℕ) : (∃ A, queryKey A = (p ^ k : ℚ) • α) → ∃ A, queryKey A = α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨A, e⟩
    have : ∀ i j, (p : ℤ) ∣ A i j := fun i j => dvd_of_valuation_lt_one (v := v) hp (by
      refine Eq.trans_lt (congrArg _ ?_) (scaleChain (mul_mem (pow_mem (natCast_mem _ p) k) (h i j)) v.lt)
      simpa [pow_succ', mul_assoc] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))
    choose B b using this
    refine ih ⟨of B, Matrix.ext fun i j => mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_⟩
    simpa [pow_succ', mul_assoc, b] using congrFun₂ e i j
theorem sameValueAt_of_eqv (c : M.Coprime p) {A B : SquareMatrix n ℤ} (h : Eqv p M (queryKey A) (queryKey B)) : sameValueAt M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := h
  refine (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  have := congrFun₂ e i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at this ⊢
  exact_mod_cast this
theorem eqv_symm {α β : SquareMatrix n ℚ} (h : Eqv p M α β) : Eqv p M β α :=
  let ⟨k, A, e⟩ := h; ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (map_neg (Int.castRingHom ℚ).mapMatrix A).symm⟩
theorem castMatrix_zsmul (k : ℤ) (A : SquareMatrix n ℤ) : queryKey (k • A) = (k : ℚ) • queryKey A := Matrix.ext fun i j => Int.cast_mul k (A i j)
theorem eqv_trans {α β γ : SquareMatrix n ℚ} (h : Eqv p M α β) (h' : Eqv p M β γ) : Eqv p M α γ :=
  let ⟨k, A, e⟩ := h; let ⟨k', A', e'⟩ := h'
  ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A', by
    rw [show queryKey (_ + _) = queryKey _ + queryKey _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, castMatrix_zsmul, castMatrix_zsmul]
    push_cast
    linear_combination (norm := module) (p : ℚ) ^ k' • e + (p : ℚ) ^ k • e'⟩
theorem eqv_mul_left {α β γ : SquareMatrix n ℚ} {j : ℕ} (g : ∃ A, queryKey A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (γ * α) (γ * β) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨j + k, B * A, by rw [intMatrixToRat_mul, b, ← mul_smul_comm, ← e, smul_mul_smul_comm, mul_sub, pow_add, Nat.cast_pow]⟩
theorem eqv_mul_right {α β γ : SquareMatrix n ℚ} {j : ℕ} (g : ∃ A, queryKey A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (α * γ) (β * γ) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨k + j, A * B, by rw [intMatrixToRat_mul, b, ← smul_mul_assoc, ← e, smul_mul_smul_comm, sub_mul, pow_add, Nat.cast_pow]⟩
theorem eqv_of_dvd {α β : SquareMatrix n ℚ} {N : ℕ} (d : N ∣ M) (h : Eqv p M α β) : Eqv p N α β :=
  let ⟨k, A, e⟩ := h; let ⟨c, b⟩ := d
  ⟨k, (c : ℤ) • A, by rw [e, castMatrix_zsmul, smul_smul, b]; push_cast; rfl⟩
theorem exists_mem_principalCongruence_eq_mul (hp : p.Prime) (c : M.Coprime p) {j j' : ℕ} (h : IsBoundedIsogeny D D (p ^ j) α) (h' : IsBoundedIsogeny D D (p ^ j') β) (e : Eqv p M α β)
    (m : MultiIndex2 v.V.toSubring (ratMatrixToComplex (α⁻¹ * β))) (m' : MultiIndex2 v.V.toSubring (ratMatrixToComplex (β⁻¹ * α))) : ∃ γ ∈ D.level2 M, β = α * queryKey γ.1 := by
  have k := isogeny_trans (admissible_inv h) h'
  obtain ⟨-, -, -, -, a, b⟩ := absoluteHeight_iff.1 k
  rw [← pow_add, Nat.cast_pow] at a b
  obtain ⟨A, a⟩ := integral_of_monic_relation hp m _ a
  obtain ⟨B, b⟩ := integral_of_monic_relation hp (by rwa [Matrix.mul_inv_rev, inv_inv_of_height h]) _ b
  obtain ⟨γ, g, rfl⟩ := isAut_of k a b
  refine ⟨γ, Subgroup.subset_closure ⟨g, sameValueAt_of_eqv c ?_⟩, by rw [a, ← mul_assoc, admissible_mul_inv h, one_mul]⟩
  rw [a, castMatrix_one3, ← admissible_inv_mul h]
  exact eqv_mul_left (absoluteHeight_iff.1 h).2.2.2.2.2 (eqv_symm e)
theorem exists_int_matrix_eq_prime_smul (hp : p.Prime) {j : ℕ} (h : IsBoundedIsogeny D D (p ^ j) α) (k : MultiIndex2 v.V.toSubring ((p : ℂ) • ratMatrixToComplex α)) : ∃ A, queryKey A = (p : ℚ) • α :=
  let ⟨A, e⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  integral_of_monic_relation hp (fun i j => by simpa using k i j) j ⟨(p : ℤ) • A, by rw [castMatrix_zsmul, e, smul_comm]; push_cast; rfl⟩
theorem eventually_entries_mem_lift_of_algebraic {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : MultiIndex2 AlgNumbers.toSubalgebra.toSubring A) : FunctionalTranscendence fun _ v => MultiIndex2 (IsRootOfBoundedPoly v) A :=
  splitData_forall fun i => splitData_forall fun j => mem_reduction_domain (mem_algebraicClosure_iff.1 (h i j))
theorem rat_matrix_entries_algebraic {l m : Type} (A : Matrix l m ℚ) : MultiIndex2 AlgNumbers.toSubalgebra.toSubring (A.map Rat.cast) := fun _ _ => SubfieldClass.ratCast_mem AlgNumbers _
end

end PureShimura2.hwLe.natSmulCancels
