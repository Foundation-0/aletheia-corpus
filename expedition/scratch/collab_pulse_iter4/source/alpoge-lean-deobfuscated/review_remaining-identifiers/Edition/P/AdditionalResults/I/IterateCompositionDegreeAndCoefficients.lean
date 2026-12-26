/- Reading edition
Controls total degrees and coefficient fields of composed polynomial maps and their affine
denominators, characterizing definedness of iterate chains by a product polynomial and
bounding its degree exponentially.
-/

import P.AdditionalResults.A.AdelicHeightDistanceFramework
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra Qbar Ω] {E : IntermediateField ℚ Qbar}
def coeffSubring4 (E : IntermediateField ℚ Qbar) (ι : Type) : Subring (MvPolynomial ι Qbar) where
  carrier := {A | Corresponds E A}
  zero_mem' := fun _ => zero_mem E
  one_mem' := fun m => by classical rw [coeff_one]; split_ifs; exacts [one_mem E, zero_mem E]
  add_mem' := fun h k m => add_mem (h m) (k m)
  neg_mem' := fun h m => neg_mem (h m)
  mul_mem' := fun h k m => by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)
theorem C_mem_coeff_subring {c : Qbar} (h : c ∈ E) : C c ∈ coeffSubring4 E ι := fun m => by
  classical rw [coeff_C]; split_ifs; exacts [h, zero_mem E]
theorem X_mem_coeffSubring3 (i : ι) : X i ∈ coeffSubring4 E ι := fun m => by
  classical rw [X, coeff_monomial]; split_ifs; exacts [one_mem E, zero_mem E]
theorem corresponds_bind {u : ι → MvPolynomial κ Qbar} {q : MvPolynomial ι Qbar} (h : Corresponds E q) (k : ∀ i, Corresponds E (u i)) :
    Corresponds E (bind₁ u q) := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact sum_mem (S := coeffSubring4 E κ) fun m _ => mul_mem (C_mem_coeff_subring (h m)) (prod_mem fun i _ => pow_mem (k i) _)
theorem eval_mem_of_coeffs {q : MvPolynomial ι Qbar} (h : Corresponds E q) {a : ι → Qbar} (k : ∀ i, a i ∈ E) : eval a q ∈ E := by
  rw [eval_eq]; exact sum_mem fun m _ => mul_mem (h m) (prod_mem fun i _ => pow_mem (k i) _)
theorem totalDegree_monomial_bind_le {u : ι → MvPolynomial κ Qbar} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (c : Qbar) (m : ι →₀ ℕ) :
    (C c * ∏ i ∈ m.support, u i ^ m i).totalDegree ≤ (∑ i ∈ m.support, m i) * δ := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i)))
theorem totalDegree_bind_le3 {u : ι → MvPolynomial κ Qbar} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (q : MvPolynomial ι Qbar) :
    (bind₁ u q).totalDegree ≤ q.totalDegree * δ := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_bind_le h _ m).trans (Nat.mul_le_mul_right _ (le_totalDegree hm))
theorem exists_homogenized_substitution (u : ι → MvPolynomial κ Qbar) (w : MvPolynomial κ Qbar) (q : MvPolynomial ι Qbar) {t δ : ℕ}
    (hq : q.totalDegree ≤ t) (hu : ∀ i, (u i).totalDegree ≤ δ) (hw : w.totalDegree ≤ δ) : ∃ p : MvPolynomial κ Qbar,
    p.totalDegree ≤ t * δ ∧ (∀ E, Corresponds E q → (∀ i, Corresponds E (u i)) → Corresponds E w → Corresponds E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω]
      (y : κ → Ω), aeval y w ≠ 0 → aeval y p = aeval y w ^ t * aeval (fun i => aeval y (u i) / aeval y w) q := by
  have h : ∀ m ∈ q.support, ∑ i ∈ m.support, m i ≤ t := fun m hm => (le_totalDegree hm).trans hq
  refine ⟨∑ m ∈ q.support, C (q.coeff m) * (∏ i ∈ m.support, u i ^ m i) * w ^ (t - ∑ i ∈ m.support, m i),
    totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ((add_le_add (totalDegree_monomial_bind_le hu _ m)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hw))).trans_eq ?_), fun E a b c => sum_mem (S := coeffSubring4 E κ)
      fun m _ => mul_mem (mul_mem (C_mem_coeff_subring (a m)) (prod_mem fun i _ => pow_mem (b i) _)) (pow_mem c _), fun Ω _ _ y hy => ?_⟩
  · rw [← add_mul, Nat.add_sub_cancel' (h m hm)]
  · rw [aeval_def (p := q), eval₂_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h m hm)
    simp only [map_mul, map_prod, map_pow, aeval_C, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
def affineComponent (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (i : Fin (N + 1)) : hMulBound6 N := bind₁ (consOne X) (Φ.F i)
theorem aeval_affineComponent (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (i) (a : Fin N → Ω) : aeval a (affineComponent Φ i) = Φ.map_mem2 (consOne a) i := by
  rw [affineComponent, aeval_bind₁, show (fun i => aeval a (consOne (X : Fin N → hMulBound6 N) i)) = consOne a from
    funext fun i => by cases i using Fin.cases <;> simp [consOne]]
  rfl
theorem totalDegree_affineChart_le (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (i) : (affineComponent Φ i).totalDegree ≤ Φ.d :=
  (totalDegree_bind_le3 (δ := 1) (fun i => by cases i using Fin.cases <;> simp [consOne]) _).trans (by simpa using (Φ.hom i).totalDegree_le)
theorem affineChart_coeffs_mem {Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N} (h : ∀ i, Corresponds E (Φ.F i)) (i) : Corresponds E (affineComponent Φ i) := corresponds_bind (h i) fun i => by
  cases i using Fin.cases
  exacts [one_mem (coeffSubring4 E _), X_mem_coeffSubring3 _]
theorem exists_pullback_clearing_denominator (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (q : hMulBound6 N) {t : ℕ} (hq : q.totalDegree ≤ t) : ∃ p : hMulBound6 N, p.totalDegree ≤ t * Φ.d ∧
    (∀ E, Corresponds E q → (∀ i, Corresponds E (Φ.F i)) → Corresponds E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (y : Fin N → Ω), den Φ y ≠ 0 →
      aeval y p = den Φ y ^ t * aeval (act2 Φ y) q := by
  obtain ⟨p, a, b, c⟩ := exists_homogenized_substitution (fun l => affineComponent Φ l.succ) (affineComponent Φ 0) q hq (fun _ => totalDegree_affineChart_le _ _) (totalDegree_affineChart_le _ _)
  simp only [aeval_affineComponent] at c
  exact ⟨p, a, fun E h k => b E h (fun _ => affineChart_coeffs_mem k _) (affineChart_coeffs_mem k _), c⟩
theorem totalDegree_rename_mul_le {d : ℕ} {A B : hMulBound6 N} (a : A.totalDegree ≤ d) (b : B.totalDegree ≤ d) (e e' : Fin N → ι) :
    (rename e A * rename e' B).totalDegree ≤ 2 * d :=
  (totalDegree_mul _ _).trans (by have := totalDegree_rename_le e A; have := totalDegree_rename_le e' B; omega)
theorem exists_pair_pullback_poly {Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N} (h : Φ'.d = Φ.d) (q : BinaryPolynomial2 N) : ∃ p : BinaryPolynomial2 N, p.totalDegree ≤ q.totalDegree * (2 * Φ.d) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (x y : Fin N → Ω), den Φ x ≠ 0 → den Φ' y ≠ 0 →
      (aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (act2 Φ x) (act2 Φ' y)) q = 0) := by
  have d := fun i j => totalDegree_rename_mul_le (totalDegree_affineChart_le Φ i) ((totalDegree_affineChart_le Φ' j).trans h.le) Sum.inl Sum.inr
  obtain ⟨p, a, -, c⟩ := exists_homogenized_substitution (Sum.elim (fun l => rename Sum.inl (affineComponent Φ l.succ) * rename Sum.inr (affineComponent Φ' 0))
    fun l => rename Sum.inl (affineComponent Φ 0) * rename Sum.inr (affineComponent Φ' l.succ)) _ q le_rfl (by rintro (l | l) <;> exact d _ _) (d 0 0)
  refine ⟨p, a, fun Ω _ _ x y hx hy => ?_⟩
  have e : ∀ i j, aeval (Sum.elim x y) (rename Sum.inl (affineComponent Φ i) * rename Sum.inr (affineComponent Φ' j) : BinaryPolynomial2 N) =
      Φ.map_mem2 (consOne x) i * Φ'.map_mem2 (consOne y) j := fun i j => by simp [aeval_rename, aeval_affineComponent]
  have h0 := (e 0 0).trans_ne (mul_ne_zero hx hy)
  rw [c Ω _ h0, mul_eq_zero, or_iff_right (pow_ne_zero _ h0)]
  refine Eq.congr_left (congrArg (aeval · q) (funext ?_))
  rintro (l | l)
  · rw [Sum.elim_inl, e, e]; exact mul_div_mul_right _ _ hy
  · rw [Sum.elim_inr, e, e]; exact mul_div_mul_left _ _ hx
theorem den_comp_and_map_comp {Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N} (g : ArithmeticBackground.HomogeneousSelfMap Qbar N) {a : Fin N → Ω} (h : den Φ a ≠ 0) :
    den (Φ.comp2 g) a = den Φ a ^ g.d * den g (act2 Φ a) ∧ act2 (Φ.comp2 g) a = act2 g (act2 Φ a) := by
  have e : Φ.map_mem2 (consOne a) = den Φ a • consOne (act2 Φ a) := funext fun i => by
    cases i using Fin.cases
    · exact (mul_one _).symm
    · exact (mul_div_cancel₀ _ h).symm
  have k : ∀ i, (Φ.comp2 g).map_mem2 (consOne a) i = den Φ a ^ g.d * g.map_mem2 (consOne (act2 Φ a)) i := fun i =>
    (Φ.aeval_pull _ _).trans (by rw [e]; exact congrFun (g.eval_smul2 _ _) i)
  exact ⟨k 0, funext fun l => by rw [act2, den, k, k]; exact mul_div_mul_left _ _ (pow_ne_zero _ h)⟩
variable {f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N} {j n : ℕ}
def iterComp (f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N) (j n : ℕ) : ArithmeticBackground.HomogeneousSelfMap Qbar N := Nat.rec (.one2 _ _) (fun n Φ => Φ.comp2 (f (j + n))) n
theorem iterate_add3 (a : Fin N → Ω) (i n : ℕ) : shiftedOrbit f j a (i + n) = shiftedOrbit f (j + i) (shiftedOrbit f j a i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ act2 (congrArg f (add_assoc j i n).symm) ih
theorem withinBounds.le {a : Fin N → Ω} (h : withinBounds f j n a) {i : ℕ} (k : i ≤ n) : withinBounds f j i a := fun t ht => h t (ht.trans_le k)
theorem withinBounds.shift {a : Fin N → Ω} (h : withinBounds f j n a) {i t : ℕ} (k : i + t ≤ n) : withinBounds f (j + i) t (shiftedOrbit f j a i) := fun s hs => by
  rw [← iterate_add3, add_assoc]; exact h _ (by omega)
theorem withinBounds.iterComp {a : Fin N → Ω} (h : withinBounds f j n a) : den (iterComp f j n) a ≠ 0 ∧ act2 (iterComp f j n) a = shiftedOrbit f j a n := by
  induction n with
  | zero => simp [K.iterComp, den, act2, shiftedOrbit, ArithmeticBackground.HomogeneousSelfMap.one2, ArithmeticBackground.HomogeneousSelfMap.map_mem2, consOne, funext_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (h.le n.le_succ)
    obtain ⟨hDenComp, hMapComp⟩ := den_comp_and_map_comp (f (j + n)) h1
    rw [h2] at hDenComp hMapComp
    exact ⟨hDenComp.trans_ne (mul_ne_zero (pow_ne_zero _ h1) (h n n.lt_succ_self)), hMapComp⟩
def denominatorProduct5 (f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N) (j n : ℕ) : hMulBound6 N := ∏ i ∈ Finset.range n, affineComponent (iterComp f j (i + 1)) 0
theorem defined_iff_chainDen_ne_zero {a : Fin N → Ω} : withinBounds f j n a ↔ aeval a (denominatorProduct5 f j n) ≠ 0 := by
  simp only [denominatorProduct5, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, aeval_affineComponent]
  refine ⟨fun h i hi => (h.le hi).iterComp.1, fun h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := withinBounds.iterComp (n := i) fun t ht => ih t ht (ht.trans hi)
    have := (den_comp_and_map_comp (f (j + i)) h1).1.symm.trans_ne (h i hi)
    rw [h2] at this
    exact right_ne_zero_of_mul this
theorem composite_coeffs_mem (h : ∀ i < n, ∀ l, Corresponds E ((f (j + i)).F l)) : ∀ l, Corresponds E ((iterComp f j n).F l) := by
  induction n with
  | zero => exact X_mem_coeffSubring3
  | succ n ih => exact fun l => corresponds_bind (h n n.lt_succ_self l) (ih fun i hi => h i (by omega))
theorem chainDen_coeffs_mem (h : ∀ i < n, ∀ l, Corresponds E ((f (j + i)).F l)) : Corresponds E (denominatorProduct5 f j n) := prod_mem (S := coeffSubring4 E _) fun i hi =>
  affineChart_coeffs_mem (composite_coeffs_mem fun t ht => h t (by have := Finset.mem_range.1 hi; omega)) 0
theorem iterComp_degree_congr {f' : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N} (h : ∀ i < n, (f' (j + i)).d = (f (j + i)).d) : (iterComp f' j n).d = (iterComp f j n).d := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih fun i hi => h i (by omega)) (h n n.lt_succ_self)
structure HeightGrowthHyp (f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N) (L W : ℕ) (U : ℝ) : Prop where
  two : 2 ≤ W
  one : 1 ≤ U
  nn : ∀ a : Fin N → Qbar, 0 ≤ projLogHeight a
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2
  cr : ∀ j < L, ∀ a, den (f j) a ≠ 0 → W * projLogHeight a ≤ projLogHeight (act2 (f j) a) + U
namespace HeightGrowthHyp
variable {L W : ℕ} {U : ℝ} (s : HeightGrowthHyp f L W U) {a : Fin N → Qbar}
include s
theorem composite_degree_bounds (h : j + n ≤ L) : W ^ n ≤ (iterComp f j n).d ∧ (iterComp f j n).d ≤ W ^ (2 * n) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := s.deg (j + n) (by omega)
    exact ⟨Nat.mul_le_mul a c, (Nat.mul_le_mul b d).trans_eq (by ring)⟩
theorem chainDen_totalDegree_le (h : j + n ≤ L) : (denominatorProduct5 f j n).totalDegree ≤ W ^ (3 * n) := by
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (W ^ (2 * n)) fun i hi => ?_).trans ?_)
  · have := Finset.mem_range.1 hi
    exact (totalDegree_affineChart_le _ _).trans ((s.composite_degree_bounds (by omega)).2.trans (Nat.pow_le_pow_right (by have := s.two; omega) (by omega)))
  · rw [Finset.card_range, smul_eq_mul, show 3 * n = n + 2 * n by ring, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self s.two).le
theorem iterate_height_descends_steps (t : ℕ) {V : ℝ} (h : j + (n + t) ≤ L) (k : withinBounds f j (n + t) a) (e : projLogHeight (shiftedOrbit f j a (n + t)) ≤ W ^ t * V + U) :
    projLogHeight (shiftedOrbit f j a n) ≤ V + U := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have w : (2 : ℝ) ≤ W := by exact_mod_cast s.two
    refine ih (by omega) (k.le (by omega)) (le_of_mul_le_mul_left ((s.cr _ (by omega) _ (k (n + t) (by omega))).trans
      ((add_le_add e le_rfl).trans ?_)) (by linarith))
    rw [pow_succ]; nlinarith [s.one]
theorem iterate_height_le_of_final_le {V : ℝ} (v : 0 ≤ V) (h : j + n ≤ L) (k : withinBounds f j n a) (e : projLogHeight (shiftedOrbit f j a n) ≤ V + U) {i : ℕ} (hi : i ≤ n) :
    projLogHeight (shiftedOrbit f j a i) ≤ V + U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact s.iterate_height_descends_steps t h k (e.trans (add_le_add (le_mul_of_one_le_left v
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans s.two))) le_rfl))
theorem scaleChain (h : j + n ≤ L) (k : withinBounds f j n a) (e : projLogHeight (shiftedOrbit f j a n) ≤ U + U) : Condition (iterComp f j n) (U + U) a :=
  ⟨k.iterComp.1, s.iterate_height_le_of_final_le (zero_le_one.trans s.one) h k e n.zero_le, k.iterComp.2 ▸ e⟩
theorem admissibleSubspaceSequence_of_withinBounds (h : j + n ≤ L) (k : withinBounds f j n a) : HeightNondecreasing (iterComp f j n) U a :=
  ⟨k.iterComp.1, k.iterComp.2 ▸ s.iterate_height_le_of_final_le (s.nn _) h k (by linarith [s.one]) n.zero_le⟩
end HeightGrowthHyp

end SupplementaryConditions.K
