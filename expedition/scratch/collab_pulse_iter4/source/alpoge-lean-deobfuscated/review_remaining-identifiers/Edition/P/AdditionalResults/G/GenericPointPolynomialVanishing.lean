/- Reading edition
Studies a generic point with coordinates 0, 0, 1 and variables, computes partial
derivatives and a Jacobian determinant, and deduces the cross ratio distance bound for
every m.
-/

import P.Arithmetic.M.MinorBoundQuotientStatements
import P.AdditionalResults.C.CrossRatioReductionToMatchings

set_option autoImplicit false

noncomputable section
namespace TwoEmbeddingInterpolation.SchemeSetting2
open NumberField Height MvPolynomial Module Filter ArithmeticCore.V ArithmeticCore.PointBounds2
open ArithmeticCore.V.Vojta (Bounded2 Exceptional2 tangentLogMinor)

theorem eventually_bounded {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded2 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem finite_bounded_polynomials3 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hMonomial : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' hEq h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hMonomial H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hMonomial H' hEq a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem exists_nonzero_vanishing_on_exceptional (σ : Type) [Finite σ] (e : ℕ) : ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧
    ∀ (F : Type) [Field F] (x : σ → F), Exceptional2 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (finite_bounded_polynomials3 σ e).toFinset.erase 0, H, Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH,
    ?_⟩
  rintro F _ x ⟨H, h0, hb, hx⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

variable {m : ℕ}

def trivialAbelianVariety (m : ℕ) : Fin (m + 3) → MvPolynomial (Fin m ⊕ Empty) ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 1 fun k => X (.inl k)))

theorem index_zero : trivialAbelianVariety m 0 = 0 := rfl
theorem genericPoint_one : trivialAbelianVariety m 1 = 0 := rfl
theorem genericPoint_two : trivialAbelianVariety m 2 = 1 := rfl
theorem genericPoint_shift (k : Fin m) : trivialAbelianVariety m (shiftByThree k) = X (.inl k) := rfl

theorem fin_add_three_cases {P : Fin (m + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ k, P (shiftByThree k)) (j : Fin (m + 3)) :
    P j := Fin.cases h0 (Fin.cases h1 (Fin.cases h2 h)) j

theorem shift_strictMono : StrictMono (shiftByThree (m := m)) := fun _ _ h => by simpa [shiftByThree] using h

theorem pderiv_genericPoint (s : Fin m) (j : Fin (m + 3)) :
    pderiv (.inl s) (trivialAbelianVariety m j) = if j = shiftByThree s then 1 else 0 := by
  have h2 : (2 : Fin (m + 3)) ≠ shiftByThree s := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two] at this
    simp [shiftByThree] at this
  have h0 : (0 : Fin (m + 3)) ≠ shiftByThree s := (Fin.succ_ne_zero s.succ.succ).symm
  induction j using fin_add_three_cases with
  | h0 => rw [if_neg h0, index_zero, map_zero]
  | h1 => rw [if_neg (one_lt_shift s).ne, genericPoint_one, map_zero]
  | h2 => rw [if_neg h2, genericPoint_two, pderiv_one]
  | h k =>
    rw [genericPoint_shift]
    by_cases hk : k = s
    · rw [hk, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Sum.inl_injective.ne hk), if_neg (shift_strictMono.injective.ne hk)]

def residueRatio (F : Type) [Field F] (s : Fin m) (q : Fin m × Fin (m + 3)) : F :=
  (if shiftByThree q.1 = shiftByThree s then 1 else 0) - if q.2 = shiftByThree s then 1 else 0

theorem jacobian_det_eq_inv_prod {F : Type} [Field F] (u : Fin m × Fin (m + 3) → F) (p : Fin m → Fin (m + 3))
    (hp : ∀ k, p k < shiftByThree k) : tangentLogMinor u (residueRatio F) (fun k => (k, p k)) = (∏ k, u (k, p k))⁻¹ := by
  rw [tangentLogMinor, Matrix.det_of_upperTriangular, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, residueRatio, if_pos rfl, if_neg (hp k).ne, sub_zero, one_div]
  · intro s t h
    have h' : shiftByThree t < shiftByThree s := shift_strictMono h
    rw [Matrix.of_apply, residueRatio, if_neg h'.ne, if_neg ((hp t).trans h').ne, sub_zero, zero_div]

theorem distance_bound_holds {E : ℕ → ℕ} (hQ : QuotientMinorHeightBound E) (m : ℕ) : CrossRatioDistanceBound m := by
  obtain ⟨g, ⟨hcard, hg⟩, hb, hb1⟩ := (((eventually_ge_atTop
    (Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)))).and (eventually_ge_atTop (2 * m))).and
    ((eventually_all.2 fun q : Fin m × Fin (m + 3) => eventually_bounded (trivialAbelianVariety m (shiftByThree q.1) - trivialAbelianVariety m q.2)).and
      (eventually_bounded (1 : MvPolynomial (Fin m ⊕ Empty) ℤ)))).exists
  obtain ⟨H, hHNonneg, hH⟩ := exists_nonzero_vanishing_on_exceptional (Fin m) (E g)
  refine ⟨H, E g, hHNonneg, fun F _ _ z z0 hTraceBounds hTopGram hz a b ha hb' => ?_⟩
  have hEvalEq : ∀ j, aeval (Sum.elim (fun k => z (shiftByThree k)) fun e : Empty => e.elim) (trivialAbelianVariety m j) = z j := fun j => by
    induction j using fin_add_three_cases with
    | h0 => rw [z0, index_zero, map_zero]
    | h1 => rw [hTraceBounds, genericPoint_one, map_zero]
    | h2 => rw [hTopGram, genericPoint_two, map_one]
    | h k => rw [genericPoint_shift, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => trivialAbelianVariety m (shiftByThree q.1) - trivialAbelianVariety m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (shiftByThree k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (shiftByThree q.1) - z q.2) (residueRatio F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [hEvalEq])
    (fun s q => by simp [residueRatio, Fintype.sum_sum_type, pderiv_genericPoint, apply_ite (aeval _)])
  have hJacA := fun v => jacobian_det_eq_inv_prod (fun q => z (shiftByThree q.1) - z q.2) (a v) fun k => (ha v k).1
  have hJacB := fun w => jacobian_det_eq_inv_prod (fun q => z (shiftByThree q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [hJacA]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [hJacB]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [placeLogSum, hJacA, hJacB, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [truncatedDistanceSum]
  congr!

end TwoEmbeddingInterpolation.SchemeSetting2
