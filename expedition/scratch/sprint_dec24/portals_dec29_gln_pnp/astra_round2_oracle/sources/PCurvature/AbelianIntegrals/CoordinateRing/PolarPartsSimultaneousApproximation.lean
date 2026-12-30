import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Dimension.Finite

namespace PCurvatureTheory.Abel.Ring
open scoped LaurentSeries PowerSeries Polynomial
open HahnSeries

variable {K : Type} [Field K] {f g : K⸨X⸩}

theorem coeff_mul_eq_zero {n : ℤ} (h : ∀ i j, i + j = n → f.coeff i = 0 ∨ g.coeff j = 0) : (f * g).coeff n = 0 := by
  by_contra hn
  obtain ⟨i, hi, j, hj, e⟩ := support_mul_subset (x := f) (y := g) hn
  exact (h i j e).elim hi hj

variable (K) in
def pol : Subring K⸨X⸩ where
  carrier := {f | ∀ n, 0 < n → f.coeff n = 0}
  mul_mem' hf hg n hn := coeff_mul_eq_zero fun i j e => Or.imp (hf i) (hg j) (by omega)
  one_mem' n hn := by simp [hn.ne']
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  neg_mem' hf n hn := by simp [hf n hn]

variable (K) in
def reg : Subring K⸨X⸩ where
  carrier := {f | ∀ n, n < 0 → f.coeff n = 0}
  mul_mem' hf hg n hn := coeff_mul_eq_zero fun i j e => Or.imp (hf i) (hg j) (by omega)
  one_mem' n hn := by simp [hn.ne]
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  neg_mem' hf n hn := by simp [hf n hn]

variable (K) in
noncomputable def rat : Subfield K⸨X⸩ := Subfield.closure (pol K)

theorem mem_rat (h : f ∈ pol K) : f ∈ rat K := Subfield.subset_closure h

theorem single_mem_pol {n : ℤ} (h : n ≤ 0) (c : K) : single n c ∈ pol K := fun _ _ => coeff_single_of_ne (by omega)

theorem X_mem_rat : single 1 1 ∈ rat K := by
  simpa using inv_mem (mem_rat (single_mem_pol (n := -1) (by simp) (1 : K)))

theorem coe_mem_reg (w : K⟦X⟧) : (w : K⸨X⸩) ∈ reg K := fun n hn => by simp [PowerSeries.coeff_coe, hn]

theorem mem_reg : f ∈ reg K ↔ 0 ≤ f.order := by
  refine ⟨fun h => not_lt.1 fun hn => ?_, fun h n hn => coeff_eq_zero_of_lt_order (hn.trans_le h)⟩
  simp [coeff_order_eq_zero.1 (h _ hn)] at hn

theorem mul_notMem_reg (hf : f ∈ pol K) (h0 : f ≠ 0) (hg : g ∉ reg K) : f * g ∉ reg K := by
  have : ¬ 0 < f.order := fun h => h0 (coeff_order_eq_zero.1 (hf _ h))
  rw [mem_reg, order_mul h0 fun h : g = 0 => hg (h ▸ zero_mem _)]
  rw [mem_reg] at hg
  omega

theorem exists_den {s : Set (rat K)} (hs : s.Finite) : ∃ D ∈ pol K, D ≠ 0 ∧ ∀ r ∈ s, D * r ∈ pol K := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | @insert r s _ _ ih =>
    obtain ⟨D, hD, h0, h⟩ := ih
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 r.2
    rw [Subring.closure_eq] at hy hz
    by_cases z0 : z = 0
    · exact ⟨D, hD, h0, Set.forall_mem_insert.2 ⟨by simp [← e, z0], h⟩⟩
    refine ⟨z * D, mul_mem hz hD, mul_ne_zero z0 h0, Set.forall_mem_insert.2 ⟨?_, fun r hr => ?_⟩⟩
    · convert mul_mem hD hy using 1
      rw [← e]; field_simp
    · rw [mul_assoc]; exact mul_mem hz (h r hr)

theorem isAlgebraic_rat {w : K⟦X⟧} (h : IsAlgebraic K[X] w) : IsAlgebraic (rat K) (w : K⸨X⸩) := by
  have e (p : K[X]) : algebraMap K[X] K⟦X⟧ p = p := by simp [PowerSeries.algebraMap_apply']
  have hp (p : K[X]) : (ofPowerSeries ℤ K).comp (algebraMap K[X] K⟦X⟧) p ∈ rat K := by
    induction p using Polynomial.induction_on with
    | C c => simpa [e] using mem_rat (single_mem_pol le_rfl c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h (by simpa [e] using X_mem_rat)
  refine h.ringHom_of_comp_eq (RingHom.codRestrict _ (rat K) hp) (ofPowerSeries ℤ K) (fun p q h => ?_) rfl
  simpa [e] using ofPowerSeries_injective (congrArg Subtype.val h)

theorem exists_approx {ι : Type} [Finite ι] (b : ι → K⸨X⸩) {s : Set K⸨X⸩} (hs : s.Finite) :
    ∃ q ∉ reg K, ∀ i, ∃ p ∈ pol K, ∀ c ∈ s, (p - q * b i) * c ∈ reg K := by
  obtain ⟨N, hN⟩ := (hs.image fun c => -c.order).bddAbove
  obtain ⟨t, a, ha, n, hn, h0⟩ := not_linearIndependent_iff.1 <| Module.Finite.not_linearIndependent_of_infinite (R := K)
    fun (n : ℕ) (z : ι × Finset.Icc 0 N) => (b z.1).coeff (z.2 - Int.negSucc n)
  set q : K⸨X⸩ := ∑ n ∈ t, single (Int.negSucc n) (a n)
  refine ⟨q, fun h => h0 ?_, fun i => ⟨truncLT 0 (q * b i), fun n hn => by simp [hn.not_gt], fun c hc n hn => ?_⟩⟩
  · simpa [q, coeff_single, hn] using h _ (Int.negSucc_lt_zero n)
  refine coeff_mul_eq_zero fun j l e => or_iff_not_imp_right.2 fun hl => ?_
  have := order_le_of_coeff_ne_zero hl
  have : -c.order ≤ N := hN ⟨c, hc, rfl⟩
  by_cases hj : j < 0
  · simp [hj]
  suffices (q * b i).coeff j = 0 by simpa [hj]
  simpa [q, Finset.sum_mul, coeff_single_mul] using congrFun ha (i, ⟨j, Finset.mem_Icc.2 (by omega)⟩)

def laurentAdjoin (w : K⟦X⟧) : Subring K⸨X⸩ where
  carrier := {f | ∃ n : ℤ, ∃ y ∈ Algebra.adjoin K {PowerSeries.X, w}, f = single n 1 * (y : K⸨X⸩)}
  mul_mem' := by
    rintro _ _ ⟨m, y, hy, rfl⟩ ⟨n, z, hz, rfl⟩
    exact ⟨m + n, y * z, mul_mem hy hz, by rw [mul_mul_mul_comm]; simp⟩
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, y, hy, rfl⟩ ⟨n, z, hz, rfl⟩
    have hX : PowerSeries.X ∈ Algebra.adjoin K {PowerSeries.X, w} := Algebra.subset_adjoin (by simp)
    refine ⟨min m n, _, add_mem (mul_mem (pow_mem hX (m - min m n).toNat) hy) (mul_mem (pow_mem hX (n - min m n).toNat) hz), ?_⟩
    simp [mul_add, ← mul_assoc]
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, y, hy, rfl⟩
    exact ⟨m, -y, neg_mem hy, by simp⟩

theorem single_mem_laurent (w : K⟦X⟧) (n : ℤ) (c : K) : single n c ∈ laurentAdjoin w := ⟨n, _, Subalgebra.algebraMap_mem _ c, by simp⟩

theorem self_mem_laurent (w : K⟦X⟧) : (w : K⸨X⸩) ∈ laurentAdjoin w := ⟨0, w, Algebra.subset_adjoin (by simp), by simp⟩

theorem mem_laurent_of_mem (w : K⟦X⟧) (h : f ∈ pol K) : f ∈ laurentAdjoin w := by
  convert sum_mem fun n (_ : n ∈ Finset.Icc f.order 0) => single_mem_laurent w n (f.coeff n)
  ext n
  rw [coeff_sum, Finset.sum_eq_single n (fun m _ hm => coeff_single_of_ne hm.symm), coeff_single_same]
  rw [coeff_single_same, Finset.mem_Icc, not_and_or, not_le, not_le]
  exact fun hn => hn.elim coeff_eq_zero_of_lt_order (h n)

end PCurvatureTheory.Abel.Ring
