import PCurvature.KatzTheorems.Kronecker.Discriminant

namespace PCurvatureTheory.Katz
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

namespace Kronecker
variable {A : Type*} [Field A] [Algebra A K] [Algebra.IsAlgebraic ℤ A]

omit [CharZero K] in
theorem alg (x : A) : IsAlgebraic ℤ (algebraMap A K x) := (Algebra.IsAlgebraic.isAlgebraic x).algebraMap

variable (A K) in
def good : Submodule A (ℕ → A) where
  carrier := {a | ∀ n, Small fun p => algebraMap A K (a (n + p) - a (n + 1))}
  zero_mem' := by simp [Small]
  add_mem' h k n := ((h n).add (k n)).congr fun p => by simp; ring
  smul_mem' c a h n := ((h n).const_mul (alg c)).congr fun p => by simp [mul_sub]

variable (A) in
def powers : Submodule A (ℕ → A) := .span A (.range fun (e : ℚ) n => (e : A) ^ n)

def shift : Module.End A (ℕ → A) := LinearMap.funLeft A A (· + 1)

omit [CharZero K] in
theorem shift_good {a : ℕ → A} (h : a ∈ good K A) (x : A) : shift a - x • a ∈ good K A :=
  sub_mem (fun n => (h (n + 1)).congr fun p => by simp [shift, add_right_comm]) (Submodule.smul_mem _ x h)

omit [CharZero K] in
theorem powers_le : powers A ≤ good K A := Submodule.span_le.2 <| Set.range_subset_iff.2 fun e n =>
  ((fixed_ratCast e).const_mul (alg ((e : A) ^ n))).congr fun p => by simp; ring

theorem double_root {u : ℕ → A} (h : u ∈ good K A) {x c : A} (e : shift u - x • u = c • (x ^ ·)) : u ∈ powers A := by
  have fix {c : A} (h0 : c ≠ 0) (h : c • (x ^ ·) ∈ good K A) : Fixed (algebraMap A K x) :=
    ((Submodule.smul_mem_iff _ h0).1 h 0).congr (by simp)
  have hu (n : ℕ) : u n = u 0 * x ^ n + c * n * x ^ (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sub_eq_iff_eq_add.1 (show u (n + 1) - x * u n = c * x ^ n from congrFun e n), ih]
      cases n <;> simp <;> ring
  obtain rfl : c = 0 := by
    by_contra h0
    have : Small fun _ => algebraMap A K c :=
      (((((fix h0 (e ▸ shift_good h x)).const_mul (alg (u 0))).add ((small_natCast.pow_mul (alg x) (· - 1)).const_mul (alg c))).add
        ((h 0).const_mul (alg (-1 : A))))).congr fun p => by simp [hu p, hu 1]; ring
    exact h0 (by simpa using eq_zero_of_frequently (alg c) (Filter.Eventually.frequently this))
  obtain ⟨d, rfl⟩ : ∃ d : A, u = d • (x ^ ·) := ⟨u 0, funext fun n => by simpa using hu n⟩
  obtain rfl | h0 := eq_or_ne d 0
  · simp
  obtain ⟨q, hq⟩ := (fix h0 h).rat (alg x)
  obtain rfl : x = q := (algebraMap A K).injective (by simpa using hq)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

omit [Algebra.IsAlgebraic ℤ A] in
theorem solve {b : ℕ → A} (h : b ∈ powers A) (x : A) :
    b ∈ (powers A).map (shift - x • 1) ⊔ A ∙ (x ^ ·) := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun e => ?_) h
  obtain rfl | h0 := eq_or_ne (e : A) x
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  refine Submodule.mem_sup_left ⟨_, Submodule.smul_mem _ (e - x)⁻¹ (Submodule.subset_span ⟨e, rfl⟩), funext fun n => ?_⟩
  have := sub_ne_zero.2 h0
  simp [shift]; field_simp; ring

theorem mem_powers [IsAlgClosed A] {a : ℕ → A} (h : a ∈ good K A) {P : A[X]} (hP : P ≠ 0) (hr : aeval (shift (A := A)) P a = 0) :
    a ∈ powers A := by
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply,
    smul_eq_zero_iff_right (leadingCoeff_ne_zero.2 hP)] at hr
  generalize P.roots = s at hr
  induction s using Multiset.induction generalizing a with
  | empty => simp_all
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul] at hr
    obtain ⟨_, ⟨b, hb, rfl⟩, _, hc, e⟩ := Submodule.mem_sup.1 (solve (ih (shift_good h x) (by simpa using hr)) x)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    refine (Submodule.sub_mem_iff_left _ hb).1 (double_root (sub_mem h (powers_le hb)) (x := x) (c := c) ?_)
    rw [eq_sub_of_add_eq' e]; simp; module

end Kronecker

open Katz.Kronecker in
theorem kronecker {a : ℕ → K} (ha : ∀ n, IsAlgebraic ℤ (a n)) {P : K[X]} (hP : P ≠ 0)
    (hr : ∀ n, ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * a (n + i) = 0)
    (h : ∀ᶠ v in large K, ∀ n, v.valuation (a (n + char v) - a (n + 1)) < 1) :
    ∃ c : ℚ →₀ K, ∀ n, a n = c.sum fun e x => x * (e : K) ^ n := by
  let L := AlgebraicClosure K
  let A := algebraicClosure ℚ L
  have : IsAlgClosed A := (algebraicClosure.isAlgClosure ℚ L).isAlgClosed
  let _ := Ring.toIntAlgebra A
  have : Algebra.IsAlgebraic ℤ A := ⟨fun x => ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2
    (mem_algebraicClosure_iff.1 x.2)).of_ringHom_of_comp_eq (RingHom.id ℤ) (algebraMap A L) Function.surjective_id
      (algebraMap A L).injective (Subsingleton.elim _ _)⟩
  let b (n : ℕ) : A := ⟨algebraMap K L (a n), mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).1 (ha n).algebraMap)⟩
  have hb : b ∈ good L A := fun n =>
    (Small.map (f := fun p => a (n + p) - a (n + 1)) (h.mono fun _ h => h n) (algebraMap K L)).congr (by simp [b])
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero A (x := algebraMap K L P.leadingCoeff) (by simpa)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <| mem_powers hb
    (P := ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (l (algebraMap K L (P.coeff i))))
    (fun e => hl (by simpa [coeff_monomial] using congrArg (coeff · P.natDegree) e)) <| funext fun n => by
      have s (i n : ℕ) : (shift (A := A) ^ i) b n = b (n + i) := by
        induction i generalizing n with
        | zero => rfl
        | succ i ih => rw [pow_succ']; exact (ih (n + 1)).trans (by rw [add_assoc, add_comm 1])
      have t (y : L) (n : ℕ) : l (y * algebraMap K L (a n)) = l y * b n := by
        rw [mul_comm, mul_comm (l y)]; exact l.map_smul (b n) y
      simpa [s, t] using congrArg (fun y => l (algebraMap K L y)) (hr n)
  obtain ⟨m, hm⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have t (x : K) (y : L) : m (y * algebraMap K L x) = m y * x := by rw [mul_comm, ← Algebra.smul_def]; simp [mul_comm]
  refine ⟨c.mapRange (fun x : A => m x) (by simp), fun n => ?_⟩
  have e : 1 * algebraMap K L (a n) = c.sum fun e x => (x : L) * algebraMap K L (e ^ n) := by
    simpa [Finsupp.sum, b] using congrArg (fun f => algebraMap A L (f n)) hc.symm
  rw [Finsupp.sum_mapRange_index (by simp)]
  have e := congrArg m e
  rw [t, hm, one_mul] at e
  simpa only [map_finsuppSum, t] using e

end PCurvatureTheory.Katz
