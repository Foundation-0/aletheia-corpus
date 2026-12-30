module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.PolynomialRepresentations

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
variable {K : Type} [Field K]

abbrev pol : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev uni (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem pol_uni (c : K) : pol (X - C c) = uni c := by simp
theorem pol_ne_zero {p : K[X]} (h : p ≠ 0) : pol p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem uni_ne_zero (c : K) : uni c ≠ 0 := pol_uni c ▸ pol_ne_zero (X_sub_C_ne_zero c)
theorem denom_mul_self (r : RatFunc K) : pol r.denom * r = pol r.num := by
  have h := pol_ne_zero r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem regAt_div {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : RegAt (c : OnePoint K) (pol p / pol q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem regAt_infty_iff {r : RatFunc K} : RegAt OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem regAt_mul {s : OnePoint K} {r r' : RatFunc K} (h : RegAt s r) (h' : RegAt s r') : RegAt s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [regAt_infty_iff] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem regAt_add {s : OnePoint K} {r r' : RatFunc K} (h : RegAt s r) (h' : RegAt s r') : RegAt s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [regAt_infty_iff] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem regAt_C (s : OnePoint K) (a : K) : RegAt s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [regAt_infty_iff]
  | coe c => simp [RegAt]

def O (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | RegAt s r}
  mul_mem' := regAt_mul
  add_mem' := regAt_add
  algebraMap_mem' := regAt_C s

theorem mem_O {s : OnePoint K} {r : RatFunc K} : r ∈ O s ↔ RegAt s r := Iff.rfl
theorem pol_mem (c : K) (p : K[X]) : pol p ∈ O (c : OnePoint K) := by simp [mem_O, RegAt]
theorem uni_mem (c c' : K) : uni c' ∈ O (c : OnePoint K) := pol_uni c' ▸ pol_mem c _
theorem div_mem {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : pol p / pol q ∈ O (c : OnePoint K) :=
  regAt_div p hq
theorem inv_mem {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (pol q)⁻¹ ∈ O (c : OnePoint K) := by
  simpa using div_mem 1 hq
theorem uni_zpow_mem (c : K) {a : ℤ} (ha : 0 ≤ a) : uni c ^ a ∈ O (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (uni_mem c c) a

theorem intDegree_X_zpow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem mem_infty_iff (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (pol p / pol q) ∈ O (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [mem_O, regAt_infty_iff, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (pol_ne_zero hp) (pol_ne_zero hq)), RatFunc.intDegree_div (pol_ne_zero hp) (pol_ne_zero hq),
    intDegree_X_zpow, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem mem_infty (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (pol p / pol q) ∈ O (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (mem_infty_iff a hp hq).2 h
theorem X_zpow_mem_infty {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ O (OnePoint.infty : OnePoint K) := by
  rwa [mem_O, regAt_infty_iff, intDegree_X_zpow]

theorem pow_dvd_of_mem {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ O (c : OnePoint K))
    (h : pol p = uni c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, pol_uni, h, ← denom_mul_self r]
  ring

theorem coeff_eq_zero_of_dvd {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section Nodes
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def nodePolynomial : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem monic_nodePolynomial : (nodePolynomial b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem nodePolynomial_ne_zero : nodePolynomial b n ≠ 0 := (monic_nodePolynomial b n).ne_zero
theorem natDegree_nodePolynomial : (nodePolynomial b n).natDegree = ∑ v, n v := by
  rw [nodePolynomial, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem eval_nodePolynomial_ne_zero {s : K} (hs : ∀ v, s ≠ b v) : (nodePolynomial b n).eval s ≠ 0 := by
  rw [nodePolynomial, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem exists_nodePolynomial_eq_pow_mul (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ nodePolynomial b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end Nodes

end AbcFoundations.JetTheory.SectionTransport
