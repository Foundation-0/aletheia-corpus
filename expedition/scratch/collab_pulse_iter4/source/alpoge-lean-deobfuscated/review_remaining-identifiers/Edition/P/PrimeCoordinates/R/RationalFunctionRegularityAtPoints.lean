/- Reading edition
Defines the subalgebra of rational functions regular at a point of ℙ¹(K), using
nonvanishing denominators or nonpositive degree at ∞, and studies node polynomials ∏(X −
bᵥ)ⁿᵛ.
-/

module
public import P.PrimeCoordinates.G.GradedSL2RepresentationsOverRationalFunctions

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
variable {K : Type} [Field K]

abbrev polyToRatFunc : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev wittVariables (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem algebraMap_X_sub_C (c : K) : polyToRatFunc (X - C c) = wittVariables c := by simp [polyToRatFunc, wittVariables]
theorem algebraMap_ne_zero2 {p : K[X]} (h : p ≠ 0) : polyToRatFunc p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem xSubC_ne_zero (c : K) : wittVariables c ≠ 0 := algebraMap_X_sub_C c ▸ algebraMap_ne_zero2 (X_sub_C_ne_zero c)
theorem denom_mul_eq_num (r : RatFunc K) : polyToRatFunc r.denom * r = polyToRatFunc r.num := by
  rw [mul_comm, ← (div_eq_iff (algebraMap_ne_zero2 r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

theorem regularAt_div {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : RegularAt3 (c : OnePoint K) (polyToRatFunc p / polyToRatFunc q) := by
  obtain ⟨d, hd⟩ := (RatFunc.denom_dvd (q := q) (by rintro rfl; simp at hq)).2 ⟨p, rfl⟩
  exact fun h0 => hq (by rw [hd, eval_mul]; exact mul_eq_zero_of_left h0 _)

theorem regularAt_infty_iff {r : RatFunc K} : RegularAt3 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem regularAt_mul {s : OnePoint K} {r r' : RatFunc K} (h : RegularAt3 s r) (h' : RegularAt3 s r') : RegularAt3 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r * r').intDegree ≤ 0
    rcases eq_or_ne r 0 with rfl | hr
    · simp [RatFunc.intDegree_zero]
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp [RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_mul hr hr').trans_le (add_nonpos h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_mul_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem regularAt_add {s : OnePoint K} {r r' : RatFunc K} (h : RegularAt3 s r) (h' : RegularAt3 s r') : RegularAt3 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r + r').intDegree ≤ 0
    rcases eq_or_ne r' 0 with rfl | hr'
    · rw [add_zero]; exact h
    rcases eq_or_ne (r + r') 0 with hs | hs
    · simp [hs, RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_add_le hr' hs).trans (max_le h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_add_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem regularAt_C (s : OnePoint K) (a : K) : RegularAt3 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => exact (RatFunc.intDegree_C a).le
  | coe c => exact (show (RatFunc.C a).denom.eval c ≠ 0 by simp [RatFunc.denom_C])

def CoordPolynomial (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | RegularAt3 s r}
  mul_mem' := regularAt_mul
  add_mem' := regularAt_add
  algebraMap_mem' := regularAt_C s

theorem mem_regularSubalgebra_iff {s : OnePoint K} {r : RatFunc K} : r ∈ CoordPolynomial s ↔ RegularAt3 s r := Iff.rfl
theorem algebraMap_mem_regularSubalgebra (c : K) (p : K[X]) : polyToRatFunc p ∈ CoordPolynomial (c : OnePoint K) :=
  show (polyToRatFunc p).denom.eval c ≠ 0 by simp [RatFunc.denom_algebraMap]
theorem xSubC_mem_regularSubalgebra (c c' : K) : wittVariables c' ∈ CoordPolynomial (c : OnePoint K) := algebraMap_X_sub_C c' ▸ algebraMap_mem_regularSubalgebra c _
theorem div_mem_regularSubalgebra {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : polyToRatFunc p / polyToRatFunc q ∈ CoordPolynomial (c : OnePoint K) := regularAt_div p hq
theorem inv_mem_regularSubalgebra {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (polyToRatFunc q)⁻¹ ∈ CoordPolynomial (c : OnePoint K) := by simpa using div_mem_regularSubalgebra 1 hq
theorem xSubC_zpow_mem_regularSubalgebra (c : K) {a : ℤ} (ha : 0 ≤ a) : wittVariables c ^ a ∈ CoordPolynomial (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (xSubC_mem_regularSubalgebra c c) a

theorem intDegree_X_zpow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, h]

theorem X_zpow_mul_div_mem_infty_iff (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (polyToRatFunc p / polyToRatFunc q) ∈ CoordPolynomial (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [mem_regularSubalgebra_iff]
  change _ ≤ 0 ↔ _
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (algebraMap_ne_zero2 hp) (algebraMap_ne_zero2 hq)),
    intDegree_X_zpow, RatFunc.intDegree_div (algebraMap_ne_zero2 hp) (algebraMap_ne_zero2 hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem X_zpow_mul_div_mem_infty (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (polyToRatFunc p / polyToRatFunc q) ∈ CoordPolynomial (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact (X_zpow_mul_div_mem_infty_iff a hp hq).2 h
theorem X_zpow_mem_infty {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ CoordPolynomial (OnePoint.infty : OnePoint K) :=
  mem_regularSubalgebra_iff.2 (show (RatFunc.X ^ a : RatFunc K).intDegree ≤ 0 by rw [intDegree_X_zpow]; exact ha)

theorem X_sub_C_pow_dvd_of_regular {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ CoordPolynomial (c : OnePoint K))
    (h : polyToRatFunc p = wittVariables c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hd : r.denom.eval c ≠ 0 := mem_regularSubalgebra_iff.1 hr
  have key : polyToRatFunc (p * r.denom) = polyToRatFunc ((X - C c) ^ j * r.num) := by
    simp only [map_mul, map_pow, algebraMap_X_sub_C, h, ← denom_mul_eq_num]
    ring
  have hdvd : (X - C c) ^ j ∣ p * r.denom :=
    ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) key⟩
  have hcop : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem coeff_eq_zero_of_X_sub_C_pow_dvd {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q => q.comp (X + C c)) hg
  simp only [sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_comp,
    add_sub_cancel_right] at hc
  have := X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section Branching
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def nodePoly : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem nodePoly_monic : (nodePoly b n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem nodePoly_ne_zero : nodePoly b n ≠ 0 := (nodePoly_monic b n).ne_zero
theorem natDegree_nodePoly : (nodePoly b n).natDegree = ∑ v, n v := by
  rw [nodePoly, natDegree_prod_of_monic (h := fun _ _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
variable {b}
theorem eval_nodePoly_ne_zero {s : K} (hs : ∀ v, s ≠ b v) : (nodePoly b n).eval s ≠ 0 := by
  rw [nodePoly, eval_prod, Finset.prod_ne_zero_iff]
  exact fun v _ => by simpa [eval_pow] using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
theorem nodePoly_factor_at (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ nodePoly b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_,
    (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun e => Finset.ne_of_mem_erase hw (hb e).symm)
end Branching

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
