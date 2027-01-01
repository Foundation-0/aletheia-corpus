import Ising.PaperII.Arithmetic.TraceFormula.Expand

set_option autoImplicit false

/-!
# Stage P2A: the trace formula, the differential projector and the explicit formula

Paper II, Theorem `thm:kummer`, second and third clauses, and the explicit formula
(eq:explicitQ), for a field `k` with a primitive `q`-th root of unity `ζ`, a graph on a finite
vertex type `Λ` given by a family of bonds (`src dst : B → Λ`), arbitrary vertex activities
`a_v` and bond weights `w_b`, and every order `q` exceeding all the degrees (the paper:
`q = 7`, degrees at most six, `a_v = t y³`, `w_b = y⁻¹`):

* (eq:Qct) `q^{-V} Tr_{L_G/E_G^*} Φ_G = CT_z Φ_G` (`p2A_Qct`);
* (eq:trace) `Q_G = q^{-V} Tr_{L_G/E_G^*} Φ_G` (`p2A_trace_formula`);
* the polynomial `Π_v` takes the value one at zero and vanishes at the other integers of
  `[-d_v, d_v]` (`p2A_Pi_eval_zero`, `p2A_Pi_eval_int`), and
  `∏_v Π_v(δ_v) Φ_G = CT_z Φ_G` (`p2A_projector_CT`);
* (eq:vertex-projector) `Q_G = [∏_v ∏_{j=1}^{d_v} (1 - δ_v²/j²)] Φ_G`
  (`p2A_projector_formula`);
* (eq:explicitQ) `Q_G = q^{-V} Σ_j ∏_v (1 + a_v ζ^{-d_v j_v}) ∏_b (…)`
  (`p2A_explicit_formula`).
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

variable {k : Type*} [Field k] {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B]
  {q : ℕ} [NeZero q] {ζ : k}

/-! ### The trace formula -/

/-- (eq:Qct) On `Φ_G` the normalized trace extracts the constant term in all the auxiliary
variables, `q^{-V} Tr_{L_G/E_G^*} Φ_G = CT_z Φ_G`, for every order `q` exceeding all the
degrees (the paper: `|r_v| ≤ d_v ≤ 6`, `q = 7`). -/
theorem p2A_Qct (hζ : IsPrimitiveRoot ζ q) (src dst : B → Λ) (a : Λ → k) (w : B → k)
    (hq : ∀ v, p2A_deg src dst v < q) :
    p2A_Tq k Λ q (p2A_Phi src dst a w) =
      algebraMap k (p2A_Estar k Λ q) (p2A_CT (p2A_PhiL src dst a w)) := by
  rw [← p2A_laurent_PhiL]
  exact p2A_Tq_laurent_inBox hζ (p2A_deg src dst) hq _ (p2A_PhiL_inBox src dst a w)

/-- (Theorem `thm:kummer`), (eq:trace): the normalized trace of `Φ_G` is the normalized partition
function, `Q_G = q^{-V} Tr_{L_G/E_G^*} Φ_G`, for every order `q` exceeding all the degrees. -/
theorem p2A_trace_formula (hζ : IsPrimitiveRoot ζ q) (src dst : B → Λ) (a : Λ → k) (w : B → k)
    (hq : ∀ v, p2A_deg src dst v < q) :
    p2A_Tq k Λ q (p2A_Phi src dst a w) =
      algebraMap k (p2A_Estar k Λ q) (p2A_QG src dst a w) := by
  rw [p2A_Qct hζ src dst a w hq, p2A_CT_PhiL]

/-! ### The differential projector -/

/-- (tex 311–316) `Π(0) = 1`; for `d = 0` the empty product is one (`p2Y_empty_product`). -/
theorem p2A_Pi_eval_zero (d : ℕ) : (p2A_Pi k d).eval 0 = 1 := by
  rw [p2A_Pi, Polynomial.eval_prod]
  simp

/-- (tex 311–315) On the integer interval `[-d, d]` the polynomial
`Π(X) = ∏_{j=1}^{d} (1 - X²/j²)` vanishes at every nonzero integer (characteristic zero). -/
theorem p2A_Pi_eval_int [CharZero k] (d : ℕ) (r : ℤ) (hr : |r| ≤ (d : ℤ)) (h0 : r ≠ 0) :
    (p2A_Pi k d).eval (r : k) = 0 := by
  rw [p2A_Pi, Polynomial.eval_prod]
  have hmem : r.natAbs ∈ Finset.Icc 1 d := by
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h0)
    · have h1 : (r.natAbs : ℤ) = |r| := Int.natCast_natAbs r
      omega
  apply Finset.prod_eq_zero hmem
  have h1 : ((r.natAbs : ℕ) : k) ^ 2 = (r : k) ^ 2 := by
    have h2 : (((r.natAbs : ℕ) : ℤ) : k) ^ 2 = (r : k) ^ 2 := by
      rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rwa [Int.cast_natCast] at h2
  have h3 : ((r.natAbs : ℕ) : k) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr h0))
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h1, inv_mul_cancel₀ h3, sub_self]

omit [Fintype Λ] [DecidableEq Λ] [Fintype B] [NeZero q] in
/-- Powers of an operator on an eigenvector. -/
theorem p2A_pow_eigen {M : Type*} [AddCommGroup M] [Module k M] (T : Module.End k M) (x : M)
    (c : k) (h : T x = c • x) (n : ℕ) : (T ^ n) x = c ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ']

omit [Fintype Λ] [DecidableEq Λ] [Fintype B] [NeZero q] in
/-- A polynomial in an operator acts on an eigenvector by the value of the polynomial. -/
theorem p2A_aeval_eigen {M : Type*} [AddCommGroup M] [Module k M] (T : Module.End k M) (x : M)
    (c : k) (h : T x = c • x) (p : k[X]) : Polynomial.aeval T p x = p.eval c • x := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, LinearMap.add_apply, hp, hr, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, mul_apply_eq_comp,
      p2A_pow_eigen T x c h, Module.algebraMap_end_apply, smul_smul]

omit [Fintype Λ] [DecidableEq Λ] [Fintype B] [NeZero q] in
/-- A product of commuting operators acts on a simultaneous eigenvector by the product of the
eigenvalues. -/
theorem p2A_noncommProd_eigen {M ι : Type*} [AddCommGroup M] [Module k M] [DecidableEq ι]
    (f : ι → Module.End k M) (x : M) (c : ι → k) (s : Finset ι) :
    ∀ (comm : (s : Set ι).Pairwise (Function.onFun Commute f)), (∀ i ∈ s, f i x = c i • x) →
      s.noncommProd f comm x = (∏ i ∈ s, c i) • x := by
  induction s using Finset.induction_on with
  | empty =>
    intro comm _
    simp
  | insert a s ha ih =>
    intro comm h
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp,
      ih _ (fun i hi => h i (Finset.mem_insert_of_mem hi)), map_smul,
      h a (Finset.mem_insert_self a s), Finset.prod_insert ha, smul_smul, mul_comm]

/-- (tex 310–317) The projector acts on a Laurent monomial by the scalar `∏_v Π_v(r_v)`. -/
theorem p2A_projector_zmon (d : Λ → ℕ) (r : Λ → ℤ) :
    p2A_projector k d (p2A_zmon k r) =
      algebraMap k (p2A_L k Λ) (∏ v, (p2A_Pi k (d v)).eval (r v : k)) * p2A_zmon k r := by
  have hv : ∀ v ∈ (Finset.univ : Finset Λ), p2A_PiOp k d v (p2A_zmon k r) =
      (p2A_Pi k (d v)).eval (r v : k) • p2A_zmon k r := by
    intro v _
    rw [p2A_PiOp]
    apply p2A_aeval_eigen
    have h := p2A_delta_zmon k v r
    rw [p2A_delta_apply] at h
    rw [Algebra.smul_def, map_intCast]
    exact h
  have h := p2A_noncommProd_eigen (p2A_PiOp k d) (p2A_zmon k r)
    (fun v => (p2A_Pi k (d v)).eval (r v : k)) Finset.univ
    (fun v _ w _ _ => p2A_PiOp_commute k d v w) hv
  rw [Algebra.smul_def] at h
  exact h

/-- (tex 316–318) "The commuting operators `Π_v(δ_v)` satisfy
`∏_v Π_v(δ_v) Φ_G = CT_z Φ_G`" (characteristic zero). -/
theorem p2A_projector_CT [CharZero k] (src dst : B → Λ) (a : Λ → k) (w : B → k) :
    p2A_projector k (p2A_deg src dst) (p2A_Phi src dst a w) =
      algebraMap k (p2A_L k Λ) (p2A_CT (p2A_PhiL src dst a w)) := by
  classical
  rw [← p2A_laurent_PhiL, p2A_laurent_eq_sum, map_sum]
  have hbox := p2A_PhiL_inBox src dst a w
  have h1 : ∀ r ∈ (p2A_PhiL src dst a w).coeff.support,
      p2A_projector k (p2A_deg src dst)
        (algebraMap k (p2A_L k Λ) ((p2A_PhiL src dst a w).coeff r) * p2A_zmon k r) =
      if r = 0 then algebraMap k (p2A_L k Λ) ((p2A_PhiL src dst a w).coeff 0) else 0 := by
    intro r hr
    rw [← Algebra.smul_def, map_smul, p2A_projector_zmon]
    by_cases h0 : r = 0
    · subst h0
      simp [p2A_Pi_eval_zero, p2A_zmon_zero, Algebra.smul_def]
    · simp only [h0, ↓reduceIte]
      obtain ⟨v, hv⟩ : ∃ v, r v ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (funext h)
      have h2 : ∏ v, (p2A_Pi k (p2A_deg src dst v)).eval (r v : k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v)
          (p2A_Pi_eval_int _ _ (hbox r (Finsupp.mem_support_iff.mp hr) v) hv)
      rw [h2, map_zero, zero_mul, smul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', p2A_CT]
  by_cases h0 : (0 : Λ → ℤ) ∈ (p2A_PhiL src dst a w).coeff.support
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    rw [Finsupp.notMem_support_iff.mp h0, map_zero]

/-- (Theorem `thm:kummer`), (eq:vertex-projector): the differential representation of the
normalized trace, `Q_G = [∏_{v ∈ Λ} ∏_{j=1}^{d_v} (1 - δ_v²/j²)] Φ_G` (characteristic zero). -/
theorem p2A_projector_formula [CharZero k] (src dst : B → Λ) (a : Λ → k) (w : B → k) :
    p2A_projector k (p2A_deg src dst) (p2A_Phi src dst a w) =
      algebraMap k (p2A_L k Λ) (p2A_QG src dst a w) := by
  rw [p2A_projector_CT, p2A_CT_PhiL]

/-- (eq:Qct), (eq:vertex-projector): on `Φ_G` the differential projector is the normalized
trace. -/
theorem p2A_projector_eq_Tq [CharZero k] (hζ : IsPrimitiveRoot ζ q) (src dst : B → Λ)
    (a : Λ → k) (w : B → k) (hq : ∀ v, p2A_deg src dst v < q) :
    p2A_projector k (p2A_deg src dst) (p2A_Phi src dst a w) =
      ((p2A_Tq k Λ q (p2A_Phi src dst a w) : p2A_Estar k Λ q) : p2A_L k Λ) := by
  rw [p2A_projector_formula, p2A_trace_formula hζ src dst a w hq]
  rfl

/-! ### The explicit formula -/

omit [Fintype Λ] [DecidableEq Λ] [NeZero q] in
/-- The support of the part of a Laurent polynomial with exponents divisible by `q`. -/
theorem p2A_qpart_support [DecidablePred fun r : Λ → ℤ => ∀ v, (q : ℤ) ∣ r v]
    (f : AddMonoidAlgebra k (Λ → ℤ)) :
    (p2A_qpart q f).coeff.support = f.coeff.support.filter (fun r => ∀ v, (q : ℤ) ∣ r v) := by
  unfold p2A_qpart
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter]
  congr

omit [DecidableEq Λ] [NeZero q] in
/-- If the exponents of `f` satisfy `|r_v| ≤ d_v < q`, the part of `f` with exponents divisible
by `q` is its constant term. -/
theorem p2A_qpart_inBox (d : Λ → ℕ) (hd : ∀ v, d v < q) (f : AddMonoidAlgebra k (Λ → ℤ))
    (hf : p2A_InBox d f) : p2A_qpart q f = AddMonoidAlgebra.single 0 (f.coeff 0) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext r
  unfold p2A_qpart
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hr : r = 0
  · subst hr
    simp
  · have hr2 : ¬ (0 = r) := fun h => hr h.symm
    simp only [hr2, ↓reduceIte]
    split_ifs with hP
    · by_contra hne
      apply hr
      funext v
      have h2 := hf r hne v
      exact Int.eq_zero_of_abs_lt_dvd (hP v) (lt_of_le_of_lt h2 (by exact_mod_cast hd v))
    · rfl

/-- The character sum over `(ℤ/q)^Λ` factors over the vertices. -/
theorem p2A_charsum_prod (ζ : k) (r : Λ → ℤ) :
    ∑ j : Λ → ZMod q, ∏ v, (ζ ^ (j v).val) ^ r v =
      ∏ v, ∑ i ∈ Finset.range q, (ζ ^ i) ^ r v := by
  rw [← Fintype.prod_sum (fun v (a : ZMod q) => (ζ ^ a.val) ^ r v)]
  apply Finset.prod_congr rfl
  intro v _
  exact p2A_sum_zmod q (fun i => (ζ ^ i) ^ r v)

/-- (tex 323) "We can set all `z_v = 1` in the sum of its Laurent polynomial conjugates": the
sum over the phases `j ∈ (ℤ/q)^Λ` of the values of a Laurent polynomial `f` at
`z_v = ζ^{j_v}` is `q^V` times the sum of the coefficients of its part with exponents divisible
by `q`. -/
theorem p2A_sum_phases (hζ : IsPrimitiveRoot ζ q) (f : AddMonoidAlgebra k (Λ → ℤ)) :
    ∑ j : Λ → ZMod q, ∑ r ∈ f.coeff.support, f.coeff r * ∏ v, (ζ ^ (j v).val) ^ r v =
      (q : k) ^ Fintype.card Λ * ∑ r ∈ (p2A_qpart q f).coeff.support, f.coeff r := by
  classical
  rw [Finset.sum_comm, p2A_qpart_support, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.mul_sum, p2A_charsum_prod]
  simp only [p2A_root_sum hζ]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  by_cases h : ∀ v, (q : ℤ) ∣ r v
  · simp only [h, implies_true, ↓reduceIte]
    ring
  · simp only [h, ↓reduceIte, mul_zero]

omit [DecidableEq Λ] in
/-- The value `∏_v c_v^{r_v}` of the Laurent monomial `z^r` at the point `z = c`. -/
theorem p2A_cmon_add (c : Λ → k) (hc : ∀ v, c v ≠ 0) (r s : Λ → ℤ) :
    ∏ v, c v ^ (r + s) v = (∏ v, c v ^ r v) * ∏ v, c v ^ s v := by
  simp only [Pi.add_apply, zpow_add₀ (hc _), Finset.prod_mul_distrib]

/-- The value of `z_v^n` at the point `z = c`. -/
theorem p2A_cmon_smul_single (c : Λ → k) (v : Λ) (n : ℤ) :
    ∏ u, c u ^ ((n • Pi.single v (1 : ℤ) : Λ → ℤ) u) = c v ^ n := by
  rw [Finset.prod_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- The value of `z_v` at the point `z = c`. -/
theorem p2A_cmon_single (c : Λ → k) (v : Λ) :
    ∏ u, c u ^ ((Pi.single v (1 : ℤ) : Λ → ℤ) u) = c v := by
  have h := p2A_cmon_smul_single c v 1
  rwa [one_smul, zpow_one] at h

omit [DecidableEq Λ] in
/-- The evaluation of Laurent polynomials at a point `z = c` with nonzero coordinates. -/
def p2A_evalAt (c : Λ → k) (hc : ∀ v, c v ≠ 0) : AddMonoidAlgebra k (Λ → ℤ) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Λ → ℤ)
    { toFun := fun r => ∏ v, c v ^ (Multiplicative.toAdd r) v
      map_one' := by simp
      map_mul' := fun r s => p2A_cmon_add c hc _ _ }

omit [DecidableEq Λ] in
/-- The evaluation of a monomial. -/
theorem p2A_evalAt_single (c : Λ → k) (hc : ∀ v, c v ≠ 0) (r : Λ → ℤ) (x : k) :
    p2A_evalAt c hc (AddMonoidAlgebra.single r x) = x * ∏ v, c v ^ r v := by
  rw [p2A_evalAt, AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

omit [DecidableEq Λ] in
/-- The evaluation of a Laurent polynomial is the sum of the values of its monomials. -/
theorem p2A_evalAt_eq_sum (c : Λ → k) (hc : ∀ v, c v ≠ 0) (f : AddMonoidAlgebra k (Λ → ℤ)) :
    p2A_evalAt c hc f = ∑ r ∈ f.coeff.support, f.coeff r * ∏ v, c v ^ r v := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => p2A_evalAt_single c hc r _

/-- The value of `Φ_G` at a point `z = c` with nonzero coordinates. -/
theorem p2A_evalAt_PhiL (c : Λ → k) (hc : ∀ v, c v ≠ 0) (src dst : B → Λ) (a : Λ → k)
    (w : B → k) :
    p2A_evalAt c hc (p2A_PhiL src dst a w) =
      (∏ v, (1 + a v * (c v ^ p2A_deg src dst v)⁻¹)) *
        ∏ b, (1 + c (src b) + c (dst b) + w b * c (src b) * c (dst b)) := by
  unfold p2A_PhiL
  rw [map_mul, map_prod, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rw [map_add, map_one, p2A_evalAt_single, p2A_cmon_smul_single, zpow_neg, zpow_natCast]
  · apply Finset.prod_congr rfl
    intro b _
    rw [map_add, map_add, map_add, map_one, p2A_evalAt_single, p2A_evalAt_single,
      p2A_evalAt_single, p2A_cmon_add c hc, p2A_cmon_single, p2A_cmon_single, one_mul,
      one_mul, mul_assoc]

/-- (eq:explicitQ) The explicit formula:
`Q_G = q^{-V} Σ_{j ∈ (ℤ/q)^Λ} ∏_v (1 + a_v ζ^{-d_v j_v})
  ∏_b (1 + ζ^{j_{src b}} + ζ^{j_{dst b}} + w_b ζ^{j_{src b} + j_{dst b}})`
for every order `q` exceeding all the degrees. -/
theorem p2A_explicit_formula (hζ : IsPrimitiveRoot ζ q) (src dst : B → Λ) (a : Λ → k)
    (w : B → k) (hq : ∀ v, p2A_deg src dst v < q) :
    p2A_QG src dst a w = ((q : k)⁻¹) ^ Fintype.card Λ * p2A_explicit q ζ src dst a w := by
  classical
  have hq0 : (q : k) ≠ 0 := (hζ.neZero').ne
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne q)
  have h1 : p2A_explicit q ζ src dst a w = ∑ j : Λ → ZMod q,
      ∑ r ∈ (p2A_PhiL src dst a w).coeff.support,
        (p2A_PhiL src dst a w).coeff r * ∏ v, (ζ ^ (j v).val) ^ r v := by
    unfold p2A_explicit
    apply Finset.sum_congr rfl
    intro j _
    rw [← p2A_evalAt_eq_sum (fun v => ζ ^ (j v).val) (fun v => pow_ne_zero _ hζ0),
      p2A_evalAt_PhiL]
    congr 1
    · apply Finset.prod_congr rfl
      intro v _
      rw [← pow_mul, mul_comm (j v).val]
    · apply Finset.prod_congr rfl
      intro b _
      rw [pow_add, mul_assoc]
  have h2 : ∑ r ∈ (p2A_qpart q (p2A_PhiL src dst a w)).coeff.support,
      (p2A_PhiL src dst a w).coeff r = (p2A_PhiL src dst a w).coeff 0 := by
    rw [p2A_qpart_inBox (p2A_deg src dst) hq _ (p2A_PhiL_inBox src dst a w),
      AddMonoidAlgebra.coeff_single]
    by_cases h0 : (p2A_PhiL src dst a w).coeff 0 = 0
    · rw [h0, Finsupp.single_zero, Finsupp.support_zero, Finset.sum_empty]
    · rw [Finsupp.support_single _ h0, Finset.sum_singleton]
  rw [h1, p2A_sum_phases hζ, h2, ← p2A_CT, p2A_CT_PhiL, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hq0, one_pow, one_mul]

end

end Ising3D
