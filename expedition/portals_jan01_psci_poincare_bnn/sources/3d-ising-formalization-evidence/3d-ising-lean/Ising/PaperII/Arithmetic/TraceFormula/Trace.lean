import Ising.PaperII.Arithmetic.TraceFormula.Galois

set_option autoImplicit false

/-!
# Stage P2A: the projection formula (eq:projection)

For a field `k` with a primitive `q`-th root of unity `ζ` and a finite vertex type `Λ`:

* the roots-of-unity filter of tex 36–45, `q⁻¹ Σ_j (ζ^j z)^r = z^r` if `q ∣ r` and `0`
  otherwise (`p2A_phase_average`);
* the trace of `L_G/E_G^*` is the sum over the automorphisms `σ_j`
  (`p2A_trace_eq_sum_sigma`);
* the projection formula (eq:projection) for the normalized trace `T_q = q^{-V} Tr` on every
  Laurent monomial `z^r`, `r ∈ ℤ^Λ`, in its two forms (`p2A_trace_zmon_charsum`,
  `p2A_trace_zmon`);
* by linearity, `T_q` on a Laurent polynomial keeps the part whose exponents are divisible by
  `q` (`p2A_Tq_laurent`), and it is the constant term when the exponents lie in a box
  `|r_v| ≤ d_v < q` (`p2A_Tq_laurent_inBox`).
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

/-- The character sum `Σ_{j=0}^{q-1} ζ^{jr}` is `q` if `q ∣ r` and `0` otherwise. -/
theorem p2A_root_sum {K : Type*} [Field K] {q : ℕ} [NeZero q] {ζ : K}
    (hζ : IsPrimitiveRoot ζ q) (r : ℤ) :
    ∑ j ∈ Finset.range q, (ζ ^ j) ^ r = if (q : ℤ) ∣ r then (q : K) else 0 := by
  have h1 : ∀ j : ℕ, (ζ ^ j) ^ r = (ζ ^ r) ^ j := by
    intro j
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  simp only [h1]
  by_cases h : (q : ℤ) ∣ r
  · simp only [h, ↓reduceIte]
    rw [(hζ.zpow_eq_one_iff_dvd r).mpr h]
    simp
  · simp only [h, ↓reduceIte]
    have h2 : ζ ^ r ≠ 1 := fun h3 => h ((hζ.zpow_eq_one_iff_dvd r).mp h3)
    have h3 : (ζ ^ r - 1) * ∑ j ∈ Finset.range q, (ζ ^ r) ^ j = 0 := by
      rw [mul_geom_sum, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hζ.pow_eq_one, one_zpow, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)

/-- A sum over the residues modulo `q` is the sum over their representatives `0, …, q - 1`. -/
theorem p2A_sum_zmod (q : ℕ) [NeZero q] {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ a : ZMod q, f a.val = ∑ i ∈ Finset.range q, f i := by
  refine Finset.sum_nbij' (fun a => a.val) (fun i => (i : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro i _
    exact Finset.mem_univ _
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro i hi
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro a _
    rfl

/-- (tex 36–45) The roots-of-unity filter: for a primitive `q`-th root of unity `ζ`,
`q⁻¹ Σ_{j=0}^{q-1} (ζ^j z)^r = z^r` if `q ∣ r`, and `0` otherwise (`r ∈ ℤ`). -/
theorem p2A_phase_average {K : Type*} [Field K] {q : ℕ} [NeZero q] {ζ : K}
    (hζ : IsPrimitiveRoot ζ q) (z : K) (r : ℤ) :
    (q : K)⁻¹ * ∑ j ∈ Finset.range q, (ζ ^ j * z) ^ r = if (q : ℤ) ∣ r then z ^ r else 0 := by
  have hq : (q : K) ≠ 0 := (hζ.neZero').ne
  have h1 : ∀ j : ℕ, (ζ ^ j * z) ^ r = (ζ ^ j) ^ r * z ^ r := fun j => mul_zpow _ _ _
  simp only [h1]
  rw [← Finset.sum_mul, p2A_root_sum hζ]
  by_cases h : (q : ℤ) ∣ r
  · simp only [h, ↓reduceIte]
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · simp only [h, ↓reduceIte, zero_mul, mul_zero]

variable {k : Type*} [Field k] {Λ : Type*} [Fintype Λ] {q : ℕ} [NeZero q] {ζ : k}

/-- The Laurent monomial with exponent `r` and coefficient `c` goes to `c z^r`. -/
theorem p2A_laurent_single (r : Λ → ℤ) (c : k) :
    p2A_laurent k Λ (AddMonoidAlgebra.single r c) =
      algebraMap k (p2A_L k Λ) c * p2A_zmon k r := by
  rw [p2A_laurent, AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

/-- A Laurent polynomial is the sum of its monomials `c_r z^r` in `L_G`. -/
theorem p2A_laurent_eq_sum (f : AddMonoidAlgebra k (Λ → ℤ)) :
    p2A_laurent k Λ f =
      ∑ r ∈ f.coeff.support, algebraMap k (p2A_L k Λ) (f.coeff r) * p2A_zmon k r := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => p2A_laurent_single r _

omit [Fintype Λ] in
/-- The image of a monomial `c X^e` in `L_G` is `c` times the image of `X^e`. -/
theorem p2A_algebraMap_monomial (e : Λ →₀ ℕ) (c : k) :
    algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.monomial e c) =
      algebraMap k (p2A_L k Λ) c *
        algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.monomial e 1) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial Λ k) (p2A_L k Λ), ← map_mul,
    MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]

/-- For a non-negative exponent vector the Laurent monomial is the image of a monomial of the
polynomial ring. -/
theorem p2A_zmon_natCast (e : Λ →₀ ℕ) :
    p2A_zmon k (fun v => (e v : ℤ)) =
      algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.monomial e 1) := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, p2A_zmon]
  apply Finset.prod_congr rfl
  intro v _
  rw [zpow_natCast, map_pow]
  rfl

/-- The Laurent monomials `z^r`, `r ∈ ℤ^Λ`, are linearly independent over `k`: the Laurent
polynomial ring embeds in `L_G`. -/
theorem p2A_laurent_injective : Function.Injective (p2A_laurent k Λ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hne (AddMonoidAlgebra.coeff_eq_zero.mp h)
  obtain ⟨r₀, hr₀⟩ := hs
  let N : Λ → ℤ := fun v => ∑ r ∈ f.coeff.support, |r v|
  have hN : ∀ r ∈ f.coeff.support, ∀ v, 0 ≤ r v + N v := by
    intro r hr v
    have h1 : |r v| ≤ N v :=
      Finset.single_le_sum (f := fun r : Λ → ℤ => |r v|) (fun _ _ => abs_nonneg _) hr
    have h2 := neg_abs_le (r v)
    linarith
  let e : (Λ → ℤ) → (Λ →₀ ℕ) := fun r =>
    Finsupp.equivFunOnFinite.symm fun v => (r v + N v).toNat
  have hev : ∀ r v, e r v = (r v + N v).toNat := fun r v => rfl
  have he : ∀ r ∈ f.coeff.support, ∀ r' ∈ f.coeff.support, e r = e r' → r = r' := by
    intro r hr r' hr' h
    funext v
    have h1 := DFunLike.congr_fun h v
    rw [hev, hev] at h1
    have h2 := hN r hr v
    have h3 := hN r' hr' v
    omega
  let P : MvPolynomial Λ k := ∑ r ∈ f.coeff.support, MvPolynomial.monomial (e r) (f.coeff r)
  have hP : algebraMap (MvPolynomial Λ k) (p2A_L k Λ) P = 0 := by
    have h1 : algebraMap (MvPolynomial Λ k) (p2A_L k Λ) P =
        p2A_laurent k Λ f * p2A_zmon k N := by
      rw [p2A_laurent_eq_sum, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [mul_assoc, ← p2A_zmon_add]
      have h2 : r + N = fun v => ((e r v : ℕ) : ℤ) := by
        funext v
        rw [hev, Pi.add_apply]
        exact (Int.toNat_of_nonneg (hN r hr v)).symm
      rw [h2, p2A_zmon_natCast, p2A_algebraMap_monomial]
    rw [h1, hf, zero_mul]
  have hP0 : P = 0 :=
    IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ) (by rw [hP, map_zero])
  have hc : P.coeff (e r₀) = f.coeff r₀ := by
    simp only [P, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r hr hne
      have h1 : e r ≠ e r₀ := fun h => hne (he r hr r₀ hr₀ h)
      simp only [h1, ↓reduceIte]
    · intro h
      exact absurd hr₀ h
  rw [hP0] at hc
  exact (Finsupp.mem_support_iff.mp hr₀) (by simpa using hc.symm)

/-- (tex 206–219) The trace of `L_G/E_G^*` is the sum of the conjugates under the
automorphisms `σ_j`, `j ∈ (ℤ/q)^Λ`. -/
theorem p2A_trace_eq_sum_sigma [DecidableEq Λ] (hζ : IsPrimitiveRoot ζ q) (x : p2A_L k Λ) :
    ((Algebra.trace (p2A_Estar k Λ q) (p2A_L k Λ) x : p2A_Estar k Λ q) : p2A_L k Λ) =
      ∑ j : Λ → ZMod q, p2A_sigma k hζ j x := by
  have := p2A_finiteDimensional k Λ q
  have := p2A_isGalois (Λ := Λ) hζ
  have h := trace_eq_sum_automorphisms (K := p2A_Estar k Λ q) (L := p2A_L k Λ) x
  rw [show ((Algebra.trace (p2A_Estar k Λ q) (p2A_L k Λ) x : p2A_Estar k Λ q) : p2A_L k Λ) =
    algebraMap (p2A_Estar k Λ q) (p2A_L k Λ) (Algebra.trace _ _ x) from rfl, h]
  symm
  exact Fintype.sum_equiv (Equiv.ofBijective (p2A_sigma k hζ (Λ := Λ))
    ⟨p2A_sigma_injective hζ, p2A_sigma_surjective hζ⟩) _ _ (fun j => rfl)

/-- The normalized trace `T_q`, read in `L_G`. -/
theorem p2A_Tq_coe (q : ℕ) (x : p2A_L k Λ) :
    ((p2A_Tq k Λ q x : p2A_Estar k Λ q) : p2A_L k Λ) =
      ((q : p2A_L k Λ)⁻¹) ^ Fintype.card Λ *
        ((Algebra.trace (p2A_Estar k Λ q) (p2A_L k Λ) x : p2A_Estar k Λ q) : p2A_L k Λ) := by
  rfl

/-- The normalized trace is `k`-linear. -/
theorem p2A_Tq_sum (q : ℕ) {ι : Type*} (s : Finset ι) (c : ι → k) (x : ι → p2A_L k Λ) :
    p2A_Tq k Λ q (∑ i ∈ s, algebraMap k (p2A_L k Λ) (c i) * x i) =
      ∑ i ∈ s, algebraMap k (p2A_Estar k Λ q) (c i) * p2A_Tq k Λ q (x i) := by
  unfold p2A_Tq
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : algebraMap k (p2A_L k Λ) (c i) * x i =
      algebraMap k (p2A_Estar k Λ q) (c i) • x i := by
    rw [Algebra.smul_def]
    rfl
  rw [h, map_smul, smul_eq_mul]
  ring

/-- (eq:projection), first line: `q^{-V} Tr(z^r) = z^r ∏_v (q⁻¹ Σ_{j=0}^{q-1} ζ^{j r_v})`. -/
theorem p2A_trace_zmon_charsum (hζ : IsPrimitiveRoot ζ q) (r : Λ → ℤ) :
    ((p2A_Tq k Λ q (p2A_zmon k r) : p2A_Estar k Λ q) : p2A_L k Λ) =
      p2A_zmon k r * ∏ v, algebraMap k (p2A_L k Λ)
        ((q : k)⁻¹ * ∑ j ∈ Finset.range q, (ζ ^ j) ^ r v) := by
  classical
  rw [p2A_Tq_coe, p2A_trace_eq_sum_sigma hζ]
  simp only [p2A_sigma_zmon]
  rw [← Finset.sum_mul, ← map_sum]
  have h1 : ∑ j : Λ → ZMod q, ∏ v, (ζ ^ (j v).val) ^ r v =
      ∏ v, ∑ i ∈ Finset.range q, (ζ ^ i) ^ r v := by
    rw [← Fintype.prod_sum (fun v (a : ZMod q) => (ζ ^ a.val) ^ r v)]
    apply Finset.prod_congr rfl
    intro v _
    exact p2A_sum_zmod q (fun i => (ζ ^ i) ^ r v)
  rw [h1, ← map_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_mul,
    map_pow, map_inv₀, map_natCast]
  ring

/-- (eq:projection) The projection formula: for every exponent vector `r ∈ ℤ^Λ`,
`q^{-V} Tr_{L_G/E_G^*}(z^r) = z^r` if `q ∣ r_v` for every `v`, and `0` otherwise. -/
theorem p2A_trace_zmon (hζ : IsPrimitiveRoot ζ q) (r : Λ → ℤ) :
    ((p2A_Tq k Λ q (p2A_zmon k r) : p2A_Estar k Λ q) : p2A_L k Λ) =
      if ∀ v, (q : ℤ) ∣ r v then p2A_zmon k r else 0 := by
  rw [p2A_trace_zmon_charsum hζ]
  have h1 : ∀ v, algebraMap k (p2A_L k Λ) ((q : k)⁻¹ * ∑ j ∈ Finset.range q, (ζ ^ j) ^ r v) =
      if (q : ℤ) ∣ r v then 1 else 0 := by
    intro v
    have h2 := p2A_phase_average hζ 1 (r v)
    simp only [mul_one, one_zpow] at h2
    rw [h2]
    split_ifs <;> simp
  simp only [h1]
  rw [Fintype.prod_boole]
  split_ifs <;> simp

/-- (eq:projection), by linearity: the normalized trace of a Laurent polynomial is its part with
all exponents divisible by `q`. -/
theorem p2A_Tq_laurent (hζ : IsPrimitiveRoot ζ q) (f : AddMonoidAlgebra k (Λ → ℤ)) :
    ((p2A_Tq k Λ q (p2A_laurent k Λ f) : p2A_Estar k Λ q) : p2A_L k Λ) =
      p2A_laurent k Λ (p2A_qpart q f) := by
  classical
  rw [p2A_laurent_eq_sum f, p2A_Tq_sum, p2A_laurent_eq_sum (p2A_qpart q f)]
  have hsupp : (p2A_qpart q f).coeff.support =
      f.coeff.support.filter (fun r => ∀ v, (q : ℤ) ∣ r v) := by
    unfold p2A_qpart
    rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter]
    congr
  have hco : ∀ r, (∀ v, (q : ℤ) ∣ r v) → (p2A_qpart q f).coeff r = f.coeff r := by
    intro r hr
    unfold p2A_qpart
    rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
    simp only [hr, implies_true, ↓reduceIte]
  rw [hsupp, Finset.sum_filter, AddSubmonoidClass.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro r _
  rw [MulMemClass.coe_mul, p2A_trace_zmon hζ]
  by_cases h : ∀ v, (q : ℤ) ∣ r v
  · simp only [h, implies_true, ↓reduceIte]
    rw [hco r h]
    rfl
  · simp only [h, ↓reduceIte, mul_zero]

/-- (tex 288–295) If the exponents of a Laurent polynomial `f` satisfy `|r_v| ≤ d_v < q`, the
normalized trace extracts its constant term: `q^{-V} Tr f = CT_z f`. -/
theorem p2A_Tq_laurent_inBox (hζ : IsPrimitiveRoot ζ q) (d : Λ → ℕ) (hd : ∀ v, d v < q)
    (f : AddMonoidAlgebra k (Λ → ℤ)) (hf : p2A_InBox d f) :
    p2A_Tq k Λ q (p2A_laurent k Λ f) = algebraMap k (p2A_Estar k Λ q) (p2A_CT f) := by
  classical
  apply Subtype.ext
  rw [p2A_Tq_laurent hζ]
  have h1 : p2A_qpart q f = AddMonoidAlgebra.single 0 (f.coeff 0) := by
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
  rw [h1, p2A_laurent_single, p2A_zmon_zero, mul_one, p2A_CT]
  rfl

end

end Ising3D
