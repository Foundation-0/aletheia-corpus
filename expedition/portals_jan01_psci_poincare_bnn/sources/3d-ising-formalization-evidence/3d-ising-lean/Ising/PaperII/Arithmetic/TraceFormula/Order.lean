import Ising.PaperII.Arithmetic.TraceFormula.Main

set_option autoImplicit false

/-!
# Stage P2A: the least order of the phase average

The remarks on the order at the start of §3.1 of Paper II (tex 46–59), and the sharpness part
of Theorem `thm:trace4` in its general form:

* for exponents in `[-d, d]` the average over `q` phases keeps only `r = 0` iff `q > d`
  (`p2A_order_iff`); seven is least for degree six (`p2A_seven_least`), and with `q = d` phases
  the exponent `r = d` is retained (`p2A_degree_retains`, `p2A_six_retains`);
* for a graph the least common order is `1 + max_v d_v` (`p2A_order_graph`), which is `2d + 1`
  on a hypercubic lattice of coordination number `2d` (`p2A_order_hypercubic`);
* for `Φ_G` itself, on a graph without loops and with `t` transcendental over a field
  containing the other parameters, the normalized trace `T_q Φ_G` is the constant term
  `CT_z Φ_G` if and only if `q` exceeds every degree (`p2A_Tq_eq_CT_iff`); the proof of the
  paper uses the coefficient `binom(d_v, q)` of `z_v^q` at `t = 0`
  (`p2A_PhiL_coeff_single`).
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ### Exponents in an interval -/

/-- (tex 46–53) For exponents `r ∈ [-d, d]`, the average over `q ≥ 1` phases retains only the
constant term `r = 0` if and only if `q > d`. -/
theorem p2A_order_iff (q d : ℕ) (hq : 0 < q) :
    (∀ r : ℤ, |r| ≤ (d : ℤ) → (q : ℤ) ∣ r → r = 0) ↔ d < q := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 := h (q : ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg q)]; exact_mod_cast hcon)
      (dvd_refl _)
    omega
  · intro h r hr hdvd
    exact Int.eq_zero_of_abs_lt_dvd hdvd (lt_of_le_of_lt hr (by exact_mod_cast h))

/-- (tex 46–47) "The exponent `r` takes every integer value from `-6` to `6`. Thus seven is the
least order for which the average retains only the constant term." -/
theorem p2A_seven_least (q : ℕ) (hq : 0 < q) :
    (∀ r : ℤ, |r| ≤ 6 → (q : ℤ) ∣ r → r = 0) ↔ 7 ≤ q := by
  have h := p2A_order_iff q 6 hq
  exact_mod_cast h

/-- (tex 48) With `q = d` phases the exponent `r = d` is retained: the average of `z^d` over
the `d` phases is `z^d`. -/
theorem p2A_degree_retains {K : Type*} [Field K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) (z : K) :
    (d : K)⁻¹ * ∑ j ∈ Finset.range d, (ζ ^ j * z) ^ (d : ℤ) = z ^ (d : ℤ) := by
  have h := p2A_phase_average hζ z (d : ℤ)
  simp only [dvd_refl, ↓reduceIte] at h
  exact h

/-- (tex 48) "Six phases would retain `r = 6`." -/
theorem p2A_six_retains {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 6) (z : K) :
    (6 : K)⁻¹ * ∑ j ∈ Finset.range 6, (ζ ^ j * z) ^ (6 : ℤ) = z ^ (6 : ℤ) := by
  have h := p2A_degree_retains (d := 6) hζ z
  exact_mod_cast h

/-- (tex 51–53) "At a vertex of degree `d_v` the exponents range from `-d_v` to `d_v`. The
least common order for the whole graph is therefore `1 + max_v d_v`." -/
theorem p2A_order_graph {Λ : Type*} [Fintype Λ] (d : Λ → ℕ) (q : ℕ) (hq : 0 < q) :
    (∀ v, ∀ r : ℤ, |r| ≤ (d v : ℤ) → (q : ℤ) ∣ r → r = 0) ↔ 1 + Finset.univ.sup d ≤ q := by
  have h1 : (∀ v, ∀ r : ℤ, |r| ≤ (d v : ℤ) → (q : ℤ) ∣ r → r = 0) ↔ ∀ v, d v < q :=
    forall_congr' fun v => p2A_order_iff q (d v) hq
  have h2 : 1 + Finset.univ.sup d ≤ q ↔ Finset.univ.sup d < q := by omega
  rw [h1, h2, Finset.sup_lt_iff (by simpa using hq)]
  simp

/-- (tex 53–55) "On a hypercubic lattice of coordination number `2d` this is `2d + 1`, giving
five, seven and nine in two, three and four dimensions." -/
theorem p2A_order_hypercubic (dim q : ℕ) (hq : 0 < q) :
    (∀ r : ℤ, |r| ≤ ((2 * dim : ℕ) : ℤ) → (q : ℤ) ∣ r → r = 0) ↔ 2 * dim + 1 ≤ q := by
  rw [p2A_order_iff q (2 * dim) hq]
  omega

/-! ### Sharpness for `Φ_G` -/

section Sharp

variable {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B]

/-- The coefficients of `Φ_G` as sums over the spin sets and the endpoint variables. -/
theorem p2A_PhiL_coeff [DecidableEq B] {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R)
    (w : B → R) (r : Λ → ℤ) :
    (p2A_PhiL src dst a w).coeff r = ∑ S : Finset Λ, ∑ η : B → Bool × Bool,
      if p2A_expo src dst S η = r then p2A_wt a w S η else 0 := by
  rw [p2A_PhiL_expand]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

omit [Fintype Λ] [DecidableEq Λ] in
/-- The weights are natural in the coefficient ring. -/
theorem p2A_wt_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (a : Λ → R)
    (w : B → R) (T : Finset Λ) (η : B → Bool × Bool) :
    g (p2A_wt a w T η) = p2A_wt (fun v => g (a v)) (fun b => g (w b)) T η := by
  unfold p2A_wt
  rw [map_mul, map_prod, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  split_ifs
  · rfl
  · exact map_one g

/-- The coefficients of `Φ_G` are natural in the coefficient ring. -/
theorem p2A_PhiL_coeff_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (src dst : B → Λ) (a : Λ → R) (w : B → R) (r : Λ → ℤ) :
    g ((p2A_PhiL src dst a w).coeff r) =
      (p2A_PhiL src dst (fun v => g (a v)) (fun b => g (w b))).coeff r := by
  classical
  rw [p2A_PhiL_coeff, p2A_PhiL_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro η _
  split_ifs
  · exact p2A_wt_map g a w T η
  · exact map_zero g

/-- At zero vertex activities only the empty spin set contributes to `Φ_G`. -/
theorem p2A_PhiL_coeff_zero_act [DecidableEq B] {R : Type*} [CommRing R] (src dst : B → Λ)
    (w : B → R) (r : Λ → ℤ) :
    (p2A_PhiL src dst (fun _ => 0) w).coeff r = ∑ η : B → Bool × Bool,
      if p2A_expo src dst ∅ η = r then
        ∏ b, (if (η b).1 = true ∧ (η b).2 = true then w b else 1) else 0 := by
  rw [p2A_PhiL_coeff, Finset.sum_eq_single (∅ : Finset Λ)]
  · apply Finset.sum_congr rfl
    intro η _
    simp [p2A_wt]
  · intro T _ hT
    obtain ⟨u, hu⟩ := Finset.nonempty_of_ne_empty hT
    apply Finset.sum_eq_zero
    intro η _
    have h : p2A_wt (fun _ => (0 : R)) w T η = 0 := by
      unfold p2A_wt
      rw [Finset.prod_eq_zero hu rfl, zero_mul]
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype Λ] in
/-- On a graph without loops, the exponent of the term of the empty spin set selected by `η` is
`n e_v` iff every incidence switched on by `η` is at `v` and there are `n` of them. -/
theorem p2A_expo_empty_iff (src dst : B → Λ) (hloop : ∀ b, src b ≠ dst b)
    (η : B → Bool × Bool) (v : Λ) (n : ℕ) :
    p2A_expo src dst ∅ η = (n : ℤ) • Pi.single v (1 : ℤ) ↔
      (∀ b, (η b).1 = true → src b = v) ∧ (∀ b, (η b).2 = true → dst b = v) ∧
        (Finset.univ.filter fun b => (η b).1 = true ∨ (η b).2 = true).card = n := by
  have hoff : (∀ u, u ≠ v → p2A_expo src dst ∅ η u = 0) ↔
      (∀ b, (η b).1 = true → src b = v) ∧ (∀ b, (η b).2 = true → dst b = v) := by
    constructor
    · intro h
      constructor
      · intro b hb
        by_contra hne
        have h1 := (p2A_expo_eq_zero_iff src dst ∅ η (src b)).mp (h _ hne) b
        exact absurd ((h1.1 rfl).mp hb) (Finset.notMem_empty _)
      · intro b hb
        by_contra hne
        have h1 := (p2A_expo_eq_zero_iff src dst ∅ η (dst b)).mp (h _ hne) b
        exact absurd ((h1.2 rfl).mp hb) (Finset.notMem_empty _)
    · rintro ⟨h1, h2⟩ u hu
      rw [p2A_expo_eq_zero_iff]
      intro b
      constructor
      · intro hs
        constructor
        · intro hx
          exact absurd (hs.symm.trans (h1 b hx)) hu
        · intro hmem
          exact absurd hmem (Finset.notMem_empty _)
      · intro hs
        constructor
        · intro hy
          exact absurd (hs.symm.trans (h2 b hy)) hu
        · intro hmem
          exact absurd hmem (Finset.notMem_empty _)
  have hon : (∀ b, (η b).1 = true → src b = v) → (∀ b, (η b).2 = true → dst b = v) →
      p2A_expo src dst ∅ η v =
        ((Finset.univ.filter fun b => (η b).1 = true ∨ (η b).2 = true).card : ℤ) := by
    intro h1 h2
    unfold p2A_expo
    rw [Finset.card_filter]
    push_cast
    simp only [Finset.notMem_empty, ↓reduceIte, sub_zero]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hx : (η b).1 = true <;> by_cases hy : (η b).2 = true
    · exact absurd ((h1 b hx).trans (h2 b hy).symm) (hloop b)
    · have h3 := h1 b hx
      simp [hx, hy, h3]
    · have h3 := h2 b hy
      simp [hx, hy, h3]
    · simp [hx, hy]
  constructor
  · intro h
    have h3 : ∀ u, u ≠ v → p2A_expo src dst ∅ η u = 0 := by
      intro u hu
      rw [h]
      simp [hu]
    obtain ⟨h1, h2⟩ := hoff.mp h3
    refine ⟨h1, h2, ?_⟩
    have h4 := hon h1 h2
    rw [h] at h4
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h4
    exact_mod_cast h4.symm
  · rintro ⟨h1, h2, h3⟩
    funext u
    by_cases hu : u = v
    · subst hu
      rw [hon h1 h2, h3]
      simp
    · rw [hoff.mpr ⟨h1, h2⟩ u hu]
      simp [hu]

/-- (Appendix H.1, proof of `thm:trace4`) At zero vertex activities (`t = 0`), on a graph
without loops, the coefficient of `z_v^n` in `Φ_G` is the binomial coefficient
`binom(d_v, n)`: "the remaining polynomial is `(1 + z_v)^{d_v}`". -/
theorem p2A_PhiL_coeff_single {R : Type*} [CommRing R] (src dst : B → Λ)
    (hloop : ∀ b, src b ≠ dst b) (w : B → R) (v : Λ) (n : ℕ) :
    (p2A_PhiL src dst (fun _ => 0) w).coeff ((n : ℤ) • Pi.single v (1 : ℤ)) =
      ((p2A_deg src dst v).choose n : R) := by
  classical
  rw [p2A_PhiL_coeff_zero_act]
  have hw : ∀ η : B → Bool × Bool, p2A_expo src dst ∅ η = (n : ℤ) • Pi.single v (1 : ℤ) →
      ∏ b, (if (η b).1 = true ∧ (η b).2 = true then w b else 1) = 1 := by
    intro η hη
    obtain ⟨h1, h2, -⟩ := (p2A_expo_empty_iff src dst hloop η v n).mp hη
    apply Finset.prod_eq_one
    intro b _
    have h3 : ¬ ((η b).1 = true ∧ (η b).2 = true) := fun ⟨hx, hy⟩ =>
      hloop b ((h1 b hx).trans (h2 b hy).symm)
    simp only [h3, ↓reduceIte]
  have h1 : ∀ η : B → Bool × Bool,
      (if p2A_expo src dst ∅ η = (n : ℤ) • Pi.single v (1 : ℤ) then
        ∏ b, (if (η b).1 = true ∧ (η b).2 = true then w b else 1) else (0 : R)) =
      if p2A_expo src dst ∅ η = (n : ℤ) • Pi.single v (1 : ℤ) then 1 else 0 := by
    intro η
    split_ifs with h
    · exact hw η h
    · rfl
  rw [Finset.sum_congr rfl fun η _ => h1 η, Finset.sum_boole]
  congr 1
  have hIcard : (Finset.univ.filter fun b => src b = v ∨ dst b = v).card =
      p2A_deg src dst v := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    · rfl
    · rw [Finset.disjoint_filter]
      intro b _ h2 h3
      exact hloop b (h2.trans h3.symm)
  have hT : ∀ T : Finset B, T ⊆ (Finset.univ.filter fun b => src b = v ∨ dst b = v) →
      (Finset.univ.filter fun b => decide (src b = v ∧ b ∈ T) = true ∨
        decide (dst b = v ∧ b ∈ T) = true) = T := by
    intro T hsub
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro hb
      have h2 := hsub hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with h | h
      · exact Or.inl ⟨h, hb⟩
      · exact Or.inr ⟨h, hb⟩
  rw [← hIcard, ← Finset.card_powersetCard]
  refine Finset.card_nbij'
    (fun η => Finset.univ.filter fun b => (η b).1 = true ∨ (η b).2 = true)
    (fun T b => (decide (src b = v ∧ b ∈ T), decide (dst b = v ∧ b ∈ T))) ?_ ?_ ?_ ?_
  · intro η hη
    rw [Finset.mem_coe, Finset.mem_filter] at hη
    obtain ⟨h2, h3, h4⟩ := (p2A_expo_empty_iff src dst hloop η v n).mp hη.2
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, h4⟩
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.imp (h2 b) (h3 b)
  · intro T hT2
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [p2A_expo_empty_iff src dst hloop]
    refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
    · simp only [decide_eq_true_eq] at hb
      exact hb.1
    · simp only [decide_eq_true_eq] at hb
      exact hb.1
    · rw [hT T hT2.1]
      exact hT2.2
  · intro η hη
    rw [Finset.mem_coe, Finset.mem_filter] at hη
    obtain ⟨h2, h3, -⟩ := (p2A_expo_empty_iff src dst hloop η v n).mp hη.2
    funext b
    apply Prod.ext
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs, hx | hy⟩
        · exact hx
        · exact absurd (hs.trans (h3 b hy).symm) (hloop b)
      · intro hx
        exact ⟨h2 b hx, Or.inl hx⟩
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs, hx | hy⟩
        · exact absurd ((h2 b hx).trans hs.symm) (hloop b)
        · exact hy
      · intro hy
        exact ⟨h3 b hy, Or.inr hy⟩
  · intro T hT2
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT2
    exact hT T hT2.1

/-- Sharp order, general form of the last sentence of Theorem `thm:trace4`: let `k` have
characteristic zero and contain a primitive `q`-th root of unity, let `t ∈ k` be transcendental
over a subfield `F`, and let the graph have no loops. With vertex activities `t c_v` and bond
weights `w_b`, `c_v, w_b ∈ F`, the normalized trace `T_q Φ_G` equals the constant term
`CT_z Φ_G` if and only if `q` exceeds every degree. -/
theorem p2A_Tq_eq_CT_iff {F k : Type*} [Field F] [Field k] [Algebra F k] [CharZero k]
    {q : ℕ} [NeZero q] {ζ : k} (hζ : IsPrimitiveRoot ζ q) (src dst : B → Λ)
    (hloop : ∀ b, src b ≠ dst b) (t : k) (ht : Transcendental F t) (c : Λ → F) (w : B → F) :
    p2A_Tq k Λ q (p2A_Phi src dst (fun u => t * algebraMap F k (c u))
        (fun b => algebraMap F k (w b))) =
      algebraMap k (p2A_Estar k Λ q) (p2A_CT (p2A_PhiL src dst
        (fun u => t * algebraMap F k (c u)) (fun b => algebraMap F k (w b)))) ↔
      ∀ v, p2A_deg src dst v < q := by
  classical
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv⟩ := hcon
    have h1 : p2A_qpart q (p2A_PhiL src dst (fun u => t * algebraMap F k (c u))
        (fun b => algebraMap F k (w b))) =
        AddMonoidAlgebra.single 0 ((p2A_PhiL src dst (fun u => t * algebraMap F k (c u))
          (fun b => algebraMap F k (w b))).coeff 0) := by
      apply p2A_laurent_injective (k := k) (Λ := Λ)
      rw [← p2A_Tq_laurent hζ, p2A_laurent_PhiL, h, p2A_laurent_single, p2A_zmon_zero, mul_one]
      rfl
    have hr0 : ¬ ((0 : Λ → ℤ) = (q : ℤ) • Pi.single v (1 : ℤ)) := by
      intro h0
      have h2 := congrFun h0 v
      simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2
      exact NeZero.ne q (by exact_mod_cast h2.symm)
    have hdiv : ∀ u, (q : ℤ) ∣ ((q : ℤ) • Pi.single v (1 : ℤ) : Λ → ℤ) u := by
      intro u
      rw [Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    have h2 : (p2A_PhiL src dst (fun u => t * algebraMap F k (c u))
        (fun b => algebraMap F k (w b))).coeff ((q : ℤ) • Pi.single v (1 : ℤ)) = 0 := by
      have h3 := congrArg (fun g => g.coeff ((q : ℤ) • Pi.single v (1 : ℤ))) h1
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hr0, ↓reduceIte] at h3
      rw [← h3]
      unfold p2A_qpart
      rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
      simp only [hdiv, implies_true, ↓reduceIte]
    have hP1 := p2A_PhiL_coeff_map (Polynomial.aeval t : F[X] →ₐ[F] k).toRingHom src dst
      (fun u => Polynomial.X * Polynomial.C (c u)) (fun b => Polynomial.C (w b))
      ((q : ℤ) • Pi.single v (1 : ℤ))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C] at hP1
    rw [h2] at hP1
    have hP := transcendental_iff.mp ht _ hP1
    have hP0 := p2A_PhiL_coeff_map (Polynomial.evalRingHom (0 : F)) src dst
      (fun u => Polynomial.X * Polynomial.C (c u)) (fun b => Polynomial.C (w b))
      ((q : ℤ) • Pi.single v (1 : ℤ))
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
      Polynomial.eval_C] at hP0
    rw [hP, Polynomial.eval_zero, p2A_PhiL_coeff_single src dst hloop w v q] at hP0
    have hF : CharZero F := (algebraMap F k).charZero
    exact (Nat.cast_ne_zero.mpr (Nat.choose_pos hv).ne') hP0.symm
  · intro hq
    exact p2A_Qct hζ src dst _ _ hq

end Sharp

end

end Ising3D
