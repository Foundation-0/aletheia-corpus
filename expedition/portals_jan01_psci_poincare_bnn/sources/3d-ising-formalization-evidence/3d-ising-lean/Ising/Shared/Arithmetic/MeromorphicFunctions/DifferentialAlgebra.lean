import Ising.Shared.Theta.HasseDerivatives.Closure

/-!
# Algebraic power series: derivatives and D-finiteness

Let `h ∈ ℂ⟦z⟧` be algebraic over `ℂ[z]` (equivalently over `ℂ(z)`). Let `d` be the least degree
of a nonzero polynomial relation for `h`, and let `T` be the saturation of the `ℂ[z]`-span of
`1, h, …, h^{d-1}` (the elements of `ℂ(z)[h]` lying in `ℂ⟦z⟧`; `artMerAlgSat`).

* `T` contains every power of `h`, is closed under products, consists of algebraic series, and
  every nonzero element of `T` has a multiple in `T` that is a nonzero polynomial.
* `h' ∈ T`: differentiating the minimal relation `Q(h) = 0` gives `Q_Y(h) h' = -Q^∂(h)`, with
  `Q_Y(h) ≠ 0` by minimality (characteristic zero); hence `T` is closed under the derivative.

Consequences: an algebraic series is D-finite (`artMer_isDFinite_of_isAlgebraic`), the
derivative of an algebraic series is algebraic (`artMer_isAlgebraic_derivative`), and a solution
of `y' = h y` with `h` algebraic is D-finite (`artMer_isDFinite_of_derivative_eq_mul`).
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The saturation `T_d(h)` of the `ℂ[z]`-span of `1, h, …, h^{d-1}` in `ℂ⟦z⟧`: the series `x`
with `s x ∈ span(h^j : j < d)` for some nonzero polynomial `s`. -/
def artMerAlgSat (h : ℂ⟦X⟧) (d : ℕ) : Submodule ℂ[X] ℂ⟦X⟧ :=
  hasseObsSat (Submodule.span ℂ[X] (Set.range fun j : Fin d ↦ h ^ (j : ℕ)))

/-- The polynomial algebra map into power series is the coercion. -/
theorem artMer_algebraMap_eq_coe (q : ℂ[X]) : algebraMap ℂ[X] ℂ⟦X⟧ q = (q : ℂ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

/-- The saturation `T_d(h)` is saturated: `s • x ∈ T` with `s ≠ 0` gives `x ∈ T`. -/
theorem artMer_algSat_of_smul {h x : ℂ⟦X⟧} {d : ℕ} {s : ℂ[X]} (hs : s ≠ 0)
    (hx : s • x ∈ artMerAlgSat h d) : x ∈ artMerAlgSat h d :=
  hasseObsSat_of_smul hs hx

/-- The saturation of `T_d(h)` is `T_d(h)` itself. -/
theorem artMer_sat_algSat_le (h : ℂ⟦X⟧) (d : ℕ) :
    hasseObsSat (artMerAlgSat h d) ≤ artMerAlgSat h d := fun _ ⟨_, hs, hx⟩ ↦
  artMer_algSat_of_smul hs hx

/-- The span of `1, h, …, h^{d-1}` is finitely generated. -/
theorem artMer_span_pow_fg (h : ℂ⟦X⟧) (d : ℕ) :
    (Submodule.span ℂ[X] (Set.range fun j : Fin d ↦ h ^ (j : ℕ))).FG :=
  Submodule.fg_span (Set.finite_range _)

/-- `h^j ∈ T_d(h)` for `j < d`. -/
theorem artMer_pow_mem_algSat_of_lt (h : ℂ⟦X⟧) {d j : ℕ} (hj : j < d) :
    h ^ j ∈ artMerAlgSat h d :=
  hasseObsSat_le _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)

/-- If `Q ≠ 0` of degree `d` annihilates `h`, then every power `h^j` lies in `T_d(h)`: the
relation `q_d h^d = -Σ_{i<d} q_i h^i` lowers exponents. -/
theorem artMer_pow_mem_algSat (h : ℂ⟦X⟧) (Q : ℂ[X][X]) (hQ : Q ≠ 0)
    (hQh : Polynomial.aeval h Q = 0) (j : ℕ) : h ^ j ∈ artMerAlgSat h Q.natDegree := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j Q.natDegree with hj | hj
    · exact artMer_pow_mem_algSat_of_lt h hj
    · have hlead : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      refine artMer_algSat_of_smul hlead ?_
      have hsum := hQh
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at hsum
      have hrel : Q.coeff Q.natDegree • h ^ j =
          -∑ i ∈ Finset.range Q.natDegree, Q.coeff i • h ^ (i + (j - Q.natDegree)) := by
        have h1 : Q.coeff Q.natDegree • h ^ Q.natDegree =
            -∑ i ∈ Finset.range Q.natDegree, Q.coeff i • h ^ i :=
          eq_neg_of_add_eq_zero_right hsum
        have h2 : h ^ j = h ^ Q.natDegree * h ^ (j - Q.natDegree) := by
          rw [← pow_add, Nat.add_sub_cancel' hj]
        rw [h2, ← smul_mul_assoc, h1, neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, pow_add]
      rw [hrel]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_)
      have hi' := Finset.mem_range.mp hi
      exact ih _ (by omega)

section Closure

variable {h : ℂ⟦X⟧} {d : ℕ}

/-- If all powers of `h` lie in `T_d(h)`, then `T_d(h)` is closed under products. -/
theorem artMer_mul_mem_algSat (hpow : ∀ j, h ^ j ∈ artMerAlgSat h d) {x y : ℂ⟦X⟧}
    (hx : x ∈ artMerAlgSat h d) (hy : y ∈ artMerAlgSat h d) : x * y ∈ artMerAlgSat h d := by
  have h1 := hasseObsSat_mul_mem hx hy
  have h2 : Submodule.span ℂ[X] (Set.range fun j : Fin d ↦ h ^ (j : ℕ)) *
      Submodule.span ℂ[X] (Set.range fun j : Fin d ↦ h ^ (j : ℕ)) ≤ artMerAlgSat h d := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    show h ^ (a : ℕ) * h ^ (b : ℕ) ∈ _
    rw [← pow_add]
    exact hpow _
  exact artMer_sat_algSat_le h d (hasseObsSat_mono h2 h1)

/-- If all powers of `h` lie in `T_d(h)`, then so does every power of an element of `T_d(h)`. -/
theorem artMer_pow_mem_algSat_of_mem (hpow : ∀ j, h ^ j ∈ artMerAlgSat h d) {x : ℂ⟦X⟧}
    (hx : x ∈ artMerAlgSat h d) (n : ℕ) : x ^ n ∈ artMerAlgSat h d := by
  induction n with
  | zero => simpa using hpow 0
  | succ n ih => rw [pow_succ]; exact artMer_mul_mem_algSat hpow ih hx

/-- If all powers of `h` lie in `T_d(h)`, then every polynomial expression in an element of
`T_d(h)`, with coefficients in `ℂ[z]`, lies in `T_d(h)`. -/
theorem artMer_aeval_mem_algSat (hpow : ∀ j, h ^ j ∈ artMerAlgSat h d) {x : ℂ⟦X⟧}
    (hx : x ∈ artMerAlgSat h d) (Q : ℂ[X][X]) : Polynomial.aeval x Q ∈ artMerAlgSat h d := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (artMer_pow_mem_algSat_of_mem hpow hx i)

/-- Every element of `T_d(h)` (with all powers of `h` in `T_d(h)`) is algebraic over `ℂ[z]`:
`x^0, …, x^d` are `d + 1` elements of the saturation of a span of at most `d` vectors. -/
theorem artMer_isAlgebraic_of_mem_algSat (hpow : ∀ j, h ^ j ∈ artMerAlgSat h d) {x : ℂ⟦X⟧}
    (hx : x ∈ artMerAlgSat h d) : IsAlgebraic ℂ[X] x := by
  classical
  set s : Finset ℂ⟦X⟧ := Finset.univ.image fun j : Fin d ↦ h ^ (j : ℕ) with hs
  have hspan : ((s : Set ℂ⟦X⟧)) = Set.range fun j : Fin d ↦ h ^ (j : ℕ) := by
    rw [hs, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hcard : s.card < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin]
    calc s.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by rw [Finset.card_univ, Fintype.card_fin]
      _ < d + 1 := Nat.lt_succ_self d
  obtain ⟨g, hg, hsum⟩ := hasseObsSat_exists_relation s (fun i : Fin (d + 1) ↦ x ^ (i : ℕ))
    (fun i ↦ by rw [hspan]; exact artMer_pow_mem_algSat_of_mem hpow hx i) hcard
  refine ⟨∑ i : Fin (d + 1), Polynomial.C (g i) * Polynomial.X ^ (i : ℕ), ?_, ?_⟩
  · intro h0
    apply hg
    funext i
    have := congrArg (fun P : ℂ[X][X] ↦ P.coeff i) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Polynomial.coeff_zero] at this
    simpa using this
  · rw [map_sum]
    simpa [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Algebra.smul_def] using hsum

/-- A nonzero element `x` of `T_d(h)` (with all powers of `h` in `T_d(h)`) has a multiple
`x y`, `y ∈ T_d(h)`, which is a nonzero polynomial. -/
theorem artMer_exists_mul_eq_poly (hpow : ∀ j, h ^ j ∈ artMerAlgSat h d) {x : ℂ⟦X⟧}
    (hx : x ∈ artMerAlgSat h d) (hx0 : x ≠ 0) :
    ∃ y ∈ artMerAlgSat h d, ∃ s : ℂ[X], s ≠ 0 ∧ x * y = (s : ℂ⟦X⟧) := by
  obtain ⟨P, hP0, hPx⟩ := artMer_isAlgebraic_of_mem_algSat hpow hx
  obtain ⟨q, hPq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPq hq
  have hq0 : q.coeff 0 ≠ 0 := fun h ↦ hq (Polynomial.X_dvd_iff.mpr h)
  have hqx : Polynomial.aeval x q = 0 := by
    rw [hPq, map_mul, map_pow, Polynomial.aeval_X] at hPx
    exact (mul_eq_zero.mp hPx).resolve_left (pow_ne_zero _ hx0)
  refine ⟨-Polynomial.aeval x (Polynomial.divX q),
    Submodule.neg_mem _ (artMer_aeval_mem_algSat hpow hx _), q.coeff 0, hq0, ?_⟩
  have h1 := congrArg (Polynomial.aeval x) (Polynomial.X_mul_divX_add q)
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqx,
    artMer_algebraMap_eq_coe] at h1
  rw [mul_neg, neg_eq_iff_add_eq_zero]
  exact h1

/-- If all powers of `h` and `h'` lie in `T_d(h)`, then `T_d(h)` is closed under the derivative.
-/
theorem artMer_derivative_mem_algSat (hpow : ∀ j, h ^ j ∈ artMerAlgSat h d)
    (hder : PowerSeries.derivative h ∈ artMerAlgSat h d) {x : ℂ⟦X⟧}
    (hx : x ∈ artMerAlgSat h d) : PowerSeries.derivative x ∈ artMerAlgSat h d := by
  refine hasseObsSat_derivative_mem _ ?_ hx
  rintro _ ⟨j, rfl⟩
  rw [Derivation.leibniz_pow, smul_eq_mul]
  exact Submodule.smul_of_tower_mem _ _
    (artMer_mul_mem_algSat hpow (hpow _) hder)

end Closure

/-- Differentiating a polynomial expression `Σ_{i<n} c_i h^i` with polynomial coefficients:
`(Σ c_i h^i)' = Σ c_i' h^i + (Σ i c_i h^{i-1}) h'`. -/
theorem artMer_derivative_sum (h : ℂ⟦X⟧) (c : ℕ → ℂ[X]) (n : ℕ) :
    PowerSeries.derivative (∑ i ∈ Finset.range n, (c i : ℂ⟦X⟧) * h ^ i) =
      ∑ i ∈ Finset.range n, ((Polynomial.derivative (c i) : ℂ[X]) : ℂ⟦X⟧) * h ^ i +
        (∑ i ∈ Finset.range n, (c i : ℂ⟦X⟧) * ((i : ℂ⟦X⟧) * h ^ (i - 1))) *
          PowerSeries.derivative h := by
  rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_coe, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

/-- **The derivative of an algebraic series lies in its saturated algebra.** For `h` algebraic
over `ℂ[z]` there is `d` with all powers of `h` and `h'` in `T_d(h)`. -/
theorem artMer_exists_algSat (h : ℂ⟦X⟧) (halg : IsAlgebraic ℂ[X] h) :
    ∃ d, (∀ j, h ^ j ∈ artMerAlgSat h d) ∧ PowerSeries.derivative h ∈ artMerAlgSat h d := by
  classical
  have hex : ∃ n, ∃ Q : ℂ[X][X], Q ≠ 0 ∧ Polynomial.aeval h Q = 0 ∧ Q.natDegree = n := by
    obtain ⟨Q, hQ, hQh⟩ := halg
    exact ⟨_, Q, hQ, hQh, rfl⟩
  obtain ⟨Q, hQ0, hQh, hQd⟩ := Nat.find_spec hex
  have hmin : ∀ R : ℂ[X][X], R ≠ 0 → Polynomial.aeval h R = 0 → Nat.find hex ≤ R.natDegree :=
    fun R hR hRh ↦ Nat.find_min' hex ⟨R, hR, hRh, rfl⟩
  have hpow := artMer_pow_mem_algSat h Q hQ0 hQh
  refine ⟨Q.natDegree, hpow, ?_⟩
  -- the degree is positive
  have hd0 : Q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C,
      artMer_algebraMap_eq_coe, Polynomial.coe_eq_zero_iff] at hQh
    exact hQ0 (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸ by rw [hQh, map_zero])
  -- the separant `Q_Y(h)` is nonzero by minimality
  have hsep0 : Polynomial.aeval h (Polynomial.derivative Q) ≠ 0 := by
    intro h0
    have hne : Polynomial.derivative Q ≠ 0 := Polynomial.derivative_ne_zero.mpr hd0
    have h1 := hmin _ hne h0
    have h2 := Polynomial.natDegree_derivative_lt hd0
    omega
  have hsepT : Polynomial.aeval h (Polynomial.derivative Q) ∈ artMerAlgSat h Q.natDegree :=
    artMer_aeval_mem_algSat hpow (by simpa using hpow 1) _
  -- differentiate the relation `Q(h) = 0`
  have hrel : Polynomial.aeval h (Polynomial.derivative Q) * PowerSeries.derivative h =
      -∑ i ∈ Finset.range (Q.natDegree + 1),
        ((Polynomial.derivative (Q.coeff i) : ℂ[X]) : ℂ⟦X⟧) * h ^ i := by
    have h1 : Polynomial.aeval h Q =
        ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i : ℂ⟦X⟧) * h ^ i := by
      rw [Polynomial.aeval_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, artMer_algebraMap_eq_coe]
    have h2 := congrArg (fun f : ℂ⟦X⟧ ↦ PowerSeries.derivative f) h1
    simp only [hQh, map_zero] at h2
    rw [artMer_derivative_sum] at h2
    have h3 : Polynomial.aeval h (Polynomial.derivative Q) =
        ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i : ℂ⟦X⟧) * ((i : ℂ⟦X⟧) * h ^ (i - 1)) := by
      rw [Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_derivative_lt hd0),
        Finset.sum_range_succ' (fun i ↦ (Q.coeff i : ℂ⟦X⟧) * ((i : ℂ⟦X⟧) * h ^ (i - 1)))]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcast : ((i : ℂ[X]) : ℂ⟦X⟧) = (i : ℂ⟦X⟧) :=
        map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) i
      rw [Polynomial.coeff_derivative, Algebra.smul_def, artMer_algebraMap_eq_coe]
      push_cast
      rw [hcast]
      ring
    rw [h3]
    exact eq_neg_of_add_eq_zero_right h2.symm
  have hrhs : -∑ i ∈ Finset.range (Q.natDegree + 1),
      ((Polynomial.derivative (Q.coeff i) : ℂ[X]) : ℂ⟦X⟧) * h ^ i ∈
        artMerAlgSat h Q.natDegree := by
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    rw [← hasseObs_smul_eq_mul]
    exact Submodule.smul_mem _ _ (hpow i)
  obtain ⟨y, hy, s, hs, hxy⟩ := artMer_exists_mul_eq_poly hpow hsepT hsep0
  refine artMer_algSat_of_smul hs ?_
  rw [hasseObs_smul_eq_mul, ← hxy, mul_comm _ y, mul_assoc, hrel]
  exact artMer_mul_mem_algSat hpow hy hrhs

/-- **The derivative of an algebraic series is algebraic** over `ℂ[z]`. -/
theorem artMer_isAlgebraic_derivative (h : ℂ⟦X⟧) (halg : IsAlgebraic ℂ[X] h) :
    IsAlgebraic ℂ[X] (PowerSeries.derivative h) := by
  obtain ⟨d, hpow, hder⟩ := artMer_exists_algSat h halg
  exact artMer_isAlgebraic_of_mem_algSat hpow hder

/-- **An algebraic series is D-finite**: all derivatives of `y` lie in the saturation `T_d(y)` of
a finitely generated `ℂ[z]`-module. -/
theorem artMer_isDFinite_of_isAlgebraic (y : ℂ⟦X⟧) (halg : IsAlgebraic ℂ[X] y) :
    IsDFinite y := by
  obtain ⟨d, hpow, hder⟩ := artMer_exists_algSat y halg
  refine hasseObs_annihilator_of_sat 1 y one_ne_zero _ (artMer_span_pow_fg y d) fun n ↦ ?_
  rw [one_mul]
  induction n with
  | zero =>
    have h1 : y ∈ artMerAlgSat y d := by simpa using hpow 1
    exact h1
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact artMer_derivative_mem_algSat hpow hder ih

/-- **A solution of `y' = h y` with `h` algebraic is D-finite**: every derivative of `y` is
`t y` with `t ∈ T_d(h)`, hence lies in the saturation of the span of `y, h y, …, h^{d-1} y`. -/
theorem artMer_isDFinite_of_derivative_eq_mul (h y : ℂ⟦X⟧) (halg : IsAlgebraic ℂ[X] h)
    (hy : PowerSeries.derivative y = h * y) : IsDFinite y := by
  obtain ⟨d, hpow, hder⟩ := artMer_exists_algSat h halg
  have hstep : ∀ n, ∃ t ∈ artMerAlgSat h d,
      (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[n] y = t * y := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using hpow 0, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, hty⟩ := ih
      refine ⟨PowerSeries.derivative t + t * h, Submodule.add_mem _
        (artMer_derivative_mem_algSat hpow hder ht)
        (artMer_mul_mem_algSat hpow ht (by simpa using hpow 1)), ?_⟩
      rw [Function.iterate_succ_apply', hty, Derivation.leibniz, hy, smul_eq_mul, smul_eq_mul]
      ring
  set N : Submodule ℂ[X] ℂ⟦X⟧ := Submodule.span ℂ[X]
    (Set.range fun j : Fin d ↦ h ^ (j : ℕ) * y) with hN
  have hNfg : N.FG := Submodule.fg_span (Set.finite_range _)
  have hmap : (Submodule.span ℂ[X] (Set.range fun j : Fin d ↦ h ^ (j : ℕ))).map
      (LinearMap.mulRight ℂ[X] y) = N := by
    rw [Submodule.map_span, hN, ← Set.range_comp]
    rfl
  refine hasseObs_annihilator_of_sat 1 y one_ne_zero N hNfg fun n ↦ ?_
  obtain ⟨t, ⟨s, hs, hst⟩, hty⟩ := hstep n
  rw [one_mul, hty]
  refine ⟨s, hs, ?_⟩
  rw [← hmap, ← smul_mul_assoc]
  exact Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ[X] y) hst

end Ising3D
