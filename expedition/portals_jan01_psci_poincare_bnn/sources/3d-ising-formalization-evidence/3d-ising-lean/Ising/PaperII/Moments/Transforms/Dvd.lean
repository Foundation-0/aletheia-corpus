import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAA: the divisibility toolkit for `(1 - y)^n`

Generic polynomial lemmas behind the divisibility `(1-y)^n ∣ C_n(y)` of Theorem `ons:height` and
the integrality statements of `cubic_ising_onsager.tex` (tex 819-822 "divisible by `(1-y)^n` over
`ℚ[y]`, hence over `ℤ[y]` by monic polynomial division", tex 3948-3953; inventory entry J108,
generic part).

* (i) `exAA_dvd_of_map_dvd`, `exAA_one_sub_dvd_of_map_dvd`: divisibility by `(y-1)^n` /
  `(1-y)^n` descends from `ℚ[y]` to `ℤ[y]` (monic division);
* (ii) `exAA_gauss`: if `(1-y)^n · p` has integer coefficients (`p ∈ ℚ[y]`), then so has `p`;
* (iii) `exAA_dvd_of_tendsto`, `exAA_dvd_of_tendsto_Ioo`, `exAA_dvd_of_tendsto_rat`: a pointwise
  limit (on an infinite set of points, e.g. on `(0,1)`) of polynomials of bounded degree that are
  all divisible by `(1-y)^n` is divisible by `(1-y)^n`;
* (iv) `exAA_dvd_of_comp_sq`, `exAA_dvd_of_comp_sq_rat`: `(1-y)^n ∣ p(y²)` implies
  `(1-y)^n ∣ p(y)` (in a domain where `2 ≠ 0`).
-/

set_option autoImplicit false

namespace Ising3D

open Polynomial Filter Topology

/-- The polynomial `1 - y` is not zero over a nontrivial commutative ring (its value at `0` is
`1`). -/
theorem exAA_dv_one_sub_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (1 - X : R[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (eval 0) h
  simp at h0

/-- Over a commutative ring, `(1-y)^n = (-1)^n (y-1)^n` and `(y-1)^n` divide the same
polynomials (they differ by the unit `(-1)^n`). -/
theorem exAA_dv_one_sub_pow_dvd_iff {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) :
    (1 - X : R[X]) ^ n ∣ p ↔ (X - 1 : R[X]) ^ n ∣ p := by
  have h : (1 - X : R[X]) ^ n = (-1) ^ n * (X - 1) ^ n := by
    rw [← mul_pow]
    ring
  rw [h]
  exact (isUnit_one.neg.pow n).mul_left_dvd

/-- **(i) Monic division.** If `(y-1)^n` divides the image of `p ∈ ℤ[y]` in `ℚ[y]`, then it
divides `p` in `ℤ[y]`. -/
theorem exAA_dvd_of_map_dvd (n : ℕ) (p : ℤ[X])
    (h : (X - 1 : ℚ[X]) ^ n ∣ p.map (Int.castRingHom ℚ)) : (X - 1 : ℤ[X]) ^ n ∣ p := by
  have hm : ((X - 1 : ℤ[X]) ^ n).Monic := by
    have := (monic_X_sub_C (1 : ℤ)).pow n
    simpa using this
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hm]
  simpa using h

/-- **(i) Monic division, in the paper's normalisation** (tex 822): if `(1-y)^n` divides the
image of `p ∈ ℤ[y]` in `ℚ[y]`, then `(1-y)^n` divides `p` in `ℤ[y]`. -/
theorem exAA_one_sub_dvd_of_map_dvd (n : ℕ) (p : ℤ[X])
    (h : (1 - X : ℚ[X]) ^ n ∣ p.map (Int.castRingHom ℚ)) : (1 - X : ℤ[X]) ^ n ∣ p := by
  rw [exAA_dv_one_sub_pow_dvd_iff] at h ⊢
  exact exAA_dvd_of_map_dvd n p h

/-- **(ii) Gauss.** If `p ∈ ℚ[y]` and `(1-y)^n · p` is the image of an integer polynomial `P`,
then `p` is the image of an integer polynomial `P'`, and `P = (1-y)^n · P'`. -/
theorem exAA_gauss (n : ℕ) (p : ℚ[X]) (P : ℤ[X])
    (h : P.map (Int.castRingHom ℚ) = (1 - X) ^ n * p) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = p ∧ P = (1 - X) ^ n * P' := by
  obtain ⟨Q, hQ⟩ := exAA_one_sub_dvd_of_map_dvd n P ⟨p, h⟩
  refine ⟨Q, ?_, hQ⟩
  have h1 : (1 - X : ℚ[X]) ^ n * Q.map (Int.castRingHom ℚ) = (1 - X) ^ n * p := by
    rw [← h, hQ]
    simp
  exact mul_left_cancel₀ (pow_ne_zero n exAA_dv_one_sub_ne_zero) h1

/-- **Lagrange interpolation passes to pointwise limits.** If real polynomials `r_i` of degree
at most `D` converge at each of `D + 1` distinct nodes `x ∈ T` to `g x`, then at every real `w`
their values converge to the value at `w` of the interpolation polynomial of `g` on `T`. -/
theorem exAA_dv_tendsto_eval_interpolate {ι : Type*} (l : Filter ι) (D : ℕ) (r : ι → ℝ[X])
    (T : Finset ℝ) (hT : T.card = D + 1) (g : ℝ → ℝ) (hdeg : ∀ i, (r i).natDegree ≤ D)
    (hlim : ∀ x ∈ T, Tendsto (fun i ↦ (r i).eval x) l (𝓝 (g x))) (w : ℝ) :
    Tendsto (fun i ↦ (r i).eval w) l (𝓝 ((Lagrange.interpolate T id g).eval w)) := by
  have key : ∀ i, (r i).eval w = ∑ x ∈ T, (r i).eval x * (Lagrange.basis T id x).eval w := by
    intro i
    have hlt : (r i).degree < T.card := by
      rw [hT]
      exact lt_of_le_of_lt (degree_le_of_natDegree_le (hdeg i))
        (by exact_mod_cast Nat.lt_succ_self D)
    have h := Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hlt
    conv_lhs => rw [h]
    simp [Lagrange.interpolate_apply, eval_finsetSum]
  simp only [key, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  exact tendsto_finsetSum _ fun x hx ↦ (hlim x hx).mul_const _

/-- **(iii) The limit lemma.** Let `p_i` (`i` along a nontrivial filter `l`) be real polynomials
of degree at most `D`, each divisible by `(1-y)^n`, and let `p` be a real polynomial with
`p_i(w) → p(w)` for every `w` in an infinite set `S`. Then `(1-y)^n ∣ p`. -/
theorem exAA_dvd_of_tendsto {ι : Type*} (l : Filter ι) [l.NeBot] (n D : ℕ) (pk : ι → ℝ[X])
    (p : ℝ[X]) (S : Set ℝ) (hS : S.Infinite) (hdeg : ∀ i, (pk i).natDegree ≤ D)
    (hdvd : ∀ i, (1 - X : ℝ[X]) ^ n ∣ pk i)
    (hlim : ∀ w ∈ S, Tendsto (fun i ↦ (pk i).eval w) l (𝓝 (p.eval w))) :
    (1 - X : ℝ[X]) ^ n ∣ p := by
  choose r hr using hdvd
  have hrdeg : ∀ i, (r i).natDegree ≤ D := by
    intro i
    by_cases h0 : r i = 0
    · simp [h0]
    · have h1 := natDegree_mul (pow_ne_zero n (exAA_dv_one_sub_ne_zero (R := ℝ))) h0
      have h2 := hdeg i
      rw [hr i, h1] at h2
      exact le_trans (Nat.le_add_left _ _) h2
  obtain ⟨T, hTS, hTcard⟩ := (hS.sdiff (Set.finite_singleton 1)).exists_subset_card_eq (D + 1)
  have hlimT : ∀ x ∈ T, Tendsto (fun i ↦ (r i).eval x) l (𝓝 (p.eval x / (1 - x) ^ n)) := by
    intro x hx
    obtain ⟨hxS, hx1⟩ := hTS hx
    have hne : (1 - x) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hx1))
    have h := (hlim x hxS).div_const ((1 - x) ^ n)
    refine h.congr fun i ↦ ?_
    rw [hr i]
    simp [hne]
  refine ⟨Lagrange.interpolate T id fun x ↦ p.eval x / (1 - x) ^ n, ?_⟩
  refine eq_of_infinite_eval_eq _ _ (hS.mono fun w hw ↦ ?_)
  have h1 := (exAA_dv_tendsto_eval_interpolate l D r T hTcard _ hrdeg hlimT w).const_mul
    ((1 - w) ^ n)
  have h2 : Tendsto (fun i ↦ (pk i).eval w) l
      (𝓝 ((1 - w) ^ n * (Lagrange.interpolate T id fun x ↦ p.eval x / (1 - x) ^ n).eval w)) := by
    refine h1.congr fun i ↦ ?_
    rw [hr i]
    simp
  have h3 := tendsto_nhds_unique (hlim w hw) h2
  simpa using h3

/-- **(iii) The limit lemma on `(0,1)`:** pointwise convergence at every `w ∈ (0,1)`. -/
theorem exAA_dvd_of_tendsto_Ioo {ι : Type*} (l : Filter ι) [l.NeBot] (n D : ℕ) (pk : ι → ℝ[X])
    (p : ℝ[X]) (hdeg : ∀ i, (pk i).natDegree ≤ D) (hdvd : ∀ i, (1 - X : ℝ[X]) ^ n ∣ pk i)
    (hlim : ∀ w ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun i ↦ (pk i).eval w) l (𝓝 (p.eval w))) :
    (1 - X : ℝ[X]) ^ n ∣ p :=
  exAA_dvd_of_tendsto l n D pk p _ (Set.Ioo_infinite zero_lt_one) hdeg hdvd hlim

/-- **(iii) The limit lemma for rational polynomials:** if `p_i ∈ ℚ[y]` have degree at most `D`,
are divisible by `(1-y)^n`, and their real values converge to those of `p ∈ ℚ[y]` at every
`w ∈ (0,1)`, then `(1-y)^n ∣ p` in `ℚ[y]`. -/
theorem exAA_dvd_of_tendsto_rat {ι : Type*} (l : Filter ι) [l.NeBot] (n D : ℕ) (pk : ι → ℚ[X])
    (p : ℚ[X]) (hdeg : ∀ i, (pk i).natDegree ≤ D) (hdvd : ∀ i, (1 - X : ℚ[X]) ^ n ∣ pk i)
    (hlim : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun i ↦ aeval w (pk i)) l (𝓝 (aeval w p))) :
    (1 - X : ℚ[X]) ^ n ∣ p := by
  have hmap : ((1 - X : ℚ[X]) ^ n).map (algebraMap ℚ ℝ) = (1 - X : ℝ[X]) ^ n := by simp
  rw [← map_dvd_map' (algebraMap ℚ ℝ), hmap]
  refine exAA_dvd_of_tendsto_Ioo l n D (fun i ↦ (pk i).map (algebraMap ℚ ℝ)) _
    (fun i ↦ le_trans natDegree_map_le (hdeg i)) (fun i ↦ ?_) fun w hw ↦ ?_
  · rw [← hmap]
    exact Polynomial.map_dvd _ (hdvd i)
  · simpa only [eval_map_algebraMap] using hlim w hw

/-- **(iv) Evenness.** In a domain with `2 ≠ 0`: if `(1-y)^n` divides `p(y²)`, then it divides
`p(y)` (the root `y = 1` of `p(y²) = p(y)∘(y²)` has the same multiplicity as in `p`, because
`1 - y² = (1-y)(1+y)` and `1 + y` does not vanish at `1`). -/
theorem exAA_dvd_of_comp_sq {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0) (n : ℕ)
    (p : R[X]) (h : (1 - X : R[X]) ^ n ∣ p.comp (X ^ 2)) : (1 - X : R[X]) ^ n ∣ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨r, rfl⟩ := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) h)
    have hfac : (((1 - X : R[X]) ^ n * r).comp (X ^ 2)) =
        (1 - X) ^ n * ((1 + X) ^ n * r.comp (X ^ 2)) := by
      rw [mul_comp, pow_comp, sub_comp, one_comp, X_comp, ← mul_assoc, ← mul_pow]
      congr 2
      ring
    rw [hfac, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n exAA_dv_one_sub_ne_zero)] at h
    obtain ⟨c, hc⟩ := h
    have h1 := congrArg (eval 1) hc
    simp only [eval_mul, eval_pow, eval_add, eval_comp, eval_X, eval_one, eval_sub, one_pow,
      sub_self, zero_mul, one_add_one_eq_two] at h1
    have hr1 : r.eval 1 = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero n h2)
    have hroot : (X - C 1 : R[X]) ∣ r := dvd_iff_isRoot.mpr hr1
    have hdvd : (1 - X : R[X]) ∣ r := by
      have h3 : (1 - X : R[X]) = -(X - C 1) := by simp
      rw [h3]
      exact neg_dvd.mpr hroot
    rw [pow_succ]
    exact mul_dvd_mul_left _ hdvd

/-- **(iv) Evenness over `ℚ`.** -/
theorem exAA_dvd_of_comp_sq_rat (n : ℕ) (p : ℚ[X])
    (h : (1 - X : ℚ[X]) ^ n ∣ p.comp (X ^ 2)) : (1 - X : ℚ[X]) ^ n ∣ p :=
  exAA_dvd_of_comp_sq (by norm_num) n p h

end Ising3D
