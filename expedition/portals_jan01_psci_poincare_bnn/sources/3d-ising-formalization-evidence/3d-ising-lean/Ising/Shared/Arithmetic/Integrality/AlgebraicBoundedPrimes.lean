import Ising.Shared.Arithmetic.Integrality.HenselIntegrality

/-!
# Algebraic power series have coefficients in `ℤ[1/c]` (a weak form of Eisenstein's theorem)

If `P ∈ ℚ⟦t⟧` is algebraic over `ℚ[t]`, choose an annihilating polynomial `G` of minimal degree,
so that `G(P) = 0` and `G'(P) ≠ 0`. A Newton–Hensel argument writes `P = u + t^N w` with `u` a
polynomial and `w` satisfying `e w = g + t w² K(w)`, where `e(0) ≠ 0` and all data have
coefficients in `ℤ[1/c]` for a suitable `c`; the Hensel integrality lemma then gives the claim.
-/

open scoped Polynomial

namespace Ising3D

/-- The subring `ℤ[1/c]` of `ℚ`: the rationals `q` such that `c ^ m * q` is an integer for
some `m`. -/
def intAway (c : ℤ) : Subring ℚ where
  carrier := {q | ∃ m : ℕ, ∃ z : ℤ, (c : ℚ) ^ m * q = z}
  mul_mem' := by
    rintro a b ⟨m, z, hz⟩ ⟨m', z', hz'⟩
    exact ⟨m + m', z * z', by push_cast; rw [← hz, ← hz']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨m, z, hz⟩ ⟨m', z', hz'⟩
    exact ⟨m + m', z * c ^ m' + c ^ m * z', by push_cast; rw [← hz, ← hz']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨m, z, hz⟩
    exact ⟨m, -z, by push_cast; rw [← hz]; ring⟩

/-- Membership in `ℤ[1/c]`. -/
theorem mem_intAway {c : ℤ} {q : ℚ} :
    q ∈ intAway c ↔ ∃ m : ℕ, ∃ z : ℤ, (c : ℚ) ^ m * q = z :=
  Iff.rfl

/-- `ℤ[1/c] ⊆ ℤ[1/(c k)]`. -/
theorem intAway_le_mul_right (c k : ℤ) : intAway c ≤ intAway (c * k) := by
  rintro q ⟨m, z, hz⟩
  exact ⟨m, k ^ m * z, by push_cast; rw [← hz]; ring⟩

/-- `ℤ[1/k] ⊆ ℤ[1/(c k)]`. -/
theorem intAway_le_mul_left (c k : ℤ) : intAway k ≤ intAway (c * k) := by
  rw [mul_comm]
  exact intAway_le_mul_right k c

/-- Every rational number lies in `ℤ[1/d]`, where `d` is its denominator. -/
theorem mem_intAway_den (q : ℚ) : q ∈ intAway q.den :=
  ⟨1, q.num, by simp⟩

/-- Finitely many rational numbers lie in a common ring `ℤ[1/c]` with `c ≠ 0`. -/
theorem exists_intAway_of_finset (s : Finset ℚ) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ q ∈ s, q ∈ intAway c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert q s _ ih =>
    obtain ⟨c, hc, hs⟩ := ih
    refine ⟨c * q.den, mul_ne_zero hc (by exact_mod_cast q.den_nz), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact intAway_le_mul_left _ _ (mem_intAway_den x)
    · exact intAway_le_mul_right _ _ (hs x hx)

/-- A nonzero element of `ℤ[1/c]` becomes invertible in a larger ring `ℤ[1/c']`. -/
theorem exists_inv_mem_intAway {c : ℤ} (hc : c ≠ 0) {q : ℚ} (hq : q ∈ intAway c)
    (hq0 : q ≠ 0) : ∃ c' : ℤ, c' ≠ 0 ∧ intAway c ≤ intAway c' ∧ q⁻¹ ∈ intAway c' := by
  obtain ⟨m, z, hz⟩ := hq
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [hc, hq0] at hz
  refine ⟨c * z, mul_ne_zero hc hz0, intAway_le_mul_right c z, 1, c ^ (m + 1), ?_⟩
  push_cast
  rw [← hz]
  field_simp
  ring

/-- The subring of power series all of whose coefficients lie in a subring `A` of `ℚ`. -/
def seriesSub (A : Subring ℚ) : Subring (PowerSeries ℚ) where
  carrier := {s | ∀ n, PowerSeries.coeff n s ∈ A}
  mul_mem' {s t} hs ht n := by
    rw [PowerSeries.coeff_mul]
    exact sum_mem fun p _ ↦ mul_mem (hs p.1) (ht p.2)
  one_mem' n := by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem A
    · exact zero_mem A
  add_mem' {s t} hs ht n := by
    rw [map_add]
    exact add_mem (hs n) (ht n)
  zero_mem' n := by
    rw [map_zero]
    exact zero_mem A
  neg_mem' {s} hs n := by
    rw [map_neg]
    exact neg_mem (hs n)

/-- Membership in the subring of series with coefficients in `A`. -/
theorem mem_seriesSub {A : Subring ℚ} {s : PowerSeries ℚ} :
    s ∈ seriesSub A ↔ ∀ n, PowerSeries.coeff n s ∈ A :=
  Iff.rfl

/-- `seriesSub` is monotone. -/
theorem seriesSub_mono {A B : Subring ℚ} (h : A ≤ B) : seriesSub A ≤ seriesSub B :=
  fun _ hs ↦ mem_seriesSub.2 fun n ↦ h (mem_seriesSub.1 hs n)

/-- The variable `t` has integral coefficients. -/
theorem X_mem_seriesSub (A : Subring ℚ) : PowerSeries.X ∈ seriesSub A := by
  refine mem_seriesSub.2 fun n ↦ ?_
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact one_mem A
  · exact zero_mem A

/-- A polynomial with coefficients in `A` is a series with coefficients in `A`. -/
theorem coe_mem_seriesSub {A : Subring ℚ} {p : ℚ[X]} (hp : ∀ n, p.coeff n ∈ A) :
    (p : PowerSeries ℚ) ∈ seriesSub A := by
  refine mem_seriesSub.2 fun n ↦ ?_
  rw [Polynomial.coeff_coe]
  exact hp n

/-- Dividing by a power of `t` preserves having coefficients in `A`. -/
theorem mem_seriesSub_of_X_pow_mul {A : Subring ℚ} {k : ℕ} {s : PowerSeries ℚ}
    (h : PowerSeries.X ^ k * s ∈ seriesSub A) : s ∈ seriesSub A := by
  refine mem_seriesSub.2 fun n ↦ ?_
  have := mem_seriesSub.1 h (n + k)
  rwa [PowerSeries.coeff_X_pow_mul] at this

/-- The subring of polynomials over `ℚ⟦t⟧` all of whose coefficients lie in a subring `R`. -/
def polySub (R : Subring (PowerSeries ℚ)) : Subring (PowerSeries ℚ)[X] where
  carrier := {p | ∀ n, p.coeff n ∈ R}
  mul_mem' {p q} hp hq n := by
    rw [Polynomial.coeff_mul]
    exact sum_mem fun x _ ↦ mul_mem (hp x.1) (hq x.2)
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs
    · exact one_mem R
    · exact zero_mem R
  add_mem' {p q} hp hq n := by
    rw [Polynomial.coeff_add]
    exact add_mem (hp n) (hq n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact zero_mem R
  neg_mem' {p} hp n := by
    rw [Polynomial.coeff_neg]
    exact neg_mem (hp n)

/-- Membership in the subring of polynomials with coefficients in `R`. -/
theorem mem_polySub {R : Subring (PowerSeries ℚ)} {p : (PowerSeries ℚ)[X]} :
    p ∈ polySub R ↔ ∀ n, p.coeff n ∈ R :=
  Iff.rfl

/-- Constant polynomials with value in `R`. -/
theorem C_mem_polySub {R : Subring (PowerSeries ℚ)} {a : PowerSeries ℚ} (ha : a ∈ R) :
    Polynomial.C a ∈ polySub R := by
  refine mem_polySub.2 fun n ↦ ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact zero_mem R

/-- The polynomial variable has coefficients in `R`. -/
theorem X_mem_polySub (R : Subring (PowerSeries ℚ)) :
    (Polynomial.X : (PowerSeries ℚ)[X]) ∈ polySub R := by
  refine mem_polySub.2 fun n ↦ ?_
  rw [Polynomial.coeff_X]
  split_ifs
  · exact one_mem R
  · exact zero_mem R

/-- Composition preserves having coefficients in `R`. -/
theorem comp_mem_polySub {R : Subring (PowerSeries ℚ)} {p q : (PowerSeries ℚ)[X]}
    (hp : p ∈ polySub R) (hq : q ∈ polySub R) : p.comp q ∈ polySub R := by
  rw [Polynomial.comp_eq_sum_left]
  exact sum_mem fun n _ ↦ mul_mem (C_mem_polySub (mem_polySub.1 hp n)) (pow_mem hq n)

/-- `divX` preserves having coefficients in `R`. -/
theorem divX_mem_polySub {R : Subring (PowerSeries ℚ)} {p : (PowerSeries ℚ)[X]}
    (hp : p ∈ polySub R) : p.divX ∈ polySub R := by
  refine mem_polySub.2 fun n ↦ ?_
  rw [Polynomial.coeff_divX]
  exact mem_polySub.1 hp (n + 1)

/-- The algebra map `ℚ[t] → ℚ⟦t⟧` is the coercion of polynomials to power series. -/
theorem algebraMap_polynomial_eq_coe (p : ℚ[X]) :
    algebraMap ℚ[X] (PowerSeries ℚ) p = (p : PowerSeries ℚ) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

/-- If `P` is algebraic over `ℚ[t]`, then it is a simple root of some polynomial: there is `G`
with `G(P) = 0` and `G'(P) ≠ 0` (take `G` of minimal degree). -/
theorem exists_aeval_eq_zero_aeval_derivative_ne_zero {P : PowerSeries ℚ}
    (h : IsAlgebraic ℚ[X] P) :
    ∃ G : ℚ[X][X], Polynomial.aeval P G = 0 ∧
      Polynomial.aeval P (Polynomial.derivative G) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ G : ℚ[X][X], G ≠ 0 ∧ Polynomial.aeval P G = 0 ∧ G.natDegree = d := by
    obtain ⟨G, hG0, hG⟩ := h
    exact ⟨_, G, hG0, hG, rfl⟩
  obtain ⟨G, hG0, hG, hGd⟩ := Nat.find_spec hex
  refine ⟨G, hG, fun hD ↦ ?_⟩
  by_cases hG' : Polynomial.derivative G = 0
  · have hC := Polynomial.eq_C_of_derivative_eq_zero hG'
    rw [hC, Polynomial.aeval_C, algebraMap_polynomial_eq_coe] at hG
    have h0 : G.coeff 0 = 0 := Polynomial.coe_injective ℚ (by rw [hG, Polynomial.coe_zero])
    exact hG0 (by rw [hC, h0, map_zero])
  · have hlt : (Polynomial.derivative G).natDegree < G.natDegree :=
      Polynomial.natDegree_derivative_lt fun h0 ↦ hG' (Polynomial.derivative_of_natDegree_zero h0)
    have := Nat.find_min' hex ⟨_, hG', hD, rfl⟩
    omega

/-- **Newton–Hensel normal form.** If `F(P) = 0` and `F'(P) ≠ 0` for `F ∈ ℚ⟦t⟧[Y]`, then for
a suitable `N`, writing `P = u + t^N w` with `u` the truncation of `P` below degree `N`, the
series `w` satisfies `e w = g + t w² K(w)` with `e(0) ≠ 0`, where `e`, `g` and the coefficients
of `K` lie in every subring `R` of `ℚ⟦t⟧` containing `t`, `u` and the coefficients of `F` and
closed under division by powers of `t`. -/
theorem exists_hensel_data (F : (PowerSeries ℚ)[X]) (P : PowerSeries ℚ) (hF : F.eval P = 0)
    (hD : (Polynomial.derivative F).eval P ≠ 0) :
    ∃ N : ℕ, ∃ w e g : PowerSeries ℚ, ∃ K : (PowerSeries ℚ)[X],
      P = (PowerSeries.trunc N P : PowerSeries ℚ) + PowerSeries.X ^ N * w ∧
      e * w = g + PowerSeries.X * w ^ 2 * K.eval w ∧ PowerSeries.coeff 0 e ≠ 0 ∧
      ∀ R : Subring (PowerSeries ℚ), PowerSeries.X ∈ R →
        (∀ (k : ℕ) (s : PowerSeries ℚ), PowerSeries.X ^ k * s ∈ R → s ∈ R) →
        (∀ j, F.coeff j ∈ R) → (PowerSeries.trunc N P : PowerSeries ℚ) ∈ R →
        e ∈ R ∧ g ∈ R ∧ ∀ j, K.coeff j ∈ R := by
  -- `F'(P) = t^r D₀` with `D₀(0) ≠ 0`
  obtain ⟨r, D₀, hD₀, hDr⟩ : ∃ r : ℕ, ∃ D₀ : PowerSeries ℚ, PowerSeries.coeff 0 D₀ ≠ 0 ∧
      (Polynomial.derivative F).eval P = PowerSeries.X ^ r * D₀ := by
    refine ⟨_, _, ?_, PowerSeries.X_pow_order_mul_divXPowOrder.symm⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.2 hD
  -- truncation `P = u + t^N w` with `N = 2 r + 1`
  obtain ⟨u, hu⟩ : ∃ u : PowerSeries ℚ,
      u = (PowerSeries.trunc (2 * r + 1) P : PowerSeries ℚ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : PowerSeries.X ^ (2 * r + 1) ∣ P - u := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [hu, PowerSeries.coeff_trunc, hm]
  have hPu : P = u + PowerSeries.X ^ (2 * r + 1) * w := by
    rw [← hw]
    ring
  -- Taylor expansion of `F` at `u`: `T = T₀ + Y (T₁ + Y Q)`
  obtain ⟨T, hT⟩ : ∃ T, T = Polynomial.taylor u F := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T.divX.divX := ⟨_, rfl⟩
  have hTQ : T = Polynomial.C (T.coeff 0) +
      Polynomial.X * (Polynomial.C (T.coeff 1) + Polynomial.X * Q) := by
    have h1 := Polynomial.divX_mul_X_add T
    have h2 := Polynomial.divX_mul_X_add T.divX
    rw [Polynomial.coeff_divX, zero_add] at h2
    rw [hQ]
    linear_combination -h1 - Polynomial.X * h2
  obtain ⟨q, hq⟩ : ∃ q, q = Q.eval (PowerSeries.X ^ (2 * r + 1) * w) := ⟨_, rfl⟩
  have hTy : T.coeff 0 + PowerSeries.X ^ (2 * r + 1) * w *
      (T.coeff 1 + PowerSeries.X ^ (2 * r + 1) * w * q) = 0 := by
    have h1 : T.eval (PowerSeries.X ^ (2 * r + 1) * w) = 0 := by
      rw [hT, Polynomial.taylor_eval, add_comm, ← hPu]
      exact hF
    rw [hTQ] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X] at h1
    rw [← hq] at h1
    exact h1
  -- the linear coefficient: `T₁ = t^r e` with `e(0) = D₀(0) ≠ 0`
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub u P (Polynomial.derivative F)
  obtain ⟨e, he⟩ : ∃ e, e = D₀ - PowerSeries.X ^ (r + 1) * w * k := ⟨_, rfl⟩
  have ht1 : T.coeff 1 = PowerSeries.X ^ r * e := by
    rw [hT, Polynomial.taylor_coeff_one, he]
    linear_combination hk + hDr - k * hPu
  have he0 : PowerSeries.coeff 0 e ≠ 0 := by
    rw [he, map_sub, mul_assoc, PowerSeries.coeff_X_pow_mul']
    simpa using hD₀
  -- the constant coefficient: `T₀ = -t^(N + r) g`
  obtain ⟨g, hg⟩ : ∃ g, g = w * e + PowerSeries.X ^ (r + 1) * w ^ 2 * q := ⟨_, rfl⟩
  have ht0 : T.coeff 0 = -(PowerSeries.X ^ (3 * r + 1) * g) := by
    rw [hg]
    linear_combination hTy - PowerSeries.X ^ (2 * r + 1) * w * ht1
  refine ⟨2 * r + 1, w, e, g, Polynomial.C (-(PowerSeries.X ^ r)) *
    Q.comp (Polynomial.C (PowerSeries.X ^ (2 * r + 1)) * Polynomial.X), ?_, ?_, he0, ?_⟩
  · rw [← hu]
    exact hPu
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    rw [← hq, hg]
    ring
  · intro R hX hdiv hFR huR
    rw [← hu] at huR
    have hTR : T ∈ polySub R := by
      rw [hT, Polynomial.taylor_apply]
      exact comp_mem_polySub (mem_polySub.2 hFR)
        (add_mem (X_mem_polySub R) (C_mem_polySub huR))
    have hQR : Q ∈ polySub R := by
      rw [hQ]
      exact divX_mem_polySub (divX_mem_polySub hTR)
    refine ⟨hdiv r e ?_, hdiv (3 * r + 1) g ?_, mem_polySub.1 ?_⟩
    · rw [← ht1]
      exact mem_polySub.1 hTR 1
    · rw [← neg_neg (PowerSeries.X ^ (3 * r + 1) * g), ← ht0]
      exact neg_mem (mem_polySub.1 hTR 0)
    · exact mul_mem (C_mem_polySub (neg_mem (pow_mem hX r)))
        (comp_mem_polySub hQR (mul_mem (C_mem_polySub (pow_mem hX _)) (X_mem_polySub R)))

/-- **Eisenstein's theorem, weak form.** If a power series with rational coefficients is
algebraic over `ℚ[t]`, then all its coefficients lie in `ℤ[1/c]` for a single nonzero integer
`c`. -/
theorem exists_pow_mul_coeff_int_of_isAlgebraic (P : PowerSeries ℚ) (h : IsAlgebraic ℚ[X] P) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ n : ℕ, ∃ m : ℕ, ∃ z : ℤ, (c : ℚ) ^ m * PowerSeries.coeff n P = z := by
  classical
  obtain ⟨G, hG, hG'⟩ := exists_aeval_eq_zero_aeval_derivative_ne_zero h
  obtain ⟨F, hFdef⟩ : ∃ F, F = G.map (algebraMap ℚ[X] (PowerSeries ℚ)) := ⟨_, rfl⟩
  have hF : F.eval P = 0 := by
    rw [hFdef, Polynomial.eval_map_algebraMap]
    exact hG
  have hD : (Polynomial.derivative F).eval P ≠ 0 := by
    rw [hFdef, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact hG'
  obtain ⟨N, w, e, g, K, hPw, hwe, he0, hR⟩ := exists_hensel_data F P hF hD
  obtain ⟨c₁, hc₁, hs⟩ := exists_intAway_of_finset
    (G.support.biUnion (fun j ↦ (G.coeff j).coeffs) ∪ (PowerSeries.trunc N P).coeffs)
  have hpoly : ∀ p : ℚ[X], (∀ i, p.coeff i ≠ 0 → p.coeff i ∈ intAway c₁) →
      (p : PowerSeries ℚ) ∈ seriesSub (intAway c₁) := by
    intro p hp
    refine coe_mem_seriesSub fun i ↦ ?_
    by_cases hi : p.coeff i = 0
    · rw [hi]
      exact zero_mem _
    · exact hp i hi
  have hFR : ∀ j, F.coeff j ∈ seriesSub (intAway c₁) := by
    intro j
    rw [hFdef, Polynomial.coeff_map, algebraMap_polynomial_eq_coe]
    refine hpoly _ fun i hi ↦ hs _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨j, Polynomial.mem_support_iff.2 fun hj ↦ hi (by rw [hj, Polynomial.coeff_zero]),
        Polynomial.coeff_mem_coeffs hi⟩))
  have huR : (PowerSeries.trunc N P : PowerSeries ℚ) ∈ seriesSub (intAway c₁) :=
    hpoly _ fun i hi ↦ hs _ (Finset.mem_union_right _ (Polynomial.coeff_mem_coeffs hi))
  obtain ⟨heR, hgR, hKR⟩ := hR _ (X_mem_seriesSub _)
    (fun _ _ ↦ mem_seriesSub_of_X_pow_mul) hFR huR
  obtain ⟨c, hc, hle, hinv⟩ := exists_inv_mem_intAway hc₁ (mem_seriesSub.1 heR 0) he0
  have hw := coeff_mem_of_hensel (intAway c) w e g K (fun n ↦ hle (mem_seriesSub.1 heR n)) he0
    hinv (fun n ↦ hle (mem_seriesSub.1 hgR n)) (fun j n ↦ hle (mem_seriesSub.1 (hKR j) n)) hwe
  have hP : P ∈ seriesSub (intAway c) := by
    rw [hPw]
    exact add_mem (seriesSub_mono hle huR)
      (mul_mem (pow_mem (X_mem_seriesSub _) N) (mem_seriesSub.2 hw))
  exact ⟨c, hc, fun n ↦ mem_intAway.1 (mem_seriesSub.1 hP n)⟩

end Ising3D
