import Ising.Shared.Theta.Integrality.Galois

/-!
# Stage C4 (integrality, part 5): integrality away from `y = 0` and `y = 1`

Let `π = y(1+y)`. The ring `R = artTowerC4I_R` of Laurent series `x` such that `π^k x` is
integral over `F₂[y]` for some `k` (the integral closure of `F₂[y, 1/π]`), and the ring
`HR = artTowerC4I_HR` of `x` all of whose Hasse derivatives lie in `R`.

* `R` is closed under roots of monic quadratics and under square roots (`artTowerC4I_R_root`,
  `artTowerC4I_R_pow2`); `HR` is closed under inverses of units of `R`, under roots
  `u² + g u + c = 0` with `g` a unit of `R` (characteristic two: the Hasse derivatives of `u` are
  determined recursively), and under `2^k`-th roots (`D^{[j 2^k]}(x^{2^k}) = (D^{[j]} x)^{2^k}`).
* `artTowerC4I_Good x`: `x ∈ HR`, `x ≠ 0`, `x⁻¹ ∈ R`; closed under products and inverses; the
  polynomials dividing a power of `π` are good (`artTowerC4I_good_poly`).
* **Theta ratios are good** at a point `g` with `Δ(g)` good (`artTowerC4I_U_good`), by induction
  on the level through the quadratic relation and the sibling product; hence so are the gauge
  factors `V_d(g)` (`artTowerC4I_V_good`), from `V_d(g)^d ∏_r u_{2d-r}(g)^{r²} = Δ(g)^{A_d}`.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-! ## The ring `R` -/

/-- `π = y(1+y)` as a polynomial. -/
noncomputable def artTowerC4I_piP : 𝔸 := Polynomial.X * (1 + Polynomial.X)

/-- `π = y(1+y)` in `F₂((y))`. -/
noncomputable def artTowerC4I_pi : Ω := algebraMap 𝔸 Ω artTowerC4I_piP

/-- `π` through `F₂(y)`. -/
theorem artTowerC4I_pi_eq : artTowerC4I_pi = algebraMap 𝔽 Ω (RatFunc.X * (1 + RatFunc.X)) := by
  rw [artTowerC4I_pi, IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, artTowerC4I_piP, map_mul, map_add,
    map_one, RatFunc.algebraMap_X]

/-- `π ≠ 0`. -/
theorem artTowerC4I_pi_ne_zero : artTowerC4I_pi ≠ 0 := by
  rw [artTowerC4I_pi, Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective 𝔸 Ω),
    artTowerC4I_piP]
  refine mul_ne_zero Polynomial.X_ne_zero ?_
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- `π` is integral over `F₂[y]`. -/
theorem artTowerC4I_pi_isIntegral : IsIntegral 𝔸 artTowerC4I_pi := isIntegral_algebraMap

/-- The ring of Laurent series `x` with `π^k x` integral over `F₂[y]` for some `k`. -/
noncomputable def artTowerC4I_R : Subring Ω where
  carrier := {x | ∃ k : ℕ, IsIntegral 𝔸 (artTowerC4I_pi ^ k * x)}
  mul_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have e : artTowerC4I_pi ^ (k + l) * (x * y) =
        (artTowerC4I_pi ^ k * x) * (artTowerC4I_pi ^ l * y) := by ring
    rw [e]
    exact hk.mul hl
  one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact isIntegral_one⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have e : artTowerC4I_pi ^ (k + l) * (x + y) =
        artTowerC4I_pi ^ l * (artTowerC4I_pi ^ k * x) +
          artTowerC4I_pi ^ k * (artTowerC4I_pi ^ l * y) := by ring
    rw [e]
    exact ((artTowerC4I_pi_isIntegral.pow l).mul hk).add
      ((artTowerC4I_pi_isIntegral.pow k).mul hl)
  zero_mem' := ⟨0, by rw [mul_zero]; exact isIntegral_zero⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [mul_neg]; exact hk.neg⟩

/-- Membership in `R`. -/
theorem artTowerC4I_mem_R {x : Ω} :
    x ∈ artTowerC4I_R ↔ ∃ k : ℕ, IsIntegral 𝔸 (artTowerC4I_pi ^ k * x) := Iff.rfl

/-- Polynomials lie in `R`. -/
theorem artTowerC4I_R_alg (p : 𝔸) : algebraMap 𝔸 Ω p ∈ artTowerC4I_R :=
  ⟨0, by rw [pow_zero, one_mul]; exact isIntegral_algebraMap⟩

/-- A root of `u² + g u + c = 0` with `g`, `c` integral over `F₂[y]` is integral. -/
theorem artTowerC4I_isIntegral_root {u g c : Ω} (hg : IsIntegral 𝔸 g) (hc : IsIntegral 𝔸 c)
    (h : u ^ 2 + g * u + c = 0) : IsIntegral 𝔸 u := by
  have hu : IsIntegral (integralClosure 𝔸 Ω) u := by
    refine ⟨Polynomial.X ^ 2 + (Polynomial.C (⟨g, hg⟩ : integralClosure 𝔸 Ω) * Polynomial.X +
      Polynomial.C (⟨c, hc⟩ : integralClosure 𝔸 Ω)),
      Polynomial.monic_X_pow_add ((Polynomial.degree_linear_le).trans_lt (by norm_num)), ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, ← add_assoc]
    exact h
  exact isIntegral_trans u hu

/-- `R` is closed under roots of monic quadratics. -/
theorem artTowerC4I_R_root {u g c : Ω} (hg : g ∈ artTowerC4I_R) (hc : c ∈ artTowerC4I_R)
    (h : u ^ 2 + g * u + c = 0) : u ∈ artTowerC4I_R := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨l, hl⟩ := hc
  have hπ := artTowerC4I_pi_isIntegral
  refine ⟨k + l, artTowerC4I_isIntegral_root (g := artTowerC4I_pi ^ (k + l) * g)
    (c := artTowerC4I_pi ^ (2 * (k + l)) * c) ?_ ?_ ?_⟩
  · have e : artTowerC4I_pi ^ (k + l) * g = artTowerC4I_pi ^ l * (artTowerC4I_pi ^ k * g) := by
      ring
    rw [e]
    exact (hπ.pow l).mul hk
  · have e : artTowerC4I_pi ^ (2 * (k + l)) * c =
        artTowerC4I_pi ^ (2 * k + l) * (artTowerC4I_pi ^ l * c) := by ring
    rw [e]
    exact (hπ.pow _).mul hl
  · linear_combination artTowerC4I_pi ^ (2 * (k + l)) * h

/-- `R` is closed under square roots (characteristic two: `x² + 0 · x + x² = 0`). -/
theorem artTowerC4I_R_sq {x : Ω} (h : x ^ 2 ∈ artTowerC4I_R) : x ∈ artTowerC4I_R :=
  artTowerC4I_R_root (zero_mem _) h (by linear_combination x ^ 2 * artTowerC4I_two)

/-- `R` is closed under `2^k`-th roots. -/
theorem artTowerC4I_R_pow2 (k : ℕ) {x : Ω} (h : x ^ 2 ^ k ∈ artTowerC4I_R) :
    x ∈ artTowerC4I_R := by
  induction k with
  | zero => rwa [pow_zero, pow_one] at h
  | succ k ih =>
    refine ih (artTowerC4I_R_sq ?_)
    rwa [← pow_mul, ← pow_succ]

/-! ## The ring `HR` -/

/-- The Laurent series all of whose Hasse derivatives lie in `R`. -/
noncomputable def artTowerC4I_HR : Subring Ω where
  carrier := {x | ∀ j, artTowerC4I_D j x ∈ artTowerC4I_R}
  mul_mem' := by
    intro x y hx hy j
    rw [artTowerC4I_D_mul]
    exact sum_mem fun i _ ↦ mul_mem (hx i) (hy _)
  one_mem' := by
    intro j
    rw [artTowerC4I_D, map_one, coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := by
    intro x y hx hy j
    rw [artTowerC4I_D_add]
    exact add_mem (hx j) (hy j)
  zero_mem' := by
    intro j
    rw [artTowerC4I_D, map_zero, map_zero]
    exact zero_mem _
  neg_mem' := by
    intro x hx j
    rw [artTowerC4I_D, map_neg, map_neg]
    exact neg_mem (hx j)

/-- Membership in `HR`. -/
theorem artTowerC4I_mem_HR {x : Ω} :
    x ∈ artTowerC4I_HR ↔ ∀ j, artTowerC4I_D j x ∈ artTowerC4I_R := Iff.rfl

/-- `HR ⊆ R`. -/
theorem artTowerC4I_HR_le {x : Ω} (hx : x ∈ artTowerC4I_HR) : x ∈ artTowerC4I_R := by
  have h := hx 0
  rwa [artTowerC4I_D_zero] at h

/-- Division of power series one coefficient at a time inside a subring `S`: if the
coefficients of `A` lie in `S`, `A(0)` is a unit of `S`, the coefficients of `F` of index `< j`
and the `j`-th coefficient of `A F` lie in `S`, then so does the `j`-th coefficient of `F`. -/
theorem artTowerC4I_coeff_mem_of_mul (S : Subring Ω) (A F : PowerSeries Ω)
    (hA : ∀ i, coeff i A ∈ S) (hA0 : (constantCoeff A)⁻¹ ∈ S) (hA0' : constantCoeff A ≠ 0)
    (j : ℕ) (hF : ∀ i < j, coeff i F ∈ S) (hAF : coeff j (A * F) ∈ S) : coeff j F ∈ S := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a A * coeff b F),
    Finset.sum_range_succ'] at hAF
  have hsum : ∑ k ∈ Finset.range j, coeff (k + 1) A * coeff (j - (k + 1)) F ∈ S :=
    sum_mem fun k hk ↦ S.mul_mem (hA _) (hF _ (by have := Finset.mem_range.mp hk; omega))
  have h0 : coeff 0 A * coeff j F ∈ S := by
    have h1 := S.sub_mem hAF hsum
    rwa [add_sub_cancel_left, Nat.sub_zero] at h1
  have h1 : coeff j F = (coeff 0 A)⁻¹ * (coeff 0 A * coeff j F) := by
    rw [← mul_assoc, inv_mul_cancel₀ (by rwa [coeff_zero_eq_constantCoeff_apply]), one_mul]
  rw [h1]
  exact S.mul_mem (by rwa [coeff_zero_eq_constantCoeff_apply]) h0

/-- `HR` is closed under inverses of units of `R`. -/
theorem artTowerC4I_HR_inv {x : Ω} (hx : x ∈ artTowerC4I_HR) (hx0 : x ≠ 0)
    (hxi : x⁻¹ ∈ artTowerC4I_R) : x⁻¹ ∈ artTowerC4I_HR := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    refine artTowerC4I_coeff_mem_of_mul artTowerC4I_R (modTwoLaurentTaylor x) _ hx
      (by rwa [modTwoLaurentTaylor_constantCoeff])
      (by rw [modTwoLaurentTaylor_constantCoeff]; exact hx0) j ih ?_
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

/-- **Roots of quadratics**: a root `u ∈ R` of `u² + g u + c = 0` with `g, c ∈ HR`, `g` a unit
of `R`, lies in `HR` (the `j`-th coefficient of the square of the Taylor shift of `u` involves
only its coefficients of index `≤ j/2`). -/
theorem artTowerC4I_HR_root {u g c : Ω} (hu : u ∈ artTowerC4I_R) (hg : g ∈ artTowerC4I_HR)
    (hgi : g⁻¹ ∈ artTowerC4I_R) (hg0 : g ≠ 0) (hc : c ∈ artTowerC4I_HR)
    (h : u ^ 2 + g * u + c = 0) : u ∈ artTowerC4I_HR := by
  have hchar := modTwo_laurent_charP
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [artTowerC4I_D_zero]
      exact hu
    · refine artTowerC4I_coeff_mem_of_mul artTowerC4I_R (modTwoLaurentTaylor g) _ hg
        (by rwa [modTwoLaurentTaylor_constantCoeff])
        (by rw [modTwoLaurentTaylor_constantCoeff]; exact hg0) j ih ?_
      have hEq : modTwoLaurentTaylor g * modTwoLaurentTaylor u =
          -(modTwoLaurentTaylor u ^ 2 + modTwoLaurentTaylor c) := by
        have h1 := congrArg modTwoLaurentTaylor h
        rw [map_add, map_add, map_mul, map_pow, map_zero] at h1
        linear_combination h1
      rw [hEq, map_neg, map_add]
      refine neg_mem (add_mem ?_ (hc j))
      have h2 := artTower_coeff_pow_two_pow (modTwoLaurentTaylor u) 1 j
      rw [pow_one] at h2
      rw [h2]
      split_ifs with hd
      · exact pow_mem (ih _ (Nat.div_lt_self hj (by norm_num))) 2
      · exact zero_mem _

/-- `HR` is closed under `2^k`-th roots: `(D^{[j]} x)^{2^k} = D^{[j 2^k]}(x^{2^k})`. -/
theorem artTowerC4I_HR_pow2 (k : ℕ) {x : Ω} (h : x ^ 2 ^ k ∈ artTowerC4I_HR) :
    x ∈ artTowerC4I_HR := by
  have hchar := modTwo_laurent_charP
  intro j
  refine artTowerC4I_R_pow2 k ?_
  have h1 := h (j * 2 ^ k)
  rw [artTowerC4I_D, map_pow, artTower_coeff_pow_two_pow] at h1
  simp only [dvd_mul_left, ↓reduceIte, Nat.mul_div_cancel _ (pow_pos two_pos k)] at h1
  exact h1

/-! ## Good elements -/

/-- `x` is good: `x ∈ HR`, `x ≠ 0` and `x⁻¹ ∈ R`. -/
def artTowerC4I_Good (x : Ω) : Prop :=
  x ∈ artTowerC4I_HR ∧ x ≠ 0 ∧ x⁻¹ ∈ artTowerC4I_R

/-- Inverses of good elements are good. -/
theorem artTowerC4I_good_inv {x : Ω} (hx : artTowerC4I_Good x) : artTowerC4I_Good x⁻¹ :=
  ⟨artTowerC4I_HR_inv hx.1 hx.2.1 hx.2.2, inv_ne_zero hx.2.1,
    by rw [inv_inv]; exact artTowerC4I_HR_le hx.1⟩

/-- Products of good elements are good. -/
theorem artTowerC4I_good_mul {x y : Ω} (hx : artTowerC4I_Good x) (hy : artTowerC4I_Good y) :
    artTowerC4I_Good (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1,
    by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

/-- `1` is good. -/
theorem artTowerC4I_good_one : artTowerC4I_Good 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

/-- Powers of good elements are good. -/
theorem artTowerC4I_good_pow {x : Ω} (hx : artTowerC4I_Good x) (k : ℕ) :
    artTowerC4I_Good (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact artTowerC4I_good_one
  | succ k ih => rw [pow_succ]; exact artTowerC4I_good_mul ih hx

/-- Finite products of good elements are good. -/
theorem artTowerC4I_good_prod {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, artTowerC4I_Good (f i)) : artTowerC4I_Good (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact artTowerC4I_good_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact artTowerC4I_good_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- A `2^k`-th root of a good element is good. -/
theorem artTowerC4I_good_pow2 (k : ℕ) {x : Ω} (hx : artTowerC4I_Good (x ^ 2 ^ k)) :
    artTowerC4I_Good x :=
  ⟨artTowerC4I_HR_pow2 k hx.1, fun h0 ↦ hx.2.1 (by rw [h0, zero_pow (by positivity)]),
    artTowerC4I_R_pow2 k (by rw [inv_pow]; exact hx.2.2)⟩

/-- The coordinate `y` lies in `HR`. -/
theorem artTowerC4I_y_mem_HR : algebraMap 𝔸 Ω Polynomial.X ∈ artTowerC4I_HR := by
  have hy : algebraMap 𝔸 Ω Polynomial.X = HahnSeries.single (1 : ℤ) (1 : ZMod 2) := by
    rw [IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, RatFunc.algebraMap_X, modTwo_algebraMap_X]
  intro j
  rw [hy, artTowerC4I_D, ← HahnSeries.ofPowerSeries_X, modTwoLaurentTaylor_coe, hasseObsTaylor_X,
    map_add, PowerSeries.map_C, PowerSeries.map_X, map_add, coeff_C, coeff_X]
  have h0 : HahnSeries.ofPowerSeries ℤ (ZMod 2) X ∈ artTowerC4I_R := by
    rw [HahnSeries.ofPowerSeries_X, ← hy]
    exact artTowerC4I_R_alg _
  split_ifs
  · exact add_mem h0 (one_mem _)
  · exact add_mem h0 (zero_mem _)
  · exact add_mem (zero_mem _) (one_mem _)
  · exact add_mem (zero_mem _) (zero_mem _)

/-- Polynomials lie in `HR`. -/
theorem artTowerC4I_poly_mem_HR (p : 𝔸) : algebraMap 𝔸 Ω p ∈ artTowerC4I_HR := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
    exact natCast_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, map_mul]
    exact mul_mem h artTowerC4I_y_mem_HR

/-- **Polynomials dividing a power of `π` are good.** -/
theorem artTowerC4I_good_poly {p : 𝔸} (hp : p ≠ 0) {k : ℕ} (hdvd : p ∣ artTowerC4I_piP ^ k) :
    artTowerC4I_Good (algebraMap 𝔸 Ω p) := by
  obtain ⟨q, hq⟩ := hdvd
  have hp' : algebraMap 𝔸 Ω p ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝔸 Ω)).mpr hp
  refine ⟨artTowerC4I_poly_mem_HR p, hp', ⟨k, ?_⟩⟩
  have e : artTowerC4I_pi ^ k * (algebraMap 𝔸 Ω p)⁻¹ = algebraMap 𝔸 Ω q := by
    rw [artTowerC4I_pi, ← map_pow, hq, map_mul]
    field_simp
  rw [e]
  exact isIntegral_algebraMap

/-- `1 + y` is good. -/
theorem artTowerC4I_good_one_add_y : artTowerC4I_Good (algebraMap 𝔽 Ω (1 + RatFunc.X)) := by
  have e : algebraMap 𝔽 Ω (1 + RatFunc.X) = algebraMap 𝔸 Ω (1 + Polynomial.X) := by
    rw [IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, map_add (algebraMap 𝔸 𝔽), map_one (algebraMap 𝔸 𝔽),
      RatFunc.algebraMap_X]
  rw [e]
  refine artTowerC4I_good_poly (k := 1) ?_ ⟨Polynomial.X, by rw [artTowerC4I_piP]; ring⟩
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- `π` is good. -/
theorem artTowerC4I_good_pi : artTowerC4I_Good artTowerC4I_pi :=
  artTowerC4I_good_poly (k := 1) (by
    rw [artTowerC4I_piP]
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this) ⟨1, by ring⟩

/-- `b = y(1+y)³` is good. -/
theorem artTowerC4I_good_b : artTowerC4I_Good artTowerC4I_b := by
  have e : artTowerC4I_b = algebraMap 𝔸 Ω (Polynomial.X * (1 + Polynomial.X) ^ 3) := by
    rw [artTowerC4I_b, IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, map_mul (algebraMap 𝔸 𝔽),
      map_pow (algebraMap 𝔸 𝔽), map_add (algebraMap 𝔸 𝔽), map_one (algebraMap 𝔸 𝔽),
      RatFunc.algebraMap_X]
  rw [e]
  refine artTowerC4I_good_poly (k := 3) ?_ ⟨Polynomial.X ^ 2, by rw [artTowerC4I_piP]; ring⟩
  refine mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 3 ?_)
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- `a = y³(1+y)` is good. -/
theorem artTowerC4I_good_a :
    artTowerC4I_Good (algebraMap 𝔽 Ω (RatFunc.X ^ 3 * (1 + RatFunc.X))) := by
  have e : algebraMap 𝔽 Ω (RatFunc.X ^ 3 * (1 + RatFunc.X)) =
      algebraMap 𝔸 Ω (Polynomial.X ^ 3 * (1 + Polynomial.X)) := by
    rw [IsScalarTower.algebraMap_apply 𝔸 𝔽 Ω, map_mul (algebraMap 𝔸 𝔽),
      map_pow (algebraMap 𝔸 𝔽), map_add (algebraMap 𝔸 𝔽), map_one (algebraMap 𝔸 𝔽),
      RatFunc.algebraMap_X]
  rw [e]
  refine artTowerC4I_good_poly (k := 3) ?_ ⟨(1 + Polynomial.X) ^ 2, by
    rw [artTowerC4I_piP]; ring⟩
  refine mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) ?_
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-! ## Theta ratios and gauge factors are good -/

/-- **Theta ratios are good** at a point `g` whose `Δ(g) = g Θ(g)⁸` is good. -/
theorem artTowerC4I_U_good (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0)
    (hΔ : artTowerC4I_Good
      (HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g))) :
    ∀ l (r : ℤ), Odd r → artTowerC4I_Good (thetaTowerU g l r) := by
  set Δ := HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g)
  intro l
  induction l with
  | zero =>
    intro r hr
    rw [artTowerC4I_U_zero g hg hr]
    exact artTowerC4I_good_one
  | succ l ih =>
    have hodd2 : ∀ r : ℤ, Odd r → Odd (2 ^ (l + 1) - r) := fun r hr ↦
      Even.sub_odd (Even.pow_of_ne_zero even_two (by omega)) hr
    -- the theta ratios of level `l + 1` lie in `R`
    have hR : ∀ r : ℤ, Odd r → thetaTowerU g (l + 1) r ∈ artTowerC4I_R := by
      intro r hr
      refine artTowerC4I_R_root (c := Δ ^ (4 ^ l) * thetaTowerU g l (2 ^ (l + 1) - r) ^ 2)
        (artTowerC4I_HR_le (ih r hr).1)
        (mul_mem (pow_mem (artTowerC4I_HR_le hΔ.1) _)
          (pow_mem (artTowerC4I_HR_le (ih _ (hodd2 r hr)).1) 2)) ?_
      exact thetaTowerField_U_quadratic g hg l r hr
    intro r hr
    have hu0 := artTower_U_ne_zero g hg hg0 (l + 1) hr
    refine ⟨?_, hu0, ?_⟩
    · exact artTowerC4I_HR_root (hR r hr) (ih r hr).1 (ih r hr).2.2 (ih r hr).2.1
        (mul_mem (pow_mem hΔ.1 _) (pow_mem (ih _ (hodd2 r hr)).1 2))
        (thetaTowerField_U_quadratic g hg l r hr)
    · have hsib := artTowerC4_U_sibling_mul g hg l hr
      have hr' : Odd ((2 : ℤ) ^ (l + 2) - r) :=
        Even.sub_odd (Even.pow_of_ne_zero even_two (by omega)) hr
      have hv := ih _ (hodd2 r hr)
      have e : (thetaTowerU g (l + 1) r)⁻¹ = thetaTowerU g (l + 1) (2 ^ (l + 2) - r) *
          ((Δ ^ (4 ^ l))⁻¹ * ((thetaTowerU g l (2 ^ (l + 1) - r))⁻¹) ^ 2) := by
        have hu'0 := artTower_U_ne_zero g hg hg0 (l + 1) hr'
        calc (thetaTowerU g (l + 1) r)⁻¹ = thetaTowerU g (l + 1) (2 ^ (l + 2) - r) *
              (thetaTowerU g (l + 1) r * thetaTowerU g (l + 1) (2 ^ (l + 2) - r))⁻¹ := by
              field_simp
          _ = _ := by rw [hsib, mul_inv, inv_pow]
      rw [e]
      exact mul_mem (hR _ hr') (mul_mem (by rw [← inv_pow]; exact pow_mem hΔ.2.2 _)
        (pow_mem hv.2.2 2))

end Ising3D
