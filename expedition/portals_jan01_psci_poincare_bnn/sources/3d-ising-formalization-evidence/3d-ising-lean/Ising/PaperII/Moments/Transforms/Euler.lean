import Ising.PaperII.Moments.Transforms.Catalan

/-!
# Stage ExAA: substitution of the Catalan series, Euler transport and the transform of densities

Generic formal algebra for (field:finite-bridge) and (field:D-transform) of
`cubic_ising_onsager.tex` (tex 807-817, inventory entries J69 and J71, generic parts).

With `ξ = ζ/(1+ζ)²` and its formal inverse `ζ(ξ)` (`exAA_catR R` over a commutative ring `R`):

* `exAA_cat_unique`, `exAA_catR_unique`: the equation `Z = η (1 + Z)²` has at most one solution
  when `η` has constant coefficient `0`; so `ζ` is THE solution of `ζ = ξ (1+ζ)²`;
* `exAA_xi`, `exAA_xi_subst_cat`, `exAA_cat_subst_xi`: `ζ(ξ)` and `ξ(ζ) = ζ/(1+ζ)²` are
  inverse to each other under substitution ("its formal inverse at zero", tex 807);
* `exAA_coeff_transform`: `[ξ^n] ((1+ζ)/(1-ζ)) F(ζ) = Σ_{m ≤ n} binom(2n, n+m) [ζ^m] F`;
* `exAA_C_transform`: the bulk form of (field:D-transform): for any sequence `q_m`,
  `[ξ^n] (ζ/(1-ζ) + ((1+ζ)/(1-ζ)) Σ_{m ≥ 1} q_m ζ^m) = ½ binom(2n, n) + Σ_{m=1}^{n}
  binom(2n, n+m) q_m` (`n ≥ 1`), the right side being the formula (ons:moment-poly) for `C_n`;
* `exAA_cat_derivative`: `ξ ζ'(ξ) (1 - ζ) = ζ (1 + ζ)`;
* `exAA_euler_transport`: `ξ ∂_ξ (F ∘ ζ) = ((1+ζ)/(1-ζ)) · ((ζ ∂_ζ F) ∘ ζ)`, in the
  division-free form `ξ ∂_ξ (F∘ζ) · (1-ζ) = (1+ζ) · ((ζ ∂_ζ F)∘ζ)`;
* `exAA_D_transform`: the identity (field:D-transform),
  `D = -(ξ/N) ∂_ξ log G = ζ/(1-ζ) - ((1+ζ)/(1-ζ)) ρ(ζ)` for `G = Q(ζ)/(1+ζ)^N` and
  `ρ = (ζ/N) ∂_ζ log Q`, with the logarithmic derivatives expressed without logarithms.
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- The Catalan series can be substituted into any power series. -/
theorem exAA_catR_hasSubst (R : Type*) [CommRing R] : HasSubst (exAA_catR R) :=
  HasSubst.of_constantCoeff_zero' (exAA_catR_constantCoeff R)

/-- If `g` has constant coefficient `0`, then `[X^n] g^d = 0` for `n < d`. -/
theorem exAA_coeff_pow_eq_zero {R : Type*} [CommRing R] (g : PowerSeries R)
    (hg : constantCoeff g = 0) (n d : ℕ) (h : n < d) : coeff n (g ^ d) = 0 := by
  have hX : X ∣ g := X_dvd_iff.2 hg
  have hXd : (X : PowerSeries R) ^ d ∣ g ^ d := pow_dvd_pow_of_dvd hX d
  exact X_pow_dvd_iff.1 hXd n h

/-- Coefficients of a substitution `F(g)` with `g(0) = 0` are finite sums:
`[X^n] F(g) = Σ_{d ≤ N} [X^d] F · [X^n] g^d` for every `N ≥ n`. -/
theorem exAA_coeff_subst {R : Type*} [CommRing R] (g F : PowerSeries R)
    (hg : constantCoeff g = 0) (n N : ℕ) (hN : n ≤ N) :
    coeff n (F.subst g) = ∑ d ∈ Finset.range (N + 1), coeff d F * coeff n (g ^ d) := by
  have hsub : (Function.support fun d ↦ coeff d F • coeff n (g ^ d)) ⊆
      ↑(Finset.range (N + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hd (by rw [exAA_coeff_pow_eq_zero g hg n d (by omega), smul_zero])
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg) F n,
    finsum_eq_sum_of_support_subset _ hsub]
  simp only [smul_eq_mul]

/-- **Uniqueness of the solution of `Z = η (1 + Z)²`** when `η` has constant coefficient `0`. -/
theorem exAA_cat_unique {R : Type*} [CommRing R] (η Z W : PowerSeries R)
    (hη : constantCoeff η = 0) (hZ : Z = η * (1 + Z) ^ 2) (hW : W = η * (1 + W) ^ 2) :
    Z = W := by
  have hprod : (1 - η * (2 + Z + W)) * (Z - W) = 0 := by
    linear_combination hZ - hW
  have hunit : IsUnit (1 - η * (2 + Z + W)) := by
    rw [isUnit_iff_constantCoeff]
    simp [hη]
  exact sub_eq_zero.1 ((hunit.mul_right_eq_zero).1 hprod)

/-- The Catalan series is the unique solution of `ζ = ξ (1 + ζ)²` over any commutative ring. -/
theorem exAA_catR_unique {R : Type*} [CommRing R] (Z : PowerSeries R)
    (hZ : Z = X * (1 + Z) ^ 2) : Z = exAA_catR R :=
  exAA_cat_unique X Z (exAA_catR R) (by simp) hZ (exAA_catR_eq R)

/-- The series `ξ(ζ) = ζ/(1+ζ)² ∈ ℤ⟦ζ⟧` of tex 807. -/
noncomputable def exAA_xi : PowerSeries ℤ := X * invOfUnit ((1 + X) ^ 2) 1

/-- `ξ(ζ) · (1 + ζ)² = ζ`. -/
theorem exAA_xi_mul : exAA_xi * (1 + X) ^ 2 = X := by
  have h : ((1 + X) ^ 2 : PowerSeries ℤ) * invOfUnit ((1 + X) ^ 2) 1 = 1 :=
    mul_invOfUnit _ _ (by simp)
  unfold exAA_xi
  linear_combination (X : PowerSeries ℤ) * h

/-- `ξ(ζ)` has constant coefficient `0`. -/
theorem exAA_xi_constantCoeff : constantCoeff exAA_xi = 0 := by
  unfold exAA_xi
  simp

/-- **`ξ(ζ(ξ)) = ξ`:** substituting the Catalan series into `ξ = ζ/(1+ζ)²` gives back `ξ`. -/
theorem exAA_xi_subst_cat : exAA_xi.subst exAA_cat = X := by
  have hs : HasSubst exAA_cat := HasSubst.of_constantCoeff_zero' exAA_cat_constantCoeff
  have h := congrArg (substAlgHom hs) exAA_xi_mul
  rw [map_mul, map_pow, map_add, map_one, coe_substAlgHom, subst_X hs] at h
  have hunit : IsUnit ((1 + exAA_cat) ^ 2) := by
    rw [isUnit_iff_constantCoeff]
    simp [exAA_cat_constantCoeff]
  have h2 : (1 + exAA_cat) ^ 2 * (exAA_xi.subst exAA_cat - X) = 0 := by
    linear_combination h + exAA_cat_eq
  exact sub_eq_zero.1 ((hunit.mul_right_eq_zero).1 h2)

/-- **`ζ(ξ(ζ)) = ζ`:** substituting `ξ = ζ/(1+ζ)²` into the Catalan series gives back `ζ`. With
`exAA_xi_subst_cat`: the Catalan series is the formal inverse at zero of `ξ = ζ/(1+ζ)²`
(tex 807). -/
theorem exAA_cat_subst_xi : exAA_cat.subst exAA_xi = X := by
  have hs : HasSubst exAA_xi := HasSubst.of_constantCoeff_zero' exAA_xi_constantCoeff
  have h := congrArg (substAlgHom hs) exAA_cat_eq
  rw [map_mul, map_pow, map_add, map_one, coe_substAlgHom, subst_X hs] at h
  exact exAA_cat_unique exAA_xi _ X exAA_xi_constantCoeff h
    (by linear_combination -exAA_xi_mul)

/-- **Coefficient extraction through the Catalan substitution.** For every power series `F`
over a commutative ring, `[ξ^n] ((1+ζ)/(1-ζ)) · F(ζ) = Σ_{m=0}^{n} binom(2n, n+m) [ζ^m] F`. -/
theorem exAA_coeff_transform {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n ((1 + exAA_catR R) * exAA_catInvR R * F.subst (exAA_catR R)) =
      ∑ m ∈ Finset.range (n + 1), (Nat.choose (2 * n) (n + m) : R) * coeff m F := by
  rw [coeff_mul]
  have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff p.1 ((1 + exAA_catR R) * exAA_catInvR R) * coeff p.2 (F.subst (exAA_catR R)) =
        ∑ d ∈ Finset.range (n + 1), coeff d F *
          (coeff p.1 ((1 + exAA_catR R) * exAA_catInvR R) * coeff p.2 (exAA_catR R ^ d)) := by
    intro p hp
    have hp2 : p.2 ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
    rw [exAA_coeff_subst (exAA_catR R) F (exAA_catR_constantCoeff R) p.2 n hp2,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.mul_sum, ← coeff_mul]
  have e : (1 + exAA_catR R) * exAA_catInvR R * exAA_catR R ^ d =
      (1 + exAA_catR R) * exAA_catR R ^ d * exAA_catInvR R := by ring
  rw [e, exAA_catR_coeff_pow_mul]
  ring

/-- **The transform of densities, bulk form of (field:D-transform)** (tex 814-817). For any
sequence `q_m` (`m ≥ 1`) in a commutative ring and `n ≥ 1`:
`[ξ^n] (ζ/(1-ζ) + ((1+ζ)/(1-ζ)) Σ_{m ≥ 1} q_m ζ^m) = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m)
q_m`. With `ρ = -Σ q_m ζ^m` the left side is `[ξ^n] (ζ/(1-ζ) - ((1+ζ)/(1-ζ)) ρ)`, and the right
side is the formula (ons:moment-poly) defining `C_n`. -/
theorem exAA_C_transform {R : Type*} [CommRing R] (q : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    coeff n (exAA_catR R * exAA_catInvR R + (1 + exAA_catR R) * exAA_catInvR R *
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else q m).subst (exAA_catR R)) =
      ((n.centralBinom / 2 : ℕ) : R) +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : R) * q m := by
  rw [map_add, exAA_catR_coeff_div R n hn, exAA_coeff_transform]
  congr 1
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact Finset.mem_range.2 (by omega)
  · intro m hm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hm
    have hm0 : m = 0 := by omega
    simp [hm0]
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    simp [hm0]

/-- The Euler derivative of the Catalan series: `ξ ζ'(ξ) (1 - ζ) = ζ (1 + ζ)`. -/
theorem exAA_cat_derivative (R : Type*) [CommRing R] :
    X * d⁄dX (exAA_catR R) * (1 - exAA_catR R) = exAA_catR R * (1 + exAA_catR R) := by
  have hd := congrArg (fun φ ↦ d⁄dX φ) (exAA_catR_eq R)
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    derivative_X, smul_eq_mul, zero_add, nsmul_eq_mul] at hd
  norm_num at hd
  linear_combination (X * (1 + exAA_catR R)) * hd -
    (2 * X * d⁄dX (exAA_catR R) + (1 + exAA_catR R)) * exAA_catR_eq R

/-- **Euler transport** (tex 814-817, the change of variable behind (field:D-transform)). For
every power series `F` over a commutative ring:
`ξ ∂_ξ (F ∘ ζ) = ((1+ζ)/(1-ζ)) · ((ζ ∂_ζ F) ∘ ζ)`, stated without division as
`ξ ∂_ξ (F∘ζ) · (1 - ζ) = (1 + ζ) · ((ζ ∂_ζ F)∘ζ)`. -/
theorem exAA_euler_transport {R : Type*} [CommRing R] (F : PowerSeries R) :
    X * d⁄dX (F.subst (exAA_catR R)) * (1 - exAA_catR R) =
      (1 + exAA_catR R) * (X * d⁄dX F).subst (exAA_catR R) := by
  have hs := exAA_catR_hasSubst R
  rw [derivative_subst hs, subst_mul hs, subst_X hs]
  linear_combination ((d⁄dX F).subst (exAA_catR R)) * exAA_cat_derivative R

/-- The Euler derivative of `(1 + ζ)^N`: `ξ ∂_ξ (1+ζ)^N · (1 - ζ) = N ζ (1+ζ)^N`. -/
theorem exAA_one_add_cat_pow_derivative (R : Type*) [CommRing R] (N : ℕ) :
    X * d⁄dX ((1 + exAA_catR R) ^ N) * (1 - exAA_catR R) =
      (N : PowerSeries R) * exAA_catR R * (1 + exAA_catR R) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hl : d⁄dX ((1 + exAA_catR R) ^ (N + 1)) =
        d⁄dX ((1 + exAA_catR R) ^ N) * (1 + exAA_catR R) +
          (1 + exAA_catR R) ^ N * d⁄dX (exAA_catR R) := by
      rw [pow_succ, Derivation.leibniz]
      simp only [map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul]
      ring
    rw [hl]
    push_cast
    linear_combination (1 + exAA_catR R) * ih +
      (1 + exAA_catR R) ^ N * exAA_cat_derivative R

/-- Multiplication by a natural number that is not a zero divisor of `R` is injective on
`R⟦X⟧`. -/
theorem exAA_natCast_mul_eq_zero {R : Type*} [CommRing R] (N : ℕ)
    (hN : ∀ a : R, (N : R) * a = 0 → a = 0) (φ : PowerSeries R)
    (h : (N : PowerSeries R) * φ = 0) : φ = 0 := by
  ext k
  have hk := congrArg (coeff k) h
  have hC : (N : PowerSeries R) = C (N : R) := (map_natCast C N).symm
  rw [hC, coeff_C_mul, map_zero] at hk
  rw [map_zero]
  exact hN _ hk

/-- **The transformed density (field:D-transform)**, tex 814-817:
`D = -(ξ/N) ∂_ξ log G = ζ/(1-ζ) - ((1+ζ)/(1-ζ)) ρ(ζ)`, where `G(ξ) = Q(ζ)/(1+ζ)^N` and
`ρ(ζ) = (ζ/N) ∂_ζ log Q`.

Formal statement over a commutative ring `R` in which the natural number `N` is not a zero
divisor: let `Q` have constant coefficient `1`, let `ρ` satisfy `N ρ Q = ζ Q'` (the definition
of `ρ` without logarithm), let `G` satisfy `G (1+ζ)^N = Q(ζ)`, and let `D` satisfy
`N D G = -ξ G'`. Then `D (1 - ζ) = ζ - (1 + ζ) ρ(ζ)`. -/
theorem exAA_D_transform {R : Type*} [CommRing R] (N : ℕ)
    (hN : ∀ a : R, (N : R) * a = 0 → a = 0) (Q ρ G D : PowerSeries R)
    (hQ : constantCoeff Q = 1)
    (hρ : (N : PowerSeries R) * (ρ * Q) = X * d⁄dX Q)
    (hG : G * (1 + exAA_catR R) ^ N = Q.subst (exAA_catR R))
    (hD : (N : PowerSeries R) * (D * G) = -(X * d⁄dX G)) :
    D * (1 - exAA_catR R) =
      exAA_catR R - (1 + exAA_catR R) * ρ.subst (exAA_catR R) := by
  have hs := exAA_catR_hasSubst R
  -- the substituted definition of `ρ`
  have hρs := congrArg (substAlgHom hs) hρ
  rw [map_mul, map_mul, map_natCast, coe_substAlgHom] at hρs
  -- Euler transport for `Q`
  have hE := exAA_euler_transport Q
  rw [← hρs, ← hG] at hE
  -- differentiate `G (1+ζ)^N`
  have hl : d⁄dX (G * (1 + exAA_catR R) ^ N) =
      d⁄dX G * (1 + exAA_catR R) ^ N + G * d⁄dX ((1 + exAA_catR R) ^ N) := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [hl] at hE
  have hP := exAA_one_add_cat_pow_derivative R N
  -- units
  have hQs : constantCoeff (Q.subst (exAA_catR R)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,
      exAA_coeff_subst (exAA_catR R) Q (exAA_catR_constantCoeff R) 0 0 le_rfl]
    simp [hQ]
  have hGP : IsUnit (G * (1 + exAA_catR R) ^ N) := by
    rw [hG, isUnit_iff_constantCoeff, hQs]
    exact isUnit_one
  have hkey : (N : PowerSeries R) * ((G * (1 + exAA_catR R) ^ N) *
      (D * (1 - exAA_catR R) -
        (exAA_catR R - (1 + exAA_catR R) * ρ.subst (exAA_catR R)))) = 0 := by
    linear_combination (-1 : PowerSeries R) * hE + G * hP +
      ((1 + exAA_catR R) ^ N * (1 - exAA_catR R)) * hD
  have h0 := exAA_natCast_mul_eq_zero N hN _ hkey
  exact sub_eq_zero.1 ((hGP.mul_right_eq_zero).1 h0)

end Ising3D
