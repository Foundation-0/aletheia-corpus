import Ising.PaperII.DifferentialAlgebra.Closure.Classes

set_option autoImplicit false

/-!
# Derivations of Hahn series (stage P2R)

Auxiliary file for the formal convention of App. I l.348-354 ("a common iterated Laurent series
field in the angular variables, with `ξ`-powers bounded below; residues are taken coefficientwise
in `ξ`").

`R⟦Γ⟧ = HahnSeries Γ R` is the ring of formal series `Σ_g a_g x^g` with well-ordered support in a
linearly ordered abelian group `Γ`. For `Γ = ℤ` these are the Laurent series `R((ξ))`; for `Γ = ℤ^m`
with the lexicographic order they are the iterated Laurent series in `m` variables.

* `p2R_euler χ`: the Euler derivation `x^g ↦ χ(g) x^g` of an additive map `χ : Γ → ℤ`;
* `p2R_hahnD χ e`: the derivation `x^g ↦ χ(g) x^{g-e}`; for `Γ = ℤ^m`, `χ` the `j`-th coordinate and
  `e` the `j`-th unit vector this is `∂/∂x_j`;
* `p2R_coeffDer d`: a derivation `d` of `R` acting on the coefficients;
* `p2R_coeffMap φ`: a linear map `φ : R → R'` acting on the coefficients.
-/

namespace Ising3D

noncomputable section

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {E R : Type*} [Field E] [CommRing R] [Algebra E R]

/-- A linear map applied to the coefficients of a Hahn series. -/
def p2R_coeffMap {R' : Type*} [CommRing R'] [Algebra E R'] (φ : R →ₗ[E] R') :
    HahnSeries Γ R →ₗ[E] HahnSeries Γ R' where
  toFun f := f.map φ
  map_add' f g := by
    ext n
    simp [HahnSeries.map_coeff]
  map_smul' c f := by
    ext n
    simp [HahnSeries.map_coeff]

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
/-- Coefficients of `p2R_coeffMap`. -/
@[simp]
theorem p2R_coeffMap_coeff {R' : Type*} [CommRing R'] [Algebra E R'] (φ : R →ₗ[E] R')
    (f : HahnSeries Γ R) (g : Γ) : (p2R_coeffMap φ f).coeff g = φ (f.coeff g) :=
  rfl

/-- A derivation `d` of `R` acting on the coefficients of Hahn series is a derivation. -/
def p2R_coeffDer (d : Derivation E R R) : Derivation E (HahnSeries Γ R) (HahnSeries Γ R) :=
  Derivation.mk' (p2R_coeffMap d.toLinearMap) (by
    intro f h
    ext g
    have h1 : (p2R_coeffMap d.toLinearMap f).support ⊆ f.support := by
      intro x hx h0
      exact hx (by rw [p2R_coeffMap_coeff, h0, map_zero])
    have h2 : (p2R_coeffMap d.toLinearMap h).support ⊆ h.support := by
      intro x hx h0
      exact hx (by rw [p2R_coeffMap_coeff, h0, map_zero])
    rw [smul_eq_mul, smul_eq_mul, mul_comm h, HahnSeries.coeff_add', Pi.add_apply,
      HahnSeries.coeff_mul_left' f.isPWO_support h1,
      HahnSeries.coeff_mul_right' h.isPWO_support h2, p2R_coeffMap_coeff, HahnSeries.coeff_mul,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change d (f.coeff x.1 * h.coeff x.2) = f.coeff x.1 * d (h.coeff x.2) +
      d (f.coeff x.1) * h.coeff x.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (h.coeff x.2)])

/-- Coefficients of `p2R_coeffDer`. -/
@[simp]
theorem p2R_coeffDer_coeff (d : Derivation E R R) (f : HahnSeries Γ R) (g : Γ) :
    (p2R_coeffDer d f).coeff g = d (f.coeff g) :=
  rfl

/-- The Euler operator `x^g ↦ χ(g) x^g` as a linear map. -/
def p2R_eulerLin (χ : Γ →+ ℤ) : HahnSeries Γ R →ₗ[E] HahnSeries Γ R where
  toFun f :=
    { coeff := fun g ↦ χ g • f.coeff g
      isPWO_support' := f.isPWO_support.mono fun x hx h0 ↦ hx (by
        change χ x • f.coeff x = 0
        rw [h0, smul_zero]) }
  map_add' f h := by
    ext g
    exact smul_add _ _ _
  map_smul' c f := by
    ext g
    exact smul_comm _ _ _

omit [IsOrderedAddMonoid Γ] in
/-- Coefficients of the Euler operator. -/
@[simp]
theorem p2R_eulerLin_coeff (χ : Γ →+ ℤ) (f : HahnSeries Γ R) (g : Γ) :
    (p2R_eulerLin (E := E) χ f).coeff g = χ g • f.coeff g :=
  rfl

/-- **The Euler derivation** `x^g ↦ χ(g) x^g` of an additive map `χ : Γ → ℤ`. -/
def p2R_euler (χ : Γ →+ ℤ) : Derivation E (HahnSeries Γ R) (HahnSeries Γ R) :=
  Derivation.mk' (p2R_eulerLin χ) (by
    intro f h
    ext g
    have h1 : (p2R_eulerLin (E := E) χ f).support ⊆ f.support := by
      intro x hx h0
      exact hx (by rw [p2R_eulerLin_coeff, h0, smul_zero])
    have h2 : (p2R_eulerLin (E := E) χ h).support ⊆ h.support := by
      intro x hx h0
      exact hx (by rw [p2R_eulerLin_coeff, h0, smul_zero])
    rw [smul_eq_mul, smul_eq_mul, mul_comm h, HahnSeries.coeff_add', Pi.add_apply,
      HahnSeries.coeff_mul_left' f.isPWO_support h1,
      HahnSeries.coeff_mul_right' h.isPWO_support h2, p2R_eulerLin_coeff, HahnSeries.coeff_mul,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hg : x.1 + x.2 = g := (Finset.mem_antidiagonal.mp hx).2.2
    rw [p2R_eulerLin_coeff, p2R_eulerLin_coeff, ← hg, map_add, add_smul, smul_mul_assoc,
      mul_smul_comm, add_comm])

/-- **The derivation `x^g ↦ χ(g) x^{g-e}`.** -/
def p2R_hahnD (χ : Γ →+ ℤ) (e : Γ) : Derivation E (HahnSeries Γ R) (HahnSeries Γ R) :=
  HahnSeries.single (-e) (1 : R) • p2R_euler χ

/-- Coefficients of `p2R_hahnD`: `[x^g] ∂f = χ(g+e) [x^{g+e}] f`. -/
@[simp]
theorem p2R_hahnD_coeff (χ : Γ →+ ℤ) (e : Γ) (f : HahnSeries Γ R) (g : Γ) :
    (p2R_hahnD (E := E) χ e f).coeff g = χ (g + e) • f.coeff (g + e) := by
  change (HahnSeries.single (-e) (1 : R) * p2R_euler (E := E) χ f).coeff g = _
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  rfl

end

end Ising3D
