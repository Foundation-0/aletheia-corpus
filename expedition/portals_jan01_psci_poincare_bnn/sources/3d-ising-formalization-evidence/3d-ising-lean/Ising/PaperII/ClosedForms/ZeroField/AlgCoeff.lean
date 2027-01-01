import Ising.Shared.Arithmetic.MeromorphicFunctions.DifferentialAlgebra

/-!
# Algebraicity of the coefficients of a cofactor (stage NoGoB, part B2)

Let `U ∈ ℂ[t][z]` be a nonzero polynomial and suppose that, over `ℂ⟦t⟧`, `U = f · B` with `f`
monic. Then every coefficient of `B` (and of `f`) is algebraic over `ℂ[t]`: the roots of `f` in
an algebraic closure of the fraction field of `ℂ⟦t⟧` are roots of `U`, hence algebraic over
`ℂ[t]`; the coefficients of the monic `f` are polynomials in these roots; and `B` is the
quotient of `U` by the monic `f`, whose coefficients are polynomials in those of `U` and `f`.

The two helper statements are proved for an arbitrary extension `R → S` of integral domains
(`R = ℂ[t]`, `S = ℂ⟦t⟧` in the application).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

open Polynomial

namespace Ising3D

noncomputable section

/-- **The coefficients of a monic factor are algebraic.** Let `R → S` be integral domains,
`U ∈ R[z]` nonzero, and `U = f · B` over `S` with `f` monic. Then every coefficient of `f` is
algebraic over `R`. Proof: in an algebraic closure `Ω` of `Frac S` the monic `f` is the product
of the `z - α` over its roots `α`; each `α` is a root of `U ≠ 0`, hence algebraic over `R`; the
algebraic elements of `Ω` form a subalgebra, so the coefficients of `f` are algebraic as
elements of `Ω`, and therefore as elements of `S` because `S → Ω` is injective. -/
theorem noGoB_isAlgebraic_coeff_monic_factor {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (U : R[X]) (hU : U ≠ 0) (f B : S[X])
    (hf : f.Monic) (h : U.map (algebraMap R S) = f * B) (n : ℕ) :
    IsAlgebraic R (f.coeff n) := by
  let Ω := AlgebraicClosure (FractionRing S)
  have hinj : Function.Injective (algebraMap S Ω) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) Ω]
    exact (algebraMap (FractionRing S) Ω).injective.comp
      (IsFractionRing.injective S (FractionRing S))
  have hroot : ∀ a ∈ (f.map (algebraMap S Ω)).roots,
      a ∈ (algebraMap (Subalgebra.algebraicClosure R Ω) Ω).range := by
    intro a ha
    have ha0 : (f.map (algebraMap S Ω)).eval a = 0 := (mem_roots'.mp ha).2
    have halg : IsAlgebraic R a := by
      refine ⟨U, hU, ?_⟩
      rw [← eval_map_algebraMap, IsScalarTower.algebraMap_eq R S Ω, ← map_map, h,
        Polynomial.map_mul, eval_mul, ha0, zero_mul]
    exact ⟨⟨a, halg⟩, rfl⟩
  have hl := (IsAlgClosed.splits (f.map (algebraMap S Ω))).mem_lift_of_roots_mem_range
    (hf.map _) _ hroot
  rw [lifts_iff_coeff_lifts] at hl
  obtain ⟨⟨y, hy⟩, hy2⟩ := hl n
  rw [coeff_map] at hy2
  rw [← isAlgebraic_algebraMap_iff hinj (R := R), ← hy2]
  exact hy

/-- **The coefficients of the cofactor of a monic factor are algebraic.** Let `R → S` be
integral domains, `U ∈ R[z]` nonzero, and `U = f · B` over `S` with `f` monic. Then every
coefficient of `B` is algebraic over `R`. Proof: let `T ⊆ S` be the subalgebra of the elements
algebraic over `R`. By `noGoB_isAlgebraic_coeff_monic_factor` the monic `f` is the image of a
monic `g ∈ T[z]`, and `U` is the image of a polynomial over `T`; since division by a monic
polynomial commutes with base change, `B = U /ₘ f` is the image of a polynomial over `T`. -/
theorem noGoB_isAlgebraic_coeff_cofactor {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (U : R[X]) (hU : U ≠ 0) (f B : S[X])
    (hf : f.Monic) (h : U.map (algebraMap R S) = f * B) (i : ℕ) :
    IsAlgebraic R (B.coeff i) := by
  have hfl : f ∈ lifts (algebraMap (Subalgebra.algebraicClosure R S) S) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨f.coeff n, noGoB_isAlgebraic_coeff_monic_factor U hU f B hf h n⟩, rfl⟩
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic hfl hf
  have hB : B = ((U.map (algebraMap R (Subalgebra.algebraicClosure R S))) /ₘ g).map
      (algebraMap (Subalgebra.algebraicClosure R S) S) := by
    rw [map_divByMonic _ hgm, hg, map_map, ← IsScalarTower.algebraMap_eq, h,
      mul_divByMonic_cancel_left _ hf]
  rw [hB, coeff_map]
  exact Subtype.property _

/-- **The coefficients of a cofactor are algebraic.** If a nonzero `U ∈ ℂ[t][z]` factors over
`ℂ⟦t⟧` as `U = f · B` with `f` monic, then every coefficient of `B` is algebraic over `ℂ[t]`. -/
theorem noGoB_isAlgebraic_coeff_of_monic_mul (U : ℂ[X][X]) (hU : U ≠ 0)
    (f B : Polynomial ℂ⟦X⟧) (hf : f.Monic)
    (h : U.map (algebraMap ℂ[X] ℂ⟦X⟧) = f * B) (i : ℕ) : IsAlgebraic ℂ[X] (B.coeff i) :=
  noGoB_isAlgebraic_coeff_cofactor U hU f B hf h i

end

end Ising3D
