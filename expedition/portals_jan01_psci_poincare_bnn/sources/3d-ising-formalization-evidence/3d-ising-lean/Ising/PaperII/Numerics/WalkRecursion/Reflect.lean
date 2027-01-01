import Ising.PaperII.Numerics.WalkRecursion.Xi

/-!
# Stage SawT: the change of variables `Y = 1/y`, `z = t y³` (step 7)

`evidence/compnote_2026_12_03/ANCHOR.md`, step 7. The recursion works in the lattice-gas
variables `z` (activity) and `Y` (bond weight); the paper's polynomials `Q_V^mag`, `Q_{V,o}^mag`
(`exAH_QV`, `exAH_QVo`) are written in `t = z Y³` and `y = 1/Y`. On coefficients the change of
variables is the reflection `Y^k ↦ y^{3m - k}` of the coefficient of `z^m`
(`Polynomial.reflect (3 * m)`).

* `sawT_bdd f`: the coefficient of `z^m` of `f` has `Y`-degree at most `3m`, for every `m`.
  These series form a subring closed under inversion of series with constant term one
  (`sawT_bdd_one`, `sawT_bdd_mul`, `sawT_bdd_invOfUnit`).
* `sawT_refl f = Σ_m reflect_{3m}([z^m] f) t^m`. On the series of `sawT_bdd` it is
  multiplicative and commutes with inversion (`sawT_refl_one`, `sawT_refl_mul`,
  `sawT_refl_invOfUnit`).
* `sawT_refl_Xi`, `sawT_refl_XiRoot`: without boosts, `sawT_refl Ξ_V = Q_V^mag` and
  `sawT_refl Ξ_{V,o} = Q_{V,o}^mag` (uses `e(S) ≤ 3|S|`, `exAH_cBonds_card_le`).
* `sawT_rooted_reflect` (**step 7**): `Q_{V,o}^mag/Q_V^mag = sawT_refl (Ξ_{V,o}/Ξ_V)`, and
  `Ξ_{V,o}/Ξ_V` satisfies `sawT_bdd`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### Series with coefficients of bounded degree -/

/-- The coefficient of `z^m` has `Y`-degree at most `3m`, for every `m`. -/
def sawT_bdd (f : (ℤ[X])⟦X⟧) : Prop := ∀ m : ℕ, (PowerSeries.coeff m f).natDegree ≤ 3 * m

/-- The change of variables `Y = 1/y`, `z = t y³` on a series: the coefficient of `t^m` is the
reflection `Y^k ↦ y^{3m - k}` of the coefficient of `z^m`. -/
def sawT_refl (f : (ℤ[X])⟦X⟧) : (ℤ[X])⟦X⟧ :=
  PowerSeries.mk fun m ↦ Polynomial.reflect (3 * m) (PowerSeries.coeff m f)

/-- The coefficients of the reflected series. -/
theorem sawT_coeff_refl (f : (ℤ[X])⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (sawT_refl f) = Polynomial.reflect (3 * m) (PowerSeries.coeff m f) :=
  PowerSeries.coeff_mk _ _

/-- Reflection of polynomials commutes with finite sums. -/
theorem sawT_reflect_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  ext k
  simp only [Polynomial.coeff_reflect, Polynomial.finsetSum_coeff]

/-- The series one has coefficients of bounded degree. -/
theorem sawT_bdd_one : sawT_bdd 1 := by
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

/-- The reflection of the series one is one. -/
theorem sawT_refl_one : sawT_refl 1 = 1 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [sawT_coeff_refl, PowerSeries.coeff_one]
  by_cases h : m = 0
  · subst h
    simp only [↓reduceIte, mul_zero]
    rw [← Polynomial.C_1, Polynomial.reflect_C, pow_zero, mul_one]
  · simp only [h, ↓reduceIte]
    exact Polynomial.reflect_zero

/-- Products of series with coefficients of bounded degree have coefficients of bounded
degree. -/
theorem sawT_bdd_mul {f g : (ℤ[X])⟦X⟧} (hf : sawT_bdd f) (hg : sawT_bdd g) :
    sawT_bdd (f * g) := by
  intro m
  rw [PowerSeries.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 := hf p.1
  have h2 := hg p.2
  omega

/-- The reflection is multiplicative on series with coefficients of bounded degree. -/
theorem sawT_refl_mul {f g : (ℤ[X])⟦X⟧} (hf : sawT_bdd f) (hg : sawT_bdd g) :
    sawT_refl (f * g) = sawT_refl f * sawT_refl g := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [sawT_coeff_refl, PowerSeries.coeff_mul, PowerSeries.coeff_mul, sawT_reflect_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have e : 3 * m = 3 * p.1 + 3 * p.2 := by omega
  rw [sawT_coeff_refl, sawT_coeff_refl, e, Polynomial.reflect_mul _ _ (hf p.1) (hg p.2)]

/-- The inverse of a series with coefficients of bounded degree has coefficients of bounded
degree. -/
theorem sawT_bdd_invOfUnit {f : (ℤ[X])⟦X⟧} (hf : sawT_bdd f) :
    sawT_bdd (PowerSeries.invOfUnit f 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [PowerSeries.coeff_invOfUnit]
    by_cases h0 : m = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, inv_one, Units.val_one, neg_mul, one_mul,
        Polynomial.natDegree_neg]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦ ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases h1 : p.2 < m
      · simp only [h1, ↓reduceIte]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2 := hf p.1
        have h3 := ih p.2 h1
        omega
      · simp only [h1, ↓reduceIte, Polynomial.natDegree_zero, Nat.zero_le]

/-- The reflection commutes with the inversion of a series with constant term one and
coefficients of bounded degree. -/
theorem sawT_refl_invOfUnit {f : (ℤ[X])⟦X⟧} (hf : sawT_bdd f)
    (h1 : PowerSeries.constantCoeff f = 1) :
    sawT_refl (PowerSeries.invOfUnit f 1) = PowerSeries.invOfUnit (sawT_refl f) 1 := by
  symm
  refine sawT_inv_unique _ _ ?_ ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sawT_coeff_refl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, ← Polynomial.C_1, Polynomial.reflect_C,
      mul_zero, pow_zero, mul_one]
  · rw [← sawT_refl_mul hf (sawT_bdd_invOfUnit hf),
      PowerSeries.mul_invOfUnit f 1 (by simp [h1]), sawT_refl_one]

/-! ### The lattice gas without boosts and the paper's polynomials -/

/-- The coefficients of the weight of a set without boosts: `z^{|S|} Y^{e(S)}`. -/
theorem sawT_coeff_wt_zero (S : Finset Site) (m : ℕ) :
    PowerSeries.coeff m (sawT_wt (fun _ ↦ 0) S) =
      if m = S.card then (X : ℤ[X]) ^ (bonds S).card else 0 := by
  rw [sawT_wt, Finset.sum_const_zero, zero_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
    ite_mul, one_mul, zero_mul]

/-- A sum of weights of sets without boosts has coefficients of bounded degree: a set `S`
spans at most `3|S|` bonds. -/
theorem sawT_bdd_sum_wt (A : Finset (Finset Site)) :
    sawT_bdd (∑ S ∈ A, sawT_wt (fun _ ↦ 0) S) := by
  intro m
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
  rw [sawT_coeff_wt_zero]
  by_cases h : m = S.card
  · simp only [h, ↓reduceIte, Polynomial.natDegree_X_pow]
    exact exAH_cBonds_card_le unitVec S
  · simp only [h, ↓reduceIte, Polynomial.natDegree_zero, Nat.zero_le]

/-- The reflection of a sum of weights `z^{|S|} Y^{e(S)}` is the sum of the paper's weights
`t^{|S|} y^{3|S| - e(S)}`. -/
theorem sawT_refl_sum_wt (A : Finset (Finset Site)) :
    sawT_refl (∑ S ∈ A, sawT_wt (fun _ ↦ 0) S) =
      ((∑ S ∈ A, monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (bonds S).card)) : (ℤ[X])[X]) :
        (ℤ[X])⟦X⟧) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [sawT_coeff_refl, map_sum, sawT_reflect_sum, Polynomial.coeff_coe,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hle : (bonds S).card ≤ 3 * S.card := exAH_cBonds_card_le unitVec S
  rw [sawT_coeff_wt_zero, Polynomial.coeff_monomial_apply]
  by_cases h : m = S.card
  · subst h
    simp only [↓reduceIte]
    rw [Polynomial.reflect_monomial, Polynomial.revAt_le hle]
  · simp only [h, Ne.symm h, ↓reduceIte]
    exact Polynomial.reflect_zero

/-- `Ξ_V` without boosts has coefficients of bounded degree. -/
theorem sawT_bdd_Xi (V : Finset Site) : sawT_bdd (sawT_Xi V fun _ ↦ 0) :=
  sawT_bdd_sum_wt _

/-- `Ξ_{V,o}` without boosts has coefficients of bounded degree. -/
theorem sawT_bdd_XiRoot (V : Finset Site) (o : Site) : sawT_bdd (sawT_XiRoot V (fun _ ↦ 0) o) :=
  sawT_bdd_sum_wt _

/-- **Variables.** The reflection of `Ξ_V` without boosts is the paper's `Q_V^mag`. -/
theorem sawT_refl_Xi (V : Finset Site) :
    sawT_refl (sawT_Xi V fun _ ↦ 0) = ((exAH_QV V : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) :=
  sawT_refl_sum_wt _

/-- **Variables.** The reflection of `Ξ_{V,o}` without boosts is the paper's `Q_{V,o}^mag`. -/
theorem sawT_refl_XiRoot (V : Finset Site) (o : Site) :
    sawT_refl (sawT_XiRoot V (fun _ ↦ 0) o) = ((exAH_QVo V o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) :=
  sawT_refl_sum_wt _

/-- **Step 7 (variables).** The quotient `Ξ_{V,o}/Ξ_V` (no boosts) has coefficients of bounded
degree, and the paper's rooted quotient `Q_{V,o}^mag/Q_V^mag` is its reflection:
`[t^m] Q_{V,o}^mag/Q_V^mag = reflect_{3m} [z^m] Ξ_{V,o}/Ξ_V`. -/
theorem sawT_rooted_reflect (V : Finset Site) (o : Site) :
    sawT_bdd (sawT_XiRoot V (fun _ ↦ 0) o *
        PowerSeries.invOfUnit (sawT_Xi V fun _ ↦ 0) 1) ∧
      ((exAH_QVo V o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) *
          PowerSeries.invOfUnit ((exAH_QV V : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) 1 =
        sawT_refl (sawT_XiRoot V (fun _ ↦ 0) o *
          PowerSeries.invOfUnit (sawT_Xi V fun _ ↦ 0) 1) := by
  have hb := sawT_bdd_invOfUnit (sawT_bdd_Xi V)
  refine ⟨sawT_bdd_mul (sawT_bdd_XiRoot V o) hb, ?_⟩
  rw [sawT_refl_mul (sawT_bdd_XiRoot V o) hb,
    sawT_refl_invOfUnit (sawT_bdd_Xi V) (sawT_Xi_constantCoeff V _), sawT_refl_Xi,
    sawT_refl_XiRoot]

end

end Ising3D
