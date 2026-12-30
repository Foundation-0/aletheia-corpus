module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearDenominator

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace InverseTower

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def degreeFamily (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WittJetsTheory.Fil (O K dep) where
  F γ := (weightedDegreeLE p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := dLe_pow (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (weightedDegreeLE p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := dLe_mul (p := p) ha hb
    show a * b ∈ weightedDegreeLE p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def freeFamily (u : Var dep) : WittJetsTheory.Fil (O K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end InverseTower

theorem inverseTower : InverseTower := by
  intro p _ K _ _ ι dep m y
  refine ⟨AbcNumberFields.SharpDiscriminant.RationalSystems.invClear (m + 1) y, ?_, ?_, ?_⟩
  · rw [AbcNumberFields.SharpDiscriminant.RationalSystems.truncate_mul_invClear]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WittJetsTheory.ComponentsInFiltration (InverseTower.degreeFamily p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ weightedDegreeLE p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := AbcNumberFields.SharpDiscriminant.RationalSystems.isobaric_invClear (m + 1) hI j hj
    change _ ∈ weightedDegreeLE p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact AbcNumberFields.SharpDiscriminant.RationalSystems.isobaric_invClear (Φ := InverseTower.freeFamily K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end AbcNumberFields.BinaryForm.AlgebraAtPrime
