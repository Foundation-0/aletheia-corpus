import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.E.Homog (homogenizationDegree kap)

namespace HomogenisedMapWeight

theorem kap_le {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    kap n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold kap homogenizationDegree
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem weight_le_mul {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end HomogenisedMapWeight

open HomogenisedMapWeight in
theorem mapWeight : MapWeight := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ hdeg i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (hdeg i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (kap n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (kap n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          weight_le_mul _ _ (kap_le n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (hdeg i))
      _ = (n + 1) * k ^ 3 := by ring

end AbcNumberFields.DegreeFree.Homog
