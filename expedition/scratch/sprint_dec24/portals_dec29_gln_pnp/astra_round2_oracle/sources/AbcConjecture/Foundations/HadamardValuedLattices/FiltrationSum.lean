module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
import AbcConjecture.Foundations.HadamardValuedLattices.LovaszExtension.Product
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationDistance.IntegralFormula

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
def filtrationInner (x y : Fil L) : ℝ := ∫ p, p.1 * p.2 ∂law2 x y
theorem filtrationDist_sq (x y : Fil L) : filtrationDist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂law2 x y := FilDistance.filtrationDist_sq x y
theorem integrable_rel (x y : Fil L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => ValLat.rel (x.step a) (y.step (a - r)) := FilDistance.integrable_rel x y r
theorem ell_eq (x y : Fil L) (r : ℝ) (hr : 0 ≤ r) : ell x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂law2 x y :=
  FilDistance.ell_eq x y r
theorem integrableOn_ell (x y : Fil L) : IntegrableOn (ell x y) (Set.Ioi 0) := FilDistance.integrableOn_ell x y
theorem sum_step_mem {S : Sublattice L} {x y : Fil L} (hx : (Set.range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (sum x y).step c ∈ S := LovaszExtension.sum_step_mem hx hxS hyS c
theorem sum_comm (x y : Fil L) : sum x y = sum y x := LovaszExtension.sum_comm x y
theorem choquet_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Fil L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : choquet deg x + choquet deg y ≤ choquet deg (sum x y) :=
  LovaszExtension.choquet_sum deg S h0 sup hx hy hxS hyS
theorem law2_comp (φ ψ : ℝ → ℝ) (hφ : Lev φ) (hψ : Lev ψ) (x y : Fil L) :
    law2 (comp φ hφ x) (comp ψ hψ y) = (law2 x y).map fun p => (φ p.1, ψ p.2) := LovaszExtension.jointLaw_comp φ ψ hφ hψ x y
theorem law2_self (x : Fil L) : law2 x x = x.law.map fun a => (a, a) := LovaszExtension.jointLaw_self x
theorem law2_scale (s t : ℝ≥0) (x y : Fil L) :
    law2 (scale s x) (scale t y) = (law2 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  LovaszExtension.jointLaw_scale s t x y
theorem law2_sum (x y : Fil L) : law2 x (sum x y) = (law2 x y).map fun p => (p.1, p.1 + p.2) := LovaszExtension.jointLaw_sum x y
theorem law_sum (x y : Fil L) : (sum x y).law = (law2 x y).map fun p => p.1 + p.2 := LovaszExtension.law_sum x y
theorem finiteProduct_add_le_sum (z : Fil L) {x y : Fil L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    filtrationInner z x + filtrationInner z y ≤ filtrationInner z (sum x y) := LovaszExtension.lawProduct_add_le_sum z hx hy
end Fil

end AbcFoundations
