/- Reading edition
Builds chart support data from points on the projective line with pairwise independent
chart rows, defines truncated and Frobenius-rescaled support fibres with their limit, and
embeds prime field projective points into a larger field.
-/

module
public import P.Analytic.S.SingleModuleReexportJ

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
section LocalModels
variable {K : Type} [Field K] (M : FiniteRankModel.{0} K)
abbrev UnitSubobject := M.Sub Unit
abbrev TriBits := Filtration2 (UnitSubobject M)
variable {M}
theorem chart_first_row_cross_products_ne2 (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    chartMatrix (N.equivFin.symm v).1 0 0 * chartMatrix (N.equivFin.symm w).1 0 1 ≠
      chartMatrix (N.equivFin.symm v).1 0 1 * chartMatrix (N.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have hFinPreimageValsNe : (N.equivFin.symm v).1 ≠ (N.equivFin.symm w).1 := fun h => hvw (by simpa using h)
  generalize (N.equivFin.symm v).1 = s, (N.equivFin.symm w).1 = t at hFinPreimageValsNe ⊢
  induction s <;> induction t <;> simp_all [chartMatrix, eq_comm]
def chartSupportData (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (R : ℕ) : Data2 M N.card where
  g v := chartMatrix (N.equivFin.symm v).1
  det v := by rw [det_chartMatrix]; exact one_ne_zero
  pairwise_first_rows_independent := chart_first_row_cross_products_ne2 N
  z v := normalizeTrunc R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := boundedBy_rounded_truncation R _
variable [Infinite K]
def truncatedSupportFiber (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (R : ℕ) (s : OnePoint K) : TriBits M :=
  (chartSupportData N z R).supportFiltration.eval2 (point2 s)
open Classical in
def scaledSupportData (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (f : ℕ) : Data2 M (N.image (Λ.onePointInverseIterate f)).card :=
  chartSupportData (N.image (Λ.onePointInverseIterate f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def rescaledSupportFiber (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (s : OnePoint K) (f : ℕ) : TriBits M :=
  (Λ.Q f)⁻¹ • (scaledSupportData Λ N z f).supportFiltration.eval2 (point2 (Λ.onePointInverseIterate f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev invFrobeniusPow (e : ℕ) : OnePoint K → OnePoint K := (FrobeniusData.iterateFrobenius2 K p).onePointInverseIterate e
def supportFiberLimit (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (s : OnePoint K) : TriBits M :=
  haveI : Nonempty (TriBits M) := ⟨0⟩
  limUnder atTop (rescaledSupportFiber (FrobeniusData.iterateFrobenius2 K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem one_point_algebra_map_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := fun a b h => by
  induction a <;> induction b <;> simp_all [(algebraMap (ZMod p) K).injective.eq_iff]
def embed2 [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), one_point_algebra_map_injective p⟩

end LocalModels
end AuxiliaryTheory.PrimeCoordinates
