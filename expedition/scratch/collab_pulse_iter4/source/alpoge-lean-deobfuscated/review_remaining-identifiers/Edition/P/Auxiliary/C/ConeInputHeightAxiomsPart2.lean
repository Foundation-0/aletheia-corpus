/- Reading edition
Defines matrix heights, coordinate inclusion and permutation matrices, row-support
logarithms and prime-local transport defects for subobjects, then packages degree axioms
covering summability, nonpositivity, block sums, reindexing and integer actions.
-/

module

public import P.Auxiliary.C.ConeInputAndLocalPlaceData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

def matrixHeight {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def projLeft (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def inclRight (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def equivMatrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def logRowSupport {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace ArithmeticModel
variable (A : ArithmeticModel) {ι κ : Type} [Fintype ι] [Fintype κ]
def localMapDefect (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.placeImage ℓ (S.map (intMatrixCast ℚ t))) ((A.placeImage ℓ S).map t)
def globalMapDefect (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.localMapDefect ℓ t S
def localJoinDefect (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.placeImage ℓ (S ⊔ S')) (A.placeImage ℓ S ⊔ A.placeImage ℓ S')).toReal
variable {A}
abbrev mapIntMatrix (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := SubmoduleModel.Sub.map (intMatrixCast ℚ t) S
abbrev infKer (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (inclRight ι κ)) S
abbrev sharp_inequalities_and_all_degrees (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := SubmoduleModel.Sub.map (intMatrixCast ℚ (projLeft ι κ)) S
abbrev perm_matrix (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := SubmoduleModel.Sub.map (equivMatrix ℚ e) S
abbrev blockSum2 (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := SubmoduleModel.Sub.blockSum S S'
abbrev replicate2 (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := SubmoduleModel.Sub.stack fun _ : Fin n => S
end ArithmeticModel

open ArithmeticModel in
structure DegreeTheory (A : ArithmeticModel) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Generated S → A.globalMapDefect t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.Generated S → deg S ≤ 0
  blockSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.Generated S → A.Generated S' →
    deg (blockSum2 S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.Generated S → deg (perm_matrix e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.Generated S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.basicSubs, -Real.binEntropy (FiniteRankModel.size2 U) ≤ deg U
  commutant_bound_of_pow_sub : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Generated S →
    Function.Injective g.mulVec →
    deg S + A.tau2 g S - FiniteRankModel.size2 S * Real.log (matrixHeight g) - logRowSupport g ≤ deg (ArithmeticModel.mapIntMatrix g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.Generated S →
    deg S + A.tau2 (projLeft ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (sharp_inequalities_and_all_degrees S)

end AuxiliaryTheory
