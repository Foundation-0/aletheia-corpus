/- Reading edition
For invertible g, graded jet dimension equals growth rate. Proves slice and Frobenius
identities, pairing and split-distance bounds, and builds graded jet filtrations.
-/

module

public import P.Auxiliary.S.ShiftedJetsAndLocalPairings
import P.Auxiliary.F.FrobeniusPullbackJetLemmas
import P.Auxiliary.O.OppositePairLocalPairingBound
import P.Auxiliary.O.OppositePairJetSpaceDistance

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def IsSplitAlong (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace SaturatedFamily
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M)
include hg
theorem dim_gradedJetSpace : FiniteRankModel.relativeDimension (𝔟.gradedJetSpace g c) = 𝔟.growthRate := OppositePair.dim_gradedJetSpace hg 𝔟 c
omit hg in
theorem gradedJetSpace_mono {𝔟 otherFamily2 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily2) : 𝔟.gradedJetSpace g c ≤ otherFamily2.gradedJetSpace g c := OppositePair.gradedJetSpace_mono h g c
theorem gradedJetSpace_const (S : M.Sub Unit) : (const S).gradedJetSpace g c = c.cellSplit Unit S := OppositePair.gradedJetSpace_const hg c S
theorem isCellSplit_gradedJetSpace : Filtration2.IsCellSplit c.z c.z' (𝔟.gradedJetSpace g c) := OppositePair.isCellSplit_gradedJetSpace 𝔟 g c
theorem gradedJetSpace_slice_eq_leading (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.gradedJetSpace g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.leadingCoefficientSpace g c.z c.R j := by
  rw [OppositePair.step_eq_intStep c.z (m := c.R - j) (by simp), OppositePair.step_eq_intStep c.z (m := c.R - j + 1) (by simp)]
  exact OppositePair.gradedJetSpace_slice_eq_leading 𝔟 g c ⟨j, Nat.lt_succ_of_le hj⟩
theorem gradedJetSpace_translate {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : CellDecomposition M)
    (m : ℤ) (hz : c'.z = c.z.translate2 m) (hz' : c'.z' = c.z'.translate2 (-m)) : 𝔟.gradedJetSpace g' c' = 𝔟.gradedJetSpace g c :=
  (OppositePair.gradedJetSpace_shift_invariant hz hz' hg' 𝔟).trans (OppositePair.gradedJetSpace_of_row_proportional hg hg' h 𝔟 c)
theorem gradedJetSpace_of_zero (hz : c.z = 0) : 𝔟.gradedJetSpace g c = 𝔟.eval2 (firstRowKernelVector g) := OppositePair.gradedJetSpace_of_zero hg 𝔟 hz
theorem gradedJetSpace_changeCoordinates (γ : GL (Fin 2) K) : (𝔟.changeCoordinates γ).gradedJetSpace (g * γ) c = 𝔟.gradedJetSpace g c := by
  simp only [gradedJetSpace, leadingCoefficientSpace, jets_change_coordinates]
theorem gradedJetSpace_map {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) (c' : CellDecomposition N)
    (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).gradedJetSpace g c' = φ.app Unit (𝔟.gradedJetSpace g c) := OppositePair.gradedJetSpace_map φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem gradedJetSpace_pull (Λ : FrobeniusData K) (s : OnePoint K) :
    (𝔟.pull Λ).gradedJetSpace (chartMatrix s) (c.smul Λ.q) = 𝔟.gradedJetSpace (chartMatrix (Λ.up 1 s)) c := OppositePair.gradedJetSpace_pull 𝔟 c Λ s
theorem localPairing_sub_le_inner_gradedJet (y : M.F) :
    𝔟.localPairing g y - 𝔟.localPairing g c.z ≤ pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') := OppositePair.localPairing_sub_le_inner_gradedJet hg 𝔟 c y
theorem gradedJetSpace_dist_le_four_dim (c' : CellDecomposition M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitAlong A B (c.z.step a) ∧ IsSplitAlong A B (c.z'.step a) ∧ IsSplitAlong A B (c'.z.step a) ∧
      IsSplitAlong A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ValuedLattice.dist2 (𝔟.gradedJetSpace g c) (𝔟.gradedJetSpace g c') ≤ 4 * FiniteRankModel.relativeDimension B :=
  OppositePair.gradedJetSpace_dist_le_four_dim hg 𝔟 c c' hAB (fun a => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsSplitAlong] using hs a) he
end SaturatedFamily

theorem SaturatedFiltration.isFiltration_gradedJetSpace (b : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : CellDecomposition M) :
    IsFiltration fun a => (b.step a).gradedJetSpace g c :=
  b.map_steps_form_filtration (·.gradedJetSpace g c) (fun _ _ h => SaturatedFamily.gradedJetSpace_mono c h) ((SaturatedFamily.gradedJetSpace_const hg c _).trans (c.cellSplit_top _))
    ((SaturatedFamily.gradedJetSpace_const hg c _).trans (c.cellSplit_bot _))
def SaturatedFiltration.gradedJetSpace (b : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : CellDecomposition M) : M.F :=
  (b.isFiltration_gradedJetSpace hg c).toFiltration3
end LocalModels
end AuxiliaryTheory
