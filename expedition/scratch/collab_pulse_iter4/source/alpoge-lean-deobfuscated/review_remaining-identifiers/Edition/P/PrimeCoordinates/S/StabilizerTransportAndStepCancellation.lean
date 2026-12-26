/- Reading edition
Constructs coordinate changes fixing a dual coordinate, transports cancellation to
admissible vector and form pairs, and derives Gram nonnegativity from step indicators.
-/

module

public import P.PrimeCoordinates.C.ConjugationLimitExtensions
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas
import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
    {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair ResidualDecomposition

theorem gram_nonneg_of_step_gram_nonneg {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} (hx : x.firstMoment = 0)
    (h : ∀ t, 0 ≤ pairing2 (Filtration2.indicator2 (y.step t)) x) : 0 ≤ pairing2 y x := by
  rw [Filtration2.inner_eq_integral_centered_step]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t

theorem exists_transfer_vector_system (Q : VectorFiltrationSystem a) (i : EquivariantEmbedding a b) : ∃ Q' :
    VectorFiltrationSystem b, ∀ v, Q'.F v = i.toFiltration3 (Q.F v) :=
  ⟨{ F v := i.toFiltration3 (Q.F v)
     F_equivariant g d hd := by rw [← i.toFiltration_equivariant, Q.F_equivariant g d hd]
     F_smul_invariant c d hc := by rw [Q.F_smul_invariant c d hc]
     mean := (firstMoment_mapFiltration _ _ _).trans Q.mean
     inner_zero_left3 := (gram_mapFiltration _ _ _ _).trans Q.inner_zero_left3
     F_add_box_eq := by simp only [EquivariantEmbedding.toFiltration3, ← isoTransfer_add, Q.F_add_box_eq] }, fun _ => rfl⟩

theorem exists_stabilizer_map_basis_and_form {v : CoordSpace p} {ψ : CoordDual p} (hCoord1Zero : coordForm2 p 1 v =
    0) (hψ : IsAdmissibleForm p ψ) (h : ψ v = 1) :
    ∃ g : finitaryGL p, g.1 (e p 0) = v ∧ dualAction g (coordForm2 p 0) = ψ ∧ dualAction g (coordForm2 p 1) = coordForm2 p 1 := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame ![v, e p 1 - ψ (e p 1) • v] ![ψ, coordForm2 p 1]
    (by simp [Fin.forall_fin_two, hψ, admissible_coordForm]) (by simp [Fin.forall_fin_two, h, hCoord1Zero])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩

theorem cancels_of_stabilizer_fixed (X : EquivariantFiltrationPair a) {z : M.F} (hz : ∀ g, dualAction g (coordForm2 p 1) =
    coordForm2 p 1 → a.toFiltration3 g z = z)
    (h : X.cancelsAt 0 z) {v ψ} (hCoord1Zero : coordForm2 p 1 v = 0) (hψ : IsAdmissibleForm p ψ) (h' : ψ v ≠ 0) :
    Filtration2.CancelsOnSteps (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_stabilizer_map_basis_and_form (v := (ψ v)⁻¹ • v) (by simp [hCoord1Zero]) hψ (by simp [h'])
  have := cancelsOnSteps_action a g h
  rwa [hz g h₂, X.F_equivariant g _ (e_ne_zero2 0), X.G_equivariant g _ (admissible_coordForm 0), h₀,
      X.F_smul_invariant _ _ (inv_ne_zero h'),
    show coordForm2 p 0 ∘ₗ _ = ψ from h₁] at this

theorem dual_action_fixes_basis_filtration (Q : VectorFiltrationSystem a) (g : finitaryGL p) (hg :
    dualAction g (coordForm2 p 1) = coordForm2 p 1) :
    (a.comp (tau2 p)).toFiltration3 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [GroupAction2.induced_comp, Q.F_equivariant _ _ (e_ne_zero2 1), ← formToVector_coordForm,
      tau_apply_formToVector g (admissible_coordForm 1), hg]

end AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
