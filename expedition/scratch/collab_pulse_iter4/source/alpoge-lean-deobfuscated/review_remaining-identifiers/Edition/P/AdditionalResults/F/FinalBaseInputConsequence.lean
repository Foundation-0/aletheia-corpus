/- Reading edition
Derives the final base consequence for abelian variety data using a dimension equality and
an auxiliary witness associated with the embedding.
-/

import P.AdditionalResults.E.EquivariantLiftAndModularImage
import P.AdditionalResults.A.AnalyticFrameRealizationStatements

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P
open diagonalEqualizer.stepFiber GrowthBounds

theorem final_consequence_of_base (base_input_of_profinite_integers : ProfiniteIntegerLaws) : SiegelModelFieldBound := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ hFSpec l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, π, b⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim (mollify A)) (model5 (mollify A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, hZSpec, -⟩ := base_witness_of_siegel_input (n := Fin (8 * AbelianVarietyGalois.dim (mollify A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := SymplecticLift.field (A := model5 (mollify A)) (g := AbelianVarietyGalois.dim (mollify A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (le_E_one_of_Le hFSpec (Le.mul (Le.factorial3 (Le.pow Le.discriminant_estimates_le_bound (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub l))))
    Le.discriminant_estimates_le_bound))), m, fun k' le r hr => ?_⟩
  have x := F.uniformization2
  refine SymplecticLift.hasSiegelModel_of_isLevelStructure_and_torsionUniformization (A := model5 (mollify A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) base_input_of_profinite_integers z (Φ.L.comap2 r)
    ⟨by have := F.periodLattice4.1; rw [← hj] at this; exact this, F.periodLattice4.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => PeriodLatticeRealization.exists_exponential_transition_matrix (A := model5 (mollify A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(toAbelianVarietyGaloisGroup (r σ)).1, (toAbelianVarietyGaloisGroup (r σ)).2⟩) hr (fun σ => hZSpec _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.torsionSmulIff (toAbelianVarietyGaloisGroup (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end TorsionPoints2.P
